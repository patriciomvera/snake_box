import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2479496 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1400875) (lf 48934106603593) (lf 3522869)) (node (lf 5435957257) (lf 30239992635415) (lf 1013431976714764448) (lf 14228185172)) (node (lf 10330573015638421454868) (lf 4362592289) (lf 139104127639781) (lf 17046683712)) (node (lf 123705863938193) (lf 15906513101) (lf 8389500989) (lf 123705863938193))) (node (node (lf 4630683653) (lf 90673421238059478307602444) (lf 123709622509769) (lf 3195211)) (node (lf 14161240211) (lf 9076653869361651826838) (lf 59930162274341) (lf 102265050841116)) (node (lf 50031738740763) (lf 97926681079912863791333380) (lf 1076488969238724782) (lf 917583)) (node (lf 55528357437477) (lf 53331750363153) (lf 1040449) (lf 55528357437477))) (node (node (lf 1630343) (lf 35737416622125) (lf 51132995575837) (lf 3457381)) (node (lf 117108257235091) (lf 846779546229620890) (lf 13208400242012121219110) (lf 139649520484396)) (node (lf 103914386186389) (lf 7896134315035445444742) (lf 2007267) (lf 15301738596)) (node (lf 1026915284114751620) (lf 14430134419) (lf 3514795) (lf 1026915284114751620))) (node (node (lf 24740957921293) (lf 3959873587) (lf 1826911) (lf 3449251)) (node (lf 100615582834835) (lf 103916332482716) (lf 128108407095464) (lf 126456320278586)) (node (lf 10671579287) (lf 8560262142083443753096) (lf 974935) (lf 10671579287)) (node (lf 127005875298467) (lf 9002984002601856041108) (lf 3522841) (lf 127005875298467)))) (node (node (node (lf 1597573) (lf 58827831894059) (lf 48934106505241) (lf 3522871)) (node (lf 10805715081) (lf 11437512784544503578646) (lf 1859683) (lf 1106032)) (node (lf 88520954929301) (lf 680003) (lf 139104127590573) (lf 15033983072)) (node (lf 12013838499) (lf 13758931085) (lf 139104597409980) (lf 12013838499))) (node (node (lf 13221568645) (lf 8707709976289488437388) (lf 123709622493337) (lf 3391829)) (node (lf 46730922074131) (lf 12416630936) (lf 1603340847750348836) (lf 116558702215196)) (node (lf 120407194837147) (lf 125908377215173) (lf 7584194609) (lf 123159530176596)) (node (lf 3020201989) (lf 123709085524113) (lf 925761) (lf 3020201989))) (node (node (lf 40134926082057) (lf 62125695672361) (lf 123709890977949) (lf 3408231)) (node (lf 117108257235077) (lf 4094124077) (lf 9076870068535266394310) (lf 109963377180726)) (node (lf 8117414157133615939732) (lf 12101460473106039095364) (lf 2023635) (lf 16912449648)) (node (lf 56628540153895) (lf 12544200349672429731908) (lf 3227913) (lf 56628540153895))) (node (node (lf 95117487743109) (lf 12282388643) (lf 123710025195679) (lf 3187075)) (node (lf 118209782161559) (lf 35738356244511) (lf 109412288176133265261609002) (lf 548928)) (node (lf 14966579351) (lf 1794253) (lf 7986798647) (lf 14966579351)) (node (lf 1333091880732508196) (lf 48934106488855) (lf 3211559) (lf 1333091880732508196)))) (node (node (node (lf 1597603) (lf 102816082649251) (lf 48933972287513) (lf 3547567)) (node (lf 14027071633) (lf 105015777091735) (lf 6913024035) (lf 100065759117336)) (node (lf 101715631349909) (lf 1728707) (lf 1957999) (lf 16913031292)) (node (lf 1351717) (lf 778319) (lf 140204243271902) (lf 1351717))) (node (node (lf 13221798021) (lf 4228243495) (lf 1794139) (lf 3473751)) (node (lf 1946361877) (lf 94905178124558541550665754) (lf 130307497435301) (lf 139648446742556)) (node (lf 120409073868947) (lf 125908377182341) (lf 974931) (lf 126458199326806)) (node (lf 125905424130211) (lf 6107603027) (lf 3195139) (lf 125905424130211))) (node (node (lf 92919001325701) (lf 91882494649641645491191824) (lf 139103322218709) (lf 3309935)) (node (lf 1237015) (lf 4362575901) (lf 9076870067985174806694) (lf 126456051843126)) (node (lf 2080595991) (lf 128106595147973) (lf 1728691) (lf 2080595991)) (node (lf 88859811084653856798556166) (lf 12544200349672429617172) (lf 3211535) (lf 88859811084653856798556166))) (node (node (lf 9961593105864873607174) (lf 837769598262853778) (lf 140202699612375) (lf 3383707)) (node (lf 6715326495144419672198) (lf 140200551866551) (lf 16040943787) (lf 1695808)) (node (lf 53328528744465) (lf 1925339) (lf 17114783927) (lf 53328528744465)) (node (lf 101716168335497) (lf 103367511432038939215052822) (lf 3440941) (lf 101716168335497)))) (node (node (node (lf 1409359877) (lf 1053944579064422562) (lf 5973286937) (lf 3227975)) (node (lf 10134659219) (lf 7010591510958326464662) (lf 15772475619) (lf 126454038577176)) (node (lf 7969822186296669536392) (lf 55530236715013) (lf 110621361578709332567638062) (lf 13422690376)) (node (lf 3020202019) (lf 1827023) (lf 1148553160883421374) (lf 3020202019))) (node (node (lf 581639) (lf 12819226795) (lf 1810525) (lf 3514795)) (node (lf 1946329093) (lf 105016045559963) (lf 9003056068993060733092) (lf 100067101294636)) (node (lf 1286173) (lf 1630279) (lf 811091) (lf 126458870415456)) (node (lf 125905424130181) (lf 14430150867) (lf 3350935) (lf 125905424130181))) (node (node (lf 110512261177481) (lf 450611) (lf 139103322218653) (lf 3252619)) (node (lf 47832447000599) (lf 103916399599773) (lf 128108474212521) (lf 12482773050)) (node (lf 10805829787) (lf 8560262142083443769540) (lf 16443547861) (lf 10805829787)) (node (lf 127004935774371) (lf 117112149942421) (lf 3227927) (lf 127004935774371))) (node (node (lf 927837191354318982) (lf 169328146415636) (lf 123710025212065) (lf 524295)) (node (lf 18143619768341) (lf 140200551833759) (lf 62129722662989) (lf 15301640256)) (node (lf 123705863954589) (lf 7315497029) (lf 974937) (lf 123705863954589)) (node (lf 8560081976655523119240) (lf 9076770979996205891734) (lf 3391797) (lf 8560081976655523119240))))) (node (node (node (node (lf 1106053) (lf 32438747504683) (lf 5973401685) (lf 3359031)) (node (lf 3288604689) (lf 34638307581975) (lf 1013431976714698912) (lf 14362402902)) (node (lf 10330573011789929414664) (lf 11806208975238779502624) (lf 130307900350637) (lf 14227767363)) (node (lf 123705863905425) (lf 14027432077) (lf 14020088513050138345532) (lf 123705863905425))) (node (node (lf 4630814725) (lf 130304812884133) (lf 123709622509721) (lf 3244363)) (node (lf 7748434236364146507923) (lf 9076653868811560468630) (lf 1603340847750594628) (lf 10469507100)) (node (lf 10404368998033204142098) (lf 97926681115943859833552900) (lf 1144045712696787118) (lf 1695856)) (node (lf 2751766533) (lf 101553310987325458780586000) (lf 1024113) (lf 2751766533))) (node (node (lf 1122313) (lf 62125695688745) (lf 68725718556701) (lf 3506533)) (node (lf 117108525670547) (lf 855786745484361882) (lf 13208400238163494748198) (lf 102266795671606)) (node (lf 103914654638229) (lf 8486430125394151096454) (lf 2007251) (lf 139653278580836)) (node (lf 1026915284316102788) (lf 14698569875) (lf 3547567) (lf 1026915284316102788))) (node (node (lf 42334217805837) (lf 3691405347) (lf 105785658228184424664121374) (lf 3473785)) (node (lf 118207768879251) (lf 138551150084252) (lf 1925227) (lf 12483166266)) (node (lf 12819095707) (lf 876635) (lf 974903) (lf 12819095707)) (node (lf 127005875364007) (lf 9003002017000365523092) (lf 3244315) (lf 127005875364007)))) (node (node (node (lf 1335431) (lf 102816082665643) (lf 5973401625) (lf 3359035)) (node (lf 11879456905) (lf 11437512780695877238806) (lf 6913040483) (lf 16912449543)) (node (lf 84122774184073) (lf 811075) (lf 130307497500845) (lf 917571)) (node (lf 15235063971) (lf 15906611405) (lf 139104597278908) (lf 15235063971))) (node (node (lf 13221601413) (lf 3288719399) (lf 119311307448473) (lf 3473749)) (node (lf 1946329107) (lf 12416516248) (lf 130307497681093) (lf 117658213859356)) (node (lf 102814874558611) (lf 117111478853765) (lf 13577312605488510795824) (lf 14227996756)) (node (lf 6778363941) (lf 941365585509941392) (lf 794689) (lf 6778363941))) (node (node (lf 79791760533807327459983364) (lf 62126769446957) (lf 139103053766869) (lf 3457383)) (node (lf 117108525670533) (lf 4094124061) (lf 9076870068535266394278) (lf 13893025846)) (node (lf 8117414157133615939724) (lf 12101460469257547055112) (lf 2023603) (lf 17046683760)) (node (lf 56628540137507) (lf 12544200349672429731860) (lf 3178765) (lf 56628540137507))) (node (node (lf 95118293082253) (lf 12282388627) (lf 140202833862871) (lf 3219847)) (node (lf 100615985488019) (lf 69823216705591) (lf 16040960235) (lf 1597504)) (node (lf 14966841503) (lf 1925325) (lf 7986667575) (lf 14966841503)) (node (lf 1333088032240467976) (lf 103367511432038939215151174) (lf 3375401) (lf 1333088032240467976)))) (node (node (node (lf 873787397950718084) (lf 129204361715875) (lf 5973385241) (lf 3178821)) (node (lf 14027202705) (lf 105015642841255) (lf 15504023779) (lf 10201071640)) (node (lf 6789122479188201341064) (lf 1859779) (lf 62129856929895) (lf 17047249022)) (node (lf 24741763391523) (lf 909391) (lf 140204243271870) (lf 24741763391523))) (node (node (lf 73735) (lf 7449468967) (lf 14967070875) (lf 3539287)) (node (lf 46731190542357) (lf 94905178115550791936065562) (lf 134705543946405) (lf 11274813480)) (node (lf 837756402579759250) (lf 7822338331541218279556) (lf 974899) (lf 14362214486)) (node (lf 125905692565667) (lf 5704933395) (lf 3227907) (lf 125905692565667))) (node (node (lf 110512261111941) (lf 97318524526761) (lf 123709890928797) (lf 3441009)) (node (lf 30238247673875) (lf 8389140541) (lf 128108608659657) (lf 12214730806)) (node (lf 4228112411) (lf 128107132035271) (lf 1108019663920054450) (lf 4228112411)) (node (lf 88859811120685952352403462) (lf 119311307530437) (lf 3244303) (lf 88859811120685952352403462))) (node (node (lf 1302673) (lf 4093943829) (lf 140202699612319) (lf 10470088732)) (node (lf 7895918115861830975622) (lf 140200551866543) (lf 1071986469458690218) (lf 14227767360)) (node (lf 53330676293657) (lf 1053962173398220994) (lf 16577781975) (lf 53330676293657)) (node (lf 128105521160359) (lf 9076798002144061571270) (lf 3457325) (lf 128105521160359)))) (node (node (node (lf 2483101701) (lf 1417261) (lf 123709622509781) (lf 3342663)) (node (lf 10403094675) (lf 9076653869361651925158) (lf 15504007331) (lf 10201464856)) (node (lf 7969822190145161576584) (lf 55531042086981) (lf 140203773485287) (lf 138551887888456)) (node (lf 6778298403) (lf 1958095) (lf 1040509) (lf 6778298403))) (node (node (lf 1122439) (lf 12819226791) (lf 51133398294557) (lf 3375461)) (node (lf 5704491029) (lf 105015911211163) (lf 9003074083391570215076) (lf 102266124582956)) (node (lf 85837127663781805736280084) (lf 56630687899719) (lf 811059) (lf 15033303136)) (node (lf 125905692565637) (lf 14698586323) (lf 3416479) (lf 125905692565637))) (node (node (lf 110512261243017) (lf 483379) (lf 139103053717709) (lf 3375481)) (node (lf 47832446984211) (lf 139100906021037) (lf 128108541542600) (lf 13087752250)) (node (lf 10805829783) (lf 7969930299079227113608) (lf 2023543) (lf 10805829783)) (node (lf 100617059377319) (lf 9003002018649834406084) (lf 3375385) (lf 100617059377319))) (node (node (lf 1187857) (lf 1387141673934684180) (lf 123710025179345) (lf 1105984)) (node (lf 13745439023113) (lf 860289795624386718) (lf 62129722662957) (lf 15435874368)) (node (lf 123705863954585) (lf 5167947789) (lf 25233899608) (lf 123705863954585)) (node (lf 8560118005452542083208) (lf 9076798002144061472918) (lf 3424565) (lf 8560118005452542083208))))) (node (node (node (node (lf 1204357) (lf 58827026571307) (lf 48934106603545) (lf 3408183)) (node (lf 5436219409) (lf 11437260579116744491030) (lf 1013431976446263456) (lf 15033491552)) (node (lf 10330573015638421454856) (lf 565315) (lf 139104127639725) (lf 14228676692)) (node (lf 11208532131) (lf 14832738501) (lf 139104127525053) (lf 11208532131))) (node (node (lf 10000343173) (lf 6936768500368374268044) (lf 119311441666201) (lf 3342667)) (node (lf 1220629) (lf 101717107875993) (lf 1603340847750594596) (lf 13087506460)) (node (lf 87421711769747) (lf 117111747322053) (lf 62129856946257) (lf 16913129596)) (node (lf 6778331173) (lf 123709085556937) (lf 1024065) (lf 6778331173))) (node (node (lf 22541666164741) (lf 35737416605737) (lf 123709890978005) (lf 3539301)) (node (lf 86321931657349) (lf 1548349) (lf 13208400242012120989734) (lf 12214337590)) (node (lf 121508719730837) (lf 8486466157489704943750) (lf 2007219) (lf 15435956326)) (node (lf 1368103) (lf 8043744303020015894674) (lf 3178761) (lf 1368103))) (node (node (lf 9887797112474236461060) (lf 3691405331) (lf 123710025195735) (lf 3506553)) (node (lf 100615985504407) (lf 1564735) (lf 7449976939) (lf 138550948364346)) (node (lf 14966579355) (lf 12175328519692063703106) (lf 8523800631) (lf 14966579355)) (node (lf 6715398561535624495238) (lf 9003002018649834291348) (lf 3522845) (lf 6715398561535624495238)))) (node (node (node (lf 1335443) (lf 102815948431523) (lf 6510288981) (lf 3440961)) (node (lf 14026940553) (lf 11437512784544503480342) (lf 7181475939) (lf 16912539772)) (node (lf 101715094462613) (lf 1614019) (lf 139104127393965) (lf 1597552)) (node (lf 11476983971) (lf 663631) (lf 139104060407996) (lf 11476983971))) (node (node (lf 11074183301) (lf 4228259887) (lf 123709622395033) (lf 3490133)) (node (lf 46731190509587) (lf 1531963) (lf 125909316706469) (lf 10469900316)) (node (lf 120407060603027) (lf 125907571875973) (lf 1007735) (lf 138552693194836)) (node (lf 6778298373) (lf 1728595) (lf 3162371) (lf 6778298373))) (node (node (lf 79791760605864921497911300) (lf 62126769446953) (lf 121510733455517) (lf 3539303)) (node (lf 702645114753925252) (lf 8389107771) (lf 9076843046387410583718) (lf 116560447045686)) (node (lf 8117414157133615890572) (lf 12101460473106039078920) (lf 1859795) (lf 139654889193596)) (node (lf 56628540203047) (lf 12544182333624451366932) (lf 3244301) (lf 56628540203047))) (node (node (lf 95118293049477) (lf 12550824099) (lf 123710025162911) (lf 3391869)) (node (lf 118209782145171) (lf 105015911309487) (lf 15906726059) (lf 13422362688)) (node (lf 1318945) (lf 1794243) (lf 17114783975) (lf 1318945)) (node (lf 1333091880732508168) (lf 103367511432038939215151126) (lf 3457321) (lf 1333091880732508168)))) (node (node (node (lf 1089541) (lf 1053937981860438178) (lf 53332287234073) (lf 3342661)) (node (lf 7674638256168252833928) (lf 105015642841239) (lf 15772459235) (lf 109961363914776)) (node (lf 7969714099905612644488) (lf 1613893) (lf 69826572574823) (lf 116561655005256)) (node (lf 2751766563) (lf 1712335) (lf 140204243140798) (lf 2751766563))) (node (node (lf 188423) (lf 12819243183) (lf 14698569883) (lf 3244383)) (node (lf 1677893637) (lf 105016045559987) (lf 9003074085041039229124) (lf 125355600674856)) (node (lf 981871590655615122) (lf 8412634141899923931268) (lf 1007715) (lf 138552827412566)) (node (lf 95119098552453) (lf 6107619411) (lf 3252619) (lf 95119098552453))) (node (node (lf 92919001391241) (lf 97318390276241) (lf 139103322218701) (lf 3457393)) (node (lf 30238650343447) (lf 4094009373) (lf 128108608659625) (lf 138550679928886)) (node (lf 4228112407) (lf 119311039013061) (lf 16980549861) (lf 4228112407)) (node (lf 96218610196643) (lf 121510330785989) (lf 3293455) (lf 96218610196643))) (node (node (lf 1433745) (lf 169328817618980) (lf 9371954918371161129118) (lf 12214919222)) (node (lf 7896026205551422750854) (lf 140200551866527) (lf 1941613) (lf 14362001472)) (node (lf 87046201075363972919820304) (lf 1679437) (lf 16577781943) (lf 87046201075363972919820304)) (node (lf 6789194545579406164104) (lf 8191327264458147414166) (lf 3309873) (lf 6789194545579406164104)))) (node (node (node (lf 4630585349) (lf 59926672416805) (lf 119311441764553) (lf 3490121)) (node (lf 14161191059) (lf 9076653869361651925142) (lf 15772442787) (lf 139648178307096)) (node (lf 7969822190145161560200) (lf 55531042021381) (lf 140203773485231) (lf 139651399532616)) (node (lf 3020234789) (lf 1712209) (lf 1040497) (lf 3020234789))) (node (node (lf 1237127) (lf 16040583343) (lf 53332555767885) (lf 3391845)) (node (lf 5704425477) (lf 855787295844221098) (lf 1892455) (lf 11543248940)) (node (lf 85837127663781805736230924) (lf 98530627489893313900199942) (lf 679987) (lf 138553498501216)) (node (lf 774711505958748292) (lf 14295916691) (lf 3449251) (lf 774711505958748292))) (node (node (lf 6198790635083801870468) (lf 417827) (lf 121510330736797) (lf 3408249)) (node (lf 47832447049751) (lf 139100906021021) (lf 128108541542568) (lf 109963645616186)) (node (lf 12819112095) (lf 8560226109437932765320) (lf 1040503) (lf 12819112095)) (node (lf 127005338443943) (lf 8117540287063797563540) (lf 3408153) (lf 127005338443943))) (node (node (lf 1140957193) (lf 169328817504276) (lf 1013431976714764496) (lf 1597575)) (node (lf 48929945346069) (lf 4362592317) (lf 62129722466349) (lf 917568)) (node (lf 88521223381137) (lf 14027432133) (lf 8255266875) (lf 88521223381137)) (node (lf 8560118009301034123400) (lf 9076798001593970114710) (lf 3473717) (lf 8560118009301034123400))))) (node (node (node (node (lf 1335429) (lf 58827831877675) (lf 5973401673) (lf 3473719)) (node (lf 14026940557) (lf 11437512784544503578662) (lf 1013430876934635680) (lf 917511)) (node (lf 10330573015638421438472) (lf 581699) (lf 139104127590605) (lf 14362894422)) (node (lf 11476967587) (lf 15906480325) (lf 139104597410012) (lf 11476967587))) (node (node (lf 11074084997) (lf 8707709974640019669132) (lf 123709622493385) (lf 3244369)) (node (lf 1677893651) (lf 12416630952) (lf 1603336999258325028) (lf 13892812828)) (node (lf 102815008792731) (lf 125907840344261) (lf 62129856946225) (lf 17047347326)) (node (lf 55528088969221) (lf 123709085556881) (lf 925793) (lf 55528088969221))) (node (node (lf 22541666230281) (lf 26941055115281) (lf 139103322218715) (lf 3359079)) (node (lf 117108525703317) (lf 4362575931) (lf 131407143526599) (lf 13087719478)) (node (lf 8117288054694580748428) (lf 1646665) (lf 2023651) (lf 139653412798566)) (node (lf 30239321546787) (lf 1744981) (lf 3211529) (lf 30239321546787))) (node (node (lf 9887797121270329483268) (lf 12550856883) (lf 140202833862875) (lf 3539321)) (node (lf 118208171548823) (lf 35738356244535) (lf 7449960547) (lf 139650460008506)) (node (lf 12819095703) (lf 1679555) (lf 7986798679) (lf 12819095703)) (node (lf 1384489) (lf 1761367) (lf 3244321) (lf 1384489)))) (node (node (node (lf 1597587) (lf 129205167038635) (lf 5973385289) (lf 3522881)) (node (lf 11879587985) (lf 105015777091763) (lf 6778806307) (lf 17046757502)) (node (lf 119307280507029) (lf 1630403) (lf 1067481769849749676) (lf 16912449603)) (node (lf 8338730055520019054755) (lf 647239) (lf 1139544861982818492) (lf 8338730055520019054755))) (node (node (lf 13221666949) (lf 7449485359) (lf 1008925627771322520) (lf 3359063)) (node (lf 5704425491) (lf 94905178124558541550665770) (lf 130307766132933) (lf 138548935098396)) (node (lf 120409073885339) (lf 125908377247941) (lf 974947) (lf 139652204838996)) (node (lf 95119098552483) (lf 5839167571) (lf 3187075) (lf 95119098552483))) (node (node (lf 92918464454789) (lf 62125695639569) (lf 123709890928845) (lf 3441003)) (node (lf 954846693886673028) (lf 4362575917) (lf 9076870068535266164902) (lf 117659958689846)) (node (lf 2214846487) (lf 114912455614661) (lf 1859763) (lf 2214846487)) (node (lf 88858040197222780681601030) (lf 12544200348022960848916) (lf 3162383) (lf 88858040197222780681601030))) (node (node (lf 918828891648401540) (lf 12550824083) (lf 140202833862815) (lf 3416479)) (node (lf 118209782210711) (lf 105015911309471) (lf 16040943843) (lf 647232)) (node (lf 35736342732825) (lf 1925315) (lf 17114783959) (lf 35736342732825)) (node (lf 1333091880732491784) (lf 103367511405016791359471638) (lf 3522857) (lf 1333091880732491784)))) (node (node (node (lf 872488965) (lf 1053944579064430763) (lf 6510288921) (lf 3211591)) (node (lf 1812127763) (lf 105015642742935) (lf 15369789603) (lf 117657945423896)) (node (lf 7969822190145161576596) (lf 55531042054213) (lf 61030076833839) (lf 117661166649416)) (node (lf 55528088969251) (lf 1695943) (lf 140203706269886) (lf 55528088969251))) (node (node (lf 319495) (lf 11745452199) (lf 999920078253867162) (lf 3318163)) (node (lf 5704458261) (lf 105016045559979) (lf 9003074085041039229092) (lf 11275206696)) (node (lf 981886983952629915) (lf 8412670172895966150788) (lf 1007667) (lf 139652339056726)) (node (lf 125905692598437) (lf 5839151123) (lf 3326211) (lf 125905692598437))) (node (node (lf 110511187435657) (lf 1466419) (lf 123709890863261) (lf 3482023)) (node (lf 47830836387863) (lf 8389107741) (lf 128108608430249) (lf 139650191573046)) (node (lf 6375596055) (lf 128107132035269) (lf 16980549845) (lf 6375596055)) (node (lf 100616656707747) (lf 121510330785941) (lf 3326223) (lf 100616656707747))) (node (node (lf 1433759) (lf 169328817618964) (lf 1843297) (lf 12483354682)) (node (lf 1253401) (lf 140200551833775) (lf 62129722712165) (lf 15033172032)) (node (lf 88521357631641) (lf 6241755205) (lf 16577650871) (lf 88521357631641)) (node (lf 8560118009301034123428) (lf 9076798002144061571222) (lf 3375413) (lf 8560118009301034123428)))) (node (node (node (lf 2483200005) (lf 90673421238059478307651620) (lf 119311441764505) (lf 3162443)) (node (lf 10403111059) (lf 9076626847213796245654) (lf 1876069) (lf 100066027552796)) (node (lf 32437539397651) (lf 97926090784102505085681668) (lf 140203773452463) (lf 14228774996)) (node (lf 24741763391493) (lf 62127843418185) (lf 1040481) (lf 24741763391493))) (node (node (lf 1368199) (lf 26941189365801) (lf 53332555767837) (lf 3424613)) (node (lf 86321931657363) (lf 855787295844221082) (lf 13208400242012121219142) (lf 11543642156)) (node (lf 103914654638235) (lf 127008023060679) (lf 2023669) (lf 139653010145376)) (node (lf 1026915284316102818) (lf 14698602707) (lf 3482023) (lf 1026915284316102818))) (node (node (lf 7379382255801213173892) (lf 417811) (lf 139103053717661) (lf 3424633)) (node (lf 84023517546408279781031942) (lf 139100905906333) (lf 128108541313192) (lf 117660227125306)) (node (lf 14966595743) (lf 8560262138234951729288) (lf 974951) (lf 14966595743)) (node (lf 127005875314855) (lf 9003002018649834406036) (lf 3490073) (lf 127005875314855))) (node (node (lf 3288473609) (lf 1499191) (lf 8302034753247350751392) (lf 1695879)) (node (lf 48929945346057) (lf 35738356162593) (lf 59930162339885) (lf 16912449600)) (node (lf 123705863938201) (lf 14832771277) (lf 2072701) (lf 123705863938201)) (node (lf 8560118009301034107016) (lf 1777753) (lf 3506485) (lf 8560118009301034107016))))))
set_option maxRecDepth 524288 in
private def p2479496 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xe8a06fc03501bd11d62ac87fc8757155c3ff4333861a0cca02ec03b00b9017e01d805e872b0e541d540f3807a03ca07ac03d01e903c601e80f087370e6c29041e5807e07921ccc39908e90f1618883c4866b0c3419a45238736148a1a2c30f06890d06187834086870c3c1a14789807a1e2243fc48b098119c62358480899315cc19f84c88cc7097c12e81a30b6916c62a3853f097500062d880008c17198c3b384a8846b19c4305408f811e08d243ec497031d178e29d84a48b6703b414e4123824600042d985e28cdf2174314c57b0c03199c32e86110cde180431487a58f4a09da43dc0e907e921e6133820f057921de0d2874087f7146c2c943f587ea15241fd48758ae60cfc1fd46d78aba1b5a439c259050d1b3e2b085630d9d0cde186833690e309642b181a50f7521be19f83f290db09e42f681e890d7038c1fb47d1853a0a6c07287d08b37168c2cd874a8e8f15743a346b58356067435a48698ac61b42433c5710b29219617b82f900f1218e1d4848490c303a408d485f875e0fba400c1dd0a3e132a029c0531001217629985310ef1216e06883f690b300f402083fc90af168c37e4855862e103c2974853841a063a3f8c53f0a821fc2428c06b02fa05322d6c6690b5a00022e4c6590b91213e2b6849b0aa5213632385ea8ef309dc3bc83ca90970b4c38046258162211a1b2c62506c921260d281ee908f041c2fc8276908b096c16382769087096414548418a920f6a41fc2cb04ed1e9e1dc841d07bd0f96225843684770a7c14e823b0f4d0f761ee854307c904ee06a80d3027520f60d287ac9077071414f482f862e20ba41cc2790f4b14f41e545ed8f4a17b241bc1c503d920d606c856b0511178619d84c28b87170c2f04833891612fa418c76904f5200e0d587bb900615ea3d4c76f04ed1c163dd85ec8b7f16fc2f646dd8dba15ea31ec561075e16ee2bd8705079514be31e85bb0cba15ec2978531094e1ea41e6482981da0a7a36bc5630dad188e31183648c7b18a431e88288bbb1774314482f8916128a416c0e907f120ae24584fb094920a625385390799209e18b879e904b03a414e48238822208602481068e8f157c3a3481f81d20a9414e481d816e0f3240dc55f1033103c2bd48178e0220562d4874a9027075c14d45df8c72177a408c32d09711dce1648772844f0b6c10782268ee7096c3b940298ff606e40fd84b709720e1c01483328eeb05ec3ba480f81d20a7a406c4930ae60cfc26984cc850f15a40e4828690171d5c13b4809839207a2403c55305860eec0b08134900b07240f548038eae09d23ffc44b0ffd18be05b827c838719c431741bf837e001c0e14801837207ea3ffc3bb07c51ff6249832909a612e23fdc55903720cc425c47f988ca0efc1f947f787760f6a3f8c1df099919062df86410395187e35685a90d4516be2d7861f06c9073612d82c704e9072e24584a481b70a2414380db039a072c09d44e7868a135c1a044e589ca139c2514081869602041a445658ed209d2175c56505d60a223e6c7cd0d65049e1058079024e0bbc15f420b84161fc23fac32909691fce19f857309991fc617682bc8fdf0bcc17a80788fdb1c043f5c59d0df91fa6235856f0b291f9e2d486888fcb083416047e3818e1f8622f855707720f7a3efc5a10d6108e615f82c102ba08e23eec2dd0b151f6e178829c8fb310ac06381148faf1bdc3eac5a70df91f4e2d585a90e751aee16782c70d751f460ed80788f9f1de41e64239847201e23e6c5a90d6d1f2e28484b68f9313d43e3c4390b0d1f161c383850b0d1f0e0ef81fa8f8316a434d47bf8b521c623dec7490a1215542c347bb8b7e198a3dcc33f0ae60fe23dbc6fb0cc21be23dac559065212e23d9c1d704d20a7a3d8c59f0e011ebe3be82788f5b096413c47ab8ac6096414347a98c82195c31542a18a960a8211ac2350f4f057403c47a58b7e17f22f2c5c30bc917ce32b85f28eb31d6431e47a38cde18f23d0c3bb07bd1e7e1d783cc8f3b15bc1fb479b8aae1d6a3ccc5fd0b7e190425347978aaa14242c44795879a1c163b0865c8db71c1400946618916129a31fc6610c7d19de36d86770025188624e855282cb059409a46038c0619c42ed45d180e20d942e8866b0c410f4e2a683d309711e4e22f858a8f2311441ef478f87720fe2304c5c30c11197e330865e8f1b124c26a84ca8f17191c32d478982c2027c078478787720fda3c2c163086d1e0e0e484c08f03102c38b477f84ee1df62e186008ef70ee41f945f98bf2177633785dc8ef317042ff477781820ef41ef4775830601e22e2c071009a173c33485c48baf15a4260853b051516e603885b90bad1dce0ce82748ee306ac13a476f8c0215ec2e186668edb0c541e6462d834a09d22e0c5c10c591dae12d82768cdb19bc33646dd8b9a196a364c3c30aa5191e33886468b9b19c4301413d8cbe1984306413b800201c42d8866b0ba1047e12d82590dba0bc43644067827a04ec033811f0b9a16d600085b38b6a16ca3b4c5fd0ecf195c320476584b209da307c5c30c1d1d8e17882e08ec319bc314475f80e601d417d475d80020d942d986590c451d6e22885868bf719742bd45bd8b7a17ea2dbc0010b7216da3acc66f0cb91d5e32e87558cde17e23a9c18102f201e21b7c36f00251d460e484c10a760a1a3a7c32907b5) (q (ReplayFast.packedGroup 6 0x3c1cb437d86fa0e52455c1c30c8e22ac1f745478a8e14fc25b48d583be15d4451405389b2014a25ac4d90969228e26a88a291a714042c440a9833602a21a0c4cd011701041a0405f8116017c0fd42ed84ce076c176829a91a30f6c1ef802f01320c4a415c1ab105503b61e080ed07f9233e24585e087430e841a648cd853e059c14d483185e2164a409c2c50d4609ec0d582df0d790f8627d81ab1062072a1c2c3e107be0e1419a4519807a00fc14f41f783ee009c0fe441584d2204a079c1990b69027e04f80f2863b09a4135863882e70c7428c416182e61052079c16101e5188e063842b07b9082631182090ba51e4620d87909197119c2ca48c984d2078414f48c7822e009408d482984d20c3a2e7c4110b9d022e0fb808b03f51a9e135882888c7124c0dc81b1061e1332150c6a708c50a661508298899f15cc26b833f099d10560248415020d13de2b784f681e30dcc007801106220c3c30c846b0ade0ff41f9842301e109c6008827081370f0c04d8436918b09642b187ba84e3003c004837304e2220a250c0bb0a410ec61e68539094502a625080a907620f3245fc5330a7622fc2bd48038ac6096416a8802821f043c14f48c391761b62460c7050af50c7e2d68613063d22fe3ac84a48f870a943e148bd854a039408d415b823a056c08c479987be0f6c05283150f3209f2117c22f0456130245dc5a90dc502ae0558276917309d429d84a6916f124c45ac555096922ce0d284a88feb15643fa480b825210da331c57b04b202c440545fb834217ec0e546338f1613122fdc7a30bf518c612c82748c0f0c541ed45d58ad20364204833b0baa0fbc29e85390516181c26145d58ad218cc31886090baa0a2c29d84c2850714f41f741058b8617bc14181048c57031c1ee45e38baa18aa2eec5e304e9173e18b85dc8b9706940f4422984fa198c13b4219804a00b40fd406d836a01b4114822509da08620b4c3f907e605a404c80f080cb173c2e5806491630ebc1f548af87720f6a456c0d107e922ae29c84be9153112c1ef48a7834a072a316c2590c59229612c81c910d9190e05b86968bbb02dc32145db8bba04021f6c3ed0bb604021b7c1b303760dba451c493099922862a883de913f150c1f9489d8002185c19e4215846e08523e7c1ad04f108560c682148c870694321853b0a721f3c13c4643834a190a303c5d50c0d226e1ef883f805e0cd21dbc0b1107d0ed61da83b70eb92266134826b0619098e13182650001225e2ac8329097215042a683e0912b03b41e087b88f3f10143cf48938c2a0c820a7c14f0205123624684a28beb1c64399880d0e8913e623584f885070a0c0f642518bea09423b6c083020d1746343870b0ba11c9624984d3096d1c7e052876c89f3108424044f7877e154a1d9c497097502a627c84f709420d942db83b301520f32327c72500220024007864e838f1c7c0e3483b83d6034441d48918a1a2232447c507111b1c8c0088009001e004a445c25b0dd52226124824d0d79006e0f4801b03d9221e02481ea910b14243a0488386220c4c2a9488187960ddc1e6480186120c141e6458f8a1215542c747ff816e2112067c09b019d0c9e19384d309691ff624484a48a4708f429147d18a02163a0e3c009038d190e25386450c861df42e082790a7a20722d7c221043e019410385af0b951c1e37887068f0305bc35644638012118a3a7c0350066040a389c19d0e191c462ea85fc8d9713ac1cd464b8d960044004800f0c95176e0e185da82e3011c0b881068e1b01240f74709808a07aa030c24700c20882383c011001e002431c46eb816e09da36dc3f507ee01041df83c100220c4231bc54d07e5118e008800f08c5071e00886368327071c0c981ea866712e425b838706651b1e0d081ee8d4b058404f80f48d3b146c24c84f28d2f096432c82770c0b1d54302468d8d3a106438e46858d0a1e0434a4685880e106434b468387ea0fdc2b983428d03156433fc4950aa519f613382f1058519d6137826d06d919ce2ac874e812b097412f85b4809f013c04a466b8ab212ea334c11d0226107c07a465984b20a22098c13106d918de00786368caf15142a8826d061a0f8a093c2d9024d004e34480128cab1a1432b464f8d1a1952325c6750c9d18e633d864a8c6f1a0436d46198d0618e2231c6730c6d0e5e3478618871f0e5c23143738cfe0dca187c041061d0d161cb834486830e5c1a04343872e0d0a19ec38f060e0cf21b9c67d06e500460088372801300241b9400f801e0dca009c70d0025195e38480128cab1c44009464f8d8e004a325c6eb002518e638380128c6f1a9400946198e26004a1b6c36d00250c3e187801286230c44009436786ce004a186c30d00250c4e189801280e318dc03845d98cb21762308c6590c31000633580008b9f19a42e745ef8c2217ba30ec6390c3918f632b86548bab195c32544e98c9e13a2038c5d500e1173e2e780708ba7174c03840db8ace036a2e2c2a50fa104ee01a813a80530024014412784ce049a290c4030c79146601985c489cf15b440043e587760f92113c505044d118e18784e68417099c10542eb84c20baa0e9c03703a5073e01b81ce83a300dc0e843a387261462190c30506410e461c8846286470c14191431f860a0c7a026c0330099012e019804a867b00e419e438d871a) (ReplayFast.packedGroup 6 0x1704080816f0d620b742c581278aaa1fc43a189090e3901ae228855708360ee42a9849b063d013e027806b0abe21a2035c04f0e8e1b3c48b855f0df60b1c0a586e0809f013c03585630da901ae02786d7058a245c0f780f70ab6158c03586c508d60b4416782c70b221a7c35c86c30a36116446e85c90a8614343a8864a809f245c0f7855d01ee013c425806b024e052e17887e8824f049c16682d30db1049e37286fe80d7158437a82d30c79013e162891703de157407b855b0afe013c31e846b0ba21fa42c882f10a36033c46e854310b20bdc178806b10c9033e46d806d85a20b1c350406b88b223743a9858d0aaa120c1d38093010e143c0a6814b00da033a027c2c508ee1a3c38082d1059e0b1c358890b0d821b9c429812703020954035814b025e04ac1cb81b5009e089c1d387268dcb0b1c37248db8db20b2c351463d8ac218f437a47318a0212ea367c55f0ac21cc20fbc54f03be13340fb88288d57135424987fb0dbe154a31ec5610abe156c36787310e6a077c355445b88b618f2437c2f104ce0a8a36fc1df1052228a355c2d1058e1aac36f82f104ce21bc43b488583b601e243bc2dd057d21be04f82a2908f0f042a9482984d620a23edc5a30e8114be2aa84550a5d1866004800f0022186232ac4510772106c2a98903115d18f60078009002219522e7c55f0b9d0cbe198832f0beb0dcc00780110619173e2d387448af3156422d852f8a0e161a14bc4970aa507be3e68579122e24340f7829705290e7613387da852f0a5c37980b70ac21bd423585630d8a157c37d85330ab616442ca85110a360bc437e86d90a5e1bb402485cf0df215542fa86eb10ba211c2fe843902da18f42c3848309ea14241ce88890a5517d616282cb11ba1a8a297c33f08421fe43838455074a11f214bc5610dea03dc2e8829590ae1bfa0f7c5a503dd09e6210886e83df245c48e85a9078e243413c88db093e158439980b70ac61b4c3a487190aaa01243f482f10dc60b1c42e81ef087222142c34279921a245c2d485630ac2157c48d8297122e2434235855b0fd2164411e89170842243423580f7055624742d480b70ac6157c3a286d30e8221dc19f887505f214bc01e8295062a01e413c83a900860d6a14bc42108d61fa41a387450da617d414b8874923b16942d48917121a1d2407b891b0e5617462ab85d09237158439945d188d60ee420d84510ba21e74483858b090202640a180cc8f27155c3c949198132033248bc90f122b1f4c37b432b86560f72489c2670aa5244616f858e921f16ac3ea490d8aba1c042ae88148e531d044848718807f00f401f82988d531ca422c86a892171cfc22c86b083df067412281ee9213104447e46258a661892477c45b0e0d1e4e16f8792907715341ea84ba8de30ee441d40078de2001a078c6f101e109c6378827080131bc4004400f8de2003a36dc6f10db500463788010811f1bc404748658de221923f7c6f10fdd171637885c480a71bc402947758de21dd211cc6f10471049e378812680f31bc403c47538de21d4a36ac8ef0da9212e425874c8fe3135c19f87f080531354014490787b600bc1ef483f87b60f7c3e2883e8053124c231802900bd2416046809303f920ee20e867284f314cc2ad82790bfe17f42ef85bf1076040a46dc74111b61c62312c16f0c49236e2e7872a83df14cc46d81ee92070f7c0178898920322143a448ff86520f7247ec31710391c8e209857a8de31c8c2d486f0903f15dc133881e91f70b543b240b5814e02d42db464381b2190a1f5c33b07d523e618a84a883cb06943e74095812a09f20c6c18d03c923de0ce827c904b15dc41245c988b20b742c6404b809617242e948f584fa10e4162858c8c17103c18b860b0af519060d281ea894b159425242658c8217f2069c26501a60a2a475c43908f920ae0d28565114d0a3641581ab0ac90a1614685330509001e00385a50dfa168c00348e58b461d2a2fcc5f902011f963d188a6800f002c00387e505b223d447585a70b5223942c684590ded23d616c87491122163422c87d30df923ce47888eb0e9123c62d2885691df0b4c362485383b2214a476c7590cc121de43b86b691d716a437f48e98aae1e4a473c5a90e91239628685050021238e3b4827c91c316241c5858a817315542c585870a120b8204ac0b901291f9616c812f0cea1f923e7c8bf04f102a605b87cf015209e246fc0b70795074e00085e903a5237622c858a87630c5c20783b08f5f1ebc333465180e2194241cc761107113b627682bc90d70f0443548d18b521b4a2dac1a3032a16d2455c46b08461202301c6030511214e136849b035e214a3c8c48b0ad2072441e871109851d4609784368a83155c2258586863f150418f45d187721e4228cc5690ea10ed62b388aa863f15344684305860a0c7a036c00700d90c2618483b484771c842e840538a3208ea014c0530051118e26a8462876f096c1db465784de195a3c8c5570f2120b62bb882c864f124c19348d791221afa353c5770d4d03b62bb80ec8fa315543e848918a0a2242447c501111d221644286be871f01041c7434580820d121a1c04106851c9e393800911ad236e2f682748bc7122c1d7833b08020c5c26185e30799056e0ad80f4841f083c16048d9858e0b9c34b44a78392175218cc319035a129a46bc7270022))) (q (q (ReplayFast.packedGroup 6 0xb943f487d28cab0aac14e45f991c2162427585f586e6003c35544c1834207a222bc6af08ae1cf21acc2670dce0aac1ce421d816e0fac202821581b217e20b2c43302c905ce2788214811b01fc0468172839f073c26040bd817a06a413e408d905e087432a405d920e0f6c19285f4804f069413e402586520d7c1ac808d00ba009c01288968497092c35b428381b217340e182828e5f02c434b47298e520f7a141c28310691ca61ed890701860c32195c0c906551c9e19880c907b900c6018830c8c0b1814439438580b601441c246e78aea077c15146038c060402372c421068502ae05080aa8d57002400888828d3302ec16887648a47135429145fb8ad21a62019c55f0bf5005e01980168a97156435541518aea05421bfc5690a950a161bf83810b190136019804c81b70a1406d414b8aae20fa00bc07d002d000e001814a8d5715d4355415189aa054234bc0410d2d156e02087ba8017002c2ad46438ad6190a370c04111b1178e2b385e281d709ac07544b9892612e21e5c56707951b7e2b388ce87a715641e946db8a8620ea36bc5711225196602086588d1f1554347445b88a2116a360c5550d8114b62b7852c87f715c4437439d8ae20e721c4c56d07f502e62b680b8846f127c480402b871200aa0c6c2370319148e2498522815f02bc36ac25f04ed03be01e80ef00f104060b780b302011b3e068885e8c5715dc40745db88921d42200c41102de02cc2ed882687d70964375430b88b21f72092c04903d900de01c8033006e18ac0f640eb81d604940514307860e0c2c25f43cb875e10041f54065875e100c1e54017802e0192364c50d0e0d0c6e18d83d08d87125425b45c78eaa20e2026c53d04ba097c47e80010b8e0132360c4950e611ae62ab83bb115112e626a84b88d63226c457463d818218f2350c2bd0582058c09a469f81ce0fd2137c26f0d911a660e484c50bae0ce4456454b839221fa144c54b04ae154442d828888b7112c22d433581761d92142c035006e0a12015c02b06691a3e284831e8d03206c18b88ec8cab0c5c330464b835609f231ec0c90c7118de0ef857509aa118c3e144a58a6e14d4252462b909a131221ac44b11dd0f16100818e815710d41e24095812a097c0554625859e23da2efc57701d2046408b808900a5174636c80cf0ed50c161bc8304839b06940e645cf8aae154a2ccc551105220b225cc5550971156e0d781f504a6095403c4177800601440bb8253036a076c0fa417780a203140be811302ee01e20bec05502fa044a01fc03f110a0a620f7c7550ec21e9201dc03b03dd0b4e16987010b3e1bda169c5ab0b421cfa04ac5b50129086616d858e812b025413a404f8aea2322020c55b009e157c2b182d30d9e1d1c34c86d101d2166439c846b08460fd41a1846b01d2108c1fa80410b221fa411e821910c9166616985ce8abb16a4362454f851e13da169c04f0a9e0b4c48b84230a65153e48685630ac2156c2a789170aba1bd4362846b01d2166437e85d10bb3168c37f45d188d6164428d85d08abb157404b45998a3e0bdc2cc455d922e153c48685630ab6157423585910a36147c2e8803d01d21dd4455844708aa192a2e8c46b0f3a0fd41df80410eea22ac22a80090db515762b082268a9f013c299c7c10d25054615281df02a2228c414829e89fb0a940ef829880c713f403182208a630cc40dd866a8a5b11c42c845238aaa06dc3e5438f883e1f8a18fc2db0b1103c600480f0859b117c31542198eea218a104c681065d07de172851108c2165a0f7c05700f1054602882a503be0a6414f81f70432023c089414b80a2231c08c808f005a07d2093c8e50e99013e027855f01bf1bec2d48744809f013c2b188d10d89013e0278295009e025e2d288e680d713441c784ca809f07bc0ef804f122e14c4299855b00d6052c16682d308d60c7c26784130dd617fc2e0881d062a025c37689090df2155406f40978a661bac2ff85c10ab607bc48b81df08d60c7c29880970aaa16a439440978a62104c29986eb0bfe170440e8315016e217421c855b03de245c23585910a360bdc17882e504fe161c2c580970ec6037c3f38126802716a400940df83be135424984b90372118c36f8846812f02dc20985330dd617fc2e088010a6222042ef874f0b7a18342fb823510ba158429682df0c3e05bc312843b11760404181807f0b520abc1588151012e037c39085d90411133e37985a90e550c7e21084d7067e18dc26642d38ac204b2166c561122e03dc2e8812c844f16a4399414b8ac2245c3f4812d8e6616a437a412785be1d4c2878381090502e628d849909a101ae2ae85610e6e07bc0ef804f122e14c4299855b00d602e439780b708261bac42e85ff0872170440e8127062a161c113871d12121d0c26a84930a02148c26540b98aba158439b868f122e07bc2ad84510aae106c1dc8655115e241c355849b061a225441f406b8aba158439b87010d1e07bc0ef804f122e14c4299855b029601ac39780b708261bac42e85ff0872170440e8315024e161c113871d12121d0c26a84930a0e140425c872708c611941df8437025a02e2113c42109ae0cfc26783590ff213ac1d2872680d7155c32a854f00d60a8a0a5c55d0ac21cdc34781ef03be245c29885330ab6099c15180d100d61cbc05b84130dd621742ff84390bbe) (ReplayFast.packedGroup 6 0x1bda016c7eb014a0c040c880990d660e340168701013a03040638639092e06140d9818703120b8c170814b0d8a096437e888910da169c0e485790dee1bec3cd884f0a020eec383409d8d26027437e8301028a0294162819101321acc13e87550cba17f42df8041061615ec376840b0de21bd204ec693014a0c041628191013209f43aa865d008200b4066800d037a088c14a879b07f902661c68301058a00b40528191013200340d88185035e061c0c58189013a1f5c0b28693019a050c0a2804104fa1d5432e857b0fd6102c380813d0de9059637c800d058a0294063842905c60b843f684510296161c36284f50f5a23142fe8767039612a437d831509ae22bc37684070de902763ea809c82970fec2b882f1100d027604c81b10312062c0c381af030a0e3418082c5005a02940c888e30dee003404e80c705c60b842288429018e1be42c384f503961bec0b2814b0a920ee41a04165801a19ec0b2877509ce1fb20b2c67b090e120437e83a902ca0b0c2ce87ef0e0102761628041014a1a4c066814504fa1d5432e84010dda15ec20586f505a60c543f987b68133029418082c5032209f43aa865d005a18e40608693013a010414a809903820e8c3768401883215ea1d1c6fd0b4e1bdc22884270ce5026614a80a506020b140c8827d0eaa19742fe876701821a4c04e8099071a01040db82db0db2096c13c86ed07460ff637b83ed882e15ea1d1c451084e0f6c18a87b70f721bd41c9c40b0af50c06180838d8aae0a52180c3010df90d762938808861700b40c880c701861a4c31c870d03662222180c5a30b4e1bfc2c584510ded0bf61b483710a1d0b4e20d88ae856b101c2bd42918492130213cc4190ab5002e0eb800a82b7056c08c424b848a092a130c3bb089a10da120c4ad0aa508ee0c182d2845f15842f04227872619441d1421d8c4e0e3210ac26105ce20d20fec2db063e162c225889083e7140c36141f184d616ca09ec41b0ce1047e0e285d4820302c43b240f181a21a5a077c1ab0c61035e10a8764800b16840028814807b11cc40540058b5210f42d48005007a0b44356403d812e00142d585a901ae03bc2a1873b0b9200f444840ef858a237439d40d7859e1afa01ec4670bb500ce1df847107ed00160028300804f15ec32e87610f460d72002c7d3007a0104209800505e207c445d40058066009c01e8041016e035c04b84130a7e15142ca85930b5207cc23083af01ee0014068809f07da21dc3c040d7804e089a01ec027043a16a427840278fa600cc20980970aaa013405b80410a8614fc23587e90b22144411e803d0842035c3ce802701de15ec1d488eb0c0100f602084130af6199c32e877d0ec21bac29e8909023d009e05b821d01e2034401e81670d2e01e4368807b004d01362d48740804f02dc02084130af6196c333865d0c8e1df42e18761060e009c375862f020606b402640f18a8614fc15a40d78a8614fc13c40898f1615ea019c7d30b5203c42b8856b0066022406b82f10dc60ff43998561082607c206bc8cb07122232044c0f10ad600cc1fe87330ac20ebc34484130ae20c2c059816f02720874470852f08aa0bf43a085870d7e0e0408081df01ae03441f6840108c21c642ca848309ae2194148808f011207f2080c6b7048a04f206bc1df07f60b82046c57100f2219428f859280670ff4399830b016600cc046858708721482046c571011a16542c882f70d9502362b083af0d12104c2b880b302de0874230846707da223444880d709c613ac35f85930a4215ec432843b0882199c03d823b0c1e0902019c7450ac21c84209830b016605bc10e852f08aa0bf43a085870d7e122c2bd84f50066196c333865d0c8e183c2e187610f460c0c08081070f3e08bc04643fd8ae20c2c09c846b0fd2164417c82f107fa146c202888d088e0efc21b813304d603b426384f6880b1fa447082fd0ec50ff63f482f70ae211ac2c8841306161d141cd855f09d6161c21c857b0166180215ac50d07f90906120830281e316a410e80f109e1023606b808c827b15ec09e830281e3104c18580b30ade11ac2b587e90b2208f407882fb02ce0ad428d840508aa111c4464405880a161a15ac6d30ac61fa4235856f0b2208f420980b3073613e42758587087216ea078c6d30fd211ac2b7859107ce0bd415a85e301e2096429782fd0e821afc0d5855a856b13ac27785890b0e0ad421c8553075a09643bc45e3888e0efc21b82b90b1515ae2d2874889f30eb427c850d8dca0fda27cc21d075a14f41fe80d10c050c2e2d4830b0b561cea185c5a90d5a16a404b830b087b10f43aa865d00821c8a21ec7ff0dc50c6e21e831a89e31b4c3218732880b15bc3f4846b080a057423dc591047a0bea202c7e908d613e43af848307020e521e8c88f0e810a0e2b582828723057417d435d862e0ec43e483d086b3055c1c843378af61d641d8421d843a0c062d0881485fb11542868586843b0c0417e86ab080a0ebc04b80b700820b9407b821d0b521b4c2b885950b2611841f680d10fa600140f9c6e303e31dbc3ff400588de15c446583e7078e099c1ac839d07f607cc1a28745055607c40e281db07360dac27784f109d619f42e480ab026a1b5c0028555066e1d041ae85e30e310a8e0d5829d917e156a0f9c29d054607cc155435d86ba11ec1af46ab844e)) (q (ReplayFast.packedGroup 6 0xf3c18a84bf096a122c3a042338e9611ac2bd83ff0c8612040ae8078842b1d5432e85f70b9a158c2d585a1012e1d2c10a852f0e55085635f87930aae11440fe85870dc6235c10a846707ca1a6c2148227090205ec09940ef87a203bc46b4227885211443bb4221885619ca101c1b90c4506be26886b6834f069c384417d8082210a023c047035d055e300872281d713643da40818676122c18b865b0cba19940e186470f4618741e5885f0dbe12fc41780810692055c11984e50a4a089a070c40501d208ec02940ad881e0c5c25183b10952123429c848f003e02b41e485b7087611041b2402381c202fc0be80eb00f10086011802104f9031606280bf072d07e60d582cf117107362ab81c188a2161a0a8c15101c2142a0cfc44708aa071a0c9c4550b0d048623583f280fb0724024843d024a064c0cf823f048e04ea02cc56f08d6165200ec05903f1005e0d284a5039a096c2fb85fd046a16fc2f987671092087c11088b303820074101801700fa0ba42d7812105610e6621983988cf70eec22286728ceb15bc33f43a389a60ee41d1467187f61ddc0ad46278aaa15e422885d38b9217d20c2c6a30a4e06142e8400d8c4e00322dcc6270eb9005e31380168153189c05443098c4e0c222d7c6270b5d0d96313836485af189c2dc40718c4e01c2140c6270ba504ee313813a845f02dc3d7872281bb146c0ef86a70115036e313855f080615ec332861d0cb6191c0e185cd0676217c06e822f01b6006416b422f8a760a04117435b87520d6a083c5ef0b86011c081810701a2020c41b829e8caf10841f9465187721ac2325c4c708e61fd21d1c33f0745190e240809108f91026228858a827b102409e464189f60a8a02ec42700b9159e2b382b481df0b3c077432b88560caa23bc4510d5110be23b842e873311dc1cc4485890a245223fc47f1229120e24189148903120448a447d88fa2452243c4871229060e0c1891482f305e448a417b82f62452232c465122911262248914888f111c48a4445888a245220dc41b1229108e21189148843108448a442d885a24521d3c3a712290ea61d4891488f311e448a446d88da2452237c46f122911a6234891488cf119c48a446b88d62452227c44f1229115622a8914874b0e9448a445388a624520bfc17f122906060c0891488b3116448a442988522452228c4511229109e2138914864f155428383268933134c19f84988c6f01042bd462d8c5a1c441bf46278c4e1c82318c2d50ee1189e2d486ee84ab13542ca425384aa094c03c40df83b2037a311c4d910210c4e24b831287a71564194889707a60f8a307c4730aa5181e3ca857a88b70a7425483ff0c0d01762ab845b00b9180e24d84cb04d2154a2f1c5711061171e333877d0cba23d42e345e18eaa197439145db85aa192a2e4c5550a02161a2e2c55511a5061e124818684f70b94068865882ab0a940ef80de80ff039403c404b859609ea006c1c904b20104145887302aa2024320822d00fe012a003c00d041a001c35043018772134c2a94031860200c2046c301011916ee180872882a30c040a845b3860222621b7c30106dd04c618081308aeb0c0433a45738602195a189c30106250db6180836c86230c04188436786020d9a2b6c3010d05023e180808e8ad70c04432454b8602171211cc301047101e618080788a5f100c2bd452785aa23da1fec2c907f9148e164825b033a09e21d1c41d07e5037e1d180de897b12f4365408d811a037a28fc6e701bd146e46a80de8a1b148c06f44b98972037a285c63701bd013e02780de89ff1e3406f44fd89fa037a1c4c38901bd02e605c80de89f3152c06f415182a2037a035c06b01bd13de43a80de805300a406f44f190a6037a231c46301bd132626480de89cf22dc06f4327864e037a271c72501bd137e34e80de88eb11d406f44dd901a037a0f1c1e301bd07760ee80de83b3076406f41e183c2037a19fc33f01bd136e28f80de89af146c06f449b8936037a0efc1df01bd13562b680de89a715cc06f44d189aa037a266c4d701bd132e2ba80de898f134c06f439b897a0e6a260c4d101bd12b626580de8933133406f44938932037a239c49301bd0d1625e834488e312f426e4461897a136a1a1c4bd0685117625e84de84cb09643b881ab04c911360d588c488870b2c19a438387060e52153c27f054d10f6024880485af00841a540f185ca03c20f7c2d7088607ba06bc40b01ad06ee0dd84ba883f0c8c010802304f51016212886087fb096c0d5827887f70ee420f83de8567096c15943f18f120fd21d9c4f511f10d062ac83db07661b041dd8340827b157c19d813c876b11741928622814f029c36a43a380b6135c0fd40e38782038c1fc438d8a7e21021bdc0d90e5d0dce28083418a0e07da186c2cf0c950c2e3f783018fce19ea171c76901390a0e1418269031d0b4e3b488a682cb059435e42838a9a127402e424f81b21b820fbc37300220024007830d06220f6a0e0c4ff04420dec25441bd858a09d413e825b01621b6416e86a2835f093c0f6418b8a16140c38341898d7a22240c3c19d03d1061634786bc82cb1414364414b8ac61dbc41e414591161b6209ec0d903860a0c1da81f707e103360ce855a813b096c0d582c904e9026635e88890e2500b6180838d013200b40df82230dfa168c2d386ff0eb6) (ReplayFast.packedGroup 6 0x82c178807281af1d040208719081e0c5c2bd86070cce14f43bf4033800a1a6c06686ad0176005c01e87410b421d2c04b85ab00820c342fb87550b9a197401988190e3100ce020857b08061ccc2b7846b00b202e42c882e50ad608f403c86d301ce0a2401983f70a8617e2066c017007a1d042d0874b012e16ac47484590e56163400284f50d3605fc240846b08ce1ccc46b8403059e0a8a04dc3a900f1005e01e87410b421d2c04b85ab058a005c052809b019a0b7c22c82dd0d7e1b8c0d5825b013a17f43b380d70e56001434d817f090211ac06d873281af1d040e683b307b9033604d8017014a0b1401e87410b421d2c04b85ab0d5a02ec058872b0d36155c22886b907f607341ee83df0e66235c44887c50a9206ac170888d09d6178c2c986d305ca0c2c12c80cd0ab5026e00b85ab01361ab405d80b10e5610a434d409b858a00f43a0809705be0b7435f86e30356096c06b4017807a1d0404b8041002e026c3b78845061a1b8c16d86be813716ac04b811f0b421d2c1ff813f026a120423e8141111a05bc39585410d720f94287809b0286056416d813282df16843a585ab000a100c34d873302f60164296823d00f105061c083a5039a08cc38c4135823e04fc1ff846f08d6119c03c8733111a100c20584070e561a6c38c85570eee0cac0e683b500ba0d9c44881350aa20b841858211058504fe1ff864308d6119c399888d08160e9c34d8183090d047e22a84471119005e2d0874b012e16ac0208371002e086c44882db02021b8c36988450eaa19742bd83ff039a1cac0028403081e1a6c399871901df11ac05c856b00b102e60c183a90909005e162803d0e8216843a580970b561afc0d5830d0bee17f43aa86470ece197400b86ad05c202e4172876306161b4c12c869701ae03442ad8041019a1ccc2b7846b0b220fd428884d7067220ca066c6d306f6100c203869b0e561c640c184510752121a05cc741008201641c48733039615ec27a8403039a1caa00bc017007a1d0435f830d0eaa19742fe87670bee17340d582c50b421d2c04b85ab0082116416e86e304b6035c06680590e6602e42bd40d787fe156a066c25b0b56025c22c836b0b421d2c02080cd0e66035c24380ef07520ad438c40ef85ca096c2b583950da6093c34b869b01a2016c3ec872b01b7100c2ad40d785ca06040bf856b0d3620d436940cd8ade11ac24086430b22057428e80788173100c205872b0d36155c16683b30b0d005e01e87410d7e0c343aa865d0b7a18342fe87670b7e06ac16285a10e96025c2d580410e161adc125857b10920ffc02180cd05ca02e4181813908b20b740b686e30902005c23584f50e66161c20185570e5503363a0805907121ccc1a284710cc2159c18a835f0e3102e617086b70d7e092c3a0830d0bfa16fc0d581e9038a16f430682c505ca035c15b83030926135405c84d709be05b42568585090e0d4c270403d8b421d2c04b85ab0aaa00f444785870b1210e422a845108b20b14446872b0d5a125400280bb0d360334216866f08061ccc2b7846b00b221ac2c884d701b612dc45a836f0062035c0d886b681b700f42d580970b421554447858708aa22343a584510e5610e42c482c508b21ab405d866f08061ccc235856f0b22135c002869b019a10b4435805909b21adc06b821b06de040436086d306a221ea06bc2e50d7e1d8c31286050da5033639580410e32103c314403d812e15542d0874b0b4a16ac23384470f7a162c2c386bf058a00f437182e104b6035c03a8643030201cc1ff84830ebe0ea42b88591097a11cc06686b7035e146c0ef808b0a9e241206bc44708ce0da406b872b000a1a6c0bf8483090210b41ca40d7888e119c1308141027e0eac241832906f900f604b85550b4216ac223858b058a1d2c233836905ba1ab401e872b07760f9415c859500b201cc2b8873300ea1b4c06d869b016205bc06b40db885208841ca847c807b16842d5874b08ce036c18585950ae200f206dc5a10e9601d403982f1007b00f436940738b421d2c2d5846706e209541cd8596807b025c2aa85a10b56111c2c5874b08ce001434d8563007a1b8c16e86ad0d321d5432e857b07fe100c32187330616016201ec0970aaa16842d584470b161d2c2338101059e086c2b182ad05c205fc24083ff0af6199c3be8765014a155417382ad02020b3c12c870b04fe1dcc13a86b7032216842d5874b007a1cac00286990d361ab40bf84590b0e03bc28384670906120421684230e320e54399807b00e6036c143403d8b421d2c2d585550202086c13f857908a217242c58587111a0b8423383bb07561ae401e84af06620ca4214841b050e1c6434d82a900be047c3994101842a1afc13f85a10b56025c3a581010d3607f439586990d5a0b7c22c858b0b1a150c0778467007a1d44143853f0b22165411e84bc850f16843a584d508f609520fec4290aae07f422886e30b0e211407780a50f41040600281010e561e4c35642558b4209543a5410185a20402123c49b03b2126211fc49909ee0714068817c8467103c3954215842a1ccc3aa865d0bfe17042fb86470b9a09642b185a10b56025c3a5856f08d601642c882e50a2208f432c80d1046610e4228845908aa111c395861f111a235c00280bb09ae13bc34d82871036108c35b871907ea0fdc19c8543075a)))) (q (q (q (ReplayFast.packedGroup 6 0x4ec0ac416d8ac615ea0aec56307da04ec0ae865a82d7185c30d800105ae00640b8413b8b4e16a437c848b06fe0224082859d0dfe04d6209841907fe1bd438086ed026a1bca082c6470cb6158c1c940fb834e034c01c833d0c2e098c000828b032e03fc0f5401b824a006c44e40f98bde03ec07c8019020a08b409d415f82be18b43ed415f8b4616040ae863b114e1d020aec64702b30dfc3a04153807a09ac2a940518aae01420a1c4270ce505062c7807a80db0ee41de803d0116118c036413f8a2e0814274413d87fe120209bc1b300f5036e0088009001e0c3a033c1b700f5017602e845508ad01763278459054100fe2ab8451115e1e9c1dc83f30f1e05a4232803f01b601743108066826b155c22888af0ade11ac3bd834f08f903760dd807a805303740ef8028824707242b485cd0c8e1e0c2eb84910275046618f807a81df184414040c5876e230a05fc41b0ef501962848555017e1a8c2c485870d1e02ec1628439088e11542e887070bee17fc3aa85cd0b821974337806500be0ffc20986f50dda1a4c2b7805908d603bc17285910d8a1eac0e484d6816b1164488405f80822062017c1230a02141c37e8707005e169c071402f8a02141c38383bb0b0a1564162802f04b20312017c5590b0a14042838707077604d402f80a50dfa1bb4284802f09560eec1e38113058a0b8412c82770aea167405a81190b9d017e28085070e0e0eec1e3850902261a8c37e855907c61e8419884af0956017c09b82e10ae6173c26a87b0826f0ffc2b182c50852198c349405f8aae1e84376827f0b4e106c21486f50d26129c2ea86b3038a0aa402f4135805a12c41f141238faa073208cc7010ade1bd2089c07b003e1bcc08c86ed0faa109c2ab845f039a044c37c80e306e5044e3ea81cd09ea109c16e86d908be048c1ee831505c6044a091c1ab0faa073427a82dd0db2096c162855708be04e405280c710261a4c2fe86fd0ece1904205845b07721bd2090c1b100d9046647486f2803f1bcc03d88e905ba1b643ea801f0d2610a422f80c707ba1ae41c786f5016a027437c832f0a02073205ac0410eaa197415a401f80f623a43ea804105ba1b6412d86e90cf20b141a381390832148c1fe86b30df21bf42bd855b0cb6199c3328191033206a42e6823503861df430e8277014e029405a80010c2a17a408c86f5011604d409181210676146c36280d9003e0bac380412384b60d8c103857d05660abc0a98122826b1be418a841f0d820eac1ba870682430d241a5839f01f60c241f7411988361f82089c1ab0951040627a845a8153106405480ed880219743b08419016e0cda075c3b908360f7a071c4270cf503862a288a0803f173412c80d9106a04f40be823103a1006600c801f03d502262b1808900af158c3c1403b875e10b403a805700761c7c08e40cf84d20a5a062c04107c60f6c05283ff0f5102fe2aa84590b0d028e0e2887f03bd024613a88b90bba097412f8021060901ee03d86bc811f1334123407b8b521afa036c49701d5019e22f85ba80a71554307405188961fda025c3770b0500fe483891907bd00ee03c803b03060d6c08d83390d9d008e2a885490a95000e011803f025a15dc07482a50846000c2cc862b03b6077c025805300f204040b5834310f5012e02a81830235000e0968423007e15dc07482a5118e000c0c1829300a500fe096857701d20a9441285510046108c2cc83f7118e11b40c1803e804716ac09680a3025a0a942bb80e90f66008c31c804b00a2046c03380e9054a209427e8551068620b2025c2a500a21014212857701d201b441282990aa2076c1fb815f009501b61528067800605740ed804b80f21bf42d38182804704b401180a500821ba433c806d0aee03a4152826b0d4e0f040f880bf018207140ef86a30de6031402d8405084a03840b68053011e038c1ce807b0306024419c86d9087e103406786f90916130c32686490efa17943b0804b063606ac0d6819b00cd033e26c81ff06c212cc12040c5825a0a9435381df07820d0c051882c80470a942bb80e90f66031431c826b0d4e07c42ef81db03be10941a18022818b03a415280510232028e3ea842280470a942ef842301d20f0401180a301da058c2198399073a04da036c06d0aee03a415280c50db2207c1ce82ed05de1c0403c805504760482062c06d054a15dc07487b3055a0b2406786bd026a05dc31c406d858e0a942bb80e90f66031435d806d026a05dc33b40c585a215dc15280e9103e0bbc176807900aa0e7411d81130fbe0a942bb80e90f661684062413584d60a9431583c103b6008a094c5a9002d049e3df86ec81af096c06b404b84b6012a090c11b0b3e108a08fc59d0e39040602d842d0235036e01785b281af0b241f040cd8b3a049a035c49309d60c04035409788360ee42b78120811b13641e94081830605ec03c403d877a0c42019c21b05c1005e02086870b4216ac04b874b007a1d0400b80730e560014019869b07fe10b421187190e660c5c2bd83af0cce197404086070efa1d843d180a501760f240fc86ad08721afc080817f10a205242c686d3011a04a446b40738aae1022019c0cd0d5a0b4401e85a10e9616ac00280bb0d3600cc08086d301ae03bc399840302021b4c35f80170b421d2c04b80410af6199c300877d087221142c686e311ae) (ReplayFast.packedGroup 6 0x178431741738cce1df40ae4171835605be45f822e82db11a43c2416b8996147c32a41698a86161a0b3c76f0189058605d87650eae206a0abc4510852155c0fb40d583561584205829d117e08bc05a40b381660b540ab405d8afe10e4223805d033e128406a415f888e11543834005800a1bb206ac44708aa1862022c24501aa1bf200bc11b008a005a0aec0bb0bb5056e2c5844702ca16220acc17f0c3d031e063861e8203155c0808586816b0b3c05a414385aa0cd205ac2d5016a187a036c51b09a2077c23984cb09f21fec036411788a6187a03fc081023a045c02a807e80c709240ce806280f701ec30f410f854a043a075c47701d504fe27a81e48223065412e855a807719743b0865b038600ec03c4091801a0d740e54059847a0202010c77d0f460242002c695000a1c52008c111090d00260088008800316742d487010b4e168c37f85c90aaa161c283870708ce04ec16e86a300421bd402c86f30176000202cc02f07ca1b1415c88668043119c1df8059057210da000c5a90d4601042d186ff0b9215542c385070e0e10c402b84f50b4e04ec16286e90cf20ebc29084030c0e11042bd83150cb6199c32f86470efa02bc13e802104ee1d940c28191033200042dc85370a761acc25c85e9027e144c0e7413b8b1623842e284470e0d004e02084010d25003e36286cd000a1a42004c00f0012004a092c1650b19048e1c3838b07b5044e10d82fc816b086c089401f8436007a03dc0b500f5047e298807a800f001c03d411b84a601ea082c4f100f503fe0c5807a8133086c04c400b801601ea07ec1f300f503ee107807a81f3086c0b940f7843201ea07ac68f00f503be286807a81b30dbc03d40d584362222069c87900f50336105807a80d301a403d40978a0a01ea044c50300f5021610d850e8107083403d407d85be01ea037c21b00dd01c610d821680cb086c0df40578a1201ea025c22300f5011e16d807a808b06d403d404385b201ea01cc23d073500de02085e1076d00d63cb807a803312740ea8213031d005e112807a802b1b1400186b2801b003400b86fd001b16a400681c9002a0dfc2e586490a521f9200ac5a30b3a0724006818700f6243c37f87010df2006403286f2801b0054487800d084617ac2e686470b3a17ec2358700801b00340f382a6803300bc039400d803623cc2d4890f001a1bcc03982c5005e18b437c400d8072072400d85a9002a243c01b86f5006a07b4021817f001a23cc2b1827f08060064044857b0dda122c333842d0df21df40ad80a5030900de006801b0b3a23cc01c85a9121e00540e4856304fe04b401a81ed00861c0401b8047023500de07a807702ce11bc2cb8595097a14fc2c381cd0872116437984a10d45003600d85a90dea006c2ce88f30ac600e401b85a9121e005407b81c9006a1c040c48045001a1be42aa8065044e1bca023c42d00321bb201ac1c90ac617ac01a81588073006c2d481c90ac600e4022c0190de900e600d824900f616742d488f1121e005407b86790dfe1c0400686f90a1201940e686f2806b1734323817d07d21312006c1c906fe0694326877d0c1217bc006883c8037005c37e4019867618cc2b3400d8032003200ac5630a66012c00a83ed0a66012c00a841702b203ec0e485630cb6199c33285cd0c8e170c30e80d30bae0c1c02b84c50a3200d406880d50912124419c801b045a05ac19e8347009210f403e8191008a00e411b804707420c542d8866b097610bc2a1855507f21cd2023c22d01aa00d42e180f902c2011a022c65b0c8e07242e685d70a66158c183804b002a105c262866701a6015c24885190a6a199430e865d0cda03ec24f85a70089012e0e4856301b2102c08286dd0bad00564788014808b07242f78035003608b406a85c300960cf430b861b00020b5c02280190ed9012e11680d5006a17bc2e181c9087a01f402580f9008e0bfc410404b8092020c0428821069a00642db8615016e09cc19183790095011e0388250802b14cc00a841301fa03ec02380970b521bca04bc55507fe114404b86850652038c0a1838d0aa215e42e9409788a21bc41a180970b3a1a32023c533002a104c20c80fd01f607242b187350e361cb419480e30de215641dc844f0c9e011c077864d098a033419c809681df125430485ef051603fc0f681eb0492064403d85030975011e12b86750199005607e8563002a1c3c345857b007314cc0e48159008e158c32d85cd0c8e00e406985d7024a10f406a82430b6a0a0200ac5330392056402380fb03ce158c2aa811f0af6196c3238039060e015c1a38125087a122422e824303220ccc00a81228073072402385630b9a191c069830700ae13142eb84910072006c19e80d5048603ba08fc4510276047c19480e3084e19cc1c685510c4d047e1a18717012e047a09dc1c9024a0924126807b005e163a07ec0fb093e14cc0f3827f027605640ae855901fa0d1c21e834303221d24228873308ba0ee420d80eb02d2151c1e8846507e20f920aec5330e56001437e41598ac6230209dc41908261cac07ec74908a21ccc378871881f714cc0e4856302be04ec0ac85eb0cb61c8c0b6841908161d041bf864d0c12057438180fb02fa03f43c8415d82b2196c0af8533027605740b6840b0e8217dc399874908a2155c07580a510790566299815f0c8e)) (q (ReplayFast.packedGroup 6 0x7442c585450b1a05642168481090e071c14283a9010a01e40dd84ec80230e1c1c0801107b9035e240817b026502fe210818b047d02be0208176814f0f5419885b30411024e24a8137023e054c06c40658846071c34f405f8316072a024c04908021c1436340518a860f041018310805700ac041404f83a2162a015c02b0299010e2de863f0bb9000600086b2807f062c0d381ce804b062c0d380be8043067c0f7400980121c1a005c2a5019218f418e81d70042002c14f87eb033d008631e82a5004a1bb437e859d0042067c20a40258fd60d1c31e81d701920c74152802d033e0a6c3d9810f119a06b40da8109021601e40fd81f501261bf42d186ff0aae0094230860307ae169c24340258aae033c43e83d90d8201c2010c63d005a029409081550df2035c2ce818080170394085800a802f0ee420d81a70316066c2b6401382c21bb2003c0070df206ac0238124800f02f42238007008e0ae40898169086d001e0db81bb00f202f422383710b1a162c089853f0a8600e421b8105002d000602080010d261f5401f80070df20694009802102ee133a010c6ed008219e41e380210af6102c0e686f50dfe060c1d14013800e1be40d280010d261ba433c8013083209e402486670cba21c4088853b04be17bc3d18849110e0c6411581d2800f00fc3ea81e700020aac3498041004a014432586ed009215ec333877d0b8617bc03280070db20edc42b807b0dfd001e239811f009e02940588117008615cc0038639025604e40a4404f8ab211cc081827d0eca09dc06881910d8a095c027866b099618e401e826f041101460f38001004a127c3ea82ab0d2601043748679099e02dc088857b0cce19743be85c30ec218bc37583eb111608a4028819d04ae1b1436c85e71046053c265810701ea05d40cb86fe807f017c02081e7000213d401f86f9004a15ec33385ef00ca015c14a40658dda000434980990df9017e02081e7000213d401f86f9004a15ec32e87610cce1df408887d50d261ba433c834700a2133c21380e308ea03fc0168189022e23fa028c0a7016e18bc37581a30a7a16dc1e688811125009634983ff024e104c20584c7099e1bd419f8024807f1f540008693034a0a7409384130816133c37a84d3067e1bf401f85d880031bf4028805f099e02ec2d381590b461bfc0f180650b3a03a42ad825b0db2000437c8641015d03a61ff84030902062c37a40af83c601f42c684f502ca0a7405e813c80bf169c02f4065834a067437c807d0281017e2ec842900a2029435c855708a20f7c1ee8549062a017c37c806509f616740f9825b04b207343e286d90d8a1c1c0d684eb03910196228855702ca161a02fc4290d72055a028c04103ce02bc36287650bfa1d542d1859d0b4e16fc2f987670cba1bfc2bd83ff00be133c22881cd0aae01cc27a802f0df222cc0288291062a011403281c507ba18f435a845b0a9a15441e2821e80bf0ffc0d487650eaa1974201805f0dea1bb40c581cb01e213da057c041099602bc37a80e903c209f43aa865d0b3a15ec2d3818b07fe0fdc27b83b9032a1bb20f0c5d9034a1be40ce81910aaa015c27186ed01ea1b6412d82770eaa169c32e81cd032b017c26740af899601040f08191034a06740d181950df202bc203857b0cce1df413b825704b61b642d186ff01ee07dc21c866f099d07de07b80570db6014a057c6f900821ba433c86ed08ea133c1d784030a42181c2bd83770642199c309877d015e16b20f0c04103ce09f42fe87550be619742d1857b0b4e1bfc1ff8403080e133c37681cd08a206342ab84f5065618e40f08603077605940ab804500ca087c100828283e706942b288b2819702f401c40c38186032c31c41f18a2214540f7c1ad0391020e063811707b9001e0218083000e04bc16041238772048c328405189ea0594459831500a1027603e81d1013a1b620f6c19d013217b40cc414f882201240a788228157154c05582be83d7124c0df81cf0982062c04541e9835a072a01cc1cf0072072a0f2c53f0a8a152c0da807882f31204321817900f106060d686d88273060411c4033827200ca099c1390265051e0a3861e8293052430f407d80fa187a0bcc1790c3d06060c0861e83c7116430f41db8892187a065c0cb0c3d075622f861e83a30b7430f40c38186187a097c12f0c3d04ae095861e839f164440b41cb8b2a205a0e4c593102d071e2378816837f135c40b41bd8a3a205a0ddc2f3102d06de17a8816836b0bdc40b41b385f2205a0d7c4db102d06b617888168353135440b41a78ade205a0cfc571102d066e20e878681530104054403b810200ea013c40f004d02ce20980b2826b102c09a403f884e00fa0ccc129037900a6079802881db010407640998252026203fc2a500fd018e16a806281d7155c0754197817607ba003c26d000d02e621680b8831b155c11341278832049a098c0870705035606a86f48233161c08c845504e101762c580730b12025c02e40f38006146c1f3808a817b119c40b4069817a02bc0798274802f0aec0988069002d010e021861e831711ac40b401f816202dc00f861e831302c4293404d809a1be20c3c3bb085211141ef414d829a187a0c2c18d09e5055e0e685070a02055a0c1c46b0b35008633380210cb905fe0f184ac82fb11f41d281f7038d037619680dc82ef) (ReplayFast.packedGroup 6 0x1e40c5833f00a2195a053c4d3077e014a042c1a9035e021204fc1d500fa027a042c1dd0109024e081806f002101b609480008007029c479812900da132c00e83c700020b1405a809f00ae112c21a800301260172069c02b008e17d2053c8f3121e01cc094802f805e1b12001c0a700050346189800280a3014400140938126000a03dc07b0005033e06e8002819b03cc001406d80da000a063c13b0005019e0338002818b0364001405780ae000a05fc0ef000500d601a8002815b03d400140a9826e000a051c0f70005027e0a08002805300a4001409d819e000a04dc1210005014e0298002805f00bc001409781c6000a046c08d000502560a880028123080c0014089864e000a043c4d10005021627f80028107146c001407988e6000a03bc4e7000501d6271800280df131c001406b89ba000a032c4b90005018e1a0800280c303f4001405f8e4e000a02ec6c1000501561978002809b118c001404b8fa2000a024c0890005011e2808002808706c4001403b8372000a015c5070005009e25b8002804b155400140238652000a010c4d9000500762ac80038006005e2d087ea802306a424981bf0959000e00887d5000500462d58002801b06a40df81c8800f069c02f40038252000c0038017078e0a542288557039a044c008818b083600fc006812280230044026401780061a4c003804d099e104c00d84fb008205c2008c4f501aa1a4a006c4eb02f9000e0068003085200440cf82a5001601fc03a8077036a07942a58023070a038408e847903950046001800d000e013400e801707ce004401082d5052a1b1412c805b085211442ab818d00360cac3388639051a00b406f4011809a00340038003003a005c1f380210d8a096431885fd0ece0b540d5842910ae1bfc2288557039a0634080801b0656004404286390aa2152414681d900d5008602d8429022e056406380830656045419286a5028e01bc0438486802f00743628003000e013437a818b004a005c214811702b203c4041401d8d8a000c003804d0dda00742038803009a056401582c50899007602686c50006001c37a801d002f1bd400b80d10316069c12c8020803b1b1400e8003002e039c0d38429031621ac006811702b2031c041847f0cd201541be401d8006005c068818b034e01340038259003a008631885f70b9a196417281ca803b000c00b810d078e03ac14a400f8316069c01f80ff0395000e267800d03ce0124003804d003a000c20188570dfe003c0b9857a803b1b14267800d03ce0124003804d0dd219e447886ff003613ec007801d0dda0b540d5815d100609942fb85fd080613342e687670dea1ff405f401d903219743b087a30159003e00d8007009a06ac072400790ae1bfc0208007020e07340218165017a0f940078693026a059a007c4510852063406b400790ae1bfc020804d001a006c3748679099e009c34984130af6196c333865d0b9a191c3be8761003a0314023802102b6003c29f854304b2001c05486f50dda062c21081cb04f60fda00ec0b70826010403e81e302b6163429f854309ea059404b80ed0f9e02f421b80390dda06440e781cb025e058c26681af0a22046c03c801d01460bea013c8570dfe0104026800d03ce018405d80270d8a00541f383af08061284303857b08720c5c376842d00b6012c01d817b117900ee15281e500ea00ea025c19f00ba161c0258165012e032c0aa402790ae1bfc00680610176010402680070dea069c0c58423007e072c02c8511047a057c0df848b004e1bb405c807900ca06dc19c88c3097e1c442214027868e009c1a1889e800f215c37f80bb0082003420184a10af610e4333877d0f5a0cd422182c51186056c2c680070a7e059405e81ca80c301f40f1815902b616342a2853f0a86059404b80bd086e00e40e781cb0902120c0978163035e10b409882fb029a077c0874021833e008406680d3035a099c1cd816b03960afc0c5809e809315842b18014801b00343e64043808e01ca006c129009201340d288570dfe003429980b10086133c0e6807309ea0b140cc82d30001010e209809a801b215c37f86fd034a1ba433c800d0122133c2148557039a01cc27a82c50086000414e86530be2122c41588a70f32096c12c86450a920ee41dd88c30d8a1df437a816503e20254203804500c6018410e852a8123003437e81a50176215437680910d8a067c04d842d0806016437a409b834a18dc33385c70efa04fa02cc18b007e120402c81ca812306943d6814b0bfa03a420185bf0ece020437a8091035e00fa006c1a5087211440af84cf09421bd40d3818b084600fc0e58511037e06f4006868101021b1437684850366026a024c7cd02520134082809d0d26215c37f81e3008a1bf427d804101aa01240d3818b007e1bb40e58421047a05e2082c129009a0274349829503c601f409a858d00e613d42678041034a05ba04ec7cd009a04140d088f30212006c26784fb0852020c0398315095216a4322877d0139042602681a1003616a4072c15903c603a402684fb0082190430582c90dda039436c4105820a1f32083c07d00e5041602688f10252056437f81e300fa163403984f502ca133c05e8041034a1204305842d0dd9040e0d481ea81ff08f40db807881e30d3c23f40d3835a034a015c1170852031c01540e583c6))) (q (q (ReplayFast.packedGroup 5 0x674124800d0d8a16740cf809c802f00144878429003a061c14a845107be03842a480d30399002e002890f0d660a5400b800b005e01ca00bc005121e10a4228818d00be18e40218063003a061c07080550032012c03f802e800b04a400080050faa1bf42af8693002e02c400f85a30dfe00ac0148025099e1c8c059866708721df42c388fb008e002600486c48053005c015801d018e073401780470013067c0148008803f001437e8693003e133c2d180370dfe02b436c401f8faa0a5400e80570381001600286b30faa1bf4349801f033a168c37f8025018e00ac0f18587058a07b402380af0dda002404b84ce800b00043ea86fd0abe1a4c00284cf0e46199c3be85a30dfe0094063804f058a051200fc6fd0faa01ec2ec40058002157c1e38117000a049c376857b0cce1df401885d9009e02d400f876b0db100c604f85d8800b026c0618004805300041b880ca8023024c458400d914a0002002c09b0046007404683e3007600f2001c1ad00650006006800100b6001400182d500d9000e006800100b623cc012801b121e078c001858a800b0034000805b11e6006c01a8003858a0142000c00311e6003426581290a66133c20980b7008200a40088005103200dc32e86d90ec2099c02983ad0c0e237c18a843901460b5400080af03220192008c8f3025200a4012800d099601bc044803105aa1f5400081df002e00440638707006602f40f44031811201bc01284cb00f2015c05f807700ea033c00085b3015200c416282cb00a602841e186d901f60022014c041001a132c47985330006133c012804d000a006c40c86670bde01ac3f580990d66077c04380830052004404585a7000e00ac14780a701b501ae2d3807a809b23cc012800d099601e4037808900fa1fac042806b0db20b2400081df01060244008808f01b601c402983c3062201340c7406b80de0094265800300f2099c0d681d101560af426480f900d501f6012805700fa1622049c35910bd016e066805b0129023e2a28091105102162658079035e05fa024c0bd03b61202006c90f11e6005c00680490036009404281e30b160b1403640498352009402b80490b0e111c08c408585aa01462d48000801b00ac0d4802500f20214028800d05f61d7c1c881c7039e06fc138844702da120c24083c3072a02441aa836d00860192028c04f017e000c00d84cf0082014404786670efa050c2ae408f8036133c40c85a90dd9014600d80410aba014402780bf0006133c0a187550cba14bc096404f804a078c027402b804a00ac0c9400d835200940e5800d017a09c2028c08f00a1012603c81bf0092061404940518352) (ReplayFast.packedGroup 3 0x3c20184a10af6167421c86670b0e1df4015804702860022007c0010016001400982d5121e0a5401281e700361bd400a81610dda1674063818b006602e40074011800a002c00080250cf21ba42af81e302b20064201857b0cb6199c0e1877d0b3a031c0158587009e0b1402386d90e0e096c218804900d210b431a80110dd9006600281e30dea108c00bc59d034e0162009c295121e0014000800b00f602ec0338057004a079c2c48587058a10e40af852100c20054010801280230cec008400b899e04a40028001121e10a400e800b03ce005c05280c9018218f401680d1052a114437e806300460f6422e802700ae)) (q (ReplayFast.packedGroup 2 0x1b6402780bb0a4d0016005802500ae01ec3e384a08007002c14a8025121e0024359801b001e02ec0028045033a0034362859d018e000c0034005800a000421180250b3a062c0d3803f10d600e40de80c501020174030848506ae1172007c0050846078c00b40098002002c4878013052a009400d855f0022) (ReplayFast.packedGroup 1 0x3616a4000800b0abe0024359890f052a000c37a84030af6199c3be80050ee6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479496 : (runProg 6 (evenMask 217) (s2479496,get4 s2479496 0) p2479496).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h52 h58 h60 h64 h90 h96 h120 h125
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2479496 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1023,Z2225,Z3570⟩,⟨(R u7 Z341 7),Z1355,(R Z2484 u128 128),Z3922⟩,⟨(R Z569 u28 28),(R u64 Z1616 64),Z2784,(R Z4078 u96 96)⟩,⟨Z799,(R u101 Z1934 101),(R u64 Z3173 64),Z799⟩⟩,⟨⟨(R u1 Z44 1),Z1102,Z2254,Z3663⟩,⟨(R u65 Z431 65),Z1392,Z2560,Z3964⟩,⟨Z615,Z1735,(R Z2855 u120 120),(R Z4124 u120 120)⟩,⟨Z877,Z2029,(R u64 (R u60 Z3271 60) 64),Z877⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1184,Z2347,Z3780⟩,⟨Z470,(R Z1498 u125 125),(R Z2616 u52 52),Z4016⟩,⟨Z684,Z1813,(R u121 Z2932 121),(R Z4154 u120 120)⟩,⟨(R Z915 u90 90),(R u121 Z2106 121),Z3337,(R Z915 u90 90)⟩⟩,⟨⟨Z261,(R u57 Z1248 57),Z2382,Z3861⟩,⟨Z522,(R (R Z1547 u90 90) u96 96),(R (R Z2699 u120 120) u124 124),Z4060⟩,⟨(R u71 Z742 71),Z1870,(R u60 (R u57 Z3002 57) 60),(R u71 Z742 71)⟩,⟨Z958,Z2167,Z3439,Z958⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1038,Z2232,Z3579⟩,⟨(R u71 Z365 71),(R Z1364 u28 28),Z2488,(R Z3932 u120 120)⟩,⟨Z573,(R u37 (R u1 Z1677 1) 37),Z2797,Z4090⟩,⟨(R u65 Z845 65),(R u101 Z1938 101),(R (R Z3206 u125 125) u128 128),(R u65 Z845 65)⟩⟩,⟨⟨(R u65 Z65 65),Z1128,Z2262,Z3708⟩,⟨Z444,(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R Z2567 u52 52) u58 58),Z3971⟩,⟨Z629,Z1752,(R u64 Z2874 64),Z4133⟩,⟨(R u26 Z881 26),Z2055,(R u64 (R u60 Z3282 60) 64),(R u26 Z881 26)⟩⟩,⟨⟨Z161,Z1195,Z2359,Z3786⟩,⟨Z481,(R u26 Z1505 26),Z2641,Z4038⟩,⟨Z701,(R Z1839 u52 52),(R u121 Z2937 121),(R Z4163 u120 120)⟩,⟨Z926,(R Z2138 u58 58),Z3353,Z926⟩⟩,⟨⟨Z285,(R u121 Z1276 121),Z2412,Z3866⟩,⟨Z529,Z1556,Z2722,(R Z4065 u96 96)⟩,⟨(R u71 Z749 71),(R u101 Z1891 101),(R u57 Z3014 57),(R u71 Z749 71)⟩,⟨(R (R Z992 u28 28) u52 52),Z2179,Z3500,(R (R Z992 u28 28) u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1060,Z2238,Z3620⟩,⟨(R u71 Z369 71),Z1373,(R u57 Z2503 57),Z3943⟩,⟨Z584,(R u101 (R u65 Z1703 65) 101),Z2806,Z4100⟩,⟨Z864,(R u37 (R u7 Z1973 7) 37),(R (R Z3258 u125 125) u128 128),Z864⟩⟩,⟨⟨(R u65 Z71 65),(R u7 Z1146 7),Z2276,Z3721⟩,⟨(R u26 Z452 26),Z1470,Z2586,Z3979⟩,⟨Z644,Z1758,(R u57 Z2921 57),Z4142⟩,⟨Z894,(R u57 Z2070 57),Z3319,Z894⟩⟩,⟨⟨Z181,Z1206,Z2367,Z3824⟩,⟨Z493,(R u26 Z1512 26),Z2646,Z4045⟩,⟨(R u7 Z716 7),Z1847,(R u121 Z2944 121),(R u7 Z716 7)⟩,⟨Z940,(R Z2143 u58 58),Z3384,Z940⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z1282 u90 90),Z2420,Z3881⟩,⟨Z540,Z1592,(R u101 Z2742 101),(R Z4069 u96 96)⟩,⟨Z776,(R u101 Z1901 101),(R u121 Z3038 121),Z776⟩,⟨Z1004,Z2195,Z3530,Z1004⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1075 u69 69),(R u60 Z2243 60),Z3645⟩,⟨(R u65 Z415 65),Z1388,(R u121 Z2525 121),Z3955⟩,⟨Z596,Z1728,Z2830,(R Z4110 u120 120)⟩,⟨(R u26 Z869 26),(R u101 (R u71 Z1999 71) 101),(R Z3263 u125 125),(R u26 Z869 26)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u71 Z1169 71),Z2329,Z3763⟩,⟨(R u26 Z457 26),Z1476,Z2591,Z4000⟩,⟨Z652,Z1765,(R u57 Z2926 57),Z4148⟩,⟨Z906,(R u121 Z2093 121),Z3328,Z906⟩⟩,⟨⟨Z186,(R u57 (R u26 Z1239 26) 57),Z2371,Z3854⟩,⟨Z503,Z1534,Z2689,(R Z4050 u96 96)⟩,⟨(R u71 Z733 71),Z1865,(R u121 Z2980 121),(R u71 Z733 71)⟩,⟨Z947,Z2152,Z3425,Z947⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R (R u26 Z1312 26) u28 28) u58 58),Z2465,(R Z3909 u96 96)⟩,⟨Z547,Z1598,Z2765,(R Z4073 u96 96)⟩,⟨Z788,(R u37 Z1911 37),(R u64 (R u60 Z3058 60) 64),Z788⟩,⟨Z1019,Z2220,Z3564,Z1019⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1025,(R u60 Z2226 60),Z3572⟩,⟨(R u7 Z342 7),Z1358,(R Z2485 u128 128),Z3924⟩,⟨(R Z570 u28 28),(R Z1627 u28 28),Z2786,Z4085⟩,⟨Z802,(R u101 Z1935 101),(R Z3183 u58 58),Z802⟩⟩,⟨⟨(R u1 Z45 1),Z1120,Z2256,Z3665⟩,⟨Z436,Z1393,(R (R Z2562 u52 52) u58 58),(R Z3965 u96 96)⟩,⟨(R Z621 u5 5),Z1737,(R Z2856 u120 120),(R Z4125 u120 120)⟩,⟨(R u26 Z878 26),Z2033,(R u64 (R u60 Z3275 60) 64),(R u26 Z878 26)⟩⟩,⟨⟨Z141,Z1189,Z2348,Z3782⟩,⟨Z473,(R Z1499 u125 125),(R Z2618 u52 52),Z4034⟩,⟨Z690,Z1814,(R u121 Z2933 121),Z4157⟩,⟨(R Z916 u90 90),(R u121 Z2109 121),Z3339,(R Z916 u90 90)⟩⟩,⟨⟨Z267,(R u57 Z1250 57),Z2406,Z3862⟩,⟨Z523,(R (R Z1552 u90 90) u96 96),Z2700,(R Z4061 u120 120)⟩,⟨(R u71 Z745 71),(R u37 Z1885 37),(R u60 (R u57 Z3003 57) 60),(R u71 Z745 71)⟩,⟨Z961,Z2168,Z3445,Z961⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1051,(R u60 Z2233 60),Z3589⟩,⟨(R u71 Z366 71),(R Z1365 u28 28),(R u57 Z2490 57),Z3935⟩,⟨Z574,(R u37 (R u1 Z1678 1) 37),Z2798,(R Z4095 u120 120)⟩,⟨(R u65 Z847 65),(R u101 Z1939 101),(R (R Z3207 u125 125) u128 128),(R u65 Z847 65)⟩⟩,⟨⟨(R u65 Z68 65),(R u7 Z1135 7),Z2264,Z3712⟩,⟨(R u26 Z446 26),(R (R (R Z1446 u90 90) u96 96) u124 124),Z2573,Z3972⟩,⟨Z631,Z1753,(R Z2882 u52 52),(R Z4136 u120 120)⟩,⟨(R u26 Z882 26),(R Z2060 u120 120),(R u64 (R u60 Z3283 60) 64),(R u26 Z882 26)⟩⟩,⟨⟨Z163,Z1197,Z2361,Z3789⟩,⟨Z484,(R u26 Z1506 26),Z2642,Z4040⟩,⟨Z702,(R Z1842 u52 52),(R u121 Z2938 121),(R Z4164 u120 120)⟩,⟨Z932,(R Z2140 u58 58),Z3372,Z932⟩⟩,⟨⟨Z287,(R u121 Z1277 121),Z2414,Z3868⟩,⟨Z531,Z1566,(R u101 Z2729 101),(R Z4066 u96 96)⟩,⟨(R u71 Z751 71),(R u101 Z1892 101),(R u57 Z3015 57),(R u71 Z751 71)⟩,⟨(R (R Z994 u28 28) u52 52),Z2191,Z3508,(R (R Z994 u28 28) u52 52)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1062,(R u60 Z2239 60),Z3632⟩,⟨(R u71 Z370 71),Z1378,(R u121 Z2516 121),(R Z3945 u96 96)⟩,⟨Z593,(R u101 (R u65 Z1704 65) 101),Z2807,Z4102⟩,⟨Z865,(R u37 (R u7 Z1974 7) 37),(R (R Z3259 u125 125) u128 128),Z865⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u7 Z1148 7),(R u101 Z2317 101),Z3724⟩,⟨Z453,Z1472,Z2587,(R Z3984 u96 96)⟩,⟨(R Z646 u69 69),Z1760,(R u57 Z2922 57),(R Z4143 u120 120)⟩,⟨Z897,(R u57 Z2074 57),Z3321,Z897⟩⟩,⟨⟨Z183,Z1209,Z2368,Z3828⟩,⟨Z496,(R u26 Z1513 26),Z2676,(R Z4046 u120 120)⟩,⟨(R u7 Z719 7),Z1850,(R (R u121 Z2945 121) u125 125),(R u7 Z719 7)⟩,⟨Z943,Z2145,Z3385,Z943⟩⟩,⟨⟨(R u71 Z320 71),(R u26 Z1305 26),Z2424,Z3898⟩,⟨Z541,Z1594,(R Z2748 u125 125),(R Z4070 u96 96)⟩,⟨Z777,(R u101 (R Z1904 u69 69) 101),(R u121 Z3039 121),Z777⟩,⟨Z1005,Z2217,Z3531,Z1005⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1076,Z2250,Z3651⟩,⟨(R u65 Z418 65),Z1389,(R u121 Z2529 121),(R Z3956 u120 120)⟩,⟨Z597,Z1729,Z2843,Z4112⟩,⟨(R u26 Z873 26),(R u101 (R u71 Z2000 71) 101),(R u64 (R u60 Z3265 60) 64),(R u26 Z873 26)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u71 Z1172 71),Z2336,Z3775⟩,⟨(R u26 Z459 26),Z1487,Z2592,Z4001⟩,⟨Z675,Z1773,(R u57 Z2927 57),(R Z4149 u120 120)⟩,⟨Z909,(R u121 Z2096 121),Z3331,Z909⟩⟩,⟨⟨Z187,(R u57 (R u26 Z1242 26) 57),Z2372,Z3858⟩,⟨Z509,Z1535,(R (R Z2694 u120 120) u124 124),Z4052⟩,⟨(R u71 Z736 71),Z1866,Z2999,(R u71 Z736 71)⟩,⟨Z948,Z2164,Z3432,Z948⟩⟩,⟨⟨Z334,(R (R u26 Z1313 26) u58 58),Z2466,(R Z3910 u96 96)⟩,⟨Z548,(R Z1600 u96 96),Z2766,(R Z4074 u96 96)⟩,⟨Z791,(R u37 Z1912 37),(R u60 (R (R (R Z3076 u28 28) u52 52) u58 58) 60),Z791⟩,⟨Z1020,Z2221,Z3566,Z1020⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1027,Z2227,Z3574⟩,⟨(R u7 Z344 7),(R Z1362 u28 28),(R Z2486 u128 128),Z3926⟩,⟨(R Z571 u28 28),(R u37 (R u1 Z1666 1) 37),Z2788,Z4086⟩,⟨(R u65 Z840 65),(R u101 Z1936 101),Z3204,(R u65 Z840 65)⟩⟩,⟨⟨(R u65 Z63 65),Z1123,Z2258,Z3670⟩,⟨Z440,Z1428,(R (R Z2563 u52 52) u58 58),Z3967⟩,⟨Z626,Z1749,Z2862,Z4129⟩,⟨(R u26 Z879 26),Z2048,(R u64 (R u60 Z3277 60) 64),(R u26 Z879 26)⟩⟩,⟨⟨Z155,Z1193,Z2356,Z3783⟩,⟨Z477,Z1500,(R Z2619 u52 52),(R Z4035 u96 96)⟩,⟨Z697,Z1817,(R u121 Z2934 121),(R Z4158 u120 120)⟩,⟨Z917,Z2112,Z3351,Z917⟩⟩,⟨⟨(R Z269 u5 5),(R u57 Z1251 57),Z2409,Z3863⟩,⟨Z525,Z1553,(R u37 Z2703 37),Z4063⟩,⟨(R u71 Z746 71),(R u37 (R Z1888 u5 5) 37),(R u57 Z3012 57),(R u71 Z746 71)⟩,⟨Z964,Z2169,Z3458,Z964⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1054,(R u60 Z2235 60),Z3616⟩,⟨(R u71 Z367 71),(R Z1366 u28 28),(R u57 Z2493 57),Z3936⟩,⟨Z575,(R u101 (R u65 Z1692 65) 101),Z2799,(R Z4096 u120 120)⟩,⟨(R u65 Z849 65),(R u37 (R u7 Z1962 7) 37),(R (R Z3208 u125 125) u128 128),(R u65 Z849 65)⟩⟩,⟨⟨(R u65 Z69 65),(R u7 Z1137 7),Z2267,Z3713⟩,⟨Z447,Z1447,Z2577,(R Z3976 u120 120)⟩,⟨Z632,Z1754,(R u57 Z2919 57),Z4138⟩,⟨(R u26 Z884 26),Z2064,Z3317,(R u26 Z884 26)⟩⟩,⟨⟨Z164,Z1200,Z2362,Z3792⟩,⟨(R Z487 u90 90),(R u26 Z1507 26),Z2644,Z4041⟩,⟨Z704,(R Z1844 u52 52),(R u121 Z2942 121),Z4167⟩,⟨Z935,(R Z2141 u58 58),Z3375,Z935⟩⟩,⟨⟨Z290,(R u121 Z1279 121),Z2415,Z3874⟩,⟨Z535,Z1590,(R u101 Z2736 101),(R Z4067 u96 96)⟩,⟨Z758,(R u101 Z1898 101),(R u121 Z3036 121),Z758⟩,⟨(R (R Z995 u28 28) u52 52),Z2193,Z3512,(R (R Z995 u28 28) u52 52)⟩⟩⟩,⟨⟨⟨Z35,(R Z1072 u69 69),Z2241,Z3641⟩,⟨Z386,Z1379,(R u121 Z2519 121),Z3948⟩,⟨Z594,Z1712,Z2811,Z4105⟩,⟨(R u26 Z866 26),(R u101 (R u71 Z1988 71) 101),(R (R Z3260 u125 125) u128 128),(R u26 Z866 26)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u71 Z1163 71),(R u101 Z2320 101),Z3753⟩,⟨(R u26 Z454 26),Z1474,Z2588,Z3993⟩,⟨(R Z647 u69 69),Z1761,(R u57 Z2923 57),Z4145⟩,⟨Z902,(R u57 Z2076 57),Z3322,Z902⟩⟩,⟨⟨Z184,Z1220,Z2369,Z3829⟩,⟨Z499,(R u26 Z1517 26),Z2677,Z4048⟩,⟨(R u7 Z722 7),Z1855,(R u121 Z2977 121),(R u7 Z722 7)⟩,⟨Z944,Z2148,Z3388,Z944⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R u26 Z1310 26) u28 28) u58 58),Z2432,Z3906⟩,⟨Z545,Z1595,Z2753,(R Z4071 u96 96)⟩,⟨Z782,Z1905,(R u121 Z3040 121),Z782⟩,⟨Z1017,Z2218,Z3550,Z1017⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1089,Z2251,Z3658⟩,⟨(R u65 Z422 65),Z1390,(R u121 Z2532 121),Z3959⟩,⟨Z598,Z1732,Z2847,Z4113⟩,⟨(R u26 Z875 26),Z2011,(R u64 (R u60 Z3269 60) 64),(R u26 Z875 26)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u71 Z1175 71),Z2340,Z3776⟩,⟨(R u26 Z460 26),(R Z1495 u125 125),Z2594,(R Z4002 u96 96)⟩,⟨Z678,Z1787,(R u57 Z2928 57),Z4151⟩,⟨(R Z911 u90 90),(R u121 Z2100 121),Z3333,(R Z911 u90 90)⟩⟩,⟨⟨Z188,(R u57 (R u26 Z1244 26) 57),Z2373,Z3859⟩,⟨Z512,Z1536,(R (R Z2695 u120 120) u124 124),Z4053⟩,⟨(R u71 Z739 71),Z1867,(R u60 (R u57 Z3000 57) 60),(R u71 Z739 71)⟩,⟨Z950,Z2165,Z3433,Z950⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R u26 Z1314 26) u28 28) u58 58),(R Z2482 u128 128),Z3914⟩,⟨Z550,(R u64 Z1610 64),Z2769,(R (R Z4075 u96 96) u120 120)⟩,⟨Z795,(R u101 Z1932 101),(R u57 Z3123 57),Z795⟩,⟨Z1021,Z2222,Z3568,Z1021⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1032,(R u60 Z2231 60),Z3577⟩,⟨(R u71 Z364 71),(R Z1363 u28 28),(R Z2487 u128 128),(R Z3931 u120 120)⟩,⟨(R Z572 u28 28),(R u37 (R u1 Z1672 1) 37),Z2796,Z4088⟩,⟨(R u65 Z843 65),(R u101 Z1937 101),(R (R Z3205 u125 125) u128 128),(R u65 Z843 65)⟩⟩,⟨⟨(R u65 Z64 65),Z1127,Z2260,Z3691⟩,⟨(R u26 Z443 26),(R (R (R Z1442 u90 90) u96 96) u124 124),(R (R Z2565 u52 52) u58 58),Z3970⟩,⟨Z628,Z1750,Z2863,Z4131⟩,⟨Z880,Z2052,(R u64 (R u60 Z3281 60) 64),Z880⟩⟩,⟨⟨Z158,Z1194,Z2358,Z3784⟩,⟨Z479,(R u26 Z1501 26),Z2632,Z4037⟩,⟨Z700,Z1818,(R u121 Z2936 121),Z4161⟩,⟨Z919,Z2117,Z3352,Z919⟩⟩,⟨⟨(R Z270 u5 5),(R u121 Z1274 121),Z2411,Z3864⟩,⟨Z526,Z1554,(R u37 Z2712 37),Z4064⟩,⟨(R u71 Z748 71),(R u101 Z1890 101),(R u57 Z3013 57),(R u71 Z748 71)⟩,⟨Z970,Z2170,Z3471,Z970⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1058,(R u60 Z2237 60),Z3619⟩,⟨(R u71 Z368 71),Z1368,(R u57 Z2497 57),Z3938⟩,⟨Z576,(R u101 (R u65 Z1698 65) 101),(R Z2802 u120 120),Z4099⟩,⟨Z859,(R u37 (R u7 Z1971 7) 37),(R Z3209 u125 125),Z859⟩⟩,⟨⟨(R u65 Z70 65),(R u7 Z1139 7),(R Z2275 u124 124),Z3716⟩,⟨(R u26 Z450 26),Z1469,Z2579,Z3978⟩,⟨Z635,Z1755,(R u57 Z2920 57),Z4139⟩,⟨Z891,(R u57 Z2067 57),Z3318,Z891⟩⟩,⟨⟨Z179,Z1201,Z2366,Z3805⟩,⟨(R Z490 u90 90),(R u26 Z1511 26),Z2645,Z4042⟩,⟨(R u7 Z710 7),Z1845,(R u121 Z2943 121),(R u7 Z710 7)⟩,⟨Z938,(R Z2142 u58 58),Z3382,Z938⟩⟩,⟨⟨(R Z296 u69 69),(R u121 Z1280 121),Z2418,Z3875⟩,⟨Z538,Z1591,(R u101 Z2738 101),(R Z4068 u96 96)⟩,⟨Z770,(R u101 Z1899 101),(R u121 Z3037 121),Z770⟩,⟨(R (R Z996 u28 28) u52 52),Z2194,Z3515,(R (R Z996 u28 28) u52 52)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z1073 u69 69),(R u60 Z2242 60),Z3644⟩,⟨(R u1 Z398 1),Z1384,(R u121 Z2523 121),Z3952⟩,⟨Z595,Z1726,Z2819,Z4106⟩,⟨Z868,(R u101 (R u71 Z1997 71) 101),(R (R Z3261 u125 125) u128 128),Z868⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u71 Z1167 71),(R Z2325 u125 125),Z3756⟩,⟨(R u26 Z456 26),Z1475,Z2589,(R Z3995 u120 120)⟩,⟨(R Z649 u69 69),Z1763,(R u57 Z2925 57),Z4146⟩,⟨Z903,(R u57 Z2080 57),Z3327,Z903⟩⟩,⟨⟨Z185,Z1235,Z2370,Z3830⟩,⟨Z500,(R u26 Z1519 26),Z2683,Z4049⟩,⟨(R u7 Z723 7),Z1856,(R u121 Z2978 121),(R u7 Z723 7)⟩,⟨Z945,Z2150,Z3390,Z945⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R u26 Z1311 26) u28 28) u58 58),Z2435,Z3908⟩,⟨Z546,Z1597,Z2754,(R Z4072 u96 96)⟩,⟨Z785,(R u37 Z1910 37),(R u121 Z3041 121),Z785⟩,⟨Z1018,Z2219,Z3563,Z1018⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1098,Z2253,Z3661⟩,⟨(R u65 Z424 65),Z1391,Z2541,Z3963⟩,⟨Z605,Z1734,Z2850,Z4115⟩,⟨Z876,Z2023,(R u64 (R u60 Z3270 60) 64),Z876⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1183,Z2342,Z3778⟩,⟨Z467,(R Z1496 u125 125),(R Z2615 u52 52),(R Z4013 u120 120)⟩,⟨Z681,Z1799,(R u121 Z2930 121),Z4152⟩,⟨(R Z912 u90 90),(R u121 Z2102 121),Z3335,(R Z912 u90 90)⟩⟩,⟨⟨Z189,(R u57 (R u26 Z1245 26) 57),Z2374,Z3860⟩,⟨Z519,Z1546,(R (R Z2698 u120 120) u124 124),Z4057⟩,⟨(R u71 Z740 71),Z1868,(R u60 (R u57 Z3001 57) 60),(R u71 Z740 71)⟩,⟨Z952,Z2166,Z3437,Z952⟩⟩,⟨⟨(R u7 Z340 7),Z1341,Z2483,Z3920⟩,⟨Z555,Z1614,Z2772,(R Z4077 u96 96)⟩,⟨Z797,(R u101 Z1933 101),Z3158,Z797⟩,⟨Z1022,Z2223,Z3569,Z1022⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479496 ok2479496)
