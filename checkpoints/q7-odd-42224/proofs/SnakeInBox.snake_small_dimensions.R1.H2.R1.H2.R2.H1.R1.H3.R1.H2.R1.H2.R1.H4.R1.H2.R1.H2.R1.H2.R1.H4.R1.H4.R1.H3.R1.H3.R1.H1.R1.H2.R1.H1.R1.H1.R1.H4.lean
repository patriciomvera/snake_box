import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2479550 : Store4 := (node (node (node (node (node (lf 1204357) (lf 29140413874196) (lf 1843297) (lf 98966247473176)) (node (lf 99516071190661) (lf 35738221944865) (lf 62129453998121) (lf 138551351017536)) (node (lf 14966841503) (lf 15906611405) (lf 141303419363565) (lf 14966841503)) (node (lf 92919941079177) (lf 123709622509769) (lf 4686022498755334094910) (lf 92919941079177))) (node (node (lf 92919001325701) (lf 101167352037526) (lf 9445746397716005126304) (lf 116558702215196)) (node (lf 963870386419859607) (lf 1613893) (lf 7315742819) (lf 139652204838996)) (node (lf 106113677893785) (lf 1080978823225868432) (lf 974899) (lf 106113677893785)) (node (lf 11745452195) (lf 122060556427418) (lf 141303419248833) (lf 11745452195))) (node (node (lf 918820095555379332) (lf 549473243426603050) (lf 1062977070777794724) (lf 126455112319016)) (node (lf 119309428007049) (lf 15436792007) (lf 16175177963) (lf 131956831289446)) (node (lf 11342749859) (lf 531476438982516818) (lf 974951) (lf 11342749859)) (node (lf 12819226795) (lf 139103322218715) (lf 3162443) (lf 12819226795))) (node (node (lf 10403094675) (lf 4362592311) (lf 7047274597) (lf 109963377180726)) (node (lf 51131384602653) (lf 8560262142083443753096) (lf 132507192090799) (lf 51131384602653)) (node (lf 127004935774371) (lf 53332287348809) (lf 2072701) (lf 127004935774371)) (node (lf 11879653521) (lf 69825498701915) (lf 1277980) (lf 11879653521)))) (node (node (node (lf 9463472261) (lf 101167217803412) (lf 436900847076180000) (lf 116558433779736)) (node (lf 117110136348821) (lf 35738154827808) (lf 128108608659625) (lf 123158724870216)) (node (lf 53328528777241) (lf 62128917192777) (lf 132507191877809) (lf 53328528777241)) (node (lf 101716168335497) (lf 123709622493337) (lf 140754602934462) (lf 101716168335497))) (node (node (lf 110511187435657) (lf 101717107974313) (lf 7181475939) (lf 126454307012636)) (node (lf 5905784852) (lf 112713432342661) (lf 15906726059) (lf 131955757547606)) (node (lf 123708011454621) (lf 6107619411) (lf 811091) (lf 123708011454621)) (node (lf 11879620749) (lf 68725718605909) (lf 3227925) (lf 11879620749))) (node (node (lf 11678236816) (lf 549473242755448858) (lf 64878166204514) (lf 100067638165556)) (node (lf 7969822186296669536392) (lf 57180510879817) (lf 16175177957) (lf 139654083887216)) (node (lf 15369281699) (lf 122609976533143) (lf 8523800663) (lf 15369281699)) (node (lf 16040583343) (lf 123709890928845) (lf 3293515) (lf 16040583343))) (node (node (lf 29139004497941) (lf 106115691372719) (lf 62129454243913) (lf 125356540198966)) (node (lf 121506572181645) (lf 1925339) (lf 140203773485287) (lf 121506572181645)) (node (lf 100617059360931) (lf 5973401625) (lf 68727664771132) (lf 100617059360931)) (node (lf 16174686353) (lf 123710025195735) (lf 1572928) (lf 16174686353)))) (node (node (node (lf 10000375941) (lf 64875347238962) (lf 123710025113761) (lf 131951596797976)) (node (lf 87421443301523) (lf 141300197744801) (lf 132506789388489) (lf 138551887888456)) (node (lf 1297089473536073756) (lf 132506252353741) (lf 9445818464107210014896) (lf 1297089473536073756)) (node (lf 6789194545579406164104) (lf 1008925627905638552) (lf 141304359002337) (lf 6789194545579406164104))) (node (node (lf 900803498022609028) (lf 101717107875993) (lf 59930162520101) (lf 98967321215016)) (node (lf 101715094462613) (lf 125908377182341) (lf 62129722712165) (lf 126458870415456)) (node (lf 123708011454609) (lf 51132995510293) (lf 2072805) (lf 123708011454609)) (node (lf 1062946280492531852) (lf 68725987057741) (lf 3326241) (lf 1062946280492531852))) (node (node (lf 10805715081) (lf 4094074909) (lf 131407143297191) (lf 117659824472116)) (node (lf 87421711769747) (lf 119310502125705) (lf 15906676941) (lf 87421711769747)) (node (lf 99517145063557) (lf 118761685827734) (lf 7986667575) (lf 99517145063557)) (node (lf 167133284139057) (lf 123709890863261) (lf 3211615) (lf 167133284139057))) (node (node (lf 1243039678521868309) (lf 140200686117023) (lf 7584161893) (lf 139650191573046)) (node (lf 990879889489035404) (lf 7315628109) (lf 1974385) (lf 990879889489035404)) (node (lf 1035923583082487970) (lf 5973385289) (lf 16980484317) (lf 1035923583082487970)) (node (lf 132504104607889) (lf 140202833862815) (lf 1835104) (lf 132504104607889)))) (node (node (node (lf 13221666949) (lf 105015642742935) (lf 123709890896033) (lf 98966515908636)) (node (lf 118209782161559) (lf 1153027620231119008) (lf 1080992019110461640) (lf 125358553464916)) (node (lf 106113677910169) (lf 132505178546321) (lf 9445818463007429755056) (lf 106113677910169)) (node (lf 8560118009301034123400) (lf 4501428942933745877018) (lf 141304358772929) (lf 8560118009301034123400))) (node (node (lf 112710479126669) (lf 106115288604825) (lf 486445941139456036) (lf 116559507521576)) (node (lf 119307280507017) (lf 1026937276964839556) (lf 68727060930637) (lf 126459138850916)) (node (lf 11476983971) (lf 414379549934518292) (lf 1876149) (lf 11476983971)) (node (lf 11879702695) (lf 68725718491165) (lf 3260721) (lf 11879702695))) (node (node (lf 14027071633) (lf 68723839311925) (lf 127558852591782) (lf 131953475846196)) (node (lf 119857371906203) (lf 8560262142083443769540) (lf 69826572574823) (lf 119857371906203)) (node (lf 15369281669) (lf 53332287348821) (lf 1024123) (lf 15369281669)) (node (lf 106114751783081) (lf 9298167940976811344076) (lf 3285391) (lf 106114751783081))) (node (node (lf 99516339626131) (lf 1144019871287591070) (lf 7047258153) (lf 123158187999296)) (node (lf 10671579287) (lf 14027432077) (lf 508967238281003056) (lf 10671579287)) (node (lf 6979657764) (lf 6510288921) (lf 572024230805094462) (lf 6979657764)) (node (lf 1482805) (lf 140202699579551) (lf 2064508) (lf 1482805))))) (node (node (node (node (lf 1335429) (lf 270245118056103956) (lf 53332690051105) (lf 100065759117336)) (node (lf 117108257235077) (lf 35738289143856) (lf 7047028777) (lf 139650862661696)) (node (lf 8191210140627843104918) (lf 14832738445) (lf 132507192107217) (lf 8191210140627843104918)) (node (lf 128104447402149) (lf 123709622509721) (lf 140203773386943) (lf 128104447402149))) (node (node (lf 110511187370117) (lf 855785096552431766) (lf 9445746397715736690848) (lf 117658213859356)) (node (lf 963870386419851410) (lf 55531042054213) (lf 7315742763) (lf 123159664394326)) (node (lf 123705863938201) (lf 1080987069898653840) (lf 1007715) (lf 123705863938201)) (node (lf 15772016811) (lf 1810525) (lf 1157564759124345056) (lf 15772016811))) (node (node (lf 1302673) (lf 549473243426603034) (lf 1892455) (lf 131952670539816)) (node (lf 6789122479188201341064) (lf 1646665) (lf 15906726117) (lf 138553901154406)) (node (lf 99517145063587) (lf 64877092331602) (lf 974935) (lf 99517145063587)) (node (lf 16040452267) (lf 123709890977949) (lf 3195211) (lf 16040452267))) (node (node (lf 10403111059) (lf 8523358271) (lf 57731273498697) (lf 116560447045686)) (node (lf 86322065875085) (lf 181426532859980) (lf 140203907735783) (lf 86322065875085)) (node (lf 100617059377319) (lf 6510288983) (lf 68726792364093) (lf 100617059377319)) (node (lf 16174686377) (lf 69825498701911) (lf 1376296) (lf 16174686377)))) (node (node (node (lf 10000343173) (lf 1499191) (lf 436899747296051232) (lf 117657945423896)) (node (lf 7822230220957885309074) (lf 106115691389089) (lf 132506789404873) (lf 125357748158536)) (node (lf 53330676293661) (lf 1513271053890756684) (lf 132507057660081) (lf 53330676293661)) (node (lf 97318121808009) (lf 119311307448473) (lf 1153061708313116862) (lf 97318121808009))) (node (node (lf 110512261177481) (lf 101717107974297) (lf 7181492323) (lf 131951865233436)) (node (lf 5905842201) (lf 125908377215173) (lf 16040943787) (lf 138552827412566)) (node (lf 106113677861009) (lf 1744981) (lf 811059) (lf 106113677861009)) (node (lf 15906250893) (lf 68725718605853) (lf 3326229) (lf 15906250893))) (node (node (lf 9731940489) (lf 4362575925) (lf 64878568865895) (lf 105565196386356)) (node (lf 7969822190145161576584) (lf 468422745127460932) (lf 139104396091597) (lf 139654889193596)) (node (lf 12148088997) (lf 122060287959238) (lf 8523800631) (lf 12148088997)) (node (lf 1450033) (lf 139103322218709) (lf 3342667) (lf 1450033))) (node (node (lf 46731190542357) (lf 106115691372703) (lf 7047274569) (lf 126456051843126)) (node (lf 720662262378037388) (lf 15705260236) (lf 140203773485231) (lf 720662262378037388)) (node (lf 127005875298467) (lf 53332287332425) (lf 563017030879117372) (lf 127005875298467)) (node (lf 106114751733905) (lf 140202833862875) (lf 1638472) (lf 106114751733905)))) (node (node (node (lf 11074117765) (lf 7919296562) (lf 123709890961617) (lf 138548666662936)) (node (lf 100615582834835) (lf 141300197695665) (lf 132506789388457) (lf 139651399532616)) (node (lf 88521357631641) (lf 132505178579089) (lf 8892402629997261095088) (lf 88521357631641)) (node (lf 8560118009301034123428) (lf 977398781112287384) (lf 141304359002305) (lf 8560118009301034123428))) (node (node (lf 900812294115631236) (lf 106115288703145) (lf 59930430971941) (lf 100066832859176)) (node (lf 119307280507029) (lf 1026937276964864197) (lf 68727060930667) (lf 131956428636256)) (node (lf 8265006124671624773776) (lf 414379549934633028) (lf 2072789) (lf 8265006124671624773776)) (node (lf 129754184630412) (lf 68725987057693) (lf 3309867) (lf 129754184630412))) (node (node (lf 11879456905) (lf 8389107765) (lf 130857454854342) (lf 123157382692916)) (node (lf 120407194837147) (lf 128106595147913) (lf 16980484301) (lf 120407194837147)) (node (lf 125905424130181) (lf 999917878962077846) (lf 8523849851) (lf 125905424130181)) (node (lf 11879702697) (lf 139103322218653) (lf 3318163) (lf 11879702697))) (node (node (lf 86321931657363) (lf 140200551833775) (lf 62129454227529) (lf 109964048269376)) (node (lf 10805829783) (lf 14027432133) (lf 62129856946225) (lf 10805829783)) (node (lf 1035927981531652258) (lf 48933972287513) (lf 140754468831452) (lf 1035927981531652258)) (node (lf 3691421747) (lf 140202699612375) (lf 1867876) (lf 3691421747)))) (node (node (node (lf 13221798021) (lf 855785096552431766) (lf 9445746397716005191888) (lf 100066027552796)) (node (lf 100615985488019) (lf 1153027620231053472) (lf 1049465172316979368) (lf 126458065109076)) (node (lf 123705863954585) (lf 132506252353681) (lf 1007735) (lf 123705863954585)) (node (lf 8560118009301034107016) (lf 14967087323) (lf 141304224686305) (lf 8560118009301034107016))) (node (node (lf 13758505101) (lf 833265998702641304) (lf 468429893160960036) (lf 117659019165736)) (node (lf 119307817394325) (lf 127008023060679) (lf 68726792429645) (lf 131956697071716)) (node (lf 93469629776035) (lf 990910679573102740) (lf 1745077) (lf 93469629776035)) (node (lf 12819243183) (lf 105180088500219139439820828) (lf 3326257) (lf 12819243183))) (node (node (lf 14027202705) (lf 68723839311901) (lf 130857387475110) (lf 138550545711156)) (node (lf 119857371898002) (lf 8560226109437932765320) (lf 1648379043718709350) (lf 119857371898002)) (node (lf 8412526037914533249156) (lf 48934106603593) (lf 8523833451) (lf 8412526037914533249156)) (node (lf 132503030849705) (lf 8265136760400524181660) (lf 3252619) (lf 132503030849705))) (node (node (lf 86321931657349) (lf 1144019320927797406) (lf 57731139051561) (lf 125357211287616)) (node (lf 12819095707) (lf 14832738501) (lf 508967238012370992) (lf 12819095707)) (node (lf 6979715113) (lf 5973286937) (lf 572024230804963390) (lf 6979715113)) (node (lf 33538661720085) (lf 1008928926708973726) (lf 2080894) (lf 33538661720085))))) (node (node (node (node (lf 1335443) (lf 32988905898004) (lf 53332689952801) (lf 105563317338136)) (node (lf 117110136316053) (lf 35738289143840) (lf 132506789404901) (lf 116561655005256)) (node (lf 1318945) (lf 1712209) (lf 132507192107185) (lf 1318945)) (node (lf 101716705222823) (lf 119311441666201) (lf 140754603065566) (lf 101716705222823))) (node (node (lf 110512261111941) (lf 104465886920854) (lf 9445746396616225063072) (lf 123155772080156)) (node (lf 1253401) (lf 1459212463857270853) (lf 7449960547) (lf 125358687682646)) (node (lf 106113677893777) (lf 5839167571) (lf 1007699) (lf 106113677893777)) (node (lf 15771984035) (lf 53332555817045) (lf 3187075) (lf 15771984035))) (node (node (lf 1433745) (lf 549473243426537498) (lf 531485236149411938) (lf 138549740404776)) (node (lf 7969714099905612644488) (lf 468422745127460932) (lf 16980484331) (lf 139653412798566)) (node (lf 125905424130211) (lf 64877494992983) (lf 974903) (lf 125905424130211)) (node (lf 12819226791) (lf 121510733455517) (lf 3244363) (lf 12819226791))) (node (node (lf 84672462880915) (lf 69823350956087) (lf 57731273498665) (lf 117659958689846)) (node (lf 121506572230797) (lf 1794253) (lf 132507192058031) (lf 121506572230797)) (node (lf 127005338443943) (lf 5973401673) (lf 68727664902236) (lf 127005338443943)) (node (lf 12953460881) (lf 1576312652513886294) (lf 1474612) (lf 12953460881)))) (node (node (node (lf 11074084997) (lf 4161200178) (lf 123710025212113) (lf 123155503644696)) (node (lf 7822230218758660702340) (lf 141300197744825) (lf 132506789404841) (lf 126457259802696)) (node (lf 53330676293657) (lf 123709085556937) (lf 141303419314385) (lf 53330676293657)) (node (lf 101716168319113) (lf 123709622395033) (lf 140203706269886) (lf 101716168319113))) (node (node (lf 110512261243017) (lf 106115288719529) (lf 1876069) (lf 138548935098396)) (node (lf 48380659310612) (lf 117111478853765) (lf 130857723322538) (lf 139652339056726)) (node (lf 123705863905425) (lf 51132995624981) (lf 679987) (lf 123705863905425)) (node (lf 96768433094796) (lf 68725987057749) (lf 3211553) (lf 96768433094796))) (node (node (lf 10805715085) (lf 4362575901) (lf 131407277777095) (lf 109963242962996)) (node (lf 7969822190145161560200) (lf 110514274869385) (lf 16980517101) (lf 7969822190145161560200)) (node (lf 11342749829) (lf 999917878962077846) (lf 7986798679) (lf 11342749829)) (node (lf 62126769446953) (lf 123709890928797) (lf 3178833) (lf 62126769446953))) (node (node (lf 46732801155093) (lf 140200686117047) (lf 7047274537) (lf 131953610063926)) (node (lf 990879889489084564) (lf 6241755205) (lf 140203773452463) (lf 990879889489084564)) (node (lf 127005875364007) (lf 6510288981) (lf 68726725247036) (lf 127005875364007)) (node (lf 132504104607913) (lf 140202833862871) (lf 1736788) (lf 132504104607913)))) (node (node (node (lf 13221601413) (lf 7919353911) (lf 141302345474265) (lf 139648178307096)) (node (lf 100615985504407) (lf 869299194036617376) (lf 128108474212521) (lf 117661971955796)) (node (lf 106113677910173) (lf 132506252353737) (lf 9445818464107209818288) (lf 106113677910173)) (node (lf 8560081976655523119240) (lf 6376104027) (lf 141304358904033) (lf 8560081976655523119240))) (node (node (lf 9731940485) (lf 106115288703129) (lf 59930162274341) (lf 105564391079976)) (node (lf 88520954929289) (lf 954875284611965060) (lf 68726792478821) (lf 138553498501216)) (node (lf 11208532131) (lf 414379549934632980) (lf 2072757) (lf 11208532131)) (node (lf 129753781928076) (lf 68725718556749) (lf 3326251) (lf 129753781928076))) (node (node (lf 14026940553) (lf 8389107741) (lf 130857454854310) (lf 125356405981236)) (node (lf 120407060603027) (lf 114912455598217) (lf 9298240007368016167116) (lf 120407060603027)) (node (lf 12148056197) (lf 122060220711062) (lf 8389615723) (lf 12148056197)) (node (lf 12953460911) (lf 121510330736797) (lf 3309933) (lf 12953460911))) (node (node (lf 99516071190675) (lf 140200551833759) (lf 62129454227497) (lf 116561118134336)) (node (lf 12819112095) (lf 14832771277) (lf 62129722499121) (lf 12819112095)) (node (lf 1384489) (lf 5973385241) (lf 2089087) (lf 1384489)) (node (lf 434227) (lf 122610245099679) (lf 1884262) (lf 434227)))) (node (node (node (lf 7231862348606289805445) (lf 104465954168998) (lf 8302034753247350751392) (lf 105563585773596)) (node (lf 118209782145171) (lf 9445602264933327044768) (lf 1080992018976014504) (lf 131955623329876)) (node (lf 123708011454623) (lf 1080987069898653896) (lf 974947) (lf 123708011454623)) (node (lf 1400875) (lf 14832853147) (lf 141304224686273) (lf 1400875))) (node (node (lf 10537246853) (lf 4228358195) (lf 486445941139210276) (lf 123156577386536)) (node (lf 119309428007061) (lf 14362935495) (lf 13429734148749317144652) (lf 138553766936676)) (node (lf 1351717) (lf 1761367) (lf 138553767657652) (lf 1351717)) (node (lf 16040468655) (lf 105181121531399715726917660) (lf 3350935) (lf 16040468655))) (node (node (lf 7674638256168252833928) (lf 68723570810909) (lf 1908841) (lf 139650057355316)) (node (lf 1286173) (lf 8560262138234951729288) (lf 132507192090855) (lf 1286173)) (node (lf 96218610196643) (lf 5973401685) (lf 8523833435) (lf 96218610196643)) (node (lf 132504104607919) (lf 9298154428528259072156) (lf 3219847) (lf 132504104607919))) (node (node (lf 99516339658901) (lf 1581121) (lf 7584161865) (lf 126456722931776)) (node (lf 14966579355) (lf 15906480325) (lf 508966138500743216) (lf 14966579355)) (node (lf 57177826205732) (lf 123709622509781) (lf 572024230268092478) (lf 57177826205732)) (node (lf 32988906012708) (lf 1144037465621479582) (lf 85772107743256) (lf 32988906012708))))) (node (node (node (node (lf 10872832132) (lf 12148056213) (lf 436900847076180048) (lf 109961363914776)) (node (lf 99516339626117) (lf 35738289045536) (lf 128108608659657) (lf 117661166649416)) (node (lf 35736342732825) (lf 53331750395977) (lf 132507192074417) (lf 35736342732825)) (node (lf 97318121824393) (lf 123709622493385) (lf 140754603065534) (lf 97318121824393))) (node (node (lf 92919001391241) (lf 106115288719541) (lf 6913040483) (lf 125354795368476)) (node (lf 48380659310612) (lf 125907840344261) (lf 16040960235) (lf 126458199326806)) (node (lf 123705863938193) (lf 6107603027) (lf 1007667) (lf 123705863938193)) (node (lf 128654538793122) (lf 68725987057755) (lf 3285391) (lf 128654538793122))) (node (node (lf 1433759) (lf 549472143243821082) (lf 531485236149411938) (lf 139649252048936)) (node (lf 7969822190145161576596) (lf 57180510822468) (lf 132507057823949) (lf 138554572243056)) (node (lf 12148056227) (lf 122610110881991) (lf 8523800679) (lf 12148056227)) (node (lf 16040452263) (lf 139103053766813) (lf 3260747) (lf 16040452263))) (node (node (lf 1220629) (lf 8523341879) (lf 7584161895) (lf 123157516910646)) (node (lf 121506840682637) (lf 1925325) (lf 140203907735727) (lf 121506840682637)) (node (lf 127005875314855) (lf 48934106505241) (lf 68727664902204) (lf 127005875314855)) (node (lf 16174817457) (lf 1576329145255452762) (lf 1490998) (lf 16174817457)))) (node (node (node (lf 13221568645) (lf 64875347238962) (lf 123710025212065) (lf 125354526933016)) (node (lf 7822230220957885309060) (lf 141300197744817) (lf 128108608430249) (lf 131954818023496)) (node (lf 1297089471455658008) (lf 132505178579145) (lf 9445818464107210014928) (lf 1297089471455658008)) (node (lf 128105521160357) (lf 1008925627905638600) (lf 141304359002353) (lf 128105521160357))) (node (node (lf 756688309946753156) (lf 106115288719513) (lf 59930162520133) (lf 139648446742556)) (node (lf 84122774184073) (lf 125907571875973) (lf 1941613) (lf 125359358771296)) (node (lf 123708011454617) (lf 46734814781461) (lf 549504032302579762) (lf 123708011454617)) (node (lf 129754184630436) (lf 53332555767837) (lf 3277089) (lf 129754184630436))) (node (node (lf 14026940557) (lf 8389140541) (lf 128108608413863) (lf 116560312827956)) (node (lf 1269787) (lf 128107668906183) (lf 16175177933) (lf 1269787)) (node (lf 15369314469) (lf 122060287959190) (lf 7986798647) (lf 15369314469)) (node (lf 167133284016168) (lf 139103322218701) (lf 3277149) (lf 167133284016168))) (node (node (lf 46732801187861) (lf 140200686117039) (lf 57731273269289) (lf 138550679928886)) (node (lf 990879889489084556) (lf 7315497029) (lf 1144045712696983726) (lf 990879889489084556)) (node (lf 819750800968704162) (lf 53332287332377) (lf 17249050845) (lf 819750800968704162)) (node (lf 132503030800529) (lf 123710025162911) (lf 1753174) (lf 132503030800529)))) (node (node (node (lf 11074183301) (lf 105015777091735) (lf 141302345474257) (lf 92369446043676)) (node (lf 118208171548823) (lf 1153027620231119024) (lf 132506789159081) (lf 123159530176596)) (node (lf 123705863954589) (lf 123709085524113) (lf 9445818464106941382832) (lf 123705863954589)) (node (lf 8560118005452542083208) (lf 6241869907) (lf 141304358904001) (lf 8560118005452542083208))) (node (node (lf 10537279629) (lf 101716973658265) (lf 486445941139456068) (lf 109962437656616)) (node (lf 119307817394327) (lf 1026932878649892996) (lf 68727060930661) (lf 139653010145376)) (node (lf 11476967587) (lf 396363501956268052) (lf 1876181) (lf 11476967587)) (node (lf 129754184581260) (lf 68725718556701) (lf 3211569) (lf 129754184581260))) (node (node (lf 11879587985) (lf 35738221977629) (lf 1071984270166769830) (lf 126455917625396)) (node (lf 120407194820755) (lf 128107668971721) (lf 1957999) (lf 120407194820755)) (node (lf 15369412773) (lf 1777753) (lf 8389615707) (lf 15369412773)) (node (lf 16174686383) (lf 139103053652125) (lf 3211631) (lf 16174686383))) (node (node (lf 117108257235091) (lf 864796144030826654) (lf 7047258185) (lf 117660629778496)) (node (lf 14966595743) (lf 15906513101) (lf 508967238281003088) (lf 14966595743)) (node (lf 57177826205732) (lf 6510288969) (lf 572024230805094494) (lf 57177826205732)) (node (lf 450611) (lf 140202699612319) (lf 1966192) (lf 450611)))) (node (node (node (lf 92918464454789) (lf 104465954168982) (lf 9445746397716005191840) (lf 109961632350236)) (node (lf 118209782210711) (lf 1153027619828400288) (lf 7449976939) (lf 138552693194836)) (node (lf 88521223381137) (lf 1008921229187940496) (lf 974931) (lf 88521223381137)) (node (lf 19999309867) (lf 14967070875) (lf 141304224555201) (lf 19999309867))) (node (node (lf 13758603405) (lf 4228358171) (lf 15369543845) (lf 125355600674856)) (node (lf 119309428072601) (lf 15436677319) (lf 139104396091627) (lf 139653278580836)) (node (lf 55528894308389) (lf 531476438982516818) (lf 1040503) (lf 55528894308389)) (node (lf 11745452199) (lf 123709890978005) (lf 3227973) (lf 11745452199))) (node (node (lf 10134659219) (lf 1564735) (lf 62129454243941) (lf 105565330604086)) (node (lf 33537319477269) (lf 8560262142083443769480) (lf 140203907735787) (lf 33537319477269)) (node (lf 100616656707747) (lf 48934106603545) (lf 1040507) (lf 100616656707747)) (node (lf 12953460905) (lf 1826911) (lf 1245208) (lf 12953460905))) (node (node (lf 117108525703317) (lf 35738356162593) (lf 7584161833) (lf 131954281152576)) (node (lf 12819095703) (lf 13758931085) (lf 132507192107241) (lf 12819095703)) (node (lf 97318121824421) (lf 119311441764505) (lf 572022031244836926) (lf 97318121824421)) (node (lf 32988906012692) (lf 1144036915530088606) (lf 92369177608216) (lf 32988906012692))))))
set_option maxRecDepth 524288 in
private def p2479550 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19c38780ec91771564129856691730a8c21e48b7904617c245ac25f0fea019c07680cf03ea156412982429167156445841bb80ae06ea458c3ad0ad122be04e821e915b10e4455c52b040121fe12e85d9876e21fa284c3f1084214242c545d783d2075c0244091812201922e1c1a5027516e61ef857a89b70b8c26d85c30bba175a2d7c5b90bb216ba454c57707be0d2a453c09f043d22960fa889491470c0418181b2914309742b4489f81320d3244ec02d0199226e2a98564913317fc09f860e912f07d4445489580da07fa449c2f506021452448c06d1051223e09f86ba911b1324220488b80da222612981fe910f094c431488584760a7a441c1f311031514109487f80de20a243ec32f066521ee2cb84e30a21214e264885290f3135c288435385760d4a3e8c53f0fa121de1b683750c1921d61b6835d0d4521ce2a185450cc921c6267851490df097c14d486d84ba2062435c48b09c6145a434c32506ba01bc19a43dd81ba0f72433c4df09821452432c06f0dc5218e0f986f690c301b419a485f80da1f6242ec2bb0695216e12e81fe90b304fc100485781fe0192197c529065e10ea42ac3a30ffd214e0a7844090a302641a7484f843e087404a8756909b058c10e484b8a2e1464424c301094e0baa423c25f108b135c2bc46c58a7e1b12421c26b04d201223c8c599090a1e42381c703090611ac32047038e0618da399c1eb0e6521061398275009120fe04c80ca907b009c02e483b8ad214941994839864a0d0a41bc16509da115241ac52103fd20ce2a9856890630f7c1a7482f82ca139422a482d83de20ae015819890531dcc0ff48278aa615ea412c037023e03c22dfc5db0b7d208e1d687fe90430eb440fc5590ac9207627184528e7708b439d481b83be0a5a40cc06f102f1fc40ff48158ab2204e1d98568902308cc10445cb8b960b8a407c53b0d41203603481fe88eb04fc23a817c901707d412581fe901307cc109480780d21faa0c4c21f03120892402c5330d411ce6110821f038a1ce2401c00d041120061d68559049e15a2168c34f05a20d523ffc2530e851ff601682dc8ff70eb419a47f98576114a3fbc52506691b8609f86e08feb094c37a47c985461f223f9c2010fe314b419a47ef87be0d522a8c13f0d7d08462a882108fdb07940ea80488fd709440ff47e9884e11123f3c06703fd1f9603482008fc704fc3c140fd81fa036a3f0c1f704c2151410747df82ce08723eec10b05111f6e1d783348fb30c9419a47d784be087a3eac3a306711f4e04e82208f9f09343e747d18a8a19c22e2c5c505c51f3e08382848f9b0e8c3de47cb864a0cca3e4c427086d1f1e04c835088e70a8c239843c8f8b0dbc08680a68f4b018c3d247c380de1f061d787bc8f7f10ec29483368f7b0dac3de473185461cc23dec2a306711eee04c821e8f73097c10e47b7821202b2362c5410d891ed604c8231043d1ece03683368f6301b410047af83da14623d6c0b503211eae0af821c8b8f173c2d3c2e30b4e171a3d4c03f036d1e9e0df8139034d1e9607c80da8f470dec05447a18a4610e2382c11b0e091206240830905911e7e04c8220890f0aec24384588f3b12240c9479b8a92154c3b14799896e159a3cbc0f70f2b015c024479382b20524003479189c6114c2c283ed05791e3e271851703ba09c41f8858a8f1b12fc287478b89ba114a3c4c3e906951e1e04a80488f0b041414241db83b60122156c023055a0b722e0c16708a907760f881dd009106f602b81bd009116962d285c105c51d1604c87448f0707d412581fc8f030b0424782bc8eff154c2b344a5893e129421b43fd81fa0e7c1fe477d864a0d023bdc06d06e615fe0ff852d066d15f62bf851b0af91de629085270af51dde0ef87688eeb152c13382108ee7149c2b44771838a06623a0c2330e811dbe2e182e28edb14d4340476b87da16223b4c14103211d9e1d683388ecb07d412882028ec70f8c2bd47618a7618e23afc53b0c111d7618a838d08491d6e137827100911d660cc813503351d5e0b180488eab0964309475383c6053c0cd4751828a065a3a7c25704091d360a581e303351d2e13a821e8e93059c0cb474789c6161a3a2c2bb06a11d0e2ac85688e83077c0a5819a82bb05740ca473f82be088239ec26d0b0d1cee0b18736837706ec39cc0f500911cde134821a8e6b07640b181988e67076402442b985be0b7417982b88e630c9419b472f8992079c18a85a10a311cb612d856c8e570aec22c472983be078c33f4727871601dc0644725875e0db419c4723846e08e43254721862a0b7a38fc31508491c762c886788e37195424886588e3308d411b86348e2f099c2bd47158bba170a389c3af0e23042c204470f819e090a386c48908a91c2e0b384588e130da43434707876e15a2382c12d00911c0e236868c8e0307dc10746ff8746159237ec13902e51bee08e813100911be62a782108def04fc0fe46f583ea07fa09bc1b7036604dc0d346f3821a0a12378c31b08411bbe01b81b68ddb1504375c25f0dd307cc10846e782160a12372c1f503f91b8e0f981fe8dc307cc10046df8086011413b46dd8ab2159a36dc239053d1b662ac824f0acd1b5e093811700911b560a18151000d1b4e246816703311b4615183328d9f1a541b186968d9b1b3435c84670d751b3623884610d81) (ReplayFast.packedGroup 6 0x1c741468375048a255c3c8890f022223a4033876f1206156411e867111f62502338c937041614e44ac8943122a1aba11ec559121e15a43388067126e236425e823f12b224fc11e88fb83ee084a46cc93705de0ccc2968913124919c624f88d90ce214b4492423d8c3608f44a1476f8ab20eb41d483b5065a1dbc25e88d9893e1284338852f03ee2502338c22712b2236414c423d921603c2088c375121e23a42ac8957095e019c08884bb096a17dc488856904fa252c19388fb066610bc151852f0ce208f441383df0be223fc2f548fb8ab20c9c11f833312b217ec217852f03ee186c07881e711f5244628f853f0a8a15044a4833312b219ac151866109c6122c2d6c1e70a21044625d84b5075a0ea413e83750b9216b408880aa921f156412a8706920715144a4891112811e4625b892a8edf14fc4ac82c38a8a150448187d10cd219b4333866b05861e42338c959120614bc0fb89590cda186c33886670cc21dbc137890f11fd25661138911053e079c36449578ab215944748067066224ac21e8437027a14ac28e8209044e249248fc5290891091638e8559048a255c2b445b589be161213fc49f123d091638e89590bd20dd42b183b507520edc2ac895d11d2019c2f080ed019e172c05585b502f6067c13f824492bb12d4495495b875a17c24acc71d0ab2159c4abc24f0bd12556151893092a7079c0694951875a20ca4a7c0cf01d925360b58454851b0a342ef49478a72183a146c71d051a17b449a893b914a179249ac2530bc916c612782530c950a3638e85b10bda156449a828d127615a249cc2670af10a361468938927b16842f8428d927a251c4748067129a24dc2cb893f0eea250c14685d5841204f40bc44bd897a0b8c2ea494d80ce095413e84bb0bee165c4a485fb047e252e2e585bb03a307440bd423f8ab20f841cc823f104d252629f87d10c5e24a649480f0928f24f42ac849f096a251649b8597127e14fc2bc825f04ce250e0f38295044e250629c8668927f14e435f493d8ab2159449dc3ad127317c42d085f6926f14e435d4935925e17a2499c327066524c629c867a925f0dd42ac824f0ace15a41d682f1075224bc054832d0be217dc2ca85fb0a7e098c2bd834307c924be2ac849f096a247c29c86bb0d5e165435f491f8a7e098c2bc45b18e3a247c2d885ec925300dc11388431251171e1bd86848777171c1dd45b18ab216c4496c799125714e42f9492780f2021e04380068b63095429c88e9125624b42ac89270aca0ea419889230be610dc21485cb0b620442496c559075a1594495c4b70be524a610481a90529249e1da84b90ac9240e2a288730fa2199c4818660924b084c2f3492386ea02aa490c5390d31247e0e6817a923b09b43b5491b84be0a1248cc5350c61245e3ba866e922b097c421857b07be1bc2489c22711b70a7c46d82988a130a6c28481dc922309b41138298921f0fc41f58049006e230a38ec71d0bf12436136821c8e3b1c742f6490b806e1d6a484c5310d31241e1888420920b134c175490387022022480c5430ef923fe18a842091fb14d42f248fb806e1d6c14d48f9839a043414448f789a6131417548f58a8a1922479c13f11591c7638e85de8dcf093437348f185da0ef238ec53511c9173e2c9859f0d6d169e38e868285db0cd41768336877b169c2e783bc81c3038419a48ef8cba164c32548ed8a6219ea475c7750c9123a61ba80a891cf0c9c1ca833491cb0dd42f288e380da02a21ccc327074a0f841cc48e180da202a46fc2630af5237613188ce91b709ac0ee48d984be15e246bc4d90a8e15da046c061011912c6258842908711f3e13187ce91ab0a7c14c826b0fd9234e2af82630ec523462af8762919f157c41248cd854210ea465c2a308751d8e2a48762904b151c41248c988ca231e213844889fb0c1427e48c5899a15ca461c0f101de01e406d48bf89d2114a07cc6af08f218f2051c0f900c6028a45bc4e9095921d60ef823905291dbe0f385a10535185630a837b0d251c263b787090c0d1dbe1b2837b0c1517762ee860d06f61a222eec37906ee181a2edc6c502d6001a00fc01f00b9174e2b6856707560ee42aa85c48b7b130417545bb8b7a16ea2dac5bd0b6916c62de85b08b5716f42d542e38ba60b8a2d4c5db0b5117262ee876e85c71724171484f8462213a3c7c5990f1d20be1ae87d8905b125c41642ad87160ab23bac1f70ee91d4e24987528e6b08b439a472f89221cba37ec48d105d1b3e0df86fc8bb321d436740d381a6176244cc4d90fd121b63fb8568901316641f6841e8bb3094c2ec85e08ffb09743d4c3b710651e4e15d87fc8e2b0edc43640d38f2617a40fc832b10aa202445b8295045a1c5414d8599117e154c0fa82530fea159c0fe806700da12bc09e889901e203b43d481af006e00f406948bf912e185245bc26904d6210c01b80ef01e2018404680db0006005c17488b68e2b202438a48bb80da20d238ac7ff0fea0eb4036860c87cb0f9417187150ba122de0d381ac916b007c0c8482589b215e2404c5e90f2608bc14a8843006e09a442a80ef04d6209403980db05d222ec09b47938bd222d414d88b70b32179c3e8880881a7034c45f804881a7034c06882eb000e1e4c460c1a5035d22fe0d181a105d6035400348bb895e22ea45ec3ad0ac922d642a88b48e1f)) (q (ReplayFast.packedGroup 6 0x12e625c83b90ad924c612e8930944304bc14c400981d6002401947eb83ea1faa070c3e30ef9037e06f80e0943f05d407c4a1d827205ba50cc3a31431286e1e98572943304142104a17875a2856151883a9023052c4084a13827e05e2508c3d7078e0baa234c6b908d21aba507c65508f218c2506c69900da183a505c69d0cb218441a186b2941301f410442158d7204fc32b420d842a14841064a0784b22542502c8550c61280e15186909403096432f49ff84be0a0a447c643111e19624fec3cd083927ee32c81cd0c61130e26184d105d527e632c88250cad10f625b843c93ef146c2b349f586da0eb44f9c903130a10e44f8c06713df04f410449ed825203e24f5c2f3067527a609e86e493cf145c17b851093cb11dc4c0c2a306e226024f1c4bf0ae527860a5820893bf14ec33149dd897e0baa4edc52703f9276625d83b10ad9275e4dd821d0276070413c49d5845e087a4e9c3ed0706107a4e8c14702aa001a109c1f30a9e084a4d5c4cf0b7913ee23884fa925308e401380c2847f0d6411f4871845a21c2460c00312511d161c287448e6b08b439a481584aa205213fc55704fd201e0fa8806916b130c46047c983c222d2231c4630f91240624a89aa873315741cc47f986ba24022edc5db0fa1173e24587f88b4f173c2d3498b8b3a2312460c1491181232e09c81709123109c23188ca88d31a2c4c586a486870eb412c8890811f11a40478342939f059c4e549cd83d6268a45ac14d11690b3e1aa82cf069d270e0b3872b891e1caa438c9c310e2210a4e5c48908b1272612f88d08e6b1cd40b181d9139200340c949c9808a00c439a49c79086229c02449c587ae15ca4e1c297053207644a5498b88d213644c549c1813a0d524dfc463118d24ee4c1893a937b149419f49bb844203fc10e49b982020d524dbc3c3074126d60b18273043926ce0c9800d033126c60a6819a935f017c10f49ad923e0d0a2b5c5590ad51bbe0f086ee935700940a9819a88130ebc20445498aa6209222fc4d90a92117a2ddc5bb0b9526a625b889a917b12dc45e49a79086269c024445f884e117c22349a78136087a4d2c02d0335268e015819a9343137422d48a18aa60ecc450499f82d608824cec0330195266e063800b019526661db82448f1f11ec3c74997800200140ad40538326014c0cb499580de01a4304499384ba095c34049918aa6204a4c7c153028a001a4c6c1cd0505262e2a483e3088a148c2bb49898382071409d471f870e1c7a4c3c4c1118126163fb85649307155425a856693030cdc294843692ff059c110497d812608824bdc23912f307ac0ec88430092088e04a822292ef024c393497581320dfc1a84973896e15b2414c3b304ba01a4414493f875624fa4b8c4af12df0e8c2b9496d89da09bc2c3481984ae0db41d788188e9308c43a4496b85760d024b4c231012a032a4b3c2310da515fe15183710afd25960b3896384621e7a3a3c58f0e8d258629586f692bf07f4295843a92bb06dc0d684c1034d252e092894a8ff313743fc495983da08cc0c9495789ba11524a5c115009124be1368299052e24bc0de4949890a207249ac9350acd251e1f685950b09251627185850202161a3a5c0950e951dee03582448ba30a8c3bd452d83c614421f3c5d107cd0d9e2a78367042614b41a1494384ca152c3744941874e24fe2ab8568927715a42b382f1074e171249bc105018524d62918436926301a4102492f81e6087a47dc84311f51e3e151878e925704fc21e44b3896615542b34929829a00f4490c1b7035a12a40d34915839209e2488c34f0442071408082789133117c2a3889892170e8c2b449038a46159247fc16b044923ee3f6829691b32094455c5230889023e29484448117022c000808e90e304943ecc1eb053d1e3e036878e83b707bc0ed478f827e22ac09f843a8f0f0c54170472f87920c442124671845e210c10e821f02da1e1a329c22b04411426182851286bf07a4189887086830fb41a542ef83ce0a7a161c4370a520cca13fc3a90ad109161af87d8847f0c942a483e3068104461b787fa81f3044438e80f90bda177c23f827f0ab211fc236848308f21174122879105de1cbc11f88a50ace193432b8653095e0c542d0850f08421e3c26b83df0aee197211fc45d0a7e150c161823f08ba19c413685970a111cbe129864d0e5e194a177c65504a60bba3c8c5590edf24d4458423f847e1ada177c8a50ca909fe44b8658847f14fc2a186c50d261ab418a83810576114c3c482d909ba0a9c17540f9822211e4490871d022211e413f89470ab211fc236848308f224dc11f845d03ce0a6c14f825f044e14e434586b90cd20bbc2a280f9062a23fc3c7851707be1dbc35f42ef8d7219a42a288bd095e144426b84e30af21afa11fc47908fe24dc2d0823f0a7203e211fc539075a165c1ba86bf0a7e20cc44d82550c4e08fc3c8849f097a0bbc19c80670eea24a44a047918ab2251213fc11108f209fc4a3476f89ae15da13fc71d04fe0442338c6a30d121ac415d881c84ff11e4241846d08fe19c42ac85690ace0eb41d483b5095e24dc498876f0a721e4425e827f0d7d1e4622e868b0d7203e418a84e30a1d1dbe49789308ce3093c498428d89c21452088c5df0bda044449d871d022224d2122c5b11275044608885de847b0ecc31041118bda) (q (ReplayFast.packedGroup 6 0x150c12586768f67092c33a4215949203e428d82150f6615042a2866b04da08b429b86b910b61b0c12987990d82165c0f6829690b703e42a285410cd608b4136859310351f962a085430d4d1ece2a282151492179c2ee80f88f6321cc2eec1670b8309b451242158bd215042fa85450bce292410a84e301f212342e04215842a09642a2851b0bba19b43cc85370cd1177610a87b104b203e4052851b1386177429b8a4d0d661e6435747b1842a09642a18a4901f2146c43981670a6e19063528799061a1aa210ac215090f14cc340430d891a1eca10aca4f0a661ad2088c1110d7611dc347411188fa11c434540f98a7e0c3407c86470a86151431d863304da04442cc876a822314fc07c8647061a151431985410c82085408886390a6e18fc23f87470c8511fe28d8a2e822303e431e8111042b03e431e83790a7e191c18685450c6609b42a1863b0a82190428f86450b2614242c483f305d614cc31c886109a625ba07cc47f10aa0c3410a84870b3203e43d8826d04de151443983ed0df6107c1be8a368f630c3410a84870b321dac39ec5430bdd121e07c82150a7e148435f813f0e7a121c1e687e50c5d1cf629f80f90d7e28b435044878a7e150c356837d08f204fc29082010a3a019c466833a81f311fc42a830d042a121c05287b106561cf413786fb01f11cf623f830d042a121c3d8806d0e7a0cac2a18599014a1dac4f686228f6315143d8826d0a6e198a3d8c5430b321dac52d478f807203c239ec52110b5121e23f853f0a4214dc44586a088ff0854186847f0e7a16642a18545090e15142cc87b107da14cc3b5826d04e209bc33486630f1e1bec0248661062e21ae1c084228f63150c29086a5027e14cc3d886948e7b0c3410a847f0a7e148436586bf027e14cc3d886a088ff1cf423f478984a218b239ec5990a8a150c29884878cde2474355447f8a7e14c43654215842a11fc0368788822301b428f811088ff08541e5c32b014a1c721a1c48308f21a2a10ac3cb042a1a5c1a18621105201a434f885912110d0e18685410d36151433187470d3a11fc28e84870d3204fc1a184390d3e12bc2c98573138a1cf41e384e905d5121e18685410d36151433187470d3a0de42a18695014a14c434f848709021a12243c48702da252c42a80f8842b14dc3d1854103f21484435821514a521ae3d185370796151443585e7061a07e42908747111e294a444c54310e61d1c354486b8f4614dc23f83430be52176274845a8f4714cc2fc47478b2e138c39e450989d21cf21e5c53f0d4214fc29085330d9614dc52a86be8687147451c430d861a0d0c31c806d0a1218d21a1c3431492150c186863b0a8219041e587970c850f2e18686350a66191412c851b0f3214dc31f430d8a8615041a18a49061a0d5c1bd83cb0cfa19dc4b58672861b0d0c52483cb0e8e19d4036830d0d021e262908888861b1d1c33a85430cee0fb42a0867d0b221614274830d0ce61e3c476430d85760e043c482eb079e0c3420d47478a8619dc1f685410cfa0df41a582bb0ce6120c3d1806700d218741e68a33058d1c7e1c0885c8a13092c41a43cb8a120d0c524852114160f2c12c871f10d61d1c4a48a2b0dee1a62515c3ed06fa0d2c3cb82be9293150429b87970d351d1e2a185410a4225243a3486b83f2148434e81fd0a6e223a38fc2590a86150428d871f0b2a0c5443583ed0702242c20d486b8a86148452d87478dee1a9238fc6a90d3a1d1c36043cb941615142a18541068629245288a5707961c7c36186ab0d8e1e5e27189468e3f150438f85430a6628aa1e5ca510a8615041e5869f0d861aac3a3c38712d50f2e2a083cb0e3f0fb42c2853314b90f2e2a185410d2a21cc35386a9070e0f2c3a383150e3e09cc43587970835295e5288a5712920fb4298869f0cde1b0c363837d090a138c1a7858b0432115252ec69b09c61a724a4c2bd0d4e25243544a578a6e295c34d4a5b8a6e1a52528c5910b2a1b1a505c1cd08fe05ea1a1ca510686282c33c4a5984b207fa505c6970a13148412588948687294428f83430cea18d4036850911f30444340450980da14c442c867a868729441a188e10c710d0e5288a590a120d0c35e8a2d0d3d142652c810d06f2150c2a08a511492148412588f91416225434d84e3090a295c34284830512072c26485090591296652885210a62092c44a87e30d31295e34a869d05762522528c5e30a66148429b8a510d0219ec52ac13f14a7094c0fe4a518a6e14cc2908a4f0d6a1abc12c86f6949f0de4526c10d01552076245881c9497132c187850e8aa314dc2a84a498a7e17ea523c8410b12161c1fc84e700910d0e1a185ec948b148451e492f925e1cf2521c69707a61882520c8bb0d0928fe28d87988f67138c22a437386e61eca505c4f1080223e647c8645068618e247cc0a503f2148451e88f9141528f644a869e9027146c40946d18a3e0eb43684a01940219ba51dc10101fe0d3a1cec0eb01e20e7406d4a39827e12dc21c4a378c6619a45168662946b0ff41a74993932618b412c861c94670a8419d479d931e1e723e2c06d0f89003e0a68195001e002c19d4a318e660a3c04f821a945f094c3cc48598a422162516c13f0a421ec2515c6870d2a1e3c3524a2984c628a23d9c2a30f6528a61258284944f01bc4054a25845a0872511c1df01a5) (ReplayFast.packedGroup 6 0xfe604c89d483f71fec35e40f9801e29240be85450c06014c30982530c1a146c3a386110f32183c29b88b10c11014e0fd8a4902fa164c4b681750a8a147402983f90a6219a423c813f0a66198c42c806f0c3603e421c8661095e0aec2b98a11116e287442e43f9845e23e2029c1fb149205f42c9896d0a8a003c301826d0a12162402983f905d614cc298860f0092216403389950bfa252c1eb878e83f729240be85930a86003c439860b045e24ba0bec00f02fa1cf40fd83830bbd07ee39e817d001e07ec302867906fe19d4240872b0d0112060fd873d02fa003c30283850ce60dfc33a85310d8a19ea1a9c6b90cc507ee2f8817d049607ec39a873d06fe1d542f641fb8a621da20bec5450e6a05f42f38a490e7a0fb4428417d8a4212043c0867b027e05f42c681fc82fb12043c0867b027e14840fe84810f0219ec09f85330cea05f407c867282fb1e0433c836d090219ec09f84790e6a150c33b85450cbe0264524851d05760d4c1ef881d0cfe21640fd84390662101c27a817c8f0312043b4c24b0a421d6e0fe813f0be51cde37b86688903120439b85f10a621d5635c85f88e6f14c42c64481890214dc33a44818e6a29242a2851b0a421cdc29b86630d2e026412585310d3e1d141a7868507f2120c1bb84810d3a138c24281fd0ace04f4257888d0bae0a842898751860a0b12240c37709011cde2a18a5a8e6b003c2ef472f845e1b440b687368e57146c37dc25311611bbe118816704351b4e0b3897a83e307c428c46d18256046402446c5827e03e2296c48d0a59147e1f98584866f01fc377831f07aa27aa0fdc51f0a3a0cdc0fd843a8d73146c458466b8092210445346419082213a30ac15f0ea104ce02281328b4f0dac368436186c20d641b5868686c31a541b086848b4300a4024447b8cd228043378a3f0cd90dce118897e842b00844cd80c90376005c0c84127893e136a07cc51d054611ec21d405b8eaa1812029c3f30b11003e10a800f0a821514029859900b61f9448e866a80b7003c10a80530b32151407c80a50a421ec41f6812700b618542a280f9001e014c10a8599014a1ec41f6812700b614841b9880d0c35016e2cc83ed024e016c129866e80b716641f681270b4207e43b5896d0eb6016c128861a8b4314cc1b9866f04ba186a029c543001e085407c853f014a146c3e886c50d5a059c4e185a100a61afc2d386410d420df435c86cb0f321b2424689570e6a1bec369872f07d20baa369c9c3091a1cd437d822d02ce0d3c04f87330da626cc018805508451ae629f88050c8314fc07c800f0fa208542d088bb0b4f0944438862e80a708b40b387d3138612244c7873500a6271a2d0c7d1045a1b140b385430d5a1f4c13e84010a3616842d38a310d921b2c3ce82530f321afa1b9c37d02520f34404412784da1622007c52106e6003c2a08127001e15042a2866b042a1b143f283ed01f20df41a5834f057e027c3208595092e0c540ed841b077e212a320c00f0a8214cc36186410d720dcc51f86c08c83003c2a083730a4214dc093c8950d35003e1b98521001e049c2a28615912a198a226c5910b09049e00787d106e6085428d854510e614cc33785370cd21e643cb866c801f0dcc0938615001e03e40b38521089a1cac3b484e3147a19042908781112a1a723c0c0f90912171c2908a4108fa07f44fb813d095e110415082c68ed303e410a844d0a421c344a38a450c831da432045c786ea171a3b4c51b0a4207fc3cc806d0d3919060528a0d03fd11362a18834801f14dc30a812701f2059c1b982150a4219041f6837d069e0d2c04e809f0ed2138c3c0800f147e1132007c21501f214840ff8069001e189a3c0c21501f214840ff8069001e18b23b4c0f90c2a0dcc0b381270a6e190410a8521128e1da4226c1ff00d21134315476986e6049c30a80f902ce14dc32087690a361e6410a861506e603e40b381270a6e190429081ff00d21134313476981f2085429081ff00d2113431646418a8603e428d86410d55115622d878108a9115e3cc86a9091a138c22b4615824e0dcc29f85210d961da429f85430d5a03e40b380a50e561a4c30a85370a421afc23b81fd13ee1ece21a82c6824f0dcc29087b310b6097c13a82730a6622541b982150802146c290804903fe019c0348a430c42090c093894e906b148441a485b8a8608542c883730a421dac2998835912a1a523d9c53f06e614842998769912a1a821b9c3730a8a1eca1b9c3730b1b07e4445444d87da0df41a58167069e027404f800f0b1a09cc42082170dae07843e489fd000e01543b4400f879a13b422680490dae07844fe800f00aa001c0a0819486e7085407c853f014a07e41b9859110b60fb4299876b0bba09cc2c8805b10811776125886080b70f4c36b842100b6013c07880ef118202321b9c24b0d05085607c8a49042a15042a283730bba1a6c335806d106a08b447c82530d8523e62c9892e8bbb151407c8a4906e617742f348cd84a61aaa447c2530d3d0dce10a852106e61a5c03681ff049619e21b9c3730a42225410a85ec86e715041b9824b0cf9222e125888e86e70dcc445488f8b621a02445c215111601b428f824b11f1222e33a82590d3d0dce2a283730f67092c32f437381f2216c10a81670f661cac1b9486184a218721b9c51f049619cc1b988ec90b7)))) (q (q (ReplayFast.packedGroup 6 0xfe629d8674817f17a42f888d3001a0fe405f853b0d2902fe0068009017d0fe61fc835701c10fe61fc800d00120ff44a880bf0d550ff60068009017e093c35540bf845602641c28653043e0afc0e280be87f314d4006439d8992175c0db40c1837e232a006c5e90be217942fd80c106fe17b42fd800d140e17e21a9c3af10d1003600685e8850314cc33a400d8be200342fd41a182d2068409d400d801a02642a8400d8be200342fd40c186ae17bc1f18344801b154400682210012087c0e28385057e02fe4dc8278801b0dfc05c800d017e02f40048385057e0d541ef83fd01da0d4c2b881a5095a135c131857c801b0dfc00680b987f218641408620801b02f40048385057e027405f80bd001a00f4003400d801a0e74112804702e100361ce80fb01d50026060800902ce194c04986d502ce194c05c809908f5002600686790012187431288150d01189629a80c0801b002400686250d6e030429a86b50aa6096c2b483b70a761a5a006c5fb001a0024060853506ae14ec11ec63d047a096c310823f0c4508f631e883312a208f231ec6ab01c21a7a006c0c10132194c0b6822b133e0e14006461b84b61ea2006c22b0132087c13c856f001a0822227c2850216113c310456f80ea020400340098bd217c4060853500121b2c2b7845707162004350456f8a6a1b2c1ab837f070a1a8434985390d7e093c50b4009818200242b7838b0a6a17f61f085c184c6154c3cd8695049e22c22b7c00908ae0302004c0c104560c3403e8099070a0022060c0c1046215bc341867912ca169e33b855f0a4115be2f880c10bf625942a8c8d30bdd14860b387b90ec5030606085e88a3f04fc29b867a818317c4060838b0bda0d5c252c385073320e42f740c181820e64252865d0cb618641d9850984b620ca252c5fb0bc211fe45085f8889f2544316439981820e6432e83f90c310e66121828190321782060c0c10502120422783990cb9113e22786470d4215443c1444f8bda0dfc202c3e1080720cc1318a290806209a1f0c8d30d550e66327837f060f234c32842818182090e29985ec818317ec060848112a217e2060c32b071e026428f853106560e3c04c833708860d5c00480c111fe097c121864d141e19542af82a30af615e41f084d7094a253424e82c509e20c1a121c24b0a12178a060c53106560e3c04c833708860d5c060828100ca033c1cc82430c9a283c32a855f04c60a8c2bc82c5094a0c24183c30709b50a06003853106560a0420285e2850314c423f8343007a03c41ce80eb07ae15c42b7804307fa03ec159831f06aa089400e8451089e04f42878177050228a44fd451f817a01cc03d851d933e001a28dc63104b21912202c3430a12195432682a30abe098c2bd8285080a0b12284c1f50eb513d6151887d0f791206127858d0cb511fe12586308013088410f80c302da09e402180fb001111ee3a4848f08af14ec1c7400d808603d4061800d00650c3605b830c889b01cc03d800687f3098c37342438abe07d4125826304850d4e50880ec866f02fc186c11f0e71027604e806507fa2702179c09d146a0192007c541001e17d20bec2bf0f8d016e033880a80a71cfc003400f8a8a003c524805300b60fe443986030c660fb41c182f30f2e19b40be82390b3204bc404842305ea1f64190417d8a8a0fe432f8a4910e6003c301805b07da1484278817d061a198c23d8591089a092c0ff84ed00de1c1430d83d313a50c361fc854502fa19a4299866f140228fa0bec54507f2197c5248873001e180c029863305e6198423e805b07060fb428d85210912092c41b87050a6219bc29b866306e207fc2b483a306621d4420e405b80a629242a2805b10e618cc186817d0cda165c27181ed091a21ec4f3851f0b7905f62a2805b02fa19a4240847f0cdd05f62a2805b090219bc129817d0ccd0c362a2805b066e0c3433443378a8a016c2408a010cce2924439800f0c06014c31982f30cc219bc28d85210b4e1e64331866d06fe138c24681e303fa204c2b3813d0c3612bc19b8512861b151402d84811402199c337854502fb14dc1a9405b9492115c0b385c108ae059c0be896308ae059c2408a49001e146c309805b09ea183c3cc830d0c2113d6240800f0c26183429b86b90c11115e0be848100a6292400785ff0c8a18f404c84570c6a09b44ea445784b2014c00785ff0a3614843a2863706ee115c31f847703fa1ecc2b3445780a6096429b86b90c7105f60298a490a86003c305863b0462059c486854300a618ec0b384810d56003c3058a490a3619dc12c817d057a272c22b86a489030fe42a28a4910e6014c31984f50cda003c30182f30cc2199c24085310cd113d6271848d0b1e25140ed89e70a3e2774288448188ee0ddc2a283090a66198c1f9c2a305890bce1c282bb005a123c3c988bf05be0bcc17583f306950fe639a873d01320dcc02985e282fb00b4247874901f304f43c1405387f2014c0be8a4901f2151400788730c0619bc1c1812f10aa20221fcc17d149209b4007854301f216641fc822f14410fe62cc826d0ed6182a07cc0530a8a148407c86670cde094c35c86630a6e1cda07cc0f902fa292413683f90a86014c35586a30902146c27a88b10d2913d62a180530d56146c240817d149222243cc85370d491206524817d04da03e40298543119a) (ReplayFast.packedGroup 6 0x8c4003873f015e0d1205cc023001a08c4004811f0a7602e4099848f0daa1d22099c23102ce087408f8337010a14ec09986970d121a8c36a86af0bb206440dd80cd00ce1cc2099c23102ce021410e811f066e14ec1b083070d2a1a1c36a86a5032206ec066806700fa1f0431141138462047c16e82b9046218541578006817302e4004800d0462008c08f8053058202fc2a886b311ba1ac207cc6bb0d9a1364223852311ad02fe1668231092e044c15c81510335014e118809900a6014205cc2bf00121f1c05c86970d46176441c40b98012003415f87c700460d8407c8539017e02e41f182df0d361a343608309080e0eb429a86c281f308c408f80f902261b540cd411f80ea024c06441138462076c0f780950e7225a207cc0f90d4e08fc34d40f9892603e405c83e3022626fc30f81690d0902e608986230a6a02e2089c23100fa07ec1a240f986c21a94169868a8163057c0f040238be200341188009023e03e409986810c9602c4011861c816319f42a9800d0462002411e82c10cee0f8c1b18113038a024c04a8673016219d415683e082fb0534003411f801a08c4004817d023e04ce17985a6823f0034099811f0ced0f8646b867e86b31c9c140c083000d047e1f18280822708c41f18363038a19cc01680cb023e044c4e4847a85031fe4140413380121f1c11e82bf001204ca1a8c2250cf50c1e1f18306866f12244c78748860f26f4290417d801200340be823105e6059c22a89bb122a0872179c167046202643e986ef0e7e0854003417d8a6214cc1798307044a05f2183c6990caa206431342f3801a00242a8823d84620144039823c855b00b424b81db055a0bca155c02d0556125416e42d388d60b4a179c759000d0b7e23082d387c61b12166c02d0462125430a82df05ba0abc00380930196016439c4133846200b404c80cb02661ed211ec2310132189402841fb812601cc06441c588d61b120b4c3590e25003600685f0810b08ac04c8051133e15ba006c5e902d2003407c822b00ea01f404080850a6a07ec0e285d9047907ee314869b094a1b0a0e2c0990a3905f631e869a82d3002407c822b00a214d41f0853b0b8103e607c830702d21204202416981f214cc2ec83990bd903e604c80090abe098c07c40b981ba1aac12d80b881c3258421d400d8be200342f440b186da0382006c0b1001a00240b48067010a05f4469880b0ca105f604c8911043d05a6058800d001205a4028853b090210142f241698a6602c205cc6ab1322188a058c00d016205a42fe80b90d3e0714131824f00fa113a05cc00901320d4403380b900fa05f20b4c0b1001a05a42a841c580b6193a0b4c00901320d4429a80b988860afc04c80b900f601cc003805b043e088431881c5026a237423682790892044c21380cb0e361954166816882fb05f432284a50c2d05f61b6846d0a721124294842703f502c600685ed00120db402880e10bdd014604c80c9018e014439c402393262642006c0230c6a08ac325800d0cea07d4299858d0a3e07f2011c00d04560024011864f04c6234c3288099069e14cc1ef88270cb5008e00680230bc616342f6853708061f8c35e402384860036115800d00ce02c43258635004607d4100813f11d902c600680b10456002402d855f04c6234c2bd88310ca103e6418857a801b00342f440238d0216344a8400d91a617bc006822b0bc90036169800d004603e42218099001205f43e382cd02d217cc112c42708c211220b4c44109860fd416840238012110c0be800d004603e417980990b42001c0b4898904490b4e004844302fa003416987c6801b002404c800d0189002600485fa83c305040c881d383a60784024413381ea04cc13c430d849a092c30c40bf88d21aea059c00700421ae40e9814d02c6064204ec07500a702040294009801217c2006c1051451002604e80b30012026433b83e30dce0fe2004c0b3013a00341ab80090cee115c1c58675064a02fc033807d0fb6187205fc38b0cea00b41f1823106ae030c08280bf0812187205fc231005a0cda004c009001a08c41ab837f070a087c33a82bf0ce6097c05f861d075e16e44aa833281670274006830d012602cc11883458daa0822186c09d068a003418686bf07c60e2c34a802d04620cdc31183af0a6a142435546bf805a0e2c1188357066e234c34a87130c450cde03e8336868b027422b830d801a08c40048385043e0afc3f7825f061902fe03e80be813b002404e834507be0f8c33b8099070a0afc1aa4345813a0d5c35f8099068a19da373c7f90ced1b1648f833e8d7f003411887d706191ae6010807b0d6e030c0898048861b157c2bd409d813a026418683e30bdd027604e86b9070a0e2c46986948d730c341f183df00120afc1aa85ee8d6f009c08f80c2866f0cdc06144a584b60ebc419409d86ae129404e447b8eae086a04ec32b071e0264004800d06ae11ec04e806704c60afc2dc8335075e202c30c45b98a4a16e41aa4667926e0a1204ec00d04620cac1c78099043e08840e2815f00120afc04e80070042030c07a82788c7b195c40c862888f70cac1c78099046211ec039862580f6014a23dc32b071e0afc05f430d8abe237a05fc0990462087c110830d038a030c01389b90091003605f800d101e02fc34186b7001a0ff629a86cb075a1b2c3a1824f0d95)) (q (ReplayFast.packedGroup 6 0x1c7c08882c50f3212dc2918437054617aa162c375058a1a3a185c5410449027e04f8362858b1424151847704fe20ec1da89830b4a173418582c4813f0d041f68797094a16544a384e707da027c28d81050de20e8c3a143418a6a17e41a085390bee17cc3cc8a3f0a4e24921a0c36304b214d429c87970a8e0d021b1c5090be10d0613e8595128e1dac1a084550c590d0629082bf06c60d5c1a045218f0a14821b1c4e707da165415f835501fe01241b1831b0c4e187c1518285143220ea2a7c06b1331118e2318690894b12941aa42cf86aa0b3c15f4547820e146a252c4a5069d149607a82768a43165418a83ed10d5147e1ef835882db09fc2918427085615a40b6856680730b9401c451d9216287a01cc3d10072230a22ac76b07da16140e484df04ee1b5c07d8455136e0baa28dc2590509142612c86f288ab0f4448343638dae1bc41e1836309be0baa1fac58f11890f861ef87f88797098433743078c5a0f4435a425987960c1c12c88a4860f0c1c2f243638dae0f443784307860e02ac2fd430784be0c1c127855906c6256c2b443638ab2093c1b18923020e24b408280a5065618ac2b483a3143e190c11487ab0296249c104436386ea16543b5858709c61f941cc436190e60e62183c2610bcd073e0ed83608157073c05585f8839f0c1c29f8263050a04141418455065602942a988330efe15e41d183a9076a127c50f81138b76073a055c53f0156115429a87cf11c2044a183c3070a6a093c2fc4361805601721adc22907c10c1e126853f01561154202824b0227044c32c410f84b6043a17fc51b092613240a781e3036e2234179c2ff05e50b0615d85f904c620cc1da83a90aa614fc22a8023085a15e40f0877e857714c40114257846e125c1604023804617b2089c59b060d014e32b82bb0ca1008e0118052821f095c32d405380a6179a05fc5350cb102761d4893280a717cc2ef805304c6027408788fd017e166c08985e0817f01bc12b857f017e17aa194c06f0e9d0c1e0898618817f0c541c6859b05060a140e581050eba108c1e083df0afa135c05f8514821f11542fb40538be60c1c2ef8263013a100402987e3021e17e2029c0530bc9043e22a825905060a140e785af021d0c1e2ef8a2700a6186c32d409d8a7e15d413e800901561822029c22b00a60272160c02d0e99038609f80e083c3127c25e416d876a12f20b5c1f70421049e3bf883305e20e540934155893e10ac2224147872a0ca419f401b8036001a089c4cd143502762fc85df0c3615d413e85f5013a1784504814702aa001c1838093013605b4329409d80ea0204003816b028e275a029c5df0a1214fc05583f50abe014c22185e3013a0b0408981e0868b11ac230868a83c3178c29f81e106e20e62089c361071a125c1a2811280a70d6c32282630a7e02ac04e805306c5142629c853f08da231c2f944898d560264309445588aa122403685088913179429a84888a1323a422a44f5845225fa252c381057d1226278853f07e9115629f8263041a11542f344818dc6179a22ac455049613c413180ab09021154142810507ea17841e9855f03ea1c3c40544558bbe100c278826307ea14d42af823109e215e44fc84d702ce1e7c22a4481944e13c447e83f48173153c05c4113805a044a1b5c36b09e911a623b88b888af153c22b444f891e113a15cc5530571044e29d8112813b08ac04e44658a8e08f222fc36b142d023e2a6808e88af11943f4444f870a1e4a183c22b060d0d662a68358889715344df4447825624a2204c00f0dd109962008264880b09f4240408585fe02120dfc1bf1439100e50585e2813f027c02440a780d6029a1fac5f90bee098c12785530af20fd42b342b98ab6157429282b887f301b44744281876a0a02043c62d00f2021a1fac4f305050f8624b81db073a058c0c9409b81360344032439d892e076c4d1804886df057c0c94361871a00b41b080c901320b0213cc5530af105b60b68278813b0e0c04c809d00a10d8e055853508860b04348838d005a0d8441286c680a70dc441c805283c3078430f4361892e1c821adc25b0e0d0d66192835b067d0d360a58192868b002c00c8786860f024c10f40ab815617c2043c0870c590c0e33782290c890bce00a82b4815715d413e832b01550b7e0ac839c85bb132428c42d3896a1592140c4bb0ac902ae004828105a6043405542d39002184a166c8a30606224c0e18136857323c43fb42818a6a0a02055c36f01550a0614085e4856f132c2b9420183ea0802140c2810bd10ab62df82a485030024140860d11c21a5a140c0090bda1f142ef426586f221dc3044009801217ea11ec4d911b107ee033820883c301f44f041c588c21fa20b4c36d08ee13d20a8c5350ca104ce03b8280823f0abc22040f9812e0d3205fc4bf120902e6236844a815f14d43254085802a0ada004c009015e197c1338084815f098c042c009041a179a029c5350d55008e132820c801b08c404c80510e7e0d62004c5fb004614ec0578679001a08c4011800900a602142d34053815e19e433a836d001a002433e8053005a19cc15f82d30f8e19da029c009001a08c4011811f015e19f433c867506da014c160867707c6071433980bf059a03e422f867e815f003405c8027004608c400480af00ea024c39c80c6815f003405c80230042) (q (ReplayFast.packedGroup 6 0x24c03986b70136012219bc37301260cda3aac46b08891b8e1f586e28e9f125c0f6884a8e230f7c1f683770e211d3642181310afd08a60a5822902ce12340f18192838303d40e0474983aa0a5a3a3c2e505d213523a2c2550efd1d0e2eb85148e7b047409880488e6f0c6c211456b84aa15aa267c4cf05d507060e080488e1b125c386469583b6145a0f0c2f103c10da61b486948e6b0f041e782ea8bb7003c2a185db0cba1ab4096822b01321ce2141c0430505176e00785430cba1ab41c185da8e0f0264117812f019600a442187ba8bb71f44115879f013201444cd80750bb516fe49e8131023a1c1a152c2a50b7e1712398c1a5098a06ba397c3c90e570efc1754727826a05c2351c1670d451c8609888428d87167c2b9411982321b0a06fc35d064a037a38fc0390bbd1c6e1b683ad10d91c5e1c1889e8e270c5c09884228e1f107c02c841a8e1b0c5428c470b8a7e15da15dc32b00720aea383c04903ba139428b4705871a04bc21242ad896e0ab2381c27d12a51ba613e8a228d831564517461584721ba208cc22f02310cfe2a6833e839f010c0e745af82561b022a5c54b0b5d17c611786148aff08b42bf45a38926214a004c59d0011100620085a2871f10041c7439188020e421edc40107b50f6620083d8863f100418f432388020c8a18ec40106390fee20083fa8847108c2f8441d883a17c2210c4210be1107e20f85f08837106c2f84425884a17c2096c12d0be104c609885f0822f045c2f8411b823617c208ec11d0be10fa61f485f087870f0c2f843c1878217c21dfc3bf0be104be09785f086fb0df42f84383870617c21c0c3810be10e361c685f0882f105c2f84419883217c2209c4130be10c6e18d85f0882310442f84317862e17c218ac3150be1103e20785f0881b10342f843ef87de17c21f8c3f10be10fae1f585f087db0fb42f84311862217c21e4c3c90be10f461e885f0879f0f3c2f845958b2a17c21e6c3cd0be1048e09185f087a70f4c2f84415882a17c21c4c3890be1166e2cd85f08b2316442f845998b3217c2094c1290be1167e2cf85f0870f0e1c2f8458f89ba1e32004c58f0b36002227dc1cd09f50b26241837b05911bf635e87e30c89002600780090bbe17c41bc8a4d0bd11bce09f89308de30f7c08146ef84aa15a2374c6d102c61eb439d41fb83f621b2373c49713491b963d381b087770eec3c145d3828605842468958855b11c42b38523086e15b425c85d3076e0ab2169c1f705a5018e03180c68d8b08ac2238843043d0a1e0b3822d105a210c3594283812a148208cc6c50232077206fc28701be0a0a371c4e30b091b5e26e84ac8dab12342ce81ed097e137428846d38da2032a006c00d057e25d2367c1f504a207f2366c96f0fe51b16361829704d21b42361c22f11b513ce11c828f04461cca10ec4d9001e13ca0cbc23102ce065a0dcc847043903ce14c81b901e61e52360c1eb10791afe0dc816e8caf0ecc2b645f589b2023a297c48d0cad110e29785f4832f065c2fa42cf88860b3a35dc9670be91ad63c585f489eb13d42fa46b38fbe17d2358c9cf0be90cde19b85f48d5f267c2fa46a78da617d2351c70d0be914b629685f48d371cbc2fa444f889e17d21b9c3730be9030622180c08d2f270c2fa468d8e8a17d2344c9a10be9173e2e785f48cfb255c2fa46718ce217d233cc6fd0be919ae22187028caf1c2c2fa416582ca17d2228c4510be905860b085f489cb13942fa44ed89da17d2274c4e90be9137626e85f482cf059c2fa448d891a17d2247c48f0be9126e221849a8917122c2fa464388861b3a0b8c44302e105ce221817288b7116c2fa445988b217d2229c4530be918f622186cc89c7138c2fa44ef888613ba24cc44309310afe22182be890b12142fa462985360a640ef823a8c4f094443242f985f20c82160c0390581189612e88628c47018407e461f84aa1b7230dc1df053d185e23c87f312e222b230ac02d0132170439d86d08c1b08bc14a85fd839605ea2ecc13f0dc902de36880b70e750aae1c582aa8b9b00b411c819a8b830e1441f416b82be05aa2ddc1f5048d16e62ab83a70ac916be2af87168b4f0e8c257889a8b4b0edc4d4457f853e0a6413587328afb0edc417455d8a76008a2adc0690aa30974371454783ea294a297c48b09ba1442196c32d0a5d065e016848f032d0eee0fa8253112a15640fa800f0ffe260c1cbc56705e20eec21883970a5d0036016837f0019047e24a811e81fb0e7c07e45219336267228dc51b04a61e2228dc65b04aa1862284c00f0a861942279c55f1271131e2c384a5838212b2169c5590a5d098e2aa82d2824f098c12785530a7e209c2bc82830efe13cc09344558a7618020aac5670ad20bc40aa84bc887311c421e4363875a1d7a1a0c9db0acd0b7624982dc8607150c2358448850b089c10e4259898e14620b5c1450325041e11489e0807300e4083824b0bc904360b58650820f14d42fc824f007102ae4818438807302ac2fd81070a860dd401c8398820f00e42f7409f860a13da01cc8e504b214d429c83410416027c1b186c7131a191418189b50cd6010c1428283020a041c08681cb0c5a1ad401b814b035a06dc254803909a90d8e29a809f0a721af41b185090d690d8e3cb89470d86135c162c5410389027e1b1809f0a720fb42f9830b0bea) (ReplayFast.packedGroup 6 0x7620286dc80330bb447385c907cd005e1b285f4802314cc32d400d846217bc00c8385001a0afc0b3879e801b17bc00c837f002e004411887d302c6026c03a806701320d541ef825f001a021c00e803b02be1de40ff403b8c9e0b0432e401d802e17bc00882310fa6058c04d807502d600641bf800d0aea057c2f6803b0c31005e2f7809904621cfc00385ef0132005c00680870462008402686b9003a041408580c300ce020437a8618809b17bc11881630f3d007600685ef003a004201dc5ef00320e142f58017075e00342f7808700320dfc160809906aa1c442fd4019802200642f78105001a0076043891a803300442f780990462032c01680270f3e058c0b380190091005e00885ef013208c41c1879f02c6059c00b87390092076400cc101057e227a00bc027025a032a008c7b50bdd00362f7823101320dcc3dd825f003e17bc00e823101321cfc01d800700f61874041867500320e0c1d780bb06ae005c339800d0c9600440108067001e0afc1aa83df0fee15ec2038683060a0c24420867f03de017200cc5ef0462026439f803b000e005c3da821502ce0afc3e34017803a006400b80210132007c11885c1070a013433d8901092a047c0dd805705c211ec28582f70646046a026c2310042170400e8019089e007c006864b002e003c21387bb004208c40dd819b08ba112201dc5ef003e0034325800f013208c43e988af02ce00ec01685c1070a1ce40dd805906a212540cd843f05c100ee00f85ef001a192c00e80770cea01cc30e82310fa6059c03380870ce60afc3e383830e361a043e188ec803b08c404c873f003a001c3e988af00a2058c0b38385057e026a00ec09904620084061801d008a1ce200ec01f0462026435c861d003e0264118802101920dfc33a800d0c9601bc1c283830186021c3cf87bb0e7206ec026803b02a600741508724807707d4101813d003a00ec159400d810e08c404c873f003e13d42b7800d00a219d41c183850ce614e429a867b08be1a0204dc2310132026c03289c101f60e7c06c40878462026439f817f010e007c325823101321cfc00f80b30bb9021e11880990e7e09341278087061a02ce0b580b2810f14d4043810680770b9c17e803b0dc905fe2b7810682fb14e42ae415f82be19042fd416b84621e7c0b1809a82bf009c02d80930462087c125825f0ccd04d611881e3016e001c0af8141032502de01089b0816b08c422e846708d61184347868b0ea6053c0138021016a001c32086930a72007c3398175016e04d429882fe816f024c03b80650312009c11880b701f61d5c0c9413585821a1205bc23103b6061c4dd40b58462057c0b589bb03b5007e0c8801f031608c40c080b50441007e118817f0f3e007c0c884650126143200fc17f046217c44be80b702fe08c41118733033204d4195817d0322001c1a98153003e0b5c1c7831b093105fe0c8823102c605fc368828f0305007e009801e8307058c368815f026a086c03381830afe081c226826d04be06440a781f902c61b440c8817f027a09f4069857d09e605f42a0859d0c7a08f430a42078322057c226820704da097c0be865d0abe209432c875d0b3a146c459865a8afb1d9431644f38eca18ba0c1c19102c61b443154135830604d42be84f3000e1adc049864f0436019c0398621032204f43b2462b82fe1e4a2bec135032205342be4135832208c409a89790eb1088e13582228afb15f40034615832204f432c87650c55119611884648be305040c8457d812601dc10d41838322060c118897d0a1b13cc0a0800689e705340c844658e761b4a10dc2310e761b440614181832208c40c080271086086a0ecc02d071a032a0c8c1910afe076430a444786ca11ac1c5c54113590a3e10c82948443009c1a94191851e06440b186d1046208840658027030e0d4e4218294844306440b186d10462025410c87330529064611884f30322009c4218220851f02dc1ab817d04620d4c1c18599127a0e341c4859f051e0a5412f8843004e06440cd815f0432117406180670d4e0e2c22684470d0a1a742fa86a0888f15f431784650c550e2e35488cf0d590d4e05b823106a60e2c39981eb09e602543ad815f030e030c099838e87170e2c0be8353016e08c414a884304da009c200819b0a6212621c5c0b7046207b43c0859d1086009c0c8819b02be0864249850d018620f400886cb0a7a1adc003435384620d4c0f686e686a70d4c147c1eb051e213a1a9c38b0be200b40be80b704fa08c414a85cd0322097c421826d043212540af8447080214d43ca88d111de1a8422683528f2b1aa43ca86ac86a70d4c317479591321a92365c077000d1a9e36386cb0d2217d435542218c2a0a520bec23102ce1a9c0be8191004e19c20bec14102ce08c4110809302f91e4e11882948f1f04b408d80488f1b04b418b8422870f0e1c3c5c31508491e2630082530c251e1e1c6889c8f0b0c542874781847207b414a41d983b21b423b5c7190c0a08cc2ff42ab8c9e1804318864d055619523b4c02d071603323b1c93d025e0a723afc22d0d651d36116859f0afe1d3408e8733052d1d7611681ed0eba24f414b475d927a1d323aac3110569128618a8123071a109224fc4a1093e1d523adc843109a271a177c93d05dd1b1624b831505c102ae4f780aa8d6f01d404986c48137))))) (q (q (q (ReplayFast.packedGroup 6 0x113e1c68706889b0e343c642dd83c60b72111c22f0445111625f86d6880f0dec2f54023804617b217cc04f05f10b0616085ec817f02bc05f43f5801a1ac419e82bc87d70fac2fd4385870a00e429b85ec870b00e42f685f30a660e142fc42bb8e3e17b2142c5910bf5021e1138087050909860f485e481e7179407981e9801e07d449240f3887a17b42f280390576177c007836d01e60fd40f440f38bca098421e85ed1032178401c82bb0bbe003c1b683a3080e0c1450880f303d311142fb40f38012219c07981e9148d10f621e85f884c3179421e826085770aec2fd426187be17b400781f504c224941b6800f0072177c222c445080509862f6824b058217ec2fb85f9103217840048260888b20e4006426187ea161426f8a1083a71924130814d879a1c0201ac04303a600d40a681b6887b20042f6441d8c8606c21ddc5950bf50e1652781f514b20e1406e83ba872f260c1cb856887db0fb42fd43e9847205da0adc15b124103c607885e081db03b42f0431987020fa42114083844e24f44898721010507c618c81f08833154c37d43c7878e178201fc03f0bc1060e0c185e0878b0f142f04413845a1d6a13dc53b04f50da629d85e486470bd434042d78a6a201c32442cf8cc619942a78602856f068c256422187d20882146c6551302193213dc37506d1085e03580690c9d02be2cd80af07822312057c5310a6a0a3425f859b042e02bc299857307a60c8c20e85fb0bda09ec01185dd0c950a362cd828c84f710742fd827b0bda008c32585d90c6902be2cd8217015e0a361758735056d02be20e85fb097e14cc13d85ed004619cc05783710546166c14685e100de1f542b9428d8b360f4c462427b8cf6008c34c4217887a11142f0859b097e14d4299841d0a6215cc1d182d7089a079c146829b0832085c16785df0232104c13d810102fa0af40df844f087e198a0dfc4bf0dae06fc344444f8172126c43c443f8c9221a4332441388260e3428a851909361372167c8070bda1dec328421783ce166c25f8573051a0a7c14d825f05ae0e8c22285e10a6a14cc20e85fb089e177c11d8843042e0c6c28a851909ae137416783df087e14fc03583750fee1602227c4bf0b3615cc146829b08321074227444d83ce12fc29982d70c72166c29a86310ae60e8c22285e1083a0a3414d841910d218ec22685df089f04641c18a3b04f51136403863085af166c22285e10a6614d40f6842b0bbe0b5c21fc8070c9d0b5e0f6859b097e15cc146829f0a6a10ac2ef86d5087e0afc1d184450bc201ac417844d0a2a1464255818f05ad113620684130696201c328441989c21292146c73d08320a32222c59b07a6278a21fc1ed0e1910f617583cf131510ae09786da884f0a8c4af441d883a166c26687350ae510762cd84df0b0a12fc26f859b07e21d0c1f884bf0b360c6c263804882bb0cac16085fb0b2a0ca42f0815d0df9060e06e818287fb192c42a868087cf074c0a681ac879b003c47a4089811217821e4c06700fa1f042f043a58dc617ea0aec3d30941048e09185e080ff01fc2f04145828a05721c7c3cd0bc10e1603485e081c311e40704129825217821bfc4b70db10dce09f86ce86ab09f411c87190c610d4e12f854886130f2421041858e6206142e142cb86120ddc165419b83be066a1a8c1e505290cd60338331041204f421e432588e211cc4f8898085270a4c290432383c61c320c5c93d03150c861cd82ea861b08bc46a86d104d21d22183c1c90f1d0c0e09f854685ff01a437a425986220962065c93b13b2032a17ec00d0cc90bd630980390d3d0666237844482e705cc0cc40f385d203ca176c5e70bd2007c2f141a5834a12b2170c65f0cc600e43014187830e1a6216bc50709fe06ba0c3c1870cf50ace15989f10ecd0ace1d6887d0ecd0a3e422845a85070dc450a423d8642108a110c383083d087e211841f05ea0c8210dc5ab00e1085632f800d0c69081e3b6864a840707dc44041ff8fda0a6a0f9c1f310de1be20f7c6ab0a621a920edc7e10c95073e18a84910a3106f6097823505dd06ee269859d03ce0b344c541b9862e0e4a02bc0570d65021e043821e82fb0c540be419b892a053c2e6419183ce14620c1c3c30305062e18a870483130e3420f41878072183a0b9c75902e5060e17583cf060d06062a088aa82ff1a8c0b381b882fb1e3c211417b807218020bbc59f0c3505c611688f90bf505ae1be834a82bf18ec2ff89750c71054e304837d0c1504b61d2833281e7137c07985b4823f0c543aa411d8f9a15ca08dc4d90171041e08e81bd052d03ee2788729092e144207ac4b708e224d2011c039004503ce2c3810107f5032e2aa85570b8903262418178817716842e04083927a0a640418296816701bc3f5409b935e0822043c0f3052d020e08e81dc80af059c2478056810324f43864077927a1cf414e40758632073a02bc22d04d6210c399882a80a3078c373404d86ba20e201dc1cd02ed0066052817d04561d2c407822b012a087c115874b07fa0254329822b0e9603d401d809500321abc003856f1006030a00cc5db020203d432380950086011c0b88003009a1a4c141803306e20e0c06186ad00ce0c0c192877d08560062026c38d069e031c356806706ba0c94236817b066a07341d186c9062a107201dc22b012a01d410f80fb00c9) (ReplayFast.packedGroup 6 0x71e1dd81c683231cf413781908107132418084af074602bc04182d903e21a2c34c837105c2129c02c82eb0caa1c541e142e183e2020c34c868b0776083c35282e106b20f7c0d242e187760c04161c3a50b7907c61dd82c3068a11dc1a1846503e218da161c5eb01060b0c1b885ec85870b0c15185ec858712bc1d182c30bd90b6634886bd0d3e11dc1b882a30585083e1f684a482d70fb40b54191927a103c0c8873c838f0c0426082eb073612920e2c541059e1fc410741878b8e0dc4303408389820c043954059894e1cbc253830105d617b41e180590106071411a822704fa135c25783a305b2061c3b580b90c05016604181c5046a08cc1138503094e140427f84d7060212bc057861305d60b6c1df83c308ca16fc2f6805900d60c6434889e509921af20e2c08309ae02bc0e2822b046e14ec0e3868105b611942648022838f129c18081c7038a1404041822b0a060c0425780af07ba0e6c12a877f08e61e3c17d842285b312bc1d18320830f01ac1ba8984821312bc1d1872c8107061c041853b021213240e280af094e140418084af0bda008c239846505b21af44d5839b02fa118a16cc3a30ada096c0e3c3c305d504262648187038a129c18084af074602bc34082eb0cf60e6c1df85ed0212226c232846113e5071605784a7060212bc1d182eb077e0f0c0e2856b0d01071639682f4830f132428284a709fe0c0425783a3015e0c3c189834d038e0b6417583bf0bda0b840c385450e3e135c340889b038a1192189c30f0992129c26b8301095e0e8c057831305b20bac1df85ed05c2061c18f86350d0202e4190c89b08c90c7e26b8039004617fc22b84648627135c05784e5062611ca187c50509fe135c25783a3015e0c3c0e384e508e60d34189c89b05b50c3e3c78503094e140418082fb0642108a17dc35707120e0c1b085ec85b7191405c866e85b31cf417742a982520a7a100c27104de01220f8c48d094a127c20681010d2906fe14685ec834b0eec252419188e61262084c35706ba214433b40dd84da128202cc5ed046a0e8c05780dd095e226c02c806b0c25037618083c30b79016644d882f0d55015629a859d005e119425280550736262a02ac59d005e119424f827103ba09bc024810905d602bc017859d08ca127c13884a507f609b40ee826f0092042429986d5097e278c0df851501ba0d1c1a4805500b20a7c11d80c502df01ec0398139834a001a084c4cb0626145206bc6610c92198c33485d10c05024617580d7012100be266802f0b3a14cc05782010a6a04e408c810882731dd433180b30c910426132831e805f0424245859d02720aa400081910d6a0bac18784cb149607c42b9850d09ca0bec16d802f023205bc22c41918212122c2ce819108a2292c17584bf03ce110a0c8c1090916167416c413982121674245819105b2122c09c8451088a292c17541918212122c22981090916167426e8190855314cc084859d0916001c20582a905b319f40c842a989161674154830f05d6137425f85ac8553122c057859d0b1e0bac26582a90a1a146428786bf08a204641c882d8881704242ce848b0b9e0646175830f0996064218fc5df02d3085c3db41098a6613342f581690a3e23f4172859d040216740f3810900de265431c82390cf21b4414f410983ce02bc1bb859d0a62042434c863f0a1a0c7c027850a8213262c1d181e7015e0ddc2ce87c10c721434182831f08160164084829f0472182228fc1690a6223f42ce84cd0a3e1fac100451f899a167428f898b06e60f1a1b5c96f06d5147e34c806f04030f1c2b941bb8472048414f41698bd616740dd84bf015e0b9c26e85350daa14c40b4864f0d3218e409f820100ce262c0f380dd0a2a0c7c02780590086146e07581b7132e036a0b4c5310be6167405781bb097e0b9c26e896f02d204f44c581e7036e037428a8037063d143624687ae837706ec175450b836e04f4366450787ae15ca27ac67f015e1a021a7c37d07da0d3a279c03701dd13be01b80f089db122c3c24085810a03c2275c35706ba107c1f6867689d301fc1c7833a886f0a9421b431789ae1262015c02b062e139e01b805c89c720e433b44e180f6137e0398006898f213c139804884eb09d42504117883e1c3c08b8048895b0fb428f867687b713043a140dd81ba0f6a020c0dd0081036606e80d88117037404540eb81d61782077c0ef0bc1045e08b85e087a70f4c2f043d187a217821e1c3c30bc1045608a85e0806f00dc2f040e781ce1782074c0e90bc100f601e85e080f701ec2f04125824a1782090c1210bc101ce03985e080f301e42f0407d80fa17821eac3d50bc10f5e1eb85e081c7038c2f040e581ca1782068c0d10bc1035606a85e0880315d420044ab8aea13ba1ffc57507fd12962c285fa894316242fd449f8b0e17ea24cc58b0bf50fc61f885fa891f16642fd448389d217ea1fbc3f70bf511f627585fa84e309c42fd426f84de17ea139c2730bf509d613a85fa88f713b42fd426d84da17ea239c4e70bf511be26f85fa88cb138c2fd445f8b0617ea22ec5970bf5116e2c985fa86f7096c32b42cd85ce0b320c2c14103090b2e2a1849e833315340cc41a188fa0b2a0bec38d02f904b6193812c8137089c04d40ad86f602b20a4c1490341015e116805683770b9c0dd40b5816a19aa040c1ed0101)) (q (ReplayFast.packedGroup 6 0xfb410784a10392135c19e81cd089a012407f80f9046e0b1402941c7849601bc240415183d221cc2f680df02a20d741cc419f88ca123428b40df81be0aec2f440df8be600642f485f901be067c1dd837f0bed067e1c183ed0bda0dfc2fb81e3038e093c0cf83b7050617aa0cfc3ed0706093c091819f083e0e8c14141c7862a071c386419f8bee067c2f540df81be0eec2fb837f0bf1037e2f680390bbe17b406f800d06ba150c1cc41fb87e209d206fc0df0bf1067e091838d033d037e115825b076e0a0c11e814b046e037c2fb82570d0e0d740fd423d8456096c1db89730bee078c14181e90ada1934257870c845707640e9c1e903a507660a5823706850736057828507da0e0c066820f09420f3c0e485250dbe08f207fc3ed041e12840e4852504ee03fc0ec417d801e15842c681f50ab20e5c2a3415d88ca14b201dc07d0e32082200cc5e3007614ec00c810f8be60dcc2f2403b8bd217b401c85df0bda17a400c803b050a0eec2fb85f301be17e201dc03b0bda17a400c822b02ba14d42fb810f041e0e0c1f684d708e6119416d889f02fa0afa0aec1cd02ba0fb412689ff0941057629a810f8d56150c02640df84b60edc4b9403b8be617b42f4801900760a141998285021e0eec2f683b70bee0a0c156403b8be617a400c80df07da0e0c01d83290cb602fc10784a103921e3c0ae403b87da17cc2f6825b076e00ec141864d0ada0ab425782730bed037e2f485ed0be6006418383290cb6194405789fb01be097c1f084a086530ca42f643338cb60ca609f8328860f17b41db825b00760a0c328856d0c9a0ab425785f707c209ca019c473006509ce18a827302fa11cc3a142f188de083a171c3db06be0baa139c047081108ae2f6890f003103861ba813f0c2d033614283ed041e107c18384a080b70e343c54019803217a401ec71f0bda14ec2f283850bbd00ee09f80e0806709cc24c401d8a7617b200cc0190246007431a8645050a02bc1e98573098a134c29a82eb00b618c200ec019024617cc00e803b002217b417180af0776196c019838d062a1094211818307e20d1a019c07d015e17cc019813d041208ac337854507961c02019c0af0d220dc4151807d077611e4091889108ca0cbc07880ed006e00f401980cd07061aac3e5846905e210ec21483bd072a1fe2066c0cd0456028a197c3a30f96083c35540118a760042171c5f30032007423c81230bee07342fc828507a615cc25784c509a60bac1f584fd084105761f68423041e0c1426b84fa807717cc00c801d08f2092c09f803b0bee02bc171869f05f2057434842f9827e11e4213401d82461a0414283d30ae614cc29a84af11ee17b432583eb027e107c234838d0ce5006600c85ed05c600742fb42e3871e048c1dd83870109007600c85ed0a760072123c509069e0f320cfc3bb062a108c21283f107d60f440c882eb08de1d0a062c6ff01e100662f185e90246106c1dd8019071a0c54212842303220fc42eb874308e6168427380488033110c03e8019027a082411587e10bcd0066221807d0776048c2f986d90fc2067c33080190ab2093c17c856904e60e8c062419f897612d403e847902460a8c1b887bf013a10ec197852b0a460ccc17183a30ac616cc07680cf033e091a221c5f3088604fc2f244438bca038612581fd040a03841988772883717a40d985f6803b17cc25b85e90ac200720d9c37f0be503160d980f08147107c06283ed0145105e116841703be0c0220bc26d045a213439e41c7838e106a20ac22f0ec5102e04a87ec83af075c2eb840987e205f21a7c099069d0ffe1b8871487f70a7c1fbc29907cf09c43f6439f83be08b414a42f9893e1284237847307e201242b385d7006e12bc09b4085871e0e2403f808484430a6c1f887ec80b70fac20f8421071a0be402d80f0834f099c20440038006069c1f341bb878204bc11041a387ee0e7c3f684f301d3080414d409f893a0af43ba845307d6135c04f842081cf077c0dd40e583ce261c0d781b70346039c07480e5006e00f4024829b10ae001a1eec251102d0f661f580dc80f301e407843d580fa175216cc2d908490e9622e823502420a6414f827103b90e6e21081c70a290e4614d84110a290dbe26b80b908c900fe1ea803f01e10d86100829486b3235408a812511f50d460928048869b0a5c14c81d50e7903be09887d880f304a403c842101fa03ba1a4c78f0e6e01221a3c46f07b506ce01b8048802706cc0d780130081084612f820104da0c6c324842103ee0fb4108865085570d941ae82aa868b0fc425040f987060fc407c434380fa0822190c3ed09410c7e229820f05790c66136822f0ce204ac1a8431385ce0f62187c26d093d0c06136848f05390bee34d822f0d5e235417d84150096001c061c03d00f603c2025c69b045e01cc06180f1009619c217dc0c71336137a043c26d010d0bd6101866e85c30b842fc4085810a13a2170c5330045050e0a1836e85b30644211851507360ffc22f41f18322144420b8512838f169c02c419180b212bc1d1889b021302bc2fc4083900e196a02cc0af0776020c0e3847303e20e6c1df83c302fa016408482f480b30eec0e38473010607c41cd817d07860efc0578059062a0ff40c8831908460d5c2f683a305b21aac32d885f0c250b661d188550ca21dec30041f19092) (q (ReplayFast.packedGroup 6 0x1ec2b9870f084212bc2628381009e04440018081042e201c0df408189e60234078407b891e00d4190825f0472177c116823307a60f3438082d6806b123c11c822d046600d4314873d00f615cc26984c5021a128203dc48f017a126423e8734806b123c2998239045a08cc138820105160284040808b019a01ec11c848f0a6608cc100828b0102022c116827101420f0406c8735098a00d40328185000d03361008271091e0fac22f80d9019a035e47b8572819b15c4032803502721cd2040c3d301fa01ee38781b90841016602c8019091e00a4136830f07b2037404080bd0e7a15cc23e890480b300a402c807a817b123c1f8840f03fd016602c8019025e020600c848f01e90166014805900f714d411d4059803208d40528029091e14cc145826f0402097c2f9805900f611340a680cd0cc61924330825105f101ee299825f07da0fac0a6866311ee25bc21f40778be611c42fb405987a602f2014c5f90052006420b805900520064247807b0bee07b40408077053a011c23984990822123c0f6851509320fac06f4081805201ec2fb8059003207b424780810e7a11cc0e64081803208cc11c848f0c5101ee02c8029003217cc0ae848f00eb077c0e4405980ea016400c8201026200a4138873304da123c03d831b0736108423781910a3203bc0c8808104be08cc11c818f059a156412a81af033a0bac12083bf03ee035a03dc0750bee05742f9407580b200641008131005209c4399826f091e00dc03a807b06360bc42108191026d01ee00c848f005209c4100805901de04c439985f30bee11c425b807b060a13dc26b84a480f700dc210805d07a206340db81ad0952135203ac733085600dc098807b063601d416c8421071e0e4a03dc0370e6617cc2fb84b70ab215941d184f301e2018406d82e90e8e04da02cc0190402123c01480ef0032117c1008131005209c439985f3091e08cc03d81070ab209543cc85f70636145402c82ff0421041e00c80290466080409880fd071e14f207ec03709e6188c078407b847208cc22f820102621e242ac8799022e17da03cc107053100a600c848f00f6037403c8019091e01ec043865b04da00a41f887ed014f201c0e4407b85ea01e62f1802900f6029c00c848f01ba01e2053c019091e00a403d8079010e03f439e81510cb211cc05341518be60064014807b00f2123c13683f10fda1bcc0e440fd891e09b411040a7891e0c3a03cc019091e01e4250848f07e20fac3f6829b0e7a1044053866d08e61d0c06fc3db099d029e24783f10fda0a6c08281c901be071c07e853b014e17b207ec3ed04f5037e2ad81c880f3029400c848f04be09c410087ed0262037c03c81510cda0c6c0fc80fd0736108c2108465074606440c185190bda126c0358381038907e618d83eb08be0b8a0a8c25f041901e600c81310fda123c01b85e702a217dc1b7831b0e86016403c40df840204c413887ed014a123c0fc888480f717cc23c8019091e12dc03d826d01be187c0e440df891e037a03dc5f3096e01ec0ae85f308f2006424780df039101ee01485f3096e029430f807a81fb0d5c389840680f717cc25b8019040204c403d80fc83f71b042f940cd891e18cc2ff80b1845e04bc0584029805203342ef41c982520a6a0c1c66d08de1cba066c019091e03341a6822f0bcd033613685e6805300642f980cd0c8a177c0c18028833f120c24f41838bbe07241b9865a805317cc32280190392196c09f812f0416123c03d869f005203d614d83450fd900a6097848f04e2080407a87ed006e060c014844d0d220a8c1b8889109060cba014c3a307da1034355805d06ba00a450187ca819b00642f980cd033e072412a85590bfe123c3cc861106de079c08b873d04de073624c839107d626aa08bc1e7091e0a6c138811704010726247812f046a0fea0cfc5e30be6033400c815d033e18940e3c48f0cb20dbc24f419f891e09c410087ed02620dcc0a8415d896e187a0a8c1510cb103fe48785ec819b082c00c848f04fa17cc094807b019a03fc3b583f7055103fe247812902ba0d3414d823503ce03fc2fb415d891e04a413882010fda0aa411a80ff0bee05461b7811786360d7c1ed839b021b0fac17540ff896e03f650f83a3103d033600c820b00f617cc06685e281eb04a42478271040209bc3f680bd053d0336094848f019a03d414d81e7110e196207ac1290416123c138820104de1fb414f823b017a0f0c1e885f706de0c6c1ed82ea817b00dc07884f300e602f407e8116819b11e4094848f096e033414d80df83961fb427c83f1062d033625b820b0252123c13e825f04e209bc3f6829f0476037c40f80cd07460fb41c1811681bf193c4478862819b034c08640b18602028e3f683f101b901ee00c81290a76123c03d823b0c520f9c14f407b871e0064094848f071201fc04284e9084a03b416a80a2804f08bc1ac4019804e14cc00c40538a760e142f240198bd200641c28369004d00662ef80530bca009c12385f90bd2092c0138389003217cc03d85f70776078c112815d033e0bdc161407b81ea1e644b982a10a4e0e8c3f3833a80a714ec013c01901be17a42f680390bbe014c29a85e5144e08c4142812307a607ec2638027006e13cc05880f100c201ec00340538032037c2f485f30bda00e42ef8151070603341e981c7050a) (ReplayFast.packedGroup 6 0x8b41cf825f1086157c0fa8825006e13cc0b380f1019e01843e48249000e06740a0813a808f14ec2f281fb003500d62f988990005006e2f1801b006a14ec00185e51286179a01ac0350bd100960918084803700941c485f703c608c40238497005a01444bb801b0d89011e012800d067a17dc15e852f001a17cc22585ea804b00d4012804f0a760cac02381db0c91013e01a80250bee021c114832b008e000c093864a808f177c2f9880702f900d62fb80350eba14ec0278648806b17dc01a875d0bcd00d60d38002804b17dc057800305c213d432280af00061d7448b40138bc6004c00483ad0be6208c01287bd00ce20442f240258012004c01a88230bee013c2f581e7075a125c0238087050e1924408814b04661d042e9806712b20094003816500be09140388664808f125c0f386010c06052c1198741028627341ad8025008e269c003405d800614fc1124035802600241b685f70be608e401a807700ba11dc15182b30bc9017601a83ad0006154c326814b0dde017203bc01f0006095c47540358832000a009c0030017008c2f440098bda000c011800900162464322400b8bee1ca40058013040e17e42f982a308ee0db4266898b0b3a0dac1d18535027a0ce4300806b078e039401a40138be61c8c10380130cb60f24408400b8e5217dc10388fd0d22196c24b8811029608cc3a0800b139a013c33781431086026c003404f8eea000a009c4cd002500262f185f7000617cc0118883009e1f0c17680770bce08b41ac80090bf102061a583df0e1501de2f986810bbe1334004806d0239013e441800300461ca41b685f7009e238c2ef404f800601dc11c801f0cde19842ce802f103600b424b804e80ef000c2f986810ce6197c10a84cd001200b41f180fb0d76135c23081810e1501c61ce82d101ee040414a4059838612aa01fc1610eed004e4c5859d059a039c40d861b025607040094029927a08cc0f682a8803b08fc244400f8b3a0462001c059000600742f98029001e00fc03884b71042080c03b89df08f212dc2dc8227015608241d8813d087212c405e407786f2019c0544071801e00fc101808108ba17da00ec02900062054001800f005200fc06285f300e201dc2fb84b713ea0072062c2330bc501c622e80710bc501660148003102a000c014803f001e17cc0648479019612dc062836300b1031611a807d0686048409e87a1018a00dc0d48360819700fc00785f7074a177a064c003005200fc007827d0be61dac02a80770bee12dc4fa80a1814217fc304808981122042050c1d90ec100fe2f2803f014200a44148002814317cc014800f0142015436085f6817b032415240a1805217cc007830300df178c11681e880ab11740f3806e807f17942f98029060600fc01488150005014e2398510807f00a400780030be6028405e805508ba17dc01f86c10c0100fe2fb86c1024218c4327887500fe014c100803f063a00dc2d740bd8bbe003c11c85e2814317cc014800f00060eb4050805508ba01642fb40a1875a02843ff860081430eb43ff835480ab015403781df0bfd0156037812107ed00a601480398a6a17e2014c7a30bf200a401c8054811b080c324405580aa022e32788070c11015600183af04ca01540b4860080ab26541ee4039805217942f98373001e01540018631007218e202ac23908b6186c40d812b040100a601485f8806b23dc28382ea805300a404585ed0be6003c22d85e5006a177a014c08b02ea003c22d85f302420c3405080550052193c33186e100ce02f406583c707ae067c1754029801e116c18685f3024211e40ba81e900520f1c1eb82eb098a067c241816f011900a6007812108b615cc05e84af09a6131403382eb051a068c25284a10742135c23d827101c613dc3f683050051032e00780bd078e15c404640bd88b615cc0788037035603a202ac00f014201542fb40a1801e116c18683cd0be62324045408d801e09c410087ed006e146a045c00f0bc605c41304087861617ca040c0870bcd01ee08a835080f318e400f866280e308cc03781eb0e66080408a829880df0a5c14f81250401017613e803a80a701fc3b4404f8ee205ca007c00f0a66003c2f4804f000500e61b683af00de0f7200cc2a30341003e2f4800f0072014c2f6400f8bf217a400c80030be601e421e800f00e214ec02e860080e301c41b4825b07660dec3b9843303f901c60ec85e500bb1b642198782801f10f42ef807b00ba12ec25a800f04b6042c14481750101003e02e832b03b21794125800f019616a4038813d086207a42f58449032d01c6038820480bb0cac04584550656022c1bd805c8117092c2b6856707620e9c2918555086d01ee2ef81750db212d425d808b03b201ea045c25b0fba02064a0811280f71b6419585e504960ddc06585a9058e01c421a820480f306cc2f4405d83b2179202cc4b7103d006e3ac801a809f14d4079403580da038200cc0190486006429a832b0bd203cc0014019803217a452780028033178c2fc80350a76006201ac5e90032000c2f9832b0bca092c09f8341096a12ec37b820512821dcc2e583b3043500a602485a100b90066001843d0bd1000e00180190052123c03c849e8053000c00c848f040204c40f2829e800700a400c80590472177c11980af091e14cc01a83ed064209c4100826f0516)))) (q (q (ReplayFast.packedGroup 6 0x1a3411f8650807700ec00485ed01b60c8c2ef8009112e17b2045c0f30bd100ee01d86130cb600241fc869e8113002438e403b807603d4077403b804600ec1368089091e067c076848f0046039406e40898bca208c066406b825202f201dc03b00d6002404587fd0bc9015e3fe80cc8077002415d803b0bda1a0432588970bbd00ee01d8009004604a402b85e501121a7c2ef818711c5022600480890dd203ea044c5530a7e002444788330746287c044863880af00ec094802300ae03dc2f280090bf203ee42a8a1f112e17fa07bc0090d3e193c31c80bd90aa287a044c22d011100ee06685f90aa61dba017c03b017a00ba04ec09d046a0d0a03ec00900fa079c023c029008d03d6004887f0bd903c600480b381661a7a074c9950aa1037e03e80e901bd03be004890f0c9d03b61e183d105d503ae094848f01ca107a074c465077600a427640e58252123c1f880fd0fda08040e4409787060fbc04b8293043d038649e831503ce00a428c40df88ca0eec18f40db82f6192a06cc0090bd2035e20282c08057123c0ef807500560802068c0d10205004e009802e819b00242f64047808e0bcc0db4025804a17da065c55b0c65000e00182aa80030fd400040c984b20002062c145000102fe0a48000817b056400040ab829e0002050c19b0001027e00181ee813b055c000409b839e0002044c17f0001021e26180008107000c0f0407f866e000203ec485000101e6001815480cf0b7400040638b460002030c2df0001017645a8000809f000c25e4047911a000201fc491000100ee157800080731344000403585620002017c441000100a62648000804b124c00040198a620002009c2a70001004624a8000801f123c1ec400b8a720002004c5370001000e2168001801217b400785330002000c23f800a801f14cc00580010a76205432d4001801217b429985f300ba00040078003024e00042f4400f80060b843404001801217b429985f9001217b42f9800106060da2000c0870002003c02785e310aa002c1bc822d06b21d7c05488430522019c277400f8bc602242f240018022013c00085df0416000c0048121045e14d400785330c9e1a7403c855f104a097c00982948003177c027800b0006009c090822f003e006403f84010a76079c14a8269108609ac01b80f101d60f1406d8001000a056a011c2030bcd00460048243002200642ef800b0006009c090822f003e01fc29d840103ce0a54134884304d600dc07880eb078a1e9406d86af132e257200cc0090bd90046004801101420982008c0090be611e401285ec8013000c19580230bd2000c29f85f300160cac0088019001211e42fc85f7118e00ba00cc04f0052000c29f85f300160db42f1839911321a5c00c85ea805300a42f98471142500a647e80110bf1004e2f981cb08e9004600583ad0be60db4001801108f2226c25d84b50aa622f4195802302f2074421a85b7025a1722008c0030aa60cac00585f3117a004a005c0110bda000c00585f3005200e41818061025200d401d803f0006196449e8027008d00fe11a82ef0bed00ee01a80390006154c2f980290502018409481750a7e004450f83a30bee06442b2826303ce24f40e4825f04f2135c0f88515062a0c6c0c3849b1086179c26d8327013a10bc16940358072000c2f9802900c204a400884b711360e8c50f85f30052000c01c84b7113600ec1d1803500c204a4027803f0bc90146227804d0ca100fe03e80f1006e19c201dc47912560cc4479403980c200e41fc85df0bf2167c01381e8807300a401c800300c200ec2cf80270a6a23aa01dc5f308f2196c11a83d48073004438e4029807e00e403081290052013c01d85f70e061d74318404f8006011e3ba85e6807700e401485f300761b04318403b8072018409480290dd2179201cc08300c204a401485f30022000c2788471007218c4322859f07a61b0c25788f70e3a017c0278047043a152c04f83df031100e601c874d0bf100e60018061025200a429f8011004600e402888750dd6013a01cc5df06ea000c014877511c61922014c00300160184001853f0be604a401c803b0bee079c49e81bd00520a6c2ff825f06ea09e441384d707be0e6c18283150c6e11dc1f9403b807217cc25b80610252000c008802311360e8c04d871903b201f401d83250c6e03b44e8838d00c5026e00180390be611c425b889b0136089c19a88e90bbd026e00180390be612dc44d809b04661dd4319409b8bbe17cc238833511d1018600880610bd9020e08485f680d7020c2ef406180c2177c03588e8810b2754205829480c3000c030803f037a17dc2f985a5007101de26b874280e302fc32d4061821e243c01f80030022008c028805f0c4e013a02fc12f003e08bc322859f11a9014609786310cb61c8c0bb404f825e18cc1f4866e808f19142cf81bb01ad00fe001800b8022002a012c53b14261792008c369002217cc09f85470f45006e40385de8023004400d80030a6619142f985530f3214ec12986308023006c00185f3004a004401f804f0006011c01fc12f04721e1c01680030be604cc44c803e809f12dc3bf853b0b61011e1708486804b006c00885f3004a1e8c25b87450005004600d80030be6004417084b7049e1dfa008c047090e004400d80030bbe201c1c7804f0a66245a027c1290006) (ReplayFast.packedGroup 6 0xfc404380170d1e004435440178e860c6c1888049056e0baa008c4470001003e0188001001e119c008801d0006006c00b82bf121e009c0b580230bdd005e130801d0006010a007c01d0006003c00b80110036177c03480a8802f000c00f801d0085003e001801d003e003c13680110036005c300865900221934247808703ce072419086510a9e193c16483050a2a135c237847300a20bac39e83df0611007e008801d0006005c24781e90002193430086590c920d9c1b7820f0ca1006e00082bf0e1205ac03540178bca17dc00e8003091e079c00b85ff003609b4053401b803a000c2fb80170bfe17940658046802f00a4247802500ce0c6c10083450071000e00e8003003600ac000801f09b205d42a08011057e006434882db0abe005c2bb809f07be1c5a00fc07100321b1c00081e7127a00640978541006a19bc20a855f003d00d60f980008057006c001801d000200d4236802b0a92097c01b825d00a601d41b28022806f01540f4402b806a154c008864d00560954000801700e900ae00081750056209412f8054806b00dc2fb80010aa615040f3803503d100de00085530a8219640f3808d006b007c20a401b803600c600c85f880370004001846d0022006c19e870900470e2c000401b8006007400d85e50046097403a401b84c21794001801d00a617dc00080110aa6150415f893d03ce007c0e4825d0ffa24fc022877f003620cc04181531151006e12e855300d202b4082801a803f00a449e825f04d6210c2bc831b00ed006e004851c8007007400d8057000204bc00c8003003e00d400084d9002201b431b8365011d007e000863100ba196a001c019014a17dc001801f0c8a000400885f7003e18dc1b2866b0a82154c12987ff028e01e200fc00103ce00a449e802500ce00c400f8239015602dc064831b0326010420e40038002004415f8003006d015e2f180010022006c19e870900ae006426c805f011e1a4202fc01b00ae007402f80610002004419e87090bea201c3034061800213642a0827904be077c094806f0529017e00084d900220cf4384808f0c99015e000801d0022006c19e87090bee00dc02b806504ba017c31b88330efe0b2c1d583b9009d017e00e875d001203a41674037800217dc008864d00c218c200dc001003a179401b801b00e618ec10e82fc806b017c01a40758002154c46b893f096612e41f240738002006409780730c8a21d412f88ce80e713c4004812f002209f4036863901a6079404b87ec80db000402ec35310e9006e02e801b0bc901ae20381870c11017600e8019006e1794094805d0c8a002407d863880bb000409480190022002402e86130d3e101c03682b9104a097c1cf803480bb00040948553104a097c1cf81e8806f00742f2805d000204bc05285f703ce02bc00882bf04fa00dc32280d302be07a202ec01100ba101c30383710012182202ec0010bca17dc00e801100ba1a1c030863a80cb00042fb80af00221a44322806188d6018202ec00100ae00742fb80af00220afc02e846b00c219142a9825d07fe20cc3bf893f0c72020c1be808080c324f4031806705421d4202ec93d015e004434886070c6e01a403385510636104c33040578bee007401885e2806f007c01b4031927a019c18d802501ce01d4421803080ab0484117808480a700442f5404780aa08ec01280318062011a00ec0190039011e00880470bed0146000833f0a520662025c05d05d5011e0f680ab0bee00940234037804a08e42fb81ed000200a405581af0c86064a01ac21d0cdd00c600081ed002200a403180ab036e00d40d780370c8600c40ca402b80560002008c01900210116403860a8023002c022801101e2196a022c011001203fa015c63102361922013c6090c9e085c12e86f48023004404e804500760044015848f004e0bd2015c00100220284322846d007600ac3638129023619bc467825f0c190116000803b00220114236812904fa00242f685e50bfa034a022c001008a17dc1c6812904fa028400486310c72034c42a81d503ca1fb407582530ab208743bf8633095e08bc4218223012a030439380c7036a235c07186f0808b062c18a893d07861d3c5024011801600440444043891e09b405181c8802300ec00885e5004700240354011802207a401180090bfe225c31c402b807e0382008c03b000218c4008812901c2008c01585f70c92099c2a4403b8016007201cc1dd00a6012200ec01d0199008e00881df015608b40c989cd02c6210c03d839e803b1e442fc40138156004401c8012800300640058043004600ec004801d0116037c2fb85e90002100a021c01d01b10006000802d00fd007601d80230632007400480430166015c021c0090c9e196c1db82551065007601d801d0176008a00ec05100760484011822f0a7e007433882fb03ca026414a855f057a097c10c828e803b00ec011822f014a0024032869f0ce20114021801d0d5e009c01b81e508020184014804b000d01962f28051007604840118009004e1004381807d111e27a2025c07300ca03540258313026d014601d802300a20c6205dc26d024208bc05e829480a300ec0908023045e002429f80510d3e19c40228043017601343554051807604840118051019a09f406980bd83ca19c2028c53f0076008c004864f00a200ec01180090c9e)) (q (ReplayFast.packedGroup 4 0x1e00c85f70022004c01d8007002e00840128027801e0eec01481d701350086000803b00e218c42368020804b17e400780cd0002092c00ec0b50a820072011c00f000202d40388021819a00042a0824f003b09fc2ac8078802f002406b4007801e000c00080cd0bee004401d854107fa192c27a801d000e163405f878f00420eec275805b057e19cc256801709c500860668001001e17dc2a088330aa61dfc1d483b501a6020c02785d704f215dc251809504be0f7c08180cf0b7500760078003019a007433983ff0246030a009c00f004a04d2008c019000600040668541002600ec01080110fc219243378a0102da07d42ac87ff065a1fd2008c0030bee0eec01486350cbe00441b78315007e143a010c00901ae000c000864b0426197a008c003000217dc1dd864b0c6a197c3768010803b00a401f802e802b000c0114013801217dc01480250156078c031801d002a001c08f80670a260eec01080270026012a013c00900020bcc15a81b105ce0162010c0090002003c17282e9056a12ac01680c4802b003c00080ab0042005420e81948047080c32f401f80061632007c03d001d006e23781a4801f000c00c8605001217b4191800b112e192a001c00b003a000c0078261091e02c200bc38301f20d22008c0010172135c24c83eb07da) (q (ReplayFast.packedGroup 2 0x4066824b0bee009c00e400583a6000e001800707fa192c340803b003e005400080cd0006003c04980050bee00841dd80270ce60ffc256812309c2006c019801308410086000800f019a17dc2a085530efe20cc43f827f0246020c06982790aee175c12f83df01a1004e18d831101220122008c0030bd1) (ReplayFast.packedGroup 1 0x2c0088003080603340008541009a003c2f2800d03d1000e00c8009000a000c07985f7002e009c01185f9001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479550 : (runProg 6 (evenMask 217) (s2479550,get4 s2479550 0) p2479550).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h3 h22 h28 h58 h60 h64 h93 h94 h122 h188
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u9 := (R u3 (R u1 Z9 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u7 (R u3 Z303 3) 7)
  have u15 := (R u7 (R u3 Z311 3) 7)
  have u23 := (R u7 (R u3 Z312 3) 7)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u86 := (R (R u3 Z3901 3) u22 22)
  have u29 := (R (R u3 Z3907 3) u93 93)
  have u33 := (R u3 Z3911 3)
  have u97 := (R u3 Z3912 3)
  have u39 := (R u3 Z3917 3)
  have u103 := (R u3 Z3918 3)
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u35 := (R u7 (R u3 (R u1 Z101 1) 3) 7)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479550 := ⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2435,Z3942⟩,⟨Z480,Z1620,Z2666,Z4077⟩,⟨(R u71 Z751 71),(R u101 Z1939 101),Z2887,(R u71 Z751 71)⟩,⟨Z999,Z2254,(R Z3237 u191 191),Z999⟩⟩,⟨⟨Z181,(R (R Z1391 u89 89) u123 123),Z2485,Z3971⟩,⟨(R Z544 u67 67),Z1712,(R u37 Z2706 37),Z4139⟩,⟨Z796,(R Z2060 u103 103),(R u57 Z2922 57),Z796⟩,⟨(R u86 Z1050 86),(R (R Z2325 u105 105) u125 125),Z3310,(R u86 Z1050 86)⟩⟩,⟨⟨(R Z295 u69 69),(R (R u29 Z1469 29) u157 157),(R Z2590 u113 113),Z3994⟩,⟨Z592,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u86 Z2783 86),Z4158⟩,⟨(R u86 Z891 86),(R (R Z2193 u11 11) u171 171),(R u60 (R u57 Z3001 57) 60),(R u86 Z891 86)⟩,⟨(R u71 Z1169 71),Z2358,Z3661,(R u71 Z1169 71)⟩⟩,⟨⟨(R u65 Z418 65),(R u29 Z1554 29),(R u60 Z2649 60),Z4038⟩,⟨Z668,Z1870,Z2836,Z668⟩,⟨Z947,Z2228,Z3158,Z947⟩,⟨(R u86 Z1220 86),Z2385,(R u3 Z3897 3),(R u86 Z1220 86)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z1335 u89 89) u94 94),(R (R Z2458 u64 64) u176 176),Z3951⟩,⟨Z485,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2677,Z4107⟩,⟨Z771,Z2028,Z2895,Z771⟩,⟨Z1004,Z2262,(R (R Z3260 u123 123) u125 125),Z1004⟩⟩,⟨⟨Z185,Z1422,(R u57 Z2493 57),Z3975⟩,⟨(R (R (R (R Z570 u4 4) u11 11) u28 28) u140 140),Z1751,(R u101 Z2736 101),Z4143⟩,⟨Z800,(R u57 Z2076 57),(R u57 Z2926 57),Z800⟩,⟨(R u86 Z1114 86),Z2335,Z3415,(R u86 Z1114 86)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u29 Z1473 29) u157 157),(R (R (R Z2618 u19 19) u35 35) u179 179),Z4017⟩,⟨Z596,(R (R (R Z1843 u4 4) u35 35) u164 164),(R u86 Z2792 86),Z4164⟩,⟨(R u86 Z897 86),Z2214,(R u57 Z3011 57),(R u86 Z897 86)⟩,⟨(R u71 Z1175 71),Z2366,Z3668,(R u71 Z1175 71)⟩⟩,⟨⟨Z452,Z1584,Z2653,Z4044⟩,⟨Z696,(R u101 Z1901 101),Z2843,Z696⟩,⟨Z954,(R u60 Z2233 60),(R (R (R Z3181 u58 58) u64 64) u190 190),Z954⟩,⟨(R u86 Z1224 86),Z2409,(R u3 Z3909 3),(R u86 Z1224 86)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z1364 u11 11) u28 28) u155 155),Z2470,Z3956⟩,⟨Z520,Z1642,Z2685,Z4112⟩,⟨(R (R Z782 u8 8) u15 15),Z2051,Z2907,(R (R Z782 u8 8) u15 15)⟩,⟨Z1017,(R Z2272 u124 124),Z3293,Z1017⟩⟩,⟨⟨(R Z189 u67 67),Z1428,Z2548,Z3981⟩,⟨Z575,Z1758,Z2754,Z4148⟩,⟨Z804,Z2135,(R u122 (R u121 Z2977 121) 122),Z804⟩,⟨(R u86 Z1125 86),Z2343,Z3475,(R u86 Z1125 86)⟩⟩,⟨⟨(R u71 Z365 71),(R u29 Z1506 29),Z2639,Z4026⟩,⟨Z626,Z1853,(R u86 Z2798 86),Z626⟩,⟨Z904,(R (R Z2220 u105 105) u123 123),(R u57 Z3015 57),Z904⟩,⟨(R (R (R Z1206 u8 8) u22 22) u23 23),Z2370,Z3752,(R (R (R Z1206 u8 8) u22 22) u23 23)⟩⟩,⟨⟨(R (R Z462 u2 2) u9 9),Z1589,(R u60 Z2658 60),Z4049⟩,⟨(R Z704 u94 94),(R u37 Z1913 37),Z2859,(R Z704 u94 94)⟩,⟨(R Z966 u67 67),(R u60 Z2237 60),(R u122 Z3201 122),(R Z966 u67 67)⟩,⟨Z1228,Z2418,(R u3 Z3925 3),Z1228⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1384,Z2476,Z3962⟩,⟨Z529,(R Z1655 u94 94),(R Z2694 u124 124),Z4134⟩,⟨Z790,Z2056,Z2911,Z790⟩,⟨Z1021,(R Z2299 u173 173),Z3300,Z1021⟩⟩,⟨⟨Z288,Z1437,(R (R Z2563 u58 58) u178 178),Z3990⟩,⟨Z581,(R Z1763 u97 97),Z2767,Z4153⟩,⟨(R u65 Z849 65),(R (R Z2143 u58 58) u170 170),(R u122 (R u121 Z2981 121) 122),(R u65 Z849 65)⟩,⟨(R u71 Z1161 71),Z2349,Z3548,(R u71 Z1161 71)⟩⟩,⟨⟨(R u71 Z369 71),Z1513,(R (R Z2644 u113 113) u123 123),Z4030⟩,⟨(R (R Z649 u69 69) u93 93),Z1865,Z2811,(R (R Z649 u69 69) u93 93)⟩,⟨(R u86 Z909 86),Z2224,(R u57 (R u29 Z3112 29) 57),(R u86 Z909 86)⟩,⟨Z1213,Z2376,Z3823,Z1213⟩⟩,⟨⟨Z472,(R Z1603 u93 93),(R u60 Z2662 60),Z4072⟩,⟨(R u71 Z742 71),(R u101 Z1935 101),(R (R Z2881 u64 64) u184 184),(R u71 Z742 71)⟩,⟨(R (R (R (R Z994 u4 4) u19 19) u28 28) u148 148),(R u60 Z2242 60),(R (R Z3233 u64 64) u191 191),(R (R (R (R Z994 u4 4) u19 19) u28 28) u148 148)⟩,⟨Z1288,Z2427,(R u3 Z3935 3),Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z1313 u58 58) u154 154),Z2439,Z3943⟩,⟨Z481,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u60 Z2667 60),Z4078⟩,⟨Z754,(R u101 Z1940 101),Z2888,Z754⟩,⟨Z1000,Z2256,Z3257,Z1000⟩⟩,⟨⟨Z182,(R Z1392 u123 123),Z2486,Z3972⟩,⟨(R Z545 u67 67),Z1726,(R u37 Z2710 37),Z4140⟩,⟨Z797,(R Z2061 u103 103),(R u57 Z2923 57),Z797⟩,⟨(R u86 Z1053 86),Z2329,(R Z3311 u124 124),(R u86 Z1053 86)⟩⟩,⟨⟨(R u71 Z320 71),(R (R u29 Z1470 29) u157 157),Z2594,Z3995⟩,⟨Z593,Z1818,(R u86 Z2786 86),Z4160⟩,⟨Z892,(R (R (R Z2194 u11 11) u35 35) u171 171),(R u60 (R u57 Z3002 57) 60),Z892⟩,⟨(R u71 Z1171 71),Z2359,Z3663,(R u71 Z1171 71)⟩⟩,⟨⟨(R u65 Z424 65),(R u29 Z1557 29),Z2650,Z4041⟩,⟨Z683,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2837,Z683⟩,⟨Z948,(R u60 Z2229 60),Z3178,Z948⟩,⟨(R u86 Z1221 86),Z2388,(R u3 Z3899 3),(R u86 Z1221 86)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1341,(R (R Z2461 u64 64) u176 176),Z3952⟩,⟨Z489,Z1638,Z2679,Z4108⟩,⟨Z774,(R (R Z2035 u8 8) u39 39),Z2901,Z774⟩,⟨Z1008,Z2264,(R Z3262 u123 123),Z1008⟩⟩,⟨⟨Z186,Z1423,(R u57 Z2499 57),Z3976⟩,⟨(R (R (R (R Z571 u4 4) u11 11) u28 28) u140 140),Z1752,(R u101 Z2742 101),Z4145⟩,⟨Z801,Z2117,(R u57 Z2927 57),Z801⟩,⟨(R u86 Z1118 86),Z2339,Z3420,(R u86 Z1118 86)⟩⟩,⟨⟨(R u71 Z361 71),(R u29 Z1501 29),(R (R (R Z2619 u19 19) u35 35) u179 179),Z4019⟩,⟨Z597,(R (R Z1844 u4 4) u164 164),Z2793,Z4167⟩,⟨(R u86 Z901 86),(R (R Z2217 u105 105) u123 123),(R u57 Z3012 57),(R u86 Z901 86)⟩,⟨Z1182,Z2367,Z3670,Z1182⟩⟩,⟨⟨Z453,Z1585,(R u60 Z2655 60),Z4045⟩,⟨(R Z699 u94 94),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2847,(R Z699 u94 94)⟩,⟨Z958,Z2234,(R (R Z3183 u58 58) u190 190),Z958⟩,⟨Z1225,Z2411,(R u3 Z3915 3),Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R (R Z1365 u11 11) u19 19) u28 28) u155 155),Z2472,Z3958⟩,⟨Z522,Z1650,Z2686,Z4113⟩,⟨Z785,Z2053,Z2908,Z785⟩,⟨Z1018,(R Z2273 u124 124),Z3294,Z1018⟩⟩,⟨⟨(R Z190 u67 67),Z1431,Z2554,Z3982⟩,⟨Z576,(R Z1759 u97 97),Z2755,Z4149⟩,⟨Z808,(R (R Z2138 u58 58) u170 170),(R u122 (R u121 Z2978 121) 122),Z808⟩,⟨(R (R u86 Z1126 86) u94 94),Z2345,Z3524,(R (R u86 Z1126 86) u94 94)⟩⟩,⟨⟨(R u71 Z366 71),(R u29 Z1507 29),(R (R Z2641 u113 113) u123 123),Z4027⟩,⟨Z629,Z1854,(R u86 Z2799 86),Z629⟩,⟨Z906,(R Z2221 u123 123),(R u57 Z3106 57),Z906⟩,⟨(R u86 Z1209 86),Z2371,Z3756,(R u86 Z1209 86)⟩⟩,⟨⟨Z467,Z1597,Z2659,Z4067⟩,⟨(R u71 Z736 71),(R u101 Z1932 101),Z2863,(R u71 Z736 71)⟩,⟨(R Z969 u67 67),Z2238,(R (R Z3208 u94 94) u125 125),(R Z969 u67 67)⟩,⟨(R u57 Z1239 57),Z2420,(R u3 Z3927 3),(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z1388 u89 89),Z2482,Z3963⟩,⟨Z531,(R Z1656 u94 94),(R Z2697 u124 124),Z4135⟩,⟨Z791,Z2057,(R u57 Z2919 57),Z791⟩,⟨Z1022,(R u101 Z2304 101),Z3304,Z1022⟩⟩,⟨⟨(R u86 Z289 86),(R Z1444 u124 124),(R (R Z2565 u58 58) u178 178),Z3991⟩,⟨Z585,Z1799,Z2770,Z4154⟩,⟨(R (R Z859 u89 89) u113 113),(R Z2165 u105 105),(R u122 (R u121 Z2982 121) 122),(R (R Z859 u89 89) u113 113)⟩,⟨(R u71 Z1163 71),Z2351,Z3551,(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z370 71),Z1516,(R (R Z2646 u113 113) u123 123),Z4032⟩,⟨(R (R Z651 u69 69) u93 93),Z1867,(R (R Z2829 u23 23) u39 39),(R (R Z651 u69 69) u93 93)⟩,⟨Z914,Z2225,(R u57 Z3116 57),Z914⟩,⟨Z1215,Z2377,Z3854,Z1215⟩⟩,⟨⟨Z477,(R Z1605 u93 93),Z2663,Z4073⟩,⟨(R u71 Z745 71),(R u101 Z1936 101),(R (R Z2884 u64 64) u184 184),(R u71 Z745 71)⟩,⟨(R (R (R (R Z995 u4 4) u19 19) u28 28) u148 148),(R u60 Z2243 60),(R (R Z3234 u64 64) u191 191),(R (R (R (R Z995 u4 4) u19 19) u28 28) u148 148)⟩,⟨Z1305,(R Z2430 u103 103),(R u3 Z3937 3),Z1305⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2444,Z3945⟩,⟨Z482,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2674,Z4105⟩,⟨Z758,Z2011,Z2889,Z758⟩,⟨Z1001,Z2258,(R (R Z3258 u123 123) u125 125),Z1001⟩⟩,⟨⟨Z183,(R (R Z1393 u89 89) u123 123),Z2487,Z3973⟩,⟨Z546,(R (R Z1734 u2 2) u33 33),(R u37 Z2712 37),Z4141⟩,⟨Z798,(R u57 Z2067 57),(R u57 Z2924 57),Z798⟩,⟨(R u86 Z1056 86),Z2330,Z3318,(R u86 Z1056 86)⟩⟩,⟨⟨(R u71 Z321 71),(R (R u29 Z1471 29) u157 157),(R (R Z2615 u35 35) u179 179),Z3997⟩,⟨Z594,(R (R Z1839 u35 35) u164 164),(R u86 Z2788 86),Z4161⟩,⟨Z894,(R (R (R Z2195 u11 11) u35 35) u171 171),(R u60 (R u57 Z3003 57) 60),Z894⟩,⟨(R u71 Z1172 71),Z2362,Z3665,(R u71 Z1172 71)⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z1560,Z2651,Z4042⟩,⟨Z687,(R u101 Z1891 101),Z2839,Z687⟩,⟨Z950,(R u60 Z2231 60),(R (R (R Z3179 u58 58) u64 64) u190 190),Z950⟩,⟨(R u86 Z1222 86),(R (R Z2404 u15 15) u39 39),(R u3 Z3903 3),(R u86 Z1222 86)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R (R Z1362 u11 11) u19 19) u28 28) u155 155),Z2463,Z3953⟩,⟨Z490,Z1639,Z2680,Z4109⟩,⟨Z777,Z2048,Z2902,Z777⟩,⟨Z1010,Z2267,(R (R Z3263 u123 123) u125 125),Z1010⟩⟩,⟨⟨Z187,Z1425,Z2541,Z3978⟩,⟨(R (R (R Z572 u4 4) u28 28) u140 140),Z1753,(R (R Z2748 u113 113) u125 125),Z4146⟩,⟨Z802,Z2124,(R u57 Z2928 57),Z802⟩,⟨(R (R u86 Z1123 86) u94 94),Z2341,Z3470,(R (R u86 Z1123 86) u94 94)⟩⟩,⟨⟨(R u71 Z362 71),(R u29 Z1503 29),Z2626,Z4022⟩,⟨Z598,Z1848,(R u86 Z2794 86),Z598⟩,⟨(R u86 Z902 86),(R Z2218 u105 105),(R u57 Z3013 57),(R u86 Z902 86)⟩,⟨Z1200,Z2368,Z3689,Z1200⟩⟩,⟨⟨Z456,Z1586,(R u60 Z2656 60),Z4046⟩,⟨(R Z701 u94 94),(R u37 Z1910 37),Z2850,(R Z701 u94 94)⟩,⟨Z961,(R u60 Z2235 60),(R (R (R Z3184 u58 58) u64 64) u190 190),Z961⟩,⟨Z1226,Z2414,(R u3 Z3921 3),Z1226⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R (R Z1366 u11 11) u19 19) u28 28) u155 155),Z2473,Z3959⟩,⟨Z525,(R Z1653 u94 94),Z2689,Z4132⟩,⟨Z787,Z2054,Z2909,Z787⟩,⟨Z1019,(R u37 Z2278 37),Z3298,Z1019⟩⟩,⟨⟨(R u86 Z285 86),Z1432,Z2560,Z3984⟩,⟨Z577,(R Z1760 u97 97),Z2758,Z4151⟩,⟨(R u65 Z840 65),(R (R Z2140 u58 58) u170 170),(R u122 (R u121 Z2979 121) 122),(R u65 Z840 65)⟩,⟨(R (R u86 Z1127 86) u94 94),Z2346,Z3525,(R (R u86 Z1127 86) u94 94)⟩⟩,⟨⟨(R u71 Z367 71),(R u29 Z1510 29),(R (R Z2642 u113 113) u123 123),Z4028⟩,⟨Z632,Z1857,Z2800,Z632⟩,⟨(R u86 Z907 86),(R (R Z2222 u105 105) u123 123),(R u57 Z3110 57),(R u86 Z907 86)⟩,⟨(R u86 Z1210 86),Z2373,Z3816,(R u86 Z1210 86)⟩⟩,⟨⟨Z469,Z1598,Z2660,Z4070⟩,⟨(R u71 Z739 71),(R u101 Z1933 101),Z2875,(R u71 Z739 71)⟩,⟨Z970,(R u60 Z2239 60),Z3211,Z970⟩,⟨(R u57 (R u29 Z1242 29) 57),Z2421,(R u3 Z3929 3),(R u57 (R u29 Z1242 29) 57)⟩⟩⟩,⟨⟨⟨Z87,(R (R Z1389 u89 89) u123 123),Z2483,Z3965⟩,⟨Z535,Z1657,(R Z2699 u124 124),Z4136⟩,⟨Z794,(R Z2058 u103 103),(R u57 Z2920 57),Z794⟩,⟨Z1023,(R u101 Z2311 101),Z3305,Z1023⟩⟩,⟨⟨(R u86 Z290 86),(R u29 Z1448 29),(R (R Z2567 u58 58) u178 178),Z3992⟩,⟨Z588,(R (R (R Z1813 u67 67) u97 97) u103 103),(R Z2776 u22 22),Z4156⟩,⟨Z864,Z2170,(R (R u122 Z2998 122) u124 124),Z864⟩,⟨(R u71 Z1165 71),Z2353,Z3613,(R u71 Z1165 71)⟩⟩,⟨⟨Z386,Z1519,Z2647,Z4033⟩,⟨Z652,Z1868,Z2833,Z652⟩,⟨Z944,(R u60 Z2226 60),(R u57 Z3117 57),Z944⟩,⟨Z1217,Z2380,Z3868,Z1217⟩⟩,⟨⟨Z478,Z1606,(R u60 Z2664 60),Z4074⟩,⟨(R u71 Z746 71),(R u101 Z1937 101),(R (R Z2885 u64 64) u184 184),(R u71 Z746 71)⟩,⟨(R (R (R Z996 u4 4) u28 28) u148 148),Z2250,(R (R Z3235 u64 64) u191 191),(R (R (R Z996 u4 4) u28 28) u148 148)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2432 u103 103),Z3939,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u122 Z1334 122),(R (R Z2456 u64 64) u176 176),Z3948⟩,⟨Z483,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2676,Z4106⟩,⟨Z770,Z2022,Z2892,Z770⟩,⟨Z1002,Z2260,(R (R Z3259 u123 123) u125 125),Z1002⟩⟩,⟨⟨Z184,Z1421,(R u57 Z2490 57),Z3974⟩,⟨(R (R (R Z569 u11 11) u28 28) u140 140),Z1750,(R u101 Z2729 101),Z4142⟩,⟨Z799,(R u57 Z2070 57),(R u57 Z2925 57),Z799⟩,⟨(R (R Z1075 u69 69) u93 93),Z2332,Z3324,(R (R Z1075 u69 69) u93 93)⟩⟩,⟨⟨(R u71 Z330 71),(R (R u29 Z1472 29) u157 157),(R (R Z2616 u19 19) u179 179),Z3998⟩,⟨Z595,(R (R (R Z1842 u4 4) u35 35) u164 164),Z2791,Z4163⟩,⟨(R u86 Z895 86),Z2201,(R u57 Z3010 57),(R u86 Z895 86)⟩,⟨(R u71 Z1174 71),Z2365,Z3666,(R u71 Z1174 71)⟩⟩,⟨⟨Z440,(R u29 Z1566 29),(R u60 Z2652 60),Z4043⟩,⟨Z693,(R u101 Z1892 101),Z2841,Z693⟩,⟨Z952,Z2232,(R (R (R Z3180 u58 58) u64 64) u190 190),Z952⟩,⟨(R u86 Z1223 86),(R (R Z2406 u15 15) u39 39),(R u3 Z3905 3),(R u86 Z1223 86)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z1363 u19 19) u28 28) u155 155),Z2465,Z3954⟩,⟨Z492,Z1641,Z2683,Z4110⟩,⟨(R (R Z780 u8 8) u15 15),Z2049,Z2906,(R (R Z780 u8 8) u15 15)⟩,⟨Z1011,(R Z2270 u124 124),Z3292,Z1011⟩⟩,⟨⟨(R Z188 u67 67),Z1426,Z2547,Z3979⟩,⟨Z574,Z1754,Z2753,Z4147⟩,⟨Z803,Z2126,(R (R (R u57 Z2929 57) u58 58) u185 185),Z803⟩,⟨(R (R u86 Z1124 86) u94 94),Z2342,Z3472,(R (R u86 Z1124 86) u94 94)⟩⟩,⟨⟨(R u71 Z364 71),(R u29 Z1504 29),Z2630,Z4025⟩,⟨Z599,Z1852,(R u86 Z2795 86),Z599⟩,⟨(R u86 Z903 86),(R (R Z2219 u105 105) u123 123),(R u57 Z3014 57),(R u86 Z903 86)⟩,⟨(R (R (R Z1205 u8 8) u22 22) u23 23),Z2369,Z3746,(R (R (R Z1205 u8 8) u22 22) u23 23)⟩⟩,⟨⟨Z459,Z1588,Z2657,Z4048⟩,⟨(R Z702 u94 94),(R u37 Z1911 37),(R Z2858 u103 103),(R Z702 u94 94)⟩,⟨(R Z964 u67 67),Z2236,(R u122 Z3196 122),(R Z964 u67 67)⟩,⟨Z1227,Z2415,(R u3 Z3923 3),Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1373,Z2475,Z3960⟩,⟨Z526,(R Z1654 u94 94),Z2692,Z4133⟩,⟨Z788,Z2055,Z2910,Z788⟩,⟨Z1020,(R u37 Z2281 37),Z3299,Z1020⟩⟩,⟨⟨(R u86 Z287 86),Z1434,(R (R Z2562 u58 58) u178 178),Z3987⟩,⟨Z579,(R Z1761 u97 97),Z2764,Z4152⟩,⟨(R u65 Z843 65),(R (R Z2141 u58 58) u170 170),(R u122 (R u121 Z2980 121) 122),(R u65 Z843 65)⟩,⟨(R (R u86 Z1128 86) u94 94),Z2348,Z3546,(R (R u86 Z1128 86) u94 94)⟩⟩,⟨⟨(R u71 Z368 71),Z1512,(R Z2643 u113 113),Z4029⟩,⟨Z638,Z1861,Z2806,Z638⟩,⟨(R u86 Z908 86),Z2223,(R u57 Z3111 57),(R u86 Z908 86)⟩,⟨(R u86 Z1212 86),Z2375,Z3820,(R u86 Z1212 86)⟩⟩,⟨⟨Z470,(R Z1600 u93 93),(R u60 Z2661 60),Z4071⟩,⟨(R u71 Z740 71),(R u101 Z1934 101),(R (R Z2880 u64 64) u184 184),(R u71 Z740 71)⟩,⟨(R (R (R Z992 u19 19) u28 28) u148 148),(R u60 Z2240 60),(R (R Z3232 u64 64) u191 191),(R (R (R Z992 u19 19) u28 28) u148 148)⟩,⟨(R u57 (R u29 Z1248 29) 57),Z2424,(R u3 Z3931 3),(R u57 (R u29 Z1248 29) 57)⟩⟩⟩,⟨⟨⟨Z179,(R (R Z1390 u89 89) u123 123),Z2484,Z3968⟩,⟨Z538,(R Z1658 u94 94),(R u37 Z2703 37),Z4138⟩,⟨Z795,(R Z2059 u103 103),(R u57 Z2921 57),Z795⟩,⟨(R (R (R (R Z1046 u5 5) u17 17) u22 22) u23 23),(R u101 Z2317 101),Z3306,(R (R (R (R Z1046 u5 5) u17 17) u22 22) u23 23)⟩⟩,⟨⟨(R u86 Z293 86),(R u29 Z1450 29),(R u122 Z2587 122),Z3993⟩,⟨Z591,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2781,Z4157⟩,⟨Z879,(R (R Z2191 u35 35) u171 171),(R u60 (R u57 Z3000 57) 60),Z879⟩,⟨(R u71 Z1167 71),Z2356,Z3635,(R u71 Z1167 71)⟩⟩,⟨⟨(R u65 Z415 65),Z1553,Z2648,Z4035⟩,⟨Z664,Z1869,Z2834,Z664⟩,⟨Z945,Z2227,(R u57 (R u29 Z3118 29) 57),Z945⟩,⟨(R u86 Z1219 86),Z2382,(R u3 Z3895 3),(R u86 Z1219 86)⟩⟩,⟨⟨Z479,Z1614,(R u60 Z2665 60),Z4075⟩,⟨(R u71 Z748 71),(R u101 Z1938 101),Z2886,(R u71 Z748 71)⟩,⟨Z997,Z2253,(R (R Z3236 u64 64) u191 191),Z997⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2434 u103 103),Z3940,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479550 ok2479550)
