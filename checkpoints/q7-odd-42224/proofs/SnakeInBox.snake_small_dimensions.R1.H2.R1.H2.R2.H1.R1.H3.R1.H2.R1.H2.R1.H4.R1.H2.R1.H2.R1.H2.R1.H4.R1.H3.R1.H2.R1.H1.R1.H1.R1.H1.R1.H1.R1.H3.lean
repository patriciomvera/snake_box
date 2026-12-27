import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2468319 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 34638307680295) (lf 9445818464107209818288) (lf 141839281831940)) (node (lf 1499287) (lf 69823216672815) (lf 9445881521099733975230) (lf 1499287)) (node (lf 55528894275589) (lf 8389369885) (lf 3178821) (lf 55528894275589)) (node (lf 4228259887) (lf 7047258153) (lf 1376296) (lf 4228259887))) (node (node (lf 13221798021) (lf 106115288703145) (lf 974951) (lf 13221798021)) (node (lf 1286173) (lf 9445602264933327044768) (lf 3482023) (lf 1286173)) (node (lf 6641602578041397330052) (lf 6376103969) (lf 3391845) (lf 6641602578041397330052)) (node (lf 62126769446959) (lf 68726792478821) (lf 131953610063926) (lf 62126769446959))) (node (node (lf 3288604689) (lf 12550840477) (lf 8523833435) (lf 3288604689)) (node (lf 12819095703) (lf 7315628109) (lf 3326231) (lf 12819095703)) (node (lf 1035923583082487970) (lf 15504007331) (lf 3375481) (lf 1035923583082487970)) (node (lf 97318390276241) (lf 139104127639781) (lf 2080894) (lf 97318390276241))) (node (node (lf 1220629) (lf 1135012671697289372) (lf 208915598884972) (lf 1220629)) (node (lf 11208532131) (lf 14899789974) (lf 3424565) (lf 11208532131)) (node (lf 8560118005452542083208) (lf 61029942616103) (lf 3359103) (lf 8560118005452542083208)) (node (lf 12148170915) (lf 13503584177088541573166) (lf 12148170915) (lf 12148170915)))) (node (node (node (lf 10872832132) (lf 11437512780695877238806) (lf 974947) (lf 10872832132)) (node (lf 12416360585) (lf 106115691372719) (lf 141304358904001) (lf 12416360585)) (node (lf 99517413499043) (lf 16980353229) (lf 3342663) (lf 99517413499043)) (node (lf 7449600047) (lf 132506789404841) (lf 138550008840236) (lf 7449600047))) (node (node (lf 11342520453) (lf 11584834533905444192282) (lf 7986798647) (lf 11342520453)) (node (lf 10478164982626875768844) (lf 15369543813) (lf 3326217) (lf 10478164982626875768844)) (node (lf 56628003282983) (lf 6241787937) (lf 3539303) (lf 56628003282983)) (node (lf 35737416605713) (lf 62129722662957) (lf 126456320278586) (lf 35737416605713))) (node (node (lf 11879456905) (lf 16980074653) (lf 17114833147) (lf 11879456905)) (node (lf 4362346527) (lf 15906611405) (lf 3522845) (lf 4362346527)) (node (lf 57727112241189) (lf 13134568226422340206660) (lf 3473785) (lf 57727112241189)) (node (lf 132503030800529) (lf 132507057823917) (lf 138554572243056) (lf 132503030800529))) (node (node (lf 12147925139) (lf 35738356244527) (lf 16980599005) (lf 12147925139)) (node (lf 8338730055520019054755) (lf 6241869851) (lf 3359031) (lf 8338730055520019054755)) (node (lf 10994736874783114616866) (lf 108203214782563847118569510) (lf 98966515908636) (lf 10994736874783114616866)) (node (lf 12282388627) (lf 140203907735783) (lf 12282388627) (lf 12282388627)))) (node (node (node (lf 2483200005) (lf 9076653869361651925142) (lf 811059) (lf 2483200005)) (node (lf 101165808402568) (lf 140200686117023) (lf 3162371) (lf 101165808402568)) (node (lf 125905692598437) (lf 1826911) (lf 3342667) (lf 125905692598437)) (node (lf 11745452199) (lf 7449960491) (lf 1474612) (lf 11745452199))) (node (node (lf 148437157003280) (lf 11585104749883086422042) (lf 2023655) (lf 148437157003280)) (node (lf 2080595991) (lf 1884359) (lf 3260687) (lf 2080595991)) (node (lf 100616656707747) (lf 7181475939) (lf 3244399) (lf 100616656707747)) (node (lf 62126769446953) (lf 68726792429645) (lf 125357211287616) (lf 62126769446953))) (node (node (lf 1204243) (lf 12953428125) (lf 17114816747) (lf 1204243)) (node (lf 12953329823) (lf 132505178579089) (lf 3424553) (lf 12953329823)) (node (lf 10920940888539839889416) (lf 13134568226422339960868) (lf 3219847) (lf 10920940888539839889416)) (node (lf 3959857203) (lf 139104127590573) (lf 3959857203) (lf 3959857203))) (node (node (lf 1220741) (lf 35738356211743) (lf 14093884496544902529086) (lf 1220741)) (node (lf 29140078338083) (lf 16846151899) (lf 3522875) (lf 29140078338083)) (node (lf 1053937981860438178) (lf 1908841) (lf 1277980) (lf 1053937981860438178)) (node (lf 1482805) (lf 1144045712696983726) (lf 1482805) (lf 1482805)))) (node (node (node (lf 11074084997) (lf 101717107974313) (lf 2056371) (lf 11074084997)) (node (lf 50031738724379) (lf 35738356162593) (lf 3260675) (lf 50031738724379)) (node (lf 99517413499013) (lf 17114587355) (lf 3490145) (lf 99517413499013)) (node (lf 16040583343) (lf 9224444023324234498218) (lf 102266795671606) (lf 16040583343))) (node (node (lf 11678236816) (lf 12953542829) (lf 8523849851) (lf 11678236816)) (node (lf 10805829783) (lf 1925339) (lf 3178773) (lf 10805829783)) (node (lf 127005875314855) (lf 15504023779) (lf 3457393) (lf 127005875314855)) (node (lf 106114751783081) (lf 110016382146554406048989228) (lf 1867876) (lf 106114751783081))) (node (node (lf 1812127763) (lf 16980025517) (lf 16846119099) (lf 1812127763)) (node (lf 2617548835) (lf 1605780) (lf 3391789) (lf 2617548835)) (node (lf 128104447385737) (lf 1044961022799544484) (lf 3441021) (lf 128104447385737)) (node (lf 3691405347) (lf 69826572574823) (lf 3691405347) (lf 3691405347))) (node (node (lf 12282159251) (lf 34638576148527) (lf 141304358985951) (lf 12282159251)) (node (lf 29139809902597) (lf 8389369947) (lf 3440961) (lf 29139809902597)) (node (lf 59926403964965) (lf 7584161895) (lf 98967321215016) (lf 59926403964965)) (node (lf 169328347742228) (lf 13577312604388730732592) (lf 169328347742228) (lf 169328347742228))))) (node (node (node (node (lf 1204357) (lf 11437260579116744491030) (lf 9445818464106941382832) (lf 1204357)) (node (lf 12282159251) (lf 69823216672799) (lf 9408965512754617893054) (lf 12282159251)) (node (lf 95119098552483) (lf 68725718491165) (lf 3195205) (lf 95119098552483)) (node (lf 7449485359) (lf 7584161833) (lf 126455112319016) (lf 7449485359))) (node (node (lf 1122313) (lf 12953526453) (lf 974903) (lf 1122313)) (node (lf 18143888236565) (lf 1613893) (lf 3547567) (lf 18143888236565)) (node (lf 1368103) (lf 778273) (lf 3424613) (lf 1368103)) (node (lf 35737416605737) (lf 59930565189677) (lf 138550679928886) (lf 35737416605737))) (node (node (lf 5436219409) (lf 16980074677) (lf 8523833403) (lf 5436219409)) (node (lf 14966841503) (lf 15906513101) (lf 3244315) (lf 14966841503)) (node (lf 1035927981531652258) (lf 1876069) (lf 3408249) (lf 1035927981531652258)) (node (lf 132503030833321) (lf 130307900350637) (lf 126459138850916) (lf 132503030833321))) (node (node (lf 29139004465171) (lf 1135009372759752860) (lf 208915598884956) (lf 29139004465171)) (node (lf 11476967587) (lf 16510599318) (lf 3473717) (lf 11476967587)) (node (lf 8560118009301034123400) (lf 108203214782563847118798918) (lf 3383707) (lf 8560118009301034123400)) (node (lf 12148170899) (lf 13503584176538450182190) (lf 12148170899) (lf 12148170899)))) (node (node (node (lf 1409359877) (lf 11437512784544503480342) (lf 974899) (lf 1409359877)) (node (lf 87970997764232) (lf 106115691372703) (lf 141304224686273) (lf 87970997764232)) (node (lf 125905692565667) (lf 14832738461) (lf 3195211) (lf 125905692565667)) (node (lf 11879702695) (lf 132506789388457) (lf 100067638165556) (lf 11879702695))) (node (node (lf 11342585993) (lf 11585104751532957909034) (lf 17114783975) (lf 11342585993)) (node (lf 1302559) (lf 125358017388676) (lf 3162383) (lf 1302559)) (node (lf 56628540153895) (lf 1585318752055590944) (lf 3441003) (lf 56628540153895)) (node (lf 62126769446957) (lf 68727060930637) (lf 131953878499386) (lf 62126769446957))) (node (node (lf 14026940553) (lf 12953493677) (lf 16980599019) (lf 14026940553)) (node (lf 2214830097) (lf 1712209) (lf 3391779) (lf 2214830097)) (node (lf 57727649128487) (lf 13134568226422340206628) (lf 3506553) (lf 57727649128487)) (node (lf 132504104607889) (lf 139104396091597) (lf 139654889193596) (lf 132504104607889))) (node (node (lf 1220755) (lf 35738356244511) (lf 1153060609606910172) (lf 1220755)) (node (lf 1351717) (lf 6376087579) (lf 3408183) (lf 1351717)) (node (lf 102815948431523) (lf 128108608413863) (lf 100066027552796) (lf 102815948431523)) (node (lf 12550824099) (lf 140203907735727) (lf 12550824099) (lf 12550824099)))) (node (node (node (lf 4630683653) (lf 9076626847213796245654) (lf 13651140118577370775602) (lf 4630683653)) (node (lf 101165808386184) (lf 140200551833775) (lf 3195139) (lf 101165808386184)) (node (lf 99517145063557) (lf 8523604059) (lf 3211615) (lf 99517145063557)) (node (lf 12819226795) (lf 109412288176133265261609002) (lf 126455917625396) (lf 12819226795))) (node (node (lf 1302673) (lf 12819325099) (lf 16577781943) (lf 1302673)) (node (lf 4228112411) (lf 181426532859980) (lf 3293455) (lf 4228112411)) (node (lf 127004935774371) (lf 6778806307) (lf 3285391) (lf 127004935774371)) (node (lf 62126769446929) (lf 68726792429613) (lf 131954281152576) (lf 62126769446929))) (node (node (lf 1543675923) (lf 16980123821) (lf 17114816731) (lf 1543675923)) (node (lf 12953329821) (lf 14027423888) (lf 3457321) (lf 12953329821)) (node (lf 10920940892388331929608) (lf 130307497435301) (lf 3375485) (lf 10920940892388331929608)) (node (lf 3557187619) (lf 9298240007368015970476) (lf 3557187619) (lf 3557187619))) (node (node (lf 1482901) (lf 69823350956087) (lf 14093884496544902398014) (lf 1482901)) (node (lf 55528894275619) (lf 14967070875) (lf 3350935) (lf 55528894275619)) (node (lf 1417261) (lf 62129454243941) (lf 126454307012636) (lf 1417261)) (node (lf 169328347856932) (lf 1974385) (lf 169328347856932) (lf 169328347856932)))) (node (node (node (lf 13221568645) (lf 12416639157) (lf 137455464104114) (lf 13221568645)) (node (lf 10404368998033204142098) (lf 175926223028272) (lf 3293443) (lf 10404368998033204142098)) (node (lf 125906229502117) (lf 140202699612319) (lf 3514795) (lf 125906229502117)) (node (lf 35737416622125) (lf 1941613) (lf 105565330604086) (lf 35737416622125))) (node (node (lf 3288473613) (lf 12953542813) (lf 8389615723) (lf 3288473613)) (node (lf 12819112095) (lf 15705260236) (lf 3326229) (lf 12819112095)) (node (lf 127005875298467) (lf 15772459235) (lf 3482023) (lf 127005875298467)) (node (lf 132503030849705) (lf 132507057873125) (lf 1884262) (lf 132503030849705))) (node (node (lf 12013723795) (lf 16980025501) (lf 2072701) (lf 12013723795)) (node (lf 2885984291) (lf 14765555860) (lf 3178801) (lf 2885984291)) (node (lf 6789194545579406164104) (lf 1062975421309026468) (lf 3473789) (lf 6789194545579406164104)) (node (lf 3691405331) (lf 62129856897071) (lf 3691405331) (lf 3691405331))) (node (node (lf 1237139) (lf 34638576148511) (lf 140204578693311) (lf 1237139)) (node (lf 55528894308389) (lf 6241869853) (lf 3506497) (lf 55528894308389)) (node (lf 11068532859376786243596) (lf 7047274537) (lf 100066832859176) (lf 11068532859376786243596)) (node (lf 12148056213) (lf 9445818464107210014928) (lf 12148056213) (lf 12148056213))))) (node (node (node (node (lf 1335429) (lf 11437512784544503578662) (lf 9445818463007429755056) (lf 1335429)) (node (lf 12416376981) (lf 106115691405495) (lf 141304359002353) (lf 12416376981)) (node (lf 99517145063587) (lf 16980353243) (lf 3227973) (lf 99517145063587)) (node (lf 7449468971) (lf 132506789404901) (lf 138549740404776) (lf 7449468971))) (node (node (lf 145136608681988) (lf 12416622761) (lf 8523800679) (lf 145136608681988)) (node (lf 51129505521691) (lf 178125984538628) (lf 3211529) (lf 51129505521691)) (node (lf 30239321546787) (lf 761937) (lf 3457381) (lf 30239321546787)) (node (lf 26941055115281) (lf 68726792478765) (lf 105565599039546) (lf 26941055115281))) (node (node (lf 82209907429036952849055752) (lf 12550774941) (lf 8255266875) (lf 82209907429036952849055752)) (node (lf 8191210140627843104918) (lf 14832738501) (lf 3326235) (lf 8191210140627843104918)) (node (lf 1384489) (lf 59930162520101) (lf 3424633) (lf 1384489)) (node (lf 106114751733905) (lf 139104396091621) (lf 139653278580836) (lf 106114751733905))) (node (node (lf 29139004465157) (lf 1564735) (lf 1711436586065690716) (lf 29139004465157)) (node (lf 12013854883) (lf 16510402710) (lf 3506485) (lf 12013854883)) (node (lf 8560118009301034107016) (lf 108203214782563847118798886) (lf 3539327) (lf 8560118009301034107016)) (node (lf 12550856883) (lf 132507192090855) (lf 12550856883) (lf 12550856883)))) (node (node (node (lf 2483101701) (lf 7010591510958326464662) (lf 1007715) (lf 2483101701)) (node (lf 101165808402580) (lf 140200686117047) (lf 141304291885248) (lf 101165808402580)) (node (lf 125906229436579) (lf 16980353181) (lf 3244363) (lf 125906229436579)) (node (lf 12819243183) (lf 7449976939) (lf 102266661453876) (lf 12819243183))) (node (node (lf 92368641532036) (lf 11585104751532957909018) (lf 2089207) (lf 92368641532036)) (node (lf 2214846491) (lf 1630279) (lf 3211535) (lf 2214846491)) (node (lf 56628540203047) (lf 1859683) (lf 3309933) (lf 56628540203047)) (node (lf 62125695672337) (lf 68727060930605) (lf 138550948364346) (lf 62125695672337))) (node (node (lf 11879587985) (lf 12953493661) (lf 16980599003) (lf 11879587985)) (node (lf 4362346525) (lf 7583965261) (lf 3227943) (lf 4362346525)) (node (lf 10920688686960707141640) (lf 13134550210374361710628) (lf 3539321) (lf 10920688686960707141640)) (node (lf 1466419) (lf 139104396091565) (lf 1466419) (lf 1466419))) (node (node (lf 1286293) (lf 69823350956091) (lf 2089087) (lf 1286293)) (node (lf 29139809902627) (lf 14967087323) (lf 3522871) (lf 29139809902627)) (node (lf 129205167038635) (lf 131407143297191) (lf 102265050841116) (lf 129205167038635)) (node (lf 12550824083) (lf 140203773485287) (lf 12550824083) (lf 12550824083)))) (node (node (node (lf 4630814725) (lf 9076653869361651826838) (lf 2023651) (lf 4630814725)) (node (lf 32437673631771) (lf 140200551833759) (lf 3227907) (lf 32437673631771)) (node (lf 125906229469349) (lf 8523603999) (lf 3318163) (lf 125906229469349)) (node (lf 16040452267) (lf 16040960235) (lf 138550545711156) (lf 16040452267))) (node (node (lf 1433745) (lf 12550824107) (lf 2023607) (lf 1433745)) (node (lf 4228112407) (lf 1794253) (lf 3326223) (lf 4228112407)) (node (lf 100617059377319) (lf 7181492323) (lf 3309935) (lf 100617059377319)) (node (lf 91882494582086001678942224) (lf 59930162339885) (lf 138551351017536) (lf 91882494582086001678942224))) (node (node (lf 1812111379) (lf 16980123805) (lf 17114816699) (lf 1812111379)) (node (lf 12953329809) (lf 1802436) (lf 3522857) (lf 12953329809)) (node (lf 10920940892388331913224) (lf 1062977070778040516) (lf 3391869) (lf 10920940892388331913224)) (node (lf 3557187603) (lf 1957999) (lf 3557187603) (lf 3557187603))) (node (node (lf 1237015) (lf 69823350956079) (lf 14093884496544365527102) (lf 1237015)) (node (lf 29140078370853) (lf 1126021967399051418) (lf 3375425) (lf 29140078370853)) (node (lf 26941055131685) (lf 7047274597) (lf 138548935098396) (lf 26941055131685)) (node (lf 169328347856916) (lf 62129856946225) (lf 169328347856916) (lf 169328347856916)))) (node (node (node (lf 11074183301) (lf 12953526455) (lf 2023543) (lf 11074183301)) (node (lf 10404369013426501148690) (lf 175926223028256) (lf 3350935) (lf 10404369013426501148690)) (node (lf 125905692565637) (lf 139652943790238) (lf 3539297) (lf 125905692565637)) (node (lf 62125695688749) (lf 68727060930667) (lf 1490998) (lf 62125695688749))) (node (node (lf 3288473609) (lf 16980123835) (lf 8389615707) (lf 3288473609)) (node (lf 14966595743) (lf 7315497029) (lf 3211543) (lf 14966595743)) (node (lf 127005875364007) (lf 15369789603) (lf 3359091) (lf 127005875364007)) (node (lf 132504104607919) (lf 139104396091627) (lf 1966192) (lf 132504104607919))) (node (node (lf 12013756563) (lf 16979959965) (lf 68727732019293) (lf 12013756563)) (node (lf 2886000675) (lf 14765555860) (lf 3375413) (lf 2886000675)) (node (lf 8560118009301034123428) (lf 1062977070777794724) (lf 3506557) (lf 8560118009301034123428)) (node (lf 12282405043) (lf 69826438291503) (lf 12282405043) (lf 12282405043))) (node (node (lf 12282224791) (lf 69823216705591) (lf 9445881521099734106334) (lf 12282224791)) (node (lf 29140078338053) (lf 68725718605853) (lf 3522881) (lf 29140078338053)) (node (lf 3288719403) (lf 7584161893) (lf 102265856147496) (lf 3288719403)) (node (lf 828761849185206420) (lf 9445818464107210014896) (lf 828761849185206420) (lf 828761849185206420))))) (node (node (node (node (lf 1335443) (lf 11437512784544503578646) (lf 1007735) (lf 1335443)) (node (lf 10805764233) (lf 140200686117051) (lf 141304359002305) (lf 10805764233)) (node (lf 125905424130211) (lf 14832853149) (lf 3293509) (lf 125905424130211)) (node (lf 7449468967) (lf 128108608659625) (lf 1409068) (lf 7449468967))) (node (node (lf 145138219294724) (lf 12953526441) (lf 8523800631) (lf 145138219294724)) (node (lf 10478164982626875817996) (lf 15369609413) (lf 3227913) (lf 10478164982626875817996)) (node (lf 30239724216359) (lf 761889) (lf 3359079) (lf 30239724216359)) (node (lf 62125695672361) (lf 68727060930661) (lf 1523770) (lf 62125695672361))) (node (node (lf 10805715081) (lf 16980074669) (lf 8255135803) (lf 10805715081)) (node (lf 1318945) (lf 15906480325) (lf 3391773) (lf 1318945)) (node (lf 26940786663461) (lf 59930430971941) (lf 3449251) (lf 26940786663461)) (node (lf 132504104607913) (lf 132507057823949) (lf 138553901154406) (lf 132504104607913))) (node (node (lf 1243008891726479364) (lf 35738356244535) (lf 208915598770268) (lf 1243008891726479364)) (node (lf 12013887651) (lf 6376104027) (lf 3522869) (lf 12013887651)) (node (lf 58827831877675) (lf 108203214755541699262988326) (lf 92369446043676) (lf 58827831877675)) (node (lf 12282388643) (lf 140203907735787) (lf 12282388643) (lf 12282388643)))) (node (node (node (lf 4630585349) (lf 9076653869361651925158) (lf 1007667) (lf 4630585349)) (node (lf 101165137297544) (lf 140200686117039) (lf 141304291786944) (lf 101165137297544)) (node (lf 99517413531813) (lf 1135028616763637916) (lf 3293515) (lf 99517413531813)) (node (lf 16040468655) (lf 7315742763) (lf 105565196386356) (lf 16040468655))) (node (node (lf 24740957921293) (lf 11585104751532957843482) (lf 17114783927) (lf 24740957921293)) (node (lf 2214846487) (lf 2670663) (lf 3244303) (lf 2214846487)) (node (lf 10847144907794660253730) (lf 6913040483) (lf 3211631) (lf 10847144907794660253730)) (node (lf 35737416572945) (lf 62129722466349) (lf 1572928) (lf 35737416572945))) (node (node (lf 14027202705) (lf 16980123829) (lf 16980598971) (lf 14027202705)) (node (lf 4362346513) (lf 7583965201) (lf 3408169) (lf 4362346513)) (node (lf 10920940892388331929636) (lf 13134568224772871192612) (lf 3187075) (lf 10920940892388331929636)) (node (lf 3691421747) (lf 139104127590605) (lf 3691421747) (lf 3691421747))) (node (node (lf 12147925125) (lf 35738356211759) (lf 14093884496544902529118) (lf 12147925125)) (node (lf 55528088969251) (lf 16846135515) (lf 3359035) (lf 55528088969251)) (node (lf 837765199746654370) (lf 9076870068535266394278) (lf 105563585773596) (lf 837765199746654370)) (node (lf 6863008549520194945170) (lf 1144046262788374702) (lf 6863008549520194945170) (lf 6863008549520194945170)))) (node (node (node (lf 10000343173) (lf 9076653868811560468630) (lf 2023603) (lf 10000343173)) (node (lf 32437539397651) (lf 7084410014100092207262) (lf 3252619) (lf 32437539397651)) (node (lf 125905424130181) (lf 1576329145188302878) (lf 3342687) (lf 125905424130181)) (node (lf 12819226791) (lf 16040943787) (lf 139650057355316) (lf 12819226791))) (node (node (lf 1433759) (lf 12953542837) (lf 25233899624) (lf 1433759)) (node (lf 6375596055) (lf 1925325) (lf 3457297) (lf 6375596055)) (node (lf 127005338443943) (lf 13060772241828668530722) (lf 3441009) (lf 127005338443943)) (node (lf 97318524526761) (lf 68726792233005) (lf 139650862661696) (lf 97318524526761))) (node (node (lf 5570207763) (lf 12148121757) (lf 16846250171) (lf 5570207763)) (node (lf 864779649745649808) (lf 1802388) (lf 3309867) (lf 864779649745649808)) (node (lf 101716168335497) (lf 1062977070778040484) (lf 3416479) (lf 101716168335497)) (node (lf 3959873587) (lf 62129856929895) (lf 3959873587) (lf 3959873587))) (node (node (lf 152834129715218) (lf 69823350956063) (lf 14093884494345342271550) (lf 152834129715218)) (node (lf 55528357437477) (lf 1810525) (lf 3408193) (lf 55528357437477)) (node (lf 59926672416811) (lf 57731273498665) (lf 139648446742556) (lf 59926672416811)) (node (lf 1387137825643986964) (lf 13577312605488510992432) (lf 1387137825643986964) (lf 1387137825643986964)))) (node (node (node (lf 13221666949) (lf 12416639145) (lf 1040503) (lf 13221666949)) (node (lf 837756402579759250) (lf 175926222913568) (lf 3449251) (lf 837756402579759250)) (node (lf 125906229436549) (lf 778333) (lf 3309923) (lf 125906229436549)) (node (lf 35737416622121) (lf 62129722712109) (lf 126456051843126) (lf 35737416622121))) (node (node (lf 5435957257) (lf 12550840493) (lf 8389615675) (lf 5435957257)) (node (lf 14966579355) (lf 5167947789) (lf 3277079) (lf 14966579355)) (node (lf 819750800968704162) (lf 15772475619) (lf 3252619) (lf 819750800968704162)) (node (lf 106114751766697) (lf 132507057873069) (lf 2064508) (lf 106114751766697))) (node (node (lf 801725406134829203) (lf 864793395117523100) (lf 1711436586065690716) (lf 801725406134829203)) (node (lf 87650737709102135901454371) (lf 16510599366) (lf 3391797) (lf 87650737709102135901454371)) (node (lf 8560081976655523119240) (lf 1892455) (lf 3539325) (lf 8560081976655523119240)) (node (lf 12550840499) (lf 13503521126143666995246) (lf 12550840499) (lf 12550840499))) (node (node (lf 1302679) (lf 69823216705583) (lf 9445881521099734106302) (lf 1302679)) (node (lf 55528894341157) (lf 8389369933) (lf 3547567) (lf 55528894341157)) (node (lf 3288719399) (lf 62129454227497) (lf 105564391079976) (lf 3288719399)) (node (lf 1499191) (lf 8892402629997261095088) (lf 1499191) (lf 1499191))))))
set_option maxRecDepth 524288 in
private def p2468319 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xb5a332c21d0512083c108813d0cc91b061d186c08d0310d434046cb83ce07a400444cf81ee069c1d484ce8d9307640ed8492896f003c01282a5096e129228dc51b08cd156e13d83b30bd2156c23046c788c21b162ff81f28d8717fc318427b8766153a04dc22b045a0e3c04d84c50a2109e613d82790935181619c86048d830cc42a746bf86221a5a056c26b015a0a7235ec1870306053a056c0ad04591aee0c183de86671434199849684eb067c13a829a8d7310cc1a0813b06dd1ade13686968a5b09f423843b987720acc29646b5881210da359c3c508d51ac61e782ba8507108c2c5428185060a04256468d84ca1a32357c1d104591ab6066829c801b053c00681528d5709b429c465187aa0dba306c60d0539193631481f28c4f17f413685638c520a722abc27504ee126a2a8c32f06ee0d2a2a7c0f7069514fe221826d0536183429dc42507b211c21b3c42902560ddc19783668a2f131428b44d786220ab417041698722000600084d702d114e60d1829a8a67059c1ef452b834e0fe20afc427040902260af808902b9055e0d0839d0c35022e091820900ea022c0ab808c8a3f137c275451585c20b8c21882b08a1f0cec20d450783da07ac004450383a6075424b44ff839e081a279c1cf0409065e2268196898b13cc26244c189e6130225dc4f3097512a627984a88567145415940318a2a00c2000c5150001135628a8506893314cc24c44cd8a7e1332265c5510c99124e2a88492896f154428144ab8a9e12aa259c4ff09a9037e2ab80de808b14ec02244af8a7614e21c9c52b07250cde28f83368567143c15940df8996037a022c4b7008900c62598030895712ac018449b895e00c2000c49b0001126624c80008a8f1084312452f8842189a1edc42907b5142e1ba8546832b075c328416b832a05aa1b2c32f06c912c625880308927124c00044f189fe13c2277c56309dd0636026818c898710441a544138ac6104a24ac09b0002125426143df85660f7c28585510a5d1aa630b854085df0bbc17684808d4f0e0c32c46a5887219642ec845e81cb039420d46a38862184a350c43908c5008e011808a896314cc258469f839e19d234ec07b05c50bce21c82f285130a2c14480388ad708ec2b5469b839e182a34cc58106f616ea315c1c50c5513861c18436872f01d417142f389c20bcc231417180ea0c44171416b872e05c2074c16b01d11a5e21c84728923153c24880008a0b14fc28244a78a7e129a34ac42b0682106a349c3cb08d51a4621f868f8602118a288c511056517d62fa829c8d1b048c10b44cf865e0ddc33584cf06950bd60e78208832f0c1417a40bb842608440cb80ba8d17099410b46898a4a0d2a317c1cf03e507de07d81f68ba7174c01845258c5e1492343c4f7053912b625680308c6f11242e044d38c6e134a250c4a109a51a1609c820e89a313440aa45f1870a0d5a268c5f109a11a0e04182128a1b143415944cf8c0e133a340c08105c919fe04082108cfb0e1c1ab467b83a2182a33cc339070e198233bc081042519d6214812b040919c60d583ad0ce119ce1c3815c8ce310fc13384610bf20a6a337c34b0cdb1034230466b86ee04ac0a746698baa07ca25cc00100ce12442a784b88ccf045c15483588ccb01f401c466384e60a6a330c10706ad15862b0856309b9197e0dd80388cbb0eec19d83548cb701c416c463b889218ea0dec1cb037a00e232cc41f086d151e197834a88ef10e423042f38a8e156205fc0bf05e60c7223ac477080e11d232bc44304551956205840f08e5194e1a685eb8bd607ca328c42704fa081a327c40f08c5193628582b28b6f09f42db464b80da192618682d685d70bac174832a8c5b18e4316464782c603840b24645850a0842321c42d05c919062ea84368c7f0ce41aa463d87a20d5a263c557098d0b1e16382c508d518ee1f4847e8c73149421b86378942152231ac43907661182319c4fd053d18c621f84628c5f14ec2ad41318262079c10941f7839e07da316c32f06ea0d32264c4c90512175e20b8214831b063405dc0bb00711326144820c8947128c26445218bae1482315c1b90071181e2ab852089fb13f4303843689b3155c26c462989be13da313c375086d18961bc84368c4701ac00445238a8e148a310c5810b720e2c2de461f844608942bf461d84fa11ca30dc031056612b42a8850a8c3317d4103451b8bf20a7a28cc51b0a31183630685608c2313f4308847289db128c27646178ac6158230ac44f083515162a385448c270ce41c3836e8c23128c2b2460f82560d92306c56309e9139e25184e68a7b01ac16b44138a7a104a25ac42906ca1044104449d8062127425a460b81ea07ca304c0ff03e5181e251854c8c0b0f2408d83568c070f241ab460181f607ca2ffc49f0ab117f60e881f48bf70a742fcc4f70aab155c2aa45f789d21502293c5630a4d17d627a84e98ac613a22f9c29d0a8a17c62a384f88bdf000401884930aa212b224bc001092b125c24a45ed869617ae27185e98a7614922f3c1d103e517960e781f48bc7128c27e4297806600d414b45e180020acc24a853f0a19127e24f84e08bbf10fc23045dd88c2176e21b85d98aaa175e2ab85428bab150c26fc55709bd174e255854f09b517461c4813902c5173e0958365082208121edc12d07b60d922e6c1ab0535) (q (ReplayFast.packedGroup 6 0xc86190829c88f70f2c15d447983460a7a224c54d0a86178c2aa86a10b0a16b43558588883b1b4420e427784ee197a20ec72b03e502462198090881718a42f340bf83fa044c155405f83d2020c05f805e8427112c370401b8842108c00d859f027f0ac4340401b8846167409f8139083a020410f85d70426079c040801b001104fe09f8580842f0154345413f8846167409f876b083a0a3410e8081020604f404080170d9504fe203840b042e04fc2d8838101f611242da81f30ca6127c151855908c60bdc18086f90add112610b813f0b6203ec1c084230b361dac32982a308920b64038806b00121b2c34a413f842e04fc23c8571081616e42df80fb0d8a19ca23cc06d0ec6101c20585b90b7e03ec0f98653093e0a8c2ac86e705b904fe10b864b0ae2033409f876b081616e42de80fb0c7607cc132856285df192c2b84217883a1dac10b84230b39085e32d833901020b8c365841b08a211e423d82ef042e188a09ec21d0dd204f4264476b883e17023b4c21f0272083232dc2a90cb506e609c81b885df0b6416b82ef0ec11a263448460823b0aa408e835a8dd3035406880388c8b020432244ab871212aa027c04f05a518f6088863c80ff0234049807f0d1b00ac01c45d183921742329c4090816194a345c0c90dd106360148017011e063400e815a86db0f541b6868b08e9053614d868d02990e361c686ba89af01d426b40198272006436547678b7a0df42dc47658ec20d623b1c3810b711d8615382ba8ebf0cf420d47378e6e07ca326c3830b7902ae055831c827f19342dc40e181c204fa3aec3e906dd1a3e03a82e48c9b06c407d864c8c07044419c86028ce7101c34745ed8bda07ca05fc0bf05c50cce1998672803f0b5400f82d68d9f0b5416b82c70d9d1d6e025804f02c50bc6178841a85e70bcc0f9416d867e115c0b6454f8812153a1a5c37f0695153e1d4837f0a9d1936205864d053d0c2e2ba830b060e0aea3acc26d05391d5e133829a8eab033414f41b3819e06cc14f41a189de178c2aa822d053602b423182e9034117be06c85ee8ea70eac38f4751887e0eb4230472b8e5607e23a7c541086d1d360ee821b03f91d2e09481528cff10d433f474984ce1ab23a3c025094e126a3a2c0cf09391d0e2f1829a840704ac101415f83ae057a3a0c46d09191cfe21f85dc8e7b03ec0a8473b80a6082239cc0730da9142e28584e28c73198c2fc84768bef17dc21b45eb884217722a8c0fb0bd61542142c12305090dce1bc84210c720dca105c6290bc9080e105840b04051cde271849f0bd215643374085886604ec10b8085041d1cd602984b88e671044204820482e305c423940e9826603a2334c717039e19a2388c7110cb11cc60d885c882bf09f40af472f89be155432781f48e5b0a7c14e81f903e606bc2ab872b80ca140a394c3830a4615141a5840909c10b0e20182c307f9142e2f4850a8e4f127c2ac8634806300c429a472580420b62391c3bb06ad1c861d8871f85fe119a38ec439066211dc23183b105f2186a368c0f901da125a254c02509521422081c21d042103a60f58341020603a2328c4270da10efe091865082db05b41df83e507311c6e31b8719860a11aa0d0c1b30341173e21485ce8e2f108c21b45f1867217c22ebc4350bad1c0e1e287028d630f0435845f580de044c0fe45258bea13ca232c52508c91c562ff8466805b023404780470059105620a8356850b0a140f2820e86e703fc1d4837287af0d04099836e87270cc437940c184260304107416787ae059c1c9471385b20b5c15182f706921bd6292846685570b6416b82c5055500660ae801902c5045e08b816486e70cbc1b9834a8dd3033c14c822b01b605f42f7409183ce04ec1094017811a005c048404982ba01240b0468388721a3a2ebc1e90d050cce08b8107001108362eb820c866310ec1d08460842b0cc419941b9844e07140dc8289007201f410a42fd85fa1bd2332c1f903e6018c032840f03a6193c24b846105fa0c0c374450188661992248c4910a020a92388c5d908ed1c3e32781f28173024c05c808e899b133424d470d8a061c2231dc485085618ea385c40908220e0407d8669086d1c2603181f48e0f07cc208834c8e0b03cc24b4703870a18fa302c3850c091c061f2833f06dd136e210837b086d12ae0e183fc82af09bc138849d0956136c0ab82f905fe068428881b50dff10ec1d2846082af12ac26d846308ce10ec21e81570c360edc0da41578756055a37ec2f905fe132a37dc6070691051e0e785e309ce13b40a3829a8df301b416e46f785f21bd621e84628de7118c23082c105f214320a3c205028e07ca378c29b053e1b4c13780cf0c351b8e30386e28ddf06bc067829e8ddb10341a446eb898607ca374c3a10a190b6e15182da873b0e7437441a18342055c30d86e988761182373c2f708c51b9603982d88dc70a8c1a4421783ce10cc09d821686c714ec206836285c301d417046e1867e106a00dc07105b2006c04746df860a0b5a2a8c0fb0aa11b76066832a8db7073c300435d858a0d7236cc10b023a002236ac1fd05b2078c0f086d48daf01d4188851489a3134414f46d585520022369c2710cbf032414e44998412081424c80b5097e01da0e4c1c90cbd1b460e78273040d19160f286448c8319040fa46cf803e0aaa366c2d9058a) (ReplayFast.packedGroup 6 0x7b400442e788ee1a8416082e7071913fe17c83a5876e0e9428844f388ae143a1e3c3c706a90d8e21383628893185c274844887f709cc1fd43978036137426f86170d7e0e5a264c33b0e450aa6154807105b912f601080088963115c22c82d58ec20b52248c6db0a3e1a7a155c029055510a6160809a80df01bc08f81fc87fb0e1c1fe4397884e0e5a170c42905c111161d3872882cf0e7c0b3436588520d9221ac43509210e5e218839682e3006c0b840b9884a02e2055c2250155059e222816686cb0ddc1b241b9886606e2248c21d0c8912361c2860288e7006c27f4441803613ca20bc01b09c1020e21a808287fb0ce431e41538706054a0dbc1b7007104be21a867681bb037409743bf8056024a1dcc2430b4d0dae219868486c713a430b815f077e11c2041c08305c50c8e07d80f5077106d62e981b486430cec1ab421788820c4c23941138c120ecc38a40bf802213fc02980be821b0e0438b40bf85360a742798041017b05fc2f740238046170205cc3d90a4e185c1b1406983c601a40fe406d8e4e1822026c33d0cc1008e2d78023009a167413983fd04e615c403685bf06461242055c073017d0136055810d044a01cc32582d7060a02e405e848d01ae105c0f0856905c600240438113009a056c158836b02c9035e1128216817b02f418e40bf83fa045405f40b9844a01cc049808d00520c8403d82028157164432580b904e615c406686ad0a4a13dc26f862f0bca0364030806300ca0b5c18282730d5a13d4274865100ea124c25e8515015601da05cc0230b39013604980b9009a035a191c5530abe185c2f183230d2d10560888414891b01ec28a417189d2185c0b884fe8893110c0ca86d708e5043608685ae840707840044147868207ac30a410d8b020434246814700461674139820307fb16fc1fdc0cd060212c2101c5910ae2080c2c1807305ae0bdc12082570891080e03982d7060e0b6416282f704061d8426484370b760dc432683bb07ca013e1fd804f07f91326139854d0a86178c2aa84c904821a84224829b0c0a1cc2264c2030992171a086c5810046051c2ce827305de04342bc85838ec610da086c59d04e6080c177865b0af210dc2c8807305ae0b6418287610d6216ec32684310be2084c08681e3001115e606685f2829b0c143b041478046051c0a68580899310e413984c8829b05342ce420b870210da0a6c2730af205340668061041515e60a684eb80da15c20a6c27305ae0bdc0a685be828f1604011859d04e60bbc0668525028e0a742a684f709be18bc0a48436872f13ac1cb84fe8aeb07b420d42e182560dec1b484b5055a0b821b2c12b06c9082e105829c8ae717cc21b4025801a00922b6c187040905360a3814c8407080c26d4569882e0b7a25fc0c90e8912c62fd86a084070dec139820287bb047c18ac10d0011080e2a684b30a82185c29384e9025619d410185cf03b619541ee831500ee12f425f86c9096206bc00645678e4a0aaa2abc21b0a7f0774039804689371bf42564023804617021b6c1d303aa12e20c6c1dd043e0634190c02900e607f408a82aa831b063410bc07303fa17d40828008831b01a403c808e827f0e9c2ee4023804604c609f81390866087c04085d70ed204c40c68008829b157c3504085881e10342f6405f836214fa011c5af004601cc063805f0b06008c0308579029a1614036807100d6159c00480cd0602079c042872f04ca1a1a0a6c05f0af2031c2c1843300460184036807100d6159c00480cd03ce0d0431386150af9017e01180730046031c02f814d06da10dc1b8806d00e215c406686cb042e0c842c9436d8c7601b42b4414d83ca053421b837100da15c42c88217819a085c190c06b00e210d404082e500120b8c18886b9010a0db4132860c842f171c2cf865e829b07942a685430c76178c273855500da01c40358575042e0024350808504ca0c840a642178b26155c2b9405f804601840638435010201b4038806b0d960024171831100be085c2b886ad09ea13dc30b84df08e6195422181f50b19085e132826d010a16a202fc61506820cf42c985730b86167c1c0854d086d008e2c0827b042e017c09f849b086e16443b180230cb61b2a24dc081086a19242b882e30b4e0334188844304da184414e4217842e09ee0ee8588842f153427385e300be085c06686ad053e09dc13a826d035e163413d849a842f017c2b485410c2e017c21a80810c960b8c18882170b1a1adc2ca42178a9a139c10b85a68ad3153427385690ada085e2fe82170bcd017e0f2805f0b13086c023405f8b1216c42c881e5086e04fc32980238866017c011864d0ec60f2432d85f10216002232fc55f0d05194e21981e50c2a0ce43b1463b8a86155431d86830b2918ee2cf854c8b6315342c8859f89ce178c2ab45898b2204fc2b8824903ca0914011c081086616fc2c380230abe1246350841d85ee0b5a011c4b30bc6008a13dc41d03aa1c2205dc32f06ee09ea023c4350102023c046804701750af615e84908ac703ec2f34557819a0a7414f81af0e5a155c07c870d083905362a685e30a82185c34b829d019a15d2063c35f027d008e0d180f508f205340638022899315042a686170bc611cc191c3230539102e2058758838306dc0e08038842f00440e8826d088615042a684ef0bc608b43ac82170535))) (q (ReplayFast.packedGroup 6 0x17f2014c44304da1aba00ec28b04190066063821f027206e400c815b005200ac3658500803306e410f801d0056056400c8500803b04e410f812f03d2079c14480d5043e0072144c289010217b200ec093003a002217ac12306e20f541b0843105e90d46139829a869f0ce41ab4215846e16b20ecc3b3069d04961e484aa81df078c20d40df892e085407781d9024a037a1a7c0ff01090bd619c836e8377006c17a41618a9a150c27385550cc90306180846680df077409c80c10ba1001608a8225000a00a408b806f02c206ec0a14015802a004c0fc4069844a01a205fc267017d097e0b9825e86530ca4319434b874a1c7a1a2c6110071029620f80a4854b03dc0d1852f09a619aa0aac4fd08f1026626781a701ee0df41d4871706fe15342a185370966181c1fc83f702aa1af43608351059a003c1f182a509aa14d204bc0970132178219bc41f0d2d0c8e1d384450ab2117c203840d0b3e14841a542e985aa1aca0bbc03505a501660eb8423086e099c2a0854d00b213a42f186750eae0a7402081768457176c34840b3802203b4191838f05d208ac059805509290ace31784e3093e17a42ac866d069d07d618082f280af006c292834503aa104c02b81f482db0acc2f083370785038e266853a80070ce41f284c90cba0eec22b839902da000c07184bc82d310fc0b4450589921d92234c2a50a0a1432224c1b1053d001e27c854509ee181c35a834c8007000c003812085ab11a416a442780c2036a0e2c1c50c2101a608a8068878f109c22440a58872029213fc44304fd0ad615a83c6877f089c1df435d884e14b2056c4270159008e245802285930b241ae4023890a008a30ac5270e9d160e07d837701090d8e13e83628047006c011405f84da017c14d86a681b3074421f801b0c62160c179855309d213bc30b80d8817f073c00d84370cd2036c2a0854d09d2178c05f82068c27077410c81fc820b0784082822103f90efe06a83be8317062c0704611805605922adc70b0ab5183619e80088c0b0ecc278454f870a0ce42a746038672106a2ffc3c50bad01be10d81dd00dd112e225833f07ca0e622fdc48b0d2517e61a0843303ce106a0a7c1a7029d083603e820c899b1aa4312436b843e0daa05fc4cd017d17d609b80388be701cc16b403d8256073c00d82090d3e02d4335873d030200f43a345bb8862106a232c4650b75153e2a785ba858f0b1c2dd4147828e16ea2f8c6a30b750d8e1b185ba872f0e5c2dd43d787ae16ea1b5c36b0b750ff61fe85ba812302442dd4213842616ea0dcc1b90b7517be30985ba803300642dd44ab895616ea246c48d0b7517462e885ba8bdb1da42dd413d827a16ea199c3330b7505b60b685ba81d303a42dd45eb8c0a16ea2ecc7010b75175e2f885ba8b8f1c0c2dd45018a0216ea295c6b90b750d7e1af86988a1719e42dd4137826e16ea099c1330b7504ee09d85ba87db0fb42dd43e587ca16ea1a0c3410b7504e609c85ba885710ac2dd4431886216ea1c4c3890b750e1e1c385ba886710cc2dd414186be05020a1c35f02850dbe1b785ba87d30fa42dd433f867e16ea19cc3390b750fc61af83f085630d7c1584385870a16ea278c1cf0c1203fc2854405838e0e2c20244cd815e0a72261c1cf01b5126e1bc85ea882f105c2ea85c6846703fc11944298a9a150c27386070851000622180008853182407f83a9098509ae1d384670ab215142cf426984d609a424d8630864f06c43aa41178052045a174c1d104610b06132820681630eb429540ad88861872052c3b30bb9026e04d8059887e099c0eb84230a8215342a184e909de178c06e8555040e08b4056829d0bba118c02c82e9014a10a204dc43f04ce108c21b80dd0abe118c04d84e909ea0c9a04dc43f084610dc06e855f08c2118c160826703ae081c26684f509de08b4058805905d2162404d44cd84ce10fc2318327864e0a7206ec26703ae108c2f184ed09e21d5c14e8205045602b40bf80410296133406e4329886e152425785430aaa0eb4233832907f113fe23184ff08c106862aa860701ee06822e9c5d908cd171e1c1801b01ea0eb40f9840f0bb9119619c867c87eb006c16f831900450ed603d82e487230c041fa416981760ecc23240db8036190203bc209040a02d403b400184fe004432b822d08e20e4406d80550001036613f801104fa06540af865708e2014c06c8168857f147c0f9417b876a05ec15f8350810b1cdc04284110d1114b6221852c829f03d40a745c38bfe18221fac3ad08cd0b9e22b841a853710e420f85410a9a150c30b85e30aaa1a5c238829b08ee0fd417345b18dfe119c17f850c8b530744304438d86ea18b2119c3b30c6a157c2ac84e70a460e340f941938466064c0b7459f86fa10da13fc27f04560614238459389be150c105454f88561d721bfc37f0a4615142a7843683430ecc337417d887e10dc2a0854d0342150a0bbc43f086e17742a0854d09de178c11580ad053605f40bb81b4806300c41f043c380ae104a0cdc26f03360a6a190c3c3064106de18b832a809301240db815c8b13099c34885f90d590f1e3b083c68b0718c42ff85fc8af3143421e86f28a4b0404382451f839e07442cc42c7858e0f3c31f4503892e140c07881f28a1f077410d867e871b10441a74147828e0e3216ac44b089a0b521c6c61503db) (q (ReplayFast.packedGroup 6 0x9342b8408385e2020a045c18b02ee0382028c0510b75021e183857080db155c2c8405189e60ad422c82ba803f0bcc17b801e802f0874048813d011a005c311404d8b22067406c80f50b02073c026855f09ce07cc07880eb0bca004403085590a8a154c274806d0b7206741b8843900360b5c16480870b7a014417340878592089c0e384c902ca057415d808b05da021c28a40518736116c2de82ad09360ae419d83950cce045c0048051097207ae050830e822f04cc2f8404d844e01b42dc819d06e21a8423b82f707360eb42de81c7022e14f4026800881eb16440e7806d0b720dec010869b01ea137417984e905ee057c2d38339055214f4258800903d616ea06cc59101b2127c2ac868301a903662f280610472169c20e80d8833b19642a6854309ce06742ce85550d420d2c2f243c38472169a0cec6590a8615542a684e70032160421a85a70c6219ec0ce43ab84fa0f1a09fc37d027d011e10e80468507006c14143938aae15ea1b6c2650d59092e1ee81fc833b0c0406a417585ee0c0427582dc81ab092c2b84095833a06b40ba8279095a025406a401583f207cc00a836c8337006c1c184370a9a178c1934031884600c20b1c4790336068c0b143778ac6169a0c9c0e703250da60f0875e837701cc087861280af015c0dd43658366186a1b1c42106f20ca60d583288697018420e42858296175a0a7c253043a0a140a74189833e1d2a0bbc17707fd02de05b831682b7056c37f850303121bca059c1d10bbe10fc31880b30bcd09be138826f039e06d42e181568453073c2b5851e82e70e4c390822882c712fc1a5400b86ee002a0a1c14302c5047e08f858682d705cc0b54125824a161a08ec11d0b0d07060e0858681d303a42c3434f8bd6161a190c4ab0b0d064e0b98192809301242c343158642161a17ac3fd0b0d0ba6246858685c31b642c342ad82e60f4a0dfc1bf0b0d04860b9812082df05cc0b7426182e60982131c17304c5095e1e6858684a30f442c341098212161a08cc1190b0d070e0e18586821f043c2c3424b84a2161a122c2450b0d08c612b858683ef092c2c34031805a19d415e8271006106261db85030451034608a86d4806f089c01b80d100fd007e29e801f0011061e0c381890881019e25d8066807b1504274854d0966139c095803d03ed087e0988580841b04c421a857c835f0dec21181af086d0826325856e835f15040d784230256075c274820900ea0bd20d7c42302561504274815f0a9a139c10685cb00ee04ac274815f03ae19d40d7824f0b2d08360eb854109d219d40d7842306f604ac0af822b043e15dc1268596834f069c106417982f20ebc04b8230843f1504274854d09ce17f42f380f901da087a106c1a5006106be13385b680ef073c03b80ed03e501de0e781f30bca03e4174400b82560d9407d852909ce13b4259800b03ed00f607d800b801600f2016c12b06f6108c18a834f0a4e185c106836506d212d420682ad00ea0b84188846f005a190c2e2402d835e0dec095834f0a4e0c5425a8075028a00b41a78527041a10342118617062a0b84188846f02560dec25a841106d20abc28484c100ee014c03a82ad05ca10b406d8596869f0dec1e1402d8cb601cc2d78223005906be1bd8315035e0f642e741af82560dec21181af0c2a0da218ac37b084617da0d7c2af0a1209c4137849d035e12fc1bd84230c650bd621682b105c9087e10f84b885d3087c24c425983d2106a11fc1ab06fa18ca100c52f0a86181c2a684e706ea03fc0dd40b385fe02ca08dc11b0b0d07ee11f8586832b09642c3414d87361c420a5c3c90b0d048e098858a823f0e2c20a402187060dc409581230ec616f408f8339086217642df82d50bfe171c01081490046164407783148293171c0a682e8823f048c095838107060f6c2e08423029604ac1c1812307020f6c2e0814906e2051417a85af040213742a9811f0c5e164208fc223046e169c1ae85df0aca0e6c276834f032a07ec08f83aa840304ac091838306e20ce421882f507020f6c2e084390846052430b836308e211bc2d38201082608dc2c84413863e0bca0fac1cf03e9101e1d686c684bb09742c3410b8216161a1fbc3ad0e2a18ba1f1c6c30bcd052e21c827302960bd423887430ac90f6e2dc854f0b790d2e37f84ff087a0d2c37841118222161a19ac4030586012e169875b006a012c0a1c6470285059e19a816687b3149c1e1c5410e2d0eee0eb827d0cad0eae03a802c87530ef423d43a5861217ea11cc2390b0d0e3e18086dc848f091c2c341918602033428d416b82d605bc0c8836e84a7094c2c343618766177a067c0c9019e12b20adc5b108c2140c20780fd03e5038e09b815a81730de430b84e907b2108c071840f0172081c26b847482e310c40b8433f8b3e0e9c1be85430bba181c37642e7886e18941b8834e857b09bc2b6412d8a4e13a41ed812d04de1cca0a9c02502a5016621f826703ae108c02c85dd075605f2145c381086e15342a184e70c0e06ea144c33d03d6106a117c02305d108a621d843d0a19002e005801102a1087e0ed873a841b108c1bd860e83a70b5430141bb83e61c1c37581d303aa005415e41b9867e0b9a0acc12b037504e6182844d0d9d04be133857281ab08a4207822e814710dc2ea86088053153427385e30a8213bc3ac80290146) (ReplayFast.packedGroup 6 0xc042f184a30d5a1b4c14f8157007602a40538055013901660c880c10abe15742f184a30a321ab4369804384ca06040da80cd06020a74021803b071e02a4188806106961b340b8403f8212006c18085bd06ea0ae41b881cf007e0e6c1d083b1068e0ffc31782cb09ba139424f84e90a3213e42ac86d30dee016201fc5890b4e069c2de82b9053a05140c880c10abe15742f185190d5a0994137834b008600fa04dc3750212026c07a405989961bc428980cf036d014e0a2805901e6014c042c123021e01cc3a6859c80a7033402985e3053e1ab40c084a306021c5c2c486d30a86152c2aa85190dee06d4021803b065602a40538055013a145c18b4059810a08c402c801b086e15042a6854309ce181c2aa810108ba015c0b941018462016400d84370a86155431880f5822e169a042c08501ea0c0409f8198810b006c042843703321774080854305fe0be4206843b08d21bea067c299019d019e2d780070b72019c1be80f5060209ac09fc423021304c42ce40f5846201660918059022e1632033c01b027d00fe188838e800f16042dc85af01ea068c07b8067019a0e0423c84d109ee13ec00384c709b2181c28c800f02f61b0425b8469005e00fc17d82eb014d019e03380af0b5e03d40d185b9021203341c086330036164208cc29d046904261778066820713ac04340f580ce065403385b9048e06342c8406780ce160203ec0ff0766073c0f982b3093e0a8c2ac817508cd019e2d7806700fa01cc13d85b90702168c38b854d0bc603d4066874908f20a3a07ac5b90702168c38b85430c0e15342f180730462068c07b82a50eae16b40ef81a7053a06e407a830b05b60d3203ec5b90b2a006c145406780ce155c03e407980e61d3410d81dd0462046408480530bc61ab4132821100f2002203ec0670b5e01cc2dc8381020607ec0a0830100fa15642a287170b3905062dc8073020608c203ec6310702166438b854d0bc601f2081c381076606842a1833b086d019e2dc859100270e0400d80fb086e02142a6854307420ec427386070aaa18040fc87070dee075432780130a220c0403340f5865a0cbc14e841a80fb1bbc07a401d80fa00740a081e70205096e14e825b06320c6a09fc37d067e04fc13582a3081e0bdc21382dc81bb16742d3836100b210fc2af837501b9083e15c8389080504d6122813481e7006c0794135826a083a0b0c2b9064103ce21b83030a8605842aa80f302020bf419885e1033a075406d430386060ec40cc433b88121c4a160c2c1063506a627c85590eaa1ab40d4815685c31a9c2ea860a85a30a1c18d4293889a1c62107c293041d09f614682450635096619d825905c108b614e81bd02e2080204bc5e1012e111c116426d884615ca11ac2b906350816146850e8397072c15b82a084030ae415b831a831b006c2c983768003185c277827d000104e62df818d0b2216e416885bd04da008c123844f027211ac1848305057608042188205046a06e209cc023027109b613680ff05de033420585a6827304e41d4426d883e057c06685a70eb2189c205826d03a213d4277861700010b4620f859f017a091c0af80290b4d0a2e07d828a831b16fc05782d1068206343b1841f019a15ca0c6c6ad09ea169c2c0818d075616721a0c2430b7d0b462df824304da169a147c1fb0b59084e026859c8333174c21b414383320e340a1802b037b0a44147803882e3097412d82ba81cf122c0b782b9053a18dc18d8291037a0a3c01c82d1050e094c0b882bb040a039c10942d187960b44200417182de0a74245863705720c1c19b40e5868203920b7c16f049e16420b7c2530036122c0a4816f0ec610dc2a684e70cf608f42d3416f82de03fc2c0823d00320afc2d3859d09ba110c13e817082df122c2dc814985aa05241e28385058e0f9402740e781ce05ba18ec2f704bf13ac16b4087810e0b5a124c6df063907060af82490b521692024c0eb01fe01240e0813706890286050825e84c3028413042638142098a04fc0a1013d08c6118857081a7034c2b8430d861a15c2124c2490ae108ee11d857084ab09542b8439f88da123a18ec46d06390e3623683f086cb11b41f7434b8906170219bc47d0b810c7e24085c0863711fc2e0431987da1702187c31b0b810a4614885c0851f0a3c2e042938526170214ac2950b810c1e18c85c0850f0a1c2e0428d851a1702173c3eb0b810b261f385c085730fa42e042b78912170215ac4850b810aa624385c0853b10ac2e0425d88a6170212dc4510b81093621685c0848b10bc2e041a788aa17020bcc39f02f1054e1c18152810707a404141838306069a001c385000500161c58004843310e4238406f843201ba120c4210719081e22c8574823f052c08f401d843a0072102c3bd0895067e0e7801b01e2173427a84f709d2137c10387350bc901de00d84e709da01da07ac3310da61c8437b80f4833b019403185e083170adc15a417f870a0cec1f2836e819f08140bf80ce82ab10841bd815482ef1d4c1ce86f70da60d920afc25d0ae104f61208570817b0df400d8429086d02be12d857080a715342af8673086d010621c82730022157c2b28463063e0cda008c2730bc6139c2768663053a17943178473088201040298011015e02f208bc2450ae103d6378819f0c35008601084ed02bd0366182822e8123)))) (q (q (ReplayFast.packedGroup 6 0x107c1c084370a9a12cc2a0861709d2150c1398219042e1aec1ef850d057a049c0c281db001a037a008c0150076001c02980430022015c2d740118afe15ec23b80110abd015e00384770abe00440844053802a00ec003841f0086014c019c4370a8215342a184e70c0e155401986a080a700ec2dc83a70b7a0e6c003834700a615fc2bd8273072e18ba029c03b000e1d04007832107aa16bc2ce841f04e618bc2b082188087003c11885908077001c09c85b480670bfc17c8007087216e41d080570a19005606a800f802a003c1f98767006500562df8015049e01d200ac00f00ce16e2007c00f0ece0054019c007014a16e200ac00f000e04e42d985c9049e0052007c0150066003c021803b0b72001c34185590a8a014c02c859d002f020400b40598b7204342c0405380a61602021c03b015616e400386830ab2148c1d9832f06ea0d2415186e4807716e400386830ab2151420f803b0086082c1c94043800e16e41fd810d0afd00ee22d807d04c1003e00a800700b2023c0078393008600ea007c0070b72003c04c816f07021c5c2a083ab0429010e00a82230b7200cc11b824f0a7e010a007c5b901320dd407b812b0e2e09042a0854d0a4e12cc1b3800f0cd502661278584811f016400a8007027216d42bf8073011e16e41c080070e2e150412183ab0b49023e13d859a80b3005400381390066051430f8075049e02a40038139028a187c03985f305b20aac162808f03d601ec17680d7056215a201fc0ad03ae0eec1ae831304fe14ca019c015012200cc00a8007083e16e431a85590a8a00fc023c20b0b0100fe2dc813d0b5e04c406e4033802a02440038139002a02bc2da4015802a1642007c151055e069400784a8802b005401f85b901fe001c341855f09ce18bc21c8033043e167201fc09b00ea001c2dc80ff083e00fc21b854d09ce18240e681cf086e153427381f900c2011c2ce403f800e16e41ba803b82de16fa00ac0150b2100ce1c0855a802b00cc00385b90c6a03fc2af84e7002a08ca019c03300ea00ec12a85c8807701d401d85b9000e107c105854d09ce19ec0b7823b0b5900ee2dc8007083e082c2a684e70cf600ec02c803f04aa10d42d640598b72001c20f820b0a9a139c09c81c10b6900ce01985bd000e01d40b78585038e089c1c484eb00b101d600381390b5d00ce0198075045216e41ba8007083e028a03ac01904aa161201fc2550b4500ce0038139041216d2005c24d04ba0c1c18f40078016026401f800b000e16e401985910702006c07d84370a9a150c273855501aa0c04387403d84560f0a01dc3810079007600e807504f900ce01d803f0b72001c0058591060202742de80330b01027600d826a8067006c18082390b4e00cc1ba822a80670adc0df803307c502660fb8006809308e40c64033844e0ae41c482c3009200cc116403f8b7e001c00582528077001c06a800b8b7202c4005809d001602c42dc803f000e026401d82050b45002e2dc8007007e02c400583810342150c38b82050b39002e01f80070016093c2e4400b8016001c07385be81631604003800b007e02ae11080a980e6024e2b382ab006e024c31580e30dd100ee01d803e813b0e0407b837f064614dc19280b0807f16442dc809d015200fc04e80070b7216fc07f830102260f8c10681cf0b3900fe04e85b9007e02a61c081d90b7d029e0d382d0807f16e405e85bd0b0213ac01f409d8016001c073809b8b7202f42de4075883219fa01fc00b000e0adc1c482b9038e083c16183bf05a5002e03a800b056200fc12685f305be0c1c3728085858a07aa03ac03b001716e4005859100ea16fc1d9858280eb16042c885bf0c0a0422005c5b900160dcc2c8400b80ea16440a28007001601be2de8637055201ba03ac0070b7216f431b82a908420ac42c085910212006411e80ff039e0afc27884dd073613a414983a5049a0b9415d807505920b02037c01d04f90166155856702c9014e1d983010dea02ea021c5a30b320c040b4403f8122001a00ec2e70039002e2ce800b0b71007610e828d048a1ba40e5801d0071002e07f81cf0db6002c24884dd09c6154427484a10746056433580b5030500ee12780078b5e010c01d80070b7200fc066813f047d00fe2de85b9007e010c01d80cd000e014c02c8085053a08940ee806f06d604d414a868c810b16e4003803b0086033401f80530b7e037403ec1df015501661ba84210b7e0ecc180819880a7089431b82b500b20a741c482b902320cdc12180c30392083c16182d30056014c14b405986ea10841dc812f021100fe01d80070b72019c02c803e80cf02f42c84059800e16f42dc80430076164408480ff056a18dc3178669093e0dd427c836d02310156314862e80a7046414a85d080870bbc2df80430212001a021c1ff000e16e401d85af007e04f406e403f8b2216fc03e81088077001c2dc803b0b5e00fc2de8257056a05840af852f048e15342d385e30e92042201fc007021216bc01d85b9007e033412385a704ce0df4136403f82be00ee2df85af000e16e4033805306ea0dc42de81c3013600fc04280cd0b7a0ae40e1814500b20e6c1d083b107fe0b2c01d855f0aba178c25185190d5a1b4c021829e80770c0421186f70c9e144426584c50a2600ec28e838f062e02dc36982710c3100ee37b8589019a) (q (ReplayFast.packedGroup 6 0x19c1cc4003801e07c400d80030b7a00542d78049065100560d3829d014e02b40468015021a01ec0f6841a8007069c14e80a70572027400a802b00050056053808d07ae016a006c5bf000e004414e8035004207c400d851f001a005402484370a9a150c27385550b7a182c3a8857c802b089c05685bd002a0e44180855f09ce16741fb85e501d6018408681c5006e17d4055400d801a00cc00a4035800e004414e81a7050e080400780350b7a105c2c04035814e02b42de823b07220c042af84e70b3a0fdc2f280eb00c201f4015808505ad001e00385be8057081c05d80930011001e0078011000e006c01585bd006a147c01c85af009210dc2a685430bc615540d986f7073a1d4c023857d0b3206c43784047803610dc2a1855504d205f201cc0a7015a038c04d859d0b5e169c2c48102806b001c01585bd053a00d42d781170336160201ac0a7015a023407180e90136081c004402b818200d2003c0390056006c0238049086e15042a185550a9a139c27786f70472147c15f80db01f203b402e839d0ea6001c21f85a680bb006c2d5822b0165016e0f685ba80731604015c29d014e089c056808d01c606fc04d816502ba097401581370266106c0de80390dd2002402e805b061e0312008c011010602c42df4003814e027408080028163003c09880b10b7a0eb40248710816307c4040c09d014e0404098843301020b8c04986cb05e202bc15d8121027603fa041c5bf087202c4008841f0e82020c0988049086e150c2aa84630d060c72041c051010502de03980df0e9902c600b8010812302d42fc80a701c2033c219800903d202da02bc433014e015c02f400380060aea041c433014e027408080f7009e017c06183e5097a015e0418090809b0ad40004047856e0ae4058800c803f011c2de40118b7e1674007810b039e007c00880eb03ea0c741794011839e10e40538057009a13ac0438091002216f420380fd0b5e09cc0cf401f801e073c08780eb0186007a087c04d09d6029c043809b06e219641a885ae8217042c2df410d815a029c054807d072a01d4156409b80fa026c048410b80da003a05dc4590175015e03e805706e20532036c1f10425003e036800e8003052400041078c1a0002082c259000104060c5800081b3036400040ff82fe000207dc405000103de142800081eb092c00040f386d20002068c0d10001038e088800081c3094400040df8236000206ec2f50001035e08f8000819f047400040c382160002060c2e9000102f6117800081770a2400040b783a6000205ac2d50001001600280008163049400040af8a0a0002034c0690001001e003816c8007000c00040ad870e0002055c5ef000102a62328000814f0ce400040a58a160002051c2c7000102761c2800081370c54000409989920002049c65b000102463b08000811f1ce4000408d8cce0002045c0070c4101fe1e0800080fb0d64000407b820e000203cc3cf000101d6153800080cf0d4c000405f86aa000202cc3570001015e1ad800080a70cf4000405182960002023c38b000100fe1e2800080270454000400f8b7e1644010800f007e004c021859d0b02193438b854d0a86178c2aa81630b5d004e000801303c6078432d8008807f00042c8802100860d3c0fd859d0846160432684370a9a178c118822b0b4a0c9c2d5400f8b220084023859d00861604007803f0b660eb41c18710807f107c139829b0c9a10da007c5af07e6107c13981a30a7218e427a83b709de185c01f800e808700040398339070e199c11281150085011e00080210b220d3c0fd804700a2166c2bd85a100be1662028c231009b0fec2d740498c9a1602023c001023601cc19c83870cce0894021c069040607f2010c591004200ec00680910b3a0c040fb8423046e1604326822b03320eb42d540218b2200ec2ce841f012208dc2c086830abe15642a284370042169a01dc00100e60ce41c3866700d20414004403580020a7419c838502960ae4142818b01160dba019c29d05720adc0538262802b000411384eb01a600dc046807f0c5601ec09b83328027000419c8385031605c42dd401180020e14264400f800210c41c283390b4e077c028400d80020ce41c2818b053a0ae415b822d02e20dbc19b803501c20c1c2824007868600060008007083e16e400681390d0615642a2800f0262011a007c59d000e04e41fd800c800316bc00080110b72003c11c818d043d00062d78013000216e400780488003167400980150b72003c01983750002091c2d340338026005401985808003001c20f84370a9a139c2a081cf001e179c00084c28067001c20f80e70ece10dc2a08227000e003c1d580930b4e01c403580e9001100562ce81f1000e01342df40138b5e004600781f70b210036007815f002a00ec00680110b72004c10f4011802a00ec003841f0b7200440298375006610dc2a685430bc6155402140538022005401d85b9001a003c2198033070201e42c84043800e16e413a86ef04ee1c72019c00d03fe003c2c081bb02450036007815f006616e40068375065e005401d8007083e10dc35281750dc6150a019c015007616e40068375000e107c01980428023005400782310b1d00360038015007616e400883810e22005400885af007616e40078013001a08c42c5400d8b720ec41d083a7000e) (ReplayFast.packedGroup 5 0x3e001800f0b7a0004146821d00320adc00e400f8002000c00885910b7a003c00a835f0b7e00042108301086e15342a184e70aaa1cbc37b806500c6056a00ac0030b22004400785bf00020d7c2108003060208ac21b85410a9a150c27484e70aaa1cbc231864f00c610ec0f982390b3215f400086d1005a14c40c383e0801f000415b8227003e071c007833505ce1ba2008c5bd0002034c007823b0b3a16040d785a6801f000415b8227003e071c15083350592050a005c2270015000e00180c70001003602980c300b1000e00080030b220034212835f086e15042a684e704a608f428f8014801b089c0a2800b04a60bbc2ce800106f2073c261854700ca018c2a0854d0a92139c0f980f1092602e42528281004e0b3c0d6802f01960112005c001016a16f400f848b007e071c1d2804b01f5000e2c8806d0b7d000600180b50002029c2dd80930d95001e2c885a7017e1672000c001053a000c05a80a70126001c07780f30011001e00182ef014e024c05a85bb0016003428380a08003000c05a80a7086216ec049800101de080a000c007014e000c05a85bb039a00342c880010b020b842de40078006001c005800d016a010c056859100020e7c051800f057601fc23580a10619003e18280a104bd002e0018011055202d405385bb001e005c03c807f05760c14183800b0a7a097c0cb8291013d005e0068003016a029c235871b06120aec18c825b03260e62008c0110006039c024800f083e003405a80a70b7607341278591086e15042a684e7002b182c2bd83ab0af900460078003002e01e403f80ad0076039c05a80a7086216ec00882bb03de1b7c03d8014802f02b405380a9014a017c25e801180d610c4008401587ae04cc1b2818f0111004634e80370491003e11e8002800f024c003400d80060244001800d00220134007819501ba057c14185bd0092164421b854d0bc6005419385ae802b15ec2bf80bf0af90046006800f0006065406e85910b02169c00085bd0d4e16bc014815e8003008c000400f848e000a006c2530005001e0538431028d000e001800d001e07c404081310022006c2de80070b0a16b427085d50cf5001e02480068023000c0088014801b16fc00680110006005c2de8131001e00542d7801b009210dc2a685430bc615540d9839d0ea6169c0e88046802f0a7405382b9013a040402880f70a5605c4067810500ae002200ac29d014e07940d3841a801b005c00140078036105c1d6873f0af9000e0038011001a16fc00781f1000600542de859d0b5e19c42d34015853a029c15c809d02020dbc0b885bb01ca05ac0f7806b0d3a0b6418380af0576))) (q (ReplayFast.packedGroup 4 0x1600180730b0200042de8069000a089410180f48007000c00480130002136c2a685e3089203240d985430aaa1bdc3a9839d096606c42bc861b094e04a40a940098002000c1bc80130a8e16042a08109025a150c2aa854d0bc605da001c0010006002c275807100c2002400985910b0204240d4849f0bc9000e0008003001710841bd84370a9a000415885910d0216740958076800716f400985910b020004001845b003e04c4158859d05ae010416c824d001601d41fa81ea801300042de82b100a2022c2c0800d01ae0ed40044013800616ba008c00108420edc17f819880170004158824d01260ed4043810700160022007c1ab0c65000e00080c70b3a000400181af001d000e00182230b02004c047400f800608dc2d3400b80f602ba001c00b00060044122800f04a61644000801906f216042a3854d09ce12cc33d814f0b4d004600782530016164412a823d0002147c1bc859d0b4e151c06d85410a9a15242a2806500c613bc27384af02ce0afc07884970926025400883f9075e05e4223819c8023125c16682cf04f2025a007c00b00020de42df85470a86155400783910ea208ec2d3400f8002108401e80d480170004007800300160064037400b801e002c00185910b3a08f428f825300020ac42c0860b09ba13a4126868f02b1) (q (ReplayFast.packedGroup 3 0x1400980cd02aa001c0398581044a0342003c00100160004210800500120de400980cd001e1604000800900260de40018131048e001a004c0050b7a004c001803f0b2202f401180d90612160400f804f05760b2404c80eb021209cc02a86ac800b0bbc001c5bf000a004c004800d000600140fd800106f2108411585a6801b00140018013046200261b18000800b00042108003000a0dec00984370a8215342a184e90bc615540048301019a08ac350864f08c611e4377843b016e07ec0188598801300041bd8421086e153425985430aaa08c40d185e308f2032437b86ff0dde00442bc84a70002186c0c481290049) (ReplayFast.packedGroup 0 0x40038003032a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2468319 : (runProg 5 (evenMask 217) (s2468319,get4 s2468319 0) p2468319).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h48 h58 h60 h64 h94 h100 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u43 := (R u60 (R u48 (R u44 Z2229 44) 48) 60)
  have u42 := (R u60 (R u48 (R u44 Z2235 44) 48) 60)
  have u36 := (R u60 (R u48 (R u44 Z2240 44) 48) 60)
  have u12 := (R u60 (R u48 (R u44 Z2242 44) 48) 60)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3915 u36 36) u100 100)
  have u67 := (R (R Z3916 u36 36) u100 100)
  have u76 := (R (R (R Z3948 u12 12) u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u39 := (R (R Z4103 u36 36) u100 100)
  have u103 := (R (R Z4104 u36 36) u100 100)
  have u106 := (R (R (R Z4105 u36 36) u42 42) u100 100)
  have u107 := (R (R (R Z4106 u36 36) u43 43) u100 100)
  have u105 := (R u121 (R u107 (R u106 Z2093 106) 107) 121)
  have good : Claims4 f s2468319 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1352,Z2909,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨(R u107 (R u76 Z529 76) 107),Z1571,Z3260,(R u107 (R u76 Z529 76) 107)⟩,⟨Z884,(R u48 Z2345 48),Z3632,Z884⟩,⟨(R u7 Z1137 7),(R u60 Z2662 60),(R (R Z3987 u36 36) u100 100),(R u7 Z1137 7)⟩⟩,⟨⟨(R u65 Z71 65),Z1431,(R u60 (R u57 Z3001 57) 60),(R u65 Z71 65)⟩,⟨Z652,Z1657,Z3335,Z652⟩,⟨Z911,(R u48 Z2439 48),Z3776,Z911⟩,⟨Z1191,Z2758,Z4046,Z1191⟩⟩,⟨⟨(R u7 Z342 7),(R u94 Z1532 94),(R u57 Z3117 57),(R u7 Z342 7)⟩,⟨(R u71 Z748 71),(R u37 Z1913 37),Z3430,(R u71 Z748 71)⟩,⟨(R Z966 u67 67),(R u121 Z2529 121),Z3858,(R Z966 u67 67)⟩,⟨Z1220,Z2784,(R (R Z4113 u36 36) u100 100),Z1220⟩⟩,⟨⟨Z440,(R u94 Z1550 94),(R (R (R Z3180 u30 30) u58 58) u64 64),Z440⟩,⟨(R u65 Z840 65),(R (R u107 (R Z2218 u105 105) 107) u108 108),Z3566,(R u65 Z840 65)⟩,⟨Z1020,Z2601,Z3880,Z1020⟩,⟨(R u121 Z1270 121),(R Z2830 u39 39),(R u121 Z1270 121),(R u121 Z1270 121)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R Z1365 u28 28),(R u57 Z2920 57),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R u76 Z586 76),Z1584,Z3299,(R u76 Z586 76)⟩,⟨Z895,(R u106 Z2372 106),Z3651,Z895⟩,⟨(R u7 Z1149 7),Z2680,Z4015,(R u7 Z1149 7)⟩⟩,⟨⟨(R u76 Z181 76),(R Z1468 u30 30),(R u57 Z3014 57),(R u76 Z181 76)⟩,⟨(R Z678 u30 30),(R u106 Z1758 106),Z3359,(R Z678 u30 30)⟩,⟨Z924,(R u48 Z2450 48),Z3792,Z924⟩,⟨Z1196,Z2766,Z4060,Z1196⟩⟩,⟨⟨(R u71 Z366 71),(R u94 Z1536 94),(R u121 Z3132 121),(R u71 Z366 71)⟩,⟨(R u48 Z768 48),(R u101 Z1939 101),Z3458,(R u48 Z768 48)⟩,⟨Z974,(R Z2562 u58 58),Z3862,Z974⟩,⟨Z1227,Z2792,Z4163,Z1227⟩⟩,⟨⟨(R u76 Z469 76),Z1555,(R u94 Z3194 94),(R u76 Z469 76)⟩,⟨Z859,(R u37 Z2285 37),Z3572,Z859⟩,⟨(R Z1046 u5 5),Z2619,Z3962,(R Z1046 u5 5)⟩,⟨(R u121 Z1277 121),Z2837,(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1390,(R u57 Z2927 57),(R u1 Z43 1)⟩,⟨(R (R u76 Z597 76) u108 108),Z1589,Z3317,(R (R u76 Z597 76) u108 108)⟩,⟨Z903,Z2382,Z3670,Z903⟩,⟨(R u71 Z1167 71),(R u37 Z2716 37),(R (R Z4022 u36 36) u100 100),(R u71 Z1167 71)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R Z1472 u30 30),(R u121 (R u107 Z3039 107) 121),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R u7 Z716 7),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),Z3386,(R u7 Z716 7)⟩,⟨Z945,(R u57 Z2493 57),Z3821,Z945⟩,⟨Z1200,Z2770,Z4073,Z1200⟩⟩,⟨⟨Z387,(R u94 Z1540 94),(R u121 Z3142 121),Z387⟩,⟨(R u76 Z790 76),Z2053,Z3510,(R u76 Z790 76)⟩,⟨(R Z994 u28 28),(R Z2567 u58 58),Z3868,(R Z994 u28 28)⟩,⟨(R u57 Z1242 57),Z2797,(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨(R u106 (R u76 Z481 76) 106),Z1559,(R Z3233 u64 64),(R u106 (R u76 Z481 76) 106)⟩,⟨Z869,(R u101 Z2316 101),Z3596,Z869⟩,⟨(R Z1072 u69 69),Z2647,(R (R Z3968 u36 36) u100 100),(R Z1072 u69 69)⟩,⟨Z1288,(R Z2858 u103 103),Z1288,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1422,(R u121 Z2941 121),(R u65 Z64 65)⟩,⟨Z609,Z1614,Z3323,Z609⟩,⟨Z907,(R u107 Z2420 107),Z3762,Z907⟩,⟨(R u71 Z1175 71),Z2748,Z4034,(R u71 Z1175 71)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u94 Z1528 94),(R u57 Z3106 57),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u71 Z736 71),(R u101 Z1901 101),Z3412,(R u71 Z736 71)⟩,⟨Z952,(R u121 Z2516 121),Z3829,Z952⟩,⟨Z1213,Z2776,(R (R Z4108 u36 36) u100 100),Z1213⟩⟩,⟨⟨(R u1 Z398 1),(R u94 Z1544 94),(R u121 Z3150 121),(R u1 Z398 1)⟩,⟨(R u1 Z814 1),(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),Z3528,(R u1 Z814 1)⟩,⟨Z1012,(R Z2591 u122 122),Z3876,Z1012⟩,⟨(R u57 Z1250 57),Z2811,(R u57 Z1250 57),(R u57 Z1250 57)⟩⟩,⟨⟨(R u76 Z522 76),Z1564,Z3240,(R u76 Z522 76)⟩,⟨Z878,(R u48 Z2332 48),Z3616,Z878⟩,⟨Z1083,(R u60 Z2652 60),Z3981,Z1083⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z2885 u64 64),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1362 u28 28),Z2910,(R u65 Z21 65)⟩,⟨(R u107 Z535 107),Z1572,Z3263,(R u107 Z535 107)⟩,⟨Z891,Z2349,Z3633,Z891⟩,⟨(R u7 Z1139 7),(R u60 Z2665 60),Z3994,(R u7 Z1139 7)⟩⟩,⟨⟨Z141,(R u76 Z1432 76),(R u60 (R u57 Z3003 57) 60),Z141⟩,⟨Z653,Z1712,Z3339,Z653⟩,⟨Z917,(R u48 (R u44 Z2442 44) 48),Z3778,Z917⟩,⟨Z1193,Z2760,Z4048,Z1193⟩⟩,⟨⟨(R u7 Z344 7),(R u94 Z1533 94),(R u57 Z3118 57),(R u7 Z344 7)⟩,⟨(R u71 Z751 71),(R u101 Z1934 101),Z3445,(R u71 Z751 71)⟩,⟨(R Z969 u67 67),Z2541,Z3859,(R Z969 u67 67)⟩,⟨Z1221,Z2786,Z4153,Z1221⟩⟩,⟨⟨Z446,(R u94 Z1551 94),(R (R (R Z3181 u30 30) u58 58) u64 64),Z446⟩,⟨(R u65 Z843 65),(R (R u107 (R Z2219 u105 105) 107) u108 108),Z3568,(R u65 Z843 65)⟩,⟨Z1021,Z2615,Z3881,Z1021⟩,⟨(R u121 Z1271 121),(R Z2832 u39 39),(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1366 u28 28),(R u57 Z2922 57),(R u1 Z37 1)⟩,⟨(R (R u76 Z594 76) u108 108),Z1585,Z3305,(R (R u76 Z594 76) u108 108)⟩,⟨Z897,(R u106 Z2373 106),Z3663,Z897⟩,⟨(R u71 Z1161 71),Z2686,Z4017,(R u71 Z1161 71)⟩⟩,⟨⟨(R u76 Z184 76),(R Z1469 u30 30),(R u121 Z3036 121),(R u76 Z184 76)⟩,⟨Z705,(R (R Z1761 u97 97) u100 100),Z3382,Z705⟩,⟨Z926,(R (R u48 Z2459 48) u64 64),Z3805,Z926⟩,⟨Z1197,Z2767,Z4061,Z1197⟩⟩,⟨⟨(R u71 Z367 71),(R u94 Z1537 94),(R u121 Z3136 121),(R u71 Z367 71)⟩,⟨(R u48 Z773 48),Z2011,Z3479,(R u48 Z773 48)⟩,⟨Z977,(R Z2563 u58 58),Z3863,Z977⟩,⟨Z1228,Z2793,Z4167,Z1228⟩⟩,⟨⟨(R u106 (R u76 Z470 76) 106),Z1556,(R Z3205 u122 122),(R u106 (R u76 Z470 76) 106)⟩,⟨Z864,(R u37 Z2291 37),Z3574,Z864⟩,⟨Z1054,Z2630,Z3963,Z1054⟩,⟨(R u121 Z1279 121),Z2841,(R u121 Z1279 121),(R u121 Z1279 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1391,(R (R u57 Z2929 57) u58 58),(R u1 Z44 1)⟩,⟨(R (R u76 Z598 76) u108 108),Z1597,Z3319,(R (R u76 Z598 76) u108 108)⟩,⟨Z904,(R u48 Z2385 48),Z3752,Z904⟩,⟨(R u71 Z1169 71),Z2722,Z4029,(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 Z320 71),(R u94 Z1475 94),(R u121 Z3040 121),(R u71 Z320 71)⟩,⟨(R u7 Z719 7),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3388,(R u7 Z719 7)⟩,⟨Z947,(R u57 Z2497 57),Z3823,Z947⟩,⟨Z1202,Z2771,Z4075,Z1202⟩⟩,⟨⟨(R u1 Z389 1),(R u94 Z1541 94),(R u121 Z3143 121),(R u1 Z389 1)⟩,⟨(R u76 Z796 76),(R (R (R Z2059 u100 100) u103 103) u112 112),Z3512,(R u76 Z796 76)⟩,⟨(R Z995 u28 28),Z2586,Z3873,(R Z995 u28 28)⟩,⟨(R u57 Z1244 57),Z2803,(R u57 Z1244 57),(R u57 Z1244 57)⟩⟩,⟨⟨(R u106 (R u76 Z482 76) 106),Z1560,(R Z3234 u64 64),(R u106 (R u76 Z482 76) 106)⟩,⟨Z873,(R u101 Z2317 101),Z3613,Z873⟩,⟨Z1076,Z2648,Z3975,Z1076⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z2859,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u76 Z1423 76),(R (R u121 (R Z2945 u105 105) 121) u122 122),(R u65 Z65 65)⟩,⟨(R Z621 u5 5),(R (R (R Z1628 u28 28) u30 30) u64 64),Z3325,(R Z621 u5 5)⟩,⟨Z908,Z2424,Z3763,Z908⟩,⟨Z1184,Z2753,Z4035,Z1184⟩⟩,⟨⟨(R u7 Z337 7),(R u94 Z1529 94),(R u57 Z3110 57),(R u7 Z337 7)⟩,⟨(R u71 Z739 71),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3420,(R u71 Z739 71)⟩,⟨Z958,(R u121 Z2519 121),Z3830,Z958⟩,⟨Z1215,Z2780,(R (R Z4109 u36 36) u100 100),Z1215⟩⟩,⟨⟨(R u65 Z427 65),(R u94 Z1545 94),Z3158,(R u65 Z427 65)⟩,⟨(R u1 Z817 1),(R (R u106 (R Z2168 u105 105) 106) u122 122),Z3545,(R u1 Z817 1)⟩,⟨Z1017,(R Z2592 u122 122),Z3877,Z1017⟩,⟨(R u57 Z1251 57),Z2813,(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),Z1565,Z3253,(R u107 (R u76 Z523 76) 107)⟩,⟨Z879,(R u48 Z2333 48),Z3618,Z879⟩,⟨(R Z1102 u30 30),(R u60 Z2656 60),Z3982,(R Z1102 u30 30)⟩,⟨(R u94 Z1331 94),Z2906,(R u94 Z1331 94),(R u94 Z1331 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1363 u28 28),Z2911,(R u65 Z22 65)⟩,⟨(R u76 Z575 76),Z1580,Z3292,(R u76 Z575 76)⟩,⟨Z892,(R u106 Z2361 106),Z3635,Z892⟩,⟨(R u7 Z1145 7),Z2674,Z3997,(R u7 Z1145 7)⟩⟩,⟨⟨(R (R (R Z163 u3 3) u12 12) u36 36),(R u76 Z1434 76),(R u57 Z3010 57),(R (R (R Z163 u3 3) u12 12) u36 36)⟩,⟨Z656,(R (R (R Z1734 u33 33) u36 36) u42 42),Z3352,Z656⟩,⟨Z919,(R u48 (R u44 Z2446 44) 48),Z3780,Z919⟩,⟨Z1194,Z2762,Z4050,Z1194⟩⟩,⟨⟨Z360,(R u94 Z1534 94),(R u57 Z3123 57),Z360⟩,⟨Z754,(R u101 Z1936 101),Z3449,Z754⟩,⟨Z970,Z2548,Z3860,Z970⟩,⟨Z1225,Z2790,Z4157,Z1225⟩⟩,⟨⟨Z457,Z1553,(R (R Z3183 u30 30) u58 58),Z457⟩,⟨(R u65 Z851 65),(R (R u107 (R Z2220 u105 105) 107) u108 108),Z3569,(R u65 Z851 65)⟩,⟨Z1022,Z2616,Z3886,Z1022⟩,⟨(R u121 Z1274 121),Z2833,(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1388,(R u57 Z2923 57),(R u1 Z38 1)⟩,⟨(R (R u76 Z595 76) u108 108),Z1586,(R (R Z3313 u112 112) u124 124),(R (R u76 Z595 76) u108 108)⟩,⟨Z899,(R u106 Z2374 106),Z3665,Z899⟩,⟨(R u71 Z1163 71),(R u37 Z2703 37),Z4018,(R u71 Z1163 71)⟩⟩,⟨⟨(R (R Z190 u67 67) u100 100),(R Z1470 u30 30),(R u121 (R u107 Z3037 107) 121),(R (R Z190 u67 67) u100 100)⟩,⟨(R u7 Z707 7),Z1765,Z3384,(R u7 Z707 7)⟩,⟨Z935,Z2488,Z3816,Z935⟩,⟨Z1198,Z2768,Z4063,Z1198⟩⟩,⟨⟨(R u71 Z368 71),(R u94 Z1538 94),(R u121 Z3137 121),(R u71 Z368 71)⟩,⟨(R u48 Z774 48),(R u48 Z2025 48),Z3501,(R u48 Z774 48)⟩,⟨(R Z991 u28 28),(R Z2565 u58 58),Z3864,(R Z991 u28 28)⟩,⟨Z1235,Z2794,Z1235,Z1235⟩⟩,⟨⟨(R u106 (R u76 Z479 76) 106),Z1557,Z3211,(R u106 (R u76 Z479 76) 106)⟩,⟨Z866,(R u101 Z2304 101),Z3579,Z866⟩,⟨Z1058,Z2639,Z3964,Z1058⟩,⟨(R u121 Z1280 121),Z2843,(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1392,(R u121 Z2936 121),(R u1 Z45 1)⟩,⟨Z602,Z1598,Z3321,Z602⟩,⟨Z905,(R u48 Z2392 48),Z3756,Z905⟩,⟨(R u71 Z1171 71),(R u101 Z2729 101),Z4032,(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 Z321 71),(R u94 Z1478 94),(R u121 (R u107 Z3041 107) 121),(R u71 Z321 71)⟩,⟨(R u7 Z722 7),(R u101 Z1891 101),Z3390,(R u7 Z722 7)⟩,⟨Z948,(R u57 Z2499 57),Z3824,Z948⟩,⟨Z1205,Z2772,Z4077,Z1205⟩⟩,⟨⟨(R u1 Z392 1),(R u94 Z1542 94),(R u121 Z3144 121),(R u1 Z392 1)⟩,⟨(R u76 Z801 76),(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122),Z3515,(R u76 Z801 76)⟩,⟨(R Z996 u28 28),(R Z2588 u122 122),Z3874,(R Z996 u28 28)⟩,⟨(R u57 Z1245 57),Z2806,(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩,⟨⟨Z493,Z1562,(R Z3235 u64 64),Z493⟩,⟨Z875,(R Z2325 u105 105),Z3614,Z875⟩,⟨Z1077,(R u60 Z2649 60),Z3978,Z1077⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z2863,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u76 Z1426 76),Z2999,(R u65 Z69 65)⟩,⟨(R Z625 u5 5),(R (R (R Z1629 u28 28) u30 30) u64 64),Z3328,(R Z625 u5 5)⟩,⟨Z909,(R (R Z2432 u103 103) u112 112),Z3764,Z909⟩,⟨Z1186,Z2755,(R (R Z4038 u36 36) u100 100),Z1186⟩⟩,⟨⟨(R u7 Z340 7),(R u94 Z1530 94),(R u57 Z3111 57),(R u7 Z340 7)⟩,⟨(R u71 Z740 71),(R u37 Z1911 37),Z3424,(R u71 Z740 71)⟩,⟨Z961,(R u121 Z2523 121),Z3833,Z961⟩,⟨Z1217,Z2781,(R (R Z4110 u36 36) u100 100),Z1217⟩⟩,⟨⟨(R u65 Z430 65),(R u94 Z1546 94),Z3166,(R u65 Z430 65)⟩,⟨(R u1 Z823 1),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3563,(R u1 Z823 1)⟩,⟨Z1018,(R Z2593 u122 122),Z3878,Z1018⟩,⟨(R u121 Z1265 121),Z2824,(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩,⟨⟨(R u76 Z525 76),Z1566,Z3258,(R u76 Z525 76)⟩,⟨Z881,Z2339,Z3619,Z881⟩,⟨(R u7 Z1132 7),(R u60 Z2658 60),Z3983,(R u7 Z1132 7)⟩,⟨(R Z1338 u122 122),Z2907,(R Z1338 u122 122),(R Z1338 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z1364 u28 28),(R u57 Z2919 57),(R u65 Z31 65)⟩,⟨(R u76 Z577 76),Z1583,Z3294,(R u76 Z577 76)⟩,⟨Z894,(R u106 Z2362 106),Z3639,Z894⟩,⟨(R u7 Z1148 7),Z2677,(R (R Z4005 u36 36) u100 100),(R u7 Z1148 7)⟩⟩,⟨⟨(R (R (R Z165 u3 3) u12 12) u36 36),(R u76 Z1437 76),(R u57 Z3012 57),(R (R (R Z165 u3 3) u12 12) u36 36)⟩,⟨(R Z676 u30 30),(R u106 Z1755 106),Z3353,(R Z676 u30 30)⟩,⟨Z922,(R u48 (R u44 Z2448 44) 48),Z3784,Z922⟩,⟨Z1195,Z2764,(R (R Z4053 u36 36) u100 100),Z1195⟩⟩,⟨⟨(R u71 Z365 71),(R u94 Z1535 94),(R u57 Z3124 57),(R u71 Z365 71)⟩,⟨Z758,(R u101 Z1937 101),Z3452,Z758⟩,⟨Z971,Z2554,Z3861,Z971⟩,⟨Z1226,Z2791,Z4160,Z1226⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),Z1554,(R (R (R Z3184 u30 30) u58 58) u64 64),(R (R Z462 u12 12) u42 42)⟩,⟨(R u65 Z854 65),(R u37 Z2278 37),Z3570,(R u65 Z854 65)⟩,⟨Z1032,Z2618,Z3960,Z1032⟩,⟨(R u121 Z1276 121),Z2834,(R u121 Z1276 121),(R u121 Z1276 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1389,(R u57 Z2925 57),(R u1 Z39 1)⟩,⟨(R (R u76 Z596 76) u108 108),Z1588,(R (R Z3315 u112 112) u124 124),(R (R u76 Z596 76) u108 108)⟩,⟨Z901,(R Z2379 u112 112),Z3668,Z901⟩,⟨(R u71 Z1165 71),(R u37 Z2710 37),Z4019,(R u71 Z1165 71)⟩⟩,⟨⟨Z261,(R Z1471 u30 30),(R u121 Z3038 121),Z261⟩,⟨(R u7 Z710 7),(R (R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39) u43 43),Z3385,(R u7 Z710 7)⟩,⟨(R Z940 u3 3),(R u57 Z2490 57),Z3820,(R Z940 u3 3)⟩,⟨Z1199,Z2769,(R (R Z4067 u36 36) u100 100),Z1199⟩⟩,⟨⟨(R u71 Z370 71),(R u94 Z1539 94),(R u121 Z3138 121),(R u71 Z370 71)⟩,⟨(R u48 Z778 48),(R u48 Z2031 48),Z3509,(R u48 Z778 48)⟩,⟨(R Z992 u28 28),(R Z2566 u58 58),Z3866,(R Z992 u28 28)⟩,⟨(R u57 Z1239 57),Z2796,(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩,⟨⟨(R u76 Z480 76),Z1558,(R Z3232 u64 64),(R u76 Z480 76)⟩,⟨Z868,(R u101 Z2310 101),Z3589,Z868⟩,⟨(R Z1070 u69 69),Z2642,Z3965,(R Z1070 u69 69)⟩,⟨Z1282,(R Z2856 u103 103),Z1282,Z1282⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1393,(R u121 Z2938 121),(R u65 Z63 65)⟩,⟨Z605,Z1600,Z3322,Z605⟩,⟨Z906,(R (R Z2408 u39 39) u43 43),Z3757,Z906⟩,⟨(R u71 Z1172 71),(R u101 Z2742 101),Z4033,(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 Z330 71),(R u94 Z1527 94),(R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64),(R u71 Z330 71)⟩,⟨(R u7 Z723 7),(R u101 Z1892 101),Z3395,(R u7 Z723 7)⟩,⟨Z950,(R Z2511 u33 33),Z3828,Z950⟩,⟨Z1209,Z2773,Z4078,Z1209⟩⟩,⟨⟨(R u1 Z396 1),(R u94 Z1543 94),(R u121 Z3149 121),(R u1 Z396 1)⟩,⟨(R Z808 u112 112),(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122),Z3524,(R Z808 u112 112)⟩,⟨Z1004,(R Z2589 u122 122),Z3875,Z1004⟩,⟨(R u57 Z1248 57),Z2807,(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u43 43),Z1563,(R Z3236 u64 64),(R (R (R Z515 u3 3) u12 12) u43 43)⟩,⟨Z877,Z2329,Z3615,Z877⟩,⟨Z1080,Z2651,Z3979,Z1080⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z2881 u64 64),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u76 Z1428 76),(R u60 (R u57 Z3000 57) 60),(R u65 Z70 65)⟩,⟨(R Z646 u69 69),(R (R (R Z1632 u28 28) u30 30) u64 64),Z3333,(R Z646 u69 69)⟩,⟨Z910,(R u48 (R u44 Z2436 44) 48),Z3773,Z910⟩,⟨Z1187,Z2757,Z4045,Z1187⟩⟩,⟨⟨(R u7 Z341 7),(R u94 Z1531 94),(R u57 Z3112 57),(R u7 Z341 7)⟩,⟨(R u71 Z746 71),(R u37 Z1912 37),Z3427,(R u71 Z746 71)⟩,⟨(R Z964 u67 67),(R u121 Z2525 121),Z3854,(R Z964 u67 67)⟩,⟨Z1219,Z2783,(R (R Z4112 u36 36) u100 100),Z1219⟩⟩,⟨⟨(R Z436 u105 105),(R u94 Z1547 94),(R (R Z3179 u58 58) u64 64),(R Z436 u105 105)⟩,⟨Z833,(R (R u107 (R Z2217 u105 105) 107) u108 108),Z3564,Z833⟩,⟨Z1019,Z2594,Z3879,Z1019⟩,⟨(R u121 Z1268 121),(R Z2829 u39 39),(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩,⟨⟨(R u107 (R u76 Z526 76) 107),Z1568,Z3259,(R u107 (R u76 Z526 76) 107)⟩,⟨Z882,(R u48 Z2343 48),Z3620,Z882⟩,⟨(R u7 Z1135 7),Z2660,Z3984,(R u7 Z1135 7)⟩,⟨Z1341,Z2908,Z1341,Z1341⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2468319 ok2468319)
