import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2481075 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 129205167055019) (lf 1098999269653364884) (lf 141304291655872)) (node (lf 10403094675) (lf 3959873587) (lf 140202699579551) (lf 1490998)) (node (lf 121506572230805) (lf 35738221977645) (lf 15638257865) (lf 121506572230805)) (node (lf 29140078338083) (lf 117111747322053) (lf 2023669) (lf 29140078338083))) (node (node (lf 11074117765) (lf 8707709976289488486564) (lf 6510272585) (lf 3195157)) (node (lf 99516339626131) (lf 32988906012708) (lf 6913040483) (lf 1736788)) (node (lf 14966595743) (lf 1564735) (lf 16040943843) (lf 14966595743)) (node (lf 125905692565667) (lf 14362935495) (lf 16443547861) (lf 125905692565667))) (node (node (lf 900812294115631236) (lf 12819226795) (lf 6376087579) (lf 3244399)) (node (lf 47832447000599) (lf 12282405017) (lf 9003074085041039229124) (lf 47832447000599)) (node (lf 53330676293649) (lf 106115691405487) (lf 1648378493627318318) (lf 53330676293649)) (node (lf 30239724216359) (lf 1925339) (lf 17114783927) (lf 30239724216359))) (node (node (lf 2214731785) (lf 11879702697) (lf 123709890928797) (lf 117658213859356)) (node (lf 144128933447761928) (lf 103916399648923) (lf 9076870068535266164902) (lf 144128933447761928)) (node (lf 123708011454609) (lf 35738356260913) (lf 17248886961) (lf 123708011454609)) (node (lf 26940786663461) (lf 15101206729) (lf 572024230805094462) (lf 26940786663461)))) (node (node (node (lf 10872832132) (lf 1053944579064430763) (lf 1761367) (lf 3252619)) (node (lf 29138736029715) (lf 12282405043) (lf 1843297) (lf 116561118134336)) (node (lf 8117414157133615939732) (lf 11658617006051033448476) (lf 15638241449) (lf 8117414157133615939732)) (node (lf 24741763391493) (lf 125907571875973) (lf 2007219) (lf 24741763391493))) (node (node (lf 13221798021) (lf 8707709976289488437388) (lf 5839069209) (lf 3244315)) (node (lf 99516339658901) (lf 12148056213) (lf 15369789603) (lf 126458870415456)) (node (lf 14966579351) (lf 69823350956091) (lf 9224444023324234498218) (lf 14966579351)) (node (lf 125905692598437) (lf 4899528773) (lf 1040503) (lf 125905692598437))) (node (node (lf 95118293049477) (lf 16040583343) (lf 14832853147) (lf 3342703)) (node (lf 87421443301523) (lf 12953493673) (lf 9003074083391570215076) (lf 87421443301523)) (node (lf 123705863954589) (lf 140200686117039) (lf 16040943791) (lf 123705863954589)) (node (lf 56628540203047) (lf 14832771277) (lf 2056315) (lf 56628540203047))) (node (node (lf 10805715085) (lf 11879686313) (lf 1008927827197264028) (lf 116559507521576)) (node (lf 10404368998033204142098) (lf 102816351084699) (lf 57731273498697) (lf 10404368998033204142098)) (node (lf 2885984291) (lf 292768064666468384) (lf 1071986469257216176) (lf 2885984291)) (node (lf 468400752277372936) (lf 1008921229187940496) (lf 141304358985951) (lf 468400752277372936)))) (node (node (node (lf 2483200005) (lf 26941055082509) (lf 1108007568553951430) (lf 3227913)) (node (lf 46732801155093) (lf 12550856883) (lf 141302345474257) (lf 116561655005256)) (node (lf 2214846491) (lf 103916399665325) (lf 7449976939) (lf 2214846491)) (node (lf 29140078338053) (lf 125908377182341) (lf 2023603) (lf 29140078338053))) (node (node (lf 9740205143287027277828) (lf 7449485359) (lf 6510256153) (lf 3195179)) (node (lf 117110136316053) (lf 531458844581576742) (lf 1053968771944571042) (lf 2080894)) (node (lf 35736342749213) (lf 69823350956079) (lf 130307900350637) (lf 35736342749213)) (node (lf 99517413499013) (lf 1044949476249747652) (lf 8523800679) (lf 99517413499013))) (node (node (lf 918828891648401540) (lf 35737416605737) (lf 14698569883) (lf 92369177608216)) (node (lf 118209782161559) (lf 105565331554472) (lf 4353927054535982596134) (lf 118209782161559)) (node (lf 106113677893785) (lf 140200551866551) (lf 140203773485287) (lf 106113677893785)) (node (lf 127005875314855) (lf 15906480325) (lf 17114816747) (lf 127005875314855))) (node (node (lf 11879587985) (lf 12953460905) (lf 69825498701855) (lf 1409068)) (node (lf 102815008776339) (lf 9224227824150619963546) (lf 57731273269289) (lf 102815008776339)) (node (lf 11476983971) (lf 12953575585) (lf 1007735) (lf 11476983971)) (node (lf 15637749897) (lf 14698602707) (lf 9445881521099733975230) (lf 15637749897)))) (node (node (node (lf 10000343173) (lf 103915460059301) (lf 1108007568553853078) (lf 3260687)) (node (lf 83418980732527781374738436) (lf 12550824083) (lf 9445746397716005126304) (lf 1638472)) (node (lf 4228112407) (lf 106115557138589) (lf 16040960235) (lf 4228112407)) (node (lf 95119098552483) (lf 1630279) (lf 1859795) (lf 95119098552483))) (node (node (lf 110511187370117) (lf 11879702695) (lf 794697) (lf 3178821)) (node (lf 117110136283269) (lf 12819292311) (lf 468429893160960036) (lf 117110136283269)) (node (lf 35736342732817) (lf 69823216705591) (lf 130307497500845) (lf 35736342732817)) (node (lf 6641602578041397330052) (lf 1044949476249731208) (lf 7986798647) (lf 6641602578041397330052))) (node (node (lf 1433759) (lf 11215841098488869093392) (lf 123709890978005) (lf 1245208)) (node (lf 963857191877664914) (lf 4501284810151336230954) (lf 9076870068535266394310) (lf 963857191877664914)) (node (lf 123708011454621) (lf 140200551833759) (lf 17248936173) (lf 123708011454621)) (node (lf 819750800968704162) (lf 14027432137) (lf 16846119099) (lf 819750800968704162))) (node (node (lf 1543675923) (lf 3691421747) (lf 140202833862871) (lf 1474612)) (node (lf 1286173) (lf 35738222026797) (lf 7047028777) (lf 1286173)) (node (lf 1351717) (lf 55530505183301) (lf 1007667) (lf 1351717)) (node (lf 96218878664867) (lf 117112149942421) (lf 17249067233) (lf 96218878664867))))) (node (node (node (node (lf 1204357) (lf 129205167022243) (lf 1098995421161226388) (lf 3162371)) (node (lf 10403111059) (lf 3691405347) (lf 1008928926708973726) (lf 105565599039546)) (node (lf 121506840682637) (lf 35738221977629) (lf 15638257833) (lf 121506840682637)) (node (lf 55528357404707) (lf 125907840344261) (lf 2056437) (lf 55528357404707))) (node (node (lf 13221601413) (lf 8707655931444491223180) (lf 794711) (lf 3211543)) (node (lf 117108525670547) (lf 32988906012692) (lf 6778806307) (lf 123159664394326)) (node (lf 10671579287) (lf 35738356244535) (lf 16846282987) (lf 10671579287)) (node (lf 125906229436579) (lf 15436677319) (lf 16443547829) (lf 125906229436579))) (node (node (lf 86321394720901) (lf 16040452267) (lf 14967087323) (lf 3260783)) (node (lf 47832447049751) (lf 12953510057) (lf 9003074085041039229092) (lf 47832447049751)) (node (lf 87046200935750735069642768) (lf 106115691405471) (lf 1648386740300103726) (lf 87046200935750735069642768)) (node (lf 56628003282983) (lf 15705260236) (lf 16577781975) (lf 56628003282983))) (node (node (lf 3288473609) (lf 12953460911) (lf 123709890863261) (lf 1277980)) (node (lf 10805780631) (lf 105015911276699) (lf 9076870067985174806694) (lf 10805780631)) (node (lf 7084274890716363292816) (lf 35738356162593) (lf 15638077617) (lf 7084274890716363292816)) (node (lf 216195324652584968) (lf 123709085524113) (lf 572024230804963390) (lf 216195324652584968)))) (node (node (node (lf 1089541) (lf 1053944579064422562) (lf 47834326425623) (lf 3260675)) (node (lf 29139004465171) (lf 12550840499) (lf 436900847076114464) (lf 117660629778496)) (node (lf 8117414157133615939724) (lf 106115557187765) (lf 128108474212521) (lf 8117414157133615939724)) (node (lf 55528357437477) (lf 125908377247941) (lf 2056439) (lf 55528357437477))) (node (node (lf 7231862348606289805445) (lf 3288719403) (lf 712729) (lf 3178785)) (node (lf 117108525703317) (lf 9002857884217955877012) (lf 15772475619) (lf 1835104)) (node (lf 14966841503) (lf 35738356211759) (lf 1941613) (lf 14966841503)) (node (lf 99517145063557) (lf 40136939708425) (lf 974951) (lf 99517145063557))) (node (node (lf 112710479093893) (lf 1450033) (lf 14967070931) (lf 3252619)) (node (lf 100615582834835) (lf 12953493657) (lf 9003074085041038983332) (lf 100615582834835)) (node (lf 123705863954585) (lf 140200686117023) (lf 17114718439) (lf 123705863954585)) (node (lf 10847144912193109418018) (lf 15906513101) (lf 8523833451) (lf 10847144912193109418018))) (node (node (lf 11879456909) (lf 106114751766673) (lf 995415378645057692) (lf 126455112319016)) (node (lf 102815008792731) (lf 7010609527555859234970) (lf 57731273498665) (lf 102815008792731)) (node (lf 2886000675) (lf 35738289045536) (lf 1153052362329948336) (lf 2886000675)) (node (lf 468400752277356552) (lf 14430150867) (lf 140204578693311) (lf 468400752277356552)))) (node (node (node (lf 4630683653) (lf 59927477755949) (lf 999917328870719638) (lf 3162383)) (node (lf 29139004465157) (lf 12282388643) (lf 1153045214564942032) (lf 117661166649416)) (node (lf 2214846487) (lf 103916399665309) (lf 7449960547) (lf 2214846487)) (node (lf 55528894341157) (lf 954875284611965060) (lf 2056419) (lf 55528894341157))) (node (node (lf 84122371432581) (lf 3154468903) (lf 696393) (lf 3178801)) (node (lf 99516339626117) (lf 531458844581576726) (lf 1876069) (lf 99516339626117)) (node (lf 35736342749209) (lf 69823350956063) (lf 15906676941) (lf 35736342749209)) (node (lf 125906229502117) (lf 936859236700815496) (lf 8523800663) (lf 125906229502117))) (node (node (lf 148437157003280) (lf 26941055115281) (lf 16846119067) (lf 109961363914776)) (node (lf 118209782145171) (lf 100067639099544) (lf 4353900032388126785574) (lf 118209782145171)) (node (lf 123705863938201) (lf 140200551866543) (lf 140203773452463) (lf 123705863938201)) (node (lf 127005338427555) (lf 13758931085) (lf 17114816731) (lf 127005338427555))) (node (node (lf 14027071633) (lf 11879653521) (lf 123710025195735) (lf 102266661453876)) (node (lf 120409073868947) (lf 9224218816401005428890) (lf 7047258185) (lf 120409073868947)) (node (lf 12013854883) (lf 12953559201) (lf 974947) (lf 12013854883)) (node (lf 8560081976655523119240) (lf 14430134419) (lf 9445881521099197104318) (lf 8560081976655523119240)))) (node (node (node (lf 11074084997) (lf 130303739125925) (lf 9076798001593970114710) (lf 3293455)) (node (lf 86321931657363) (lf 6863008549520194945170) (lf 1153045214564843680) (lf 117661971955796)) (node (lf 6375596055) (lf 106115557073053) (lf 15906726115) (lf 6375596055)) (node (lf 99517145063587) (lf 56630687899719) (lf 1859763) (lf 99517145063587))) (node (node (lf 110511187435657) (lf 12819243183) (lf 794649) (lf 3342663)) (node (lf 1237015) (lf 9076653868811560468630) (lf 486445941139210276) (lf 1237015)) (node (lf 53330676293661) (lf 69823216705567) (lf 1067481769849749676) (lf 53330676293661)) (node (lf 8412526037914533249156) (lf 181426532859980) (lf 7986667575) (lf 8412526037914533249156))) (node (node (lf 11678236816) (lf 97318524526761) (lf 123709890977949) (lf 98966515908636)) (node (lf 963870386419851410) (lf 4501284810151336230938) (lf 9076870068535266394278) (lf 963870386419851410)) (node (lf 106113677861009) (lf 9371810785588483047582) (lf 16040960209) (lf 106113677861009)) (node (lf 1035923583082487970) (lf 15101206733) (lf 2089087) (lf 1035923583082487970))) (node (node (lf 1812111379) (lf 3959857203) (lf 123710025162911) (lf 105565330604086)) (node (lf 3394471143134332141580) (lf 35738222026781) (lf 15638257893) (lf 3394471143134332141580)) (node (lf 24741763391523) (lf 55531042054213) (lf 811059) (lf 24741763391523)) (node (lf 102816082665643) (lf 121510330671253) (lf 17249067201) (lf 102816082665643))))) (node (node (node (node (lf 1335429) (lf 837765199746654370) (lf 9003002017000365523092) (lf 3195139)) (node (lf 7748434236364146507923) (lf 3691405331) (lf 1144037465621479582) (lf 116560715481146)) (node (lf 6936696433977169445004) (lf 35738221912093) (lf 128108608430249) (lf 6936696433977169445004)) (node (lf 55528894275619) (lf 125908377215173) (lf 2007267) (lf 55528894275619))) (node (node (lf 11074183301) (lf 8707709976289488486540) (lf 6510272537) (lf 3277079)) (node (lf 117110136283283) (lf 29140413874196) (lf 15504023779) (lf 125358687682646)) (node (lf 12819095707) (lf 35738356244527) (lf 16040943787) (lf 12819095707)) (node (lf 99517413531813) (lf 15436792007) (lf 16443416757) (lf 99517413531813))) (node (node (lf 95117487743109) (lf 12819226791) (lf 14832853203) (lf 3285391)) (node (lf 10256777031044749778962) (lf 12953510041) (lf 8707908163813707907236) (lf 10256777031044749778962)) (node (lf 88521357631641) (lf 140200686117051) (lf 16040943847) (lf 88521357631641)) (node (lf 56628540153895) (lf 7315497029) (lf 16577781943) (lf 56628540153895))) (node (node (lf 5435957257) (lf 106114751766697) (lf 121510330736797) (lf 102265856147496)) (node (lf 10268893321) (lf 105015911211163) (lf 1908841) (lf 10268893321)) (node (lf 8264866511433774596240) (lf 35738289143856) (lf 1153052362330144976) (lf 8264866511433774596240)) (node (lf 468400752277372964) (lf 14027399313) (lf 572024230268092478) (lf 468400752277372964)))) (node (node (node (lf 1409359877) (lf 1417261) (lf 52232641372183) (lf 3326211)) (node (lf 46732801122323) (lf 12148170915) (lf 123710025212113) (lf 125357211287616)) (node (lf 8117414155484147122316) (lf 106115557187757) (lf 15638012073) (lf 8117414155484147122316)) (node (lf 29139809902597) (lf 117111747289221) (lf 2023651) (lf 29139809902597))) (node (node (lf 1122313) (lf 3288719399) (lf 6510256201) (lf 3211559)) (node (lf 99516071190661) (lf 1499191) (lf 15504007331) (lf 1867876)) (node (lf 8191210140627843104918) (lf 35738356211743) (lf 15906726117) (lf 8191210140627843104918)) (node (lf 125906229469349) (lf 110514274869385) (lf 974935) (lf 125906229469349))) (node (node (lf 112711552966797) (lf 35737416622125) (lf 16846151899) (lf 3187075)) (node (lf 118207768879251) (lf 12148088985) (lf 1892455) (lf 118207768879251)) (node (lf 123708011454623) (lf 105015911309487) (lf 16040911023) (lf 123708011454623)) (node (lf 127004935774371) (lf 14027432077) (lf 8523833403) (lf 127004935774371))) (node (node (lf 14026940557) (lf 12953460909) (lf 1826911) (lf 1376296)) (node (lf 102814874558611) (lf 9224227824150620029098) (lf 7047274569) (lf 102814874558611)) (node (lf 11208532131) (lf 35738154827808) (lf 1153052362061512880) (lf 11208532131)) (node (lf 11342766245) (lf 14698586323) (lf 9445881521099734106334) (lf 11342766245)))) (node (node (node (lf 4630814725) (lf 2213825486369090469900) (lf 1108007568553951382) (lf 3211535)) (node (lf 46732801187861) (lf 12282388627) (lf 1013431976714698912) (lf 123158724870216)) (node (lf 4228128799) (lf 103916399599773) (lf 8255299691) (lf 4228128799)) (node (lf 55528357404677) (lf 1026932878649892996) (lf 2056403) (lf 55528357404677))) (node (node (lf 92918464454789) (lf 7449468967) (lf 5704851481) (lf 3277117)) (node (lf 117108525670533) (lf 531454995955236886) (lf 486445941139456068) (lf 117108525670533)) (node (lf 53330676293663) (lf 34638576148527) (lf 15906676909) (lf 53330676293663)) (node (lf 125905692565637) (lf 1044945627757707400) (lf 8523800631) (lf 125905692565637))) (node (node (lf 1302673) (lf 35737416605713) (lf 9224371956933029675162) (lf 116558433779736)) (node (lf 118209782210711) (lf 105565331456152) (lf 4353927054535982366758) (lf 118209782210711)) (node (lf 106113677893777) (lf 140200551866527) (lf 1144045712696983726) (lf 106113677893777)) (node (lf 127005875298467) (lf 15906611405) (lf 17114816699) (lf 127005875298467))) (node (node (lf 14027202705) (lf 12953460881) (lf 140202833862875) (lf 116560312827956)) (node (lf 981871590655615122) (lf 1548349) (lf 7047258153) (lf 981871590655615122)) (node (lf 15235113123) (lf 9445602264933595480224) (lf 974899) (lf 15235113123)) (node (lf 32438613270563) (lf 14698569875) (lf 9445881518900173848766) (lf 32438613270563)))) (node (node (node (lf 13221568645) (lf 130303739076749) (lf 6510272597) (lf 3326223)) (node (lf 99516071190675) (lf 1482805) (lf 1153045214430625952) (lf 123159530176596)) (node (lf 10805829787) (lf 103915996946589) (lf 16846266603) (lf 10805829787)) (node (lf 125905424130211) (lf 179226167279687) (lf 1728691) (lf 125905424130211))) (node (node (lf 110512261243017) (lf 16040468655) (lf 598041) (lf 3244363)) (node (lf 30238247673875) (lf 12953510069) (lf 128108474179749) (lf 30238247673875)) (node (lf 35736342700049) (lf 69823216672815) (lf 1957999) (lf 35736342700049)) (node (lf 1368103) (lf 1794253) (lf 17114783975) (lf 1368103))) (node (node (lf 1187857) (lf 106114751783085) (lf 121510733455517) (lf 102265050841116)) (node (lf 1253401) (lf 105016045559987) (lf 8781695141208057757862) (lf 1253401)) (node (lf 123705863905425) (lf 9371806279240076607646) (lf 17248936169) (lf 123705863905425)) (node (lf 1035927981531660455) (lf 123709085556881) (lf 69827243663455) (lf 1035927981531660455))) (node (node (lf 1812127763) (lf 3557187619) (lf 140202833862815) (lf 116560447045686)) (node (lf 3394471143134332092428) (lf 33539064504365) (lf 128108608659657) (lf 3394471143134332092428)) (node (lf 29139809902627) (lf 55530236715013) (lf 679987) (lf 29139809902627)) (node (lf 102815948431523) (lf 1098999269653364932) (lf 141304358772929) (lf 102815948431523))))) (node (node (node (node (lf 1335443) (lf 1053937981860438178) (lf 1098999269653250196) (lf 3227907)) (node (lf 1220629) (lf 3959840803) (lf 1144036915530088606) (lf 1523770)) (node (lf 8117288054694580748428) (lf 33538661785629) (lf 15638241481) (lf 8117288054694580748428)) (node (lf 29140078370853) (lf 117111478853765) (lf 2007251) (lf 29140078370853))) (node (node (lf 13221666949) (lf 8707709974640019669132) (lf 712777) (lf 3326231)) (node (lf 86321931657349) (lf 32988905898004) (lf 15772459235) (lf 1753174)) (node (lf 14966579355) (lf 35738356244511) (lf 15772442795) (lf 14966579355)) (node (lf 95119098552453) (lf 1646665) (lf 2023543) (lf 95119098552453))) (node (node (lf 95118293082253) (lf 16040452263) (lf 16846135515) (lf 3309935)) (node (lf 10256777044239291965458) (lf 12282306713) (lf 9003056068993060733092) (lf 10256777044239291965458)) (node (lf 106113677910173) (lf 140200686117047) (lf 17114718443) (lf 106113677910173)) (node (lf 56628540137507) (lf 14027432133) (lf 16577650871) (lf 56628540137507))) (node (node (lf 3288604689) (lf 97318390276241) (lf 1008927827197329612) (lf 109962437656616)) (node (lf 720660063086346376) (lf 138001528610971) (lf 7047274597) (lf 720660063086346376)) (node (lf 2617548835) (lf 35738289143840) (lf 1153052362330144944) (lf 2617548835)) (node (lf 468396903785332744) (lf 15101206673) (lf 572022031244836926) (lf 468396903785332744)))) (node (node (node (lf 2483101701) (lf 33538393350181) (lf 122609976533143) (lf 3350935)) (node (lf 29139004497941) (lf 12148170899) (lf 141302345490653) (lf 1572928)) (node (lf 8117414157133615890572) (lf 106115557187741) (lf 1049465172316979368) (lf 8117414157133615890572)) (node (lf 55528894308389) (lf 125907840311429) (lf 2023635) (lf 55528894308389))) (node (node (lf 40134926082057) (lf 4228259887) (lf 794709) (lf 3227943)) (node (lf 117108257235077) (lf 279253416822489110) (lf 15772442787) (lf 1884262)) (node (lf 1318945) (lf 69823350956087) (lf 15906726061) (lf 1318945)) (node (lf 125905424130181) (lf 114912455598217) (lf 974903) (lf 125905424130181))) (node (node (lf 918820095555379332) (lf 35737416622121) (lf 14967070875) (lf 3219847)) (node (lf 118208171548823) (lf 12953395353) (lf 4353927054535982596166) (lf 118208171548823)) (node (lf 88521223381137) (lf 105015911309471) (lf 17114718383) (lf 88521223381137)) (node (lf 127005338443943) (lf 14832738501) (lf 8255266875) (lf 127005338443943))) (node (node (lf 14026940553) (lf 11879686289) (lf 69825498701911) (lf 116559775957036)) (node (lf 120409073885339) (lf 9224227824150620029082) (lf 7047274537) (lf 120409073885339)) (node (lf 11476967587) (lf 12953575601) (lf 1153051262549885104) (lf 11476967587)) (node (lf 11342749833) (lf 14295916691) (lf 9445881521099734106302) (lf 11342749833)))) (node (node (node (lf 9463472261) (lf 97318390292645) (lf 1108003719927611542) (lf 3244303)) (node (lf 46732801122309) (lf 12550824099) (lf 1153045214564941984) (lf 126457259802696)) (node (lf 6375612447) (lf 106115557138605) (lf 7449960491) (lf 6375612447)) (node (lf 55528894275589) (lf 1026937276964839556) (lf 2056371) (lf 55528894275589))) (node (node (lf 92919001325701) (lf 11879702699) (lf 696345) (lf 3350935)) (node (lf 117110136348821) (lf 531458844581478422) (lf 486445941139456036) (lf 117110136348821)) (node (lf 35736342732825) (lf 34638576148511) (lf 15906480301) (lf 35736342732825)) (node (lf 125906229436549) (lf 1044949476249747592) (lf 7986798679) (lf 125906229436549))) (node (node (lf 1433745) (lf 35737416572945) (lf 1810525) (lf 117657945423896)) (node (lf 819742003801809042) (lf 105565197238424) (lf 131407277777063) (lf 819742003801809042)) (node (lf 123705863938193) (lf 140200551833775) (lf 16040960233) (lf 123705863938193)) (node (lf 127005875364007) (lf 8707854109071898083468) (lf 16846250171) (lf 127005875364007))) (node (node (lf 7674638256168252833928) (lf 1466419) (lf 123710025195679) (lf 117659824472116)) (node (lf 981886983952621714) (lf 35738222026805) (lf 57731139051561) (lf 981886983952621714)) (node (lf 8338730055520019054755) (lf 1613893) (lf 1007715) (lf 8338730055520019054755)) (node (lf 10994736881380318601250) (lf 1744981) (lf 9408965512754617893054) (lf 10994736881380318601250)))) (node (node (node (lf 10000375941) (lf 6936768500368374268044) (lf 712789) (lf 3178773)) (node (lf 117108257235091) (lf 33538661720085) (lf 1859683) (lf 126458065109076)) (node (lf 12819112095) (lf 864795044787617948) (lf 15906726059) (lf 12819112095)) (node (lf 99517413499043) (lf 127008023060679) (lf 9224480056518695862450) (lf 99517413499043))) (node (node (lf 756688309946753156) (lf 11745452199) (lf 1794139) (lf 3318163)) (node (lf 30238650343447) (lf 12282405033) (lf 130307497435301) (lf 30238650343447)) (node (lf 53330676293657) (lf 106115691405495) (lf 69826438291503) (lf 53330676293657)) (node (lf 30239321546787) (lf 1925325) (lf 17114783959) (lf 30239321546787))) (node (node (lf 2214731789) (lf 11879702701) (lf 123709890928845) (lf 105563585773596)) (node (lf 2214797335) (lf 103916399648939) (lf 9076843046387410583718) (lf 2214797335)) (node (lf 123708011454617) (lf 1581121) (lf 17248936145) (lf 123708011454617)) (node (lf 1384489) (lf 14027432081) (lf 572024230805094494) (lf 1384489))) (node (node (lf 10134659219) (lf 3557187603) (lf 140202699612375) (lf 123157516910646)) (node (lf 121506840682651) (lf 33539064504349) (lf 128108608659625) (lf 121506840682651)) (node (lf 55528088969251) (lf 11953868503918762827780) (lf 549504032302579762) (lf 55528088969251)) (node (lf 129205167038635) (lf 990909030104334484) (lf 17248821441) (lf 129205167038635))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xac2359c38507f9 0x1ad60e284d10af6 0x1ade0cd81ab0011 0x1ae60ab814900b5) (w 0x964309864d0c65 0x183c306425980a6 0x9cc2b6460d8002 0x92c1b2463387ce)) (q (w 0x181c325863c8d77 0xa8a1ddc0010776 0x9ec150463d84f2 0x181e30486068d7b) (w 0x193c30a46098002 0x1afe00080530c0a 0x1284360c18b096d 0xfd61fa859e8d87))) (q (q (w 0xd9a362c13b06cd 0x63c15046c7827e 0x1b2e29a84c28d93 0x130a35ac5b90d69) (w 0xac2366c5350366 0x58402d46cf838a 0x64c15046d1829a 0x1b560c382a08da7)) (q (w 0x183e029860f0c39 0xad230ec0470451 0x1b5e2dc84d10af6 0x1a5a36cc0b70555) (w 0xfbc200469789de 0xfac20846db813e 0x1b7e21586928dbb 0x1052370c1c509a1)))) (q (q (q (w 0x20c06b46e387d6 0xa3400446e58246 0x13fc26d46e7851e 0xfac20b46e9894a) (w 0x1bb623084008dd7 0x178a234c3c108d1 0x49c07a46ef8672 0x1bce138856c8de3)) (q (w 0x159a37ac5a50d41 0xfbc04246f784e2 0x1bee04f80088df3 0x1bf625084e70971) (w 0x1052318c64f0c61 0x1bec20146ff8b7e 0x1c062d085990952 0x16a381c3ed0801))) (q (q (w 0x16a382c23b023e 0x9e415847078686 0x1c2e13c82a48e13 0x1c362d08385098d) (w 0x1c3e1cf85c3082d 0x1302388c19f0555 0x90402d4713894a 0x1c5e18086708e2b)) (q (w 0x1c5238cc1fd0441 0x1c5617782f3023e 0x1c1a237c46f0bc5 0x175435847078682) (w 0x1c760a980e68e37 0x17c238fc1fd05e5 0x16a390c4790b7e 0xbb2391c35306aa))))) (q (q (q (q (w 0x12a42614725869a 0x1ca607686f88e4f 0x130220dc39f0835 0x7ec392472b870a) (w 0x3ac1a782ee8e4b 0x1cbe392805b0e5b 0x1cc62da83390565 0x1cce2a782610ad9)) (q (w 0x16242c180470e5d 0x15d42bc85e28e6b 0x1ce62e682d88e6f 0x17962f385710bc9) (w 0x179e093844f0909 0x1cee031806106d5 0x1cf61d285050741 0x12da39fc64f0c09))) (q (q (w 0xbdc15047418942 0x98c02d474384f6 0xe041fe474584ea 0xe41c383b48e8f) (w 0x1d2e05784028e93 0x14b43a6c4a70981 0x986130805a8e9f 0x10423a8c1790541)) (q (w 0x13623a9c47307e2 0x131a3aac5450956 0x1d5e2d081af0722 0x12941c284fd098d) (w 0x1d6e1c583fc8eb3 0x264301864d0c3d 0x112407a461f8002 0xcfc17740818102)))) (q (q (q (w 0x13c40f3475d8522 0x7140f2475f838a 0x1b3a3b1c4eb0ec3 0x9ec36a46cf8b72) (w 0xe24263476585fa 0x70419a82b08ecf 0x1dae02682288ed3 0x43a3b6c2f906c9)) (q (w 0x6f40f2476f809a 0x1dce06884168ee3 0xd9a3bac4a10969 0x1de617d8777826e) (w 0xaaa3bdc4fb0985 0x4ec1b6477d8366 0x1e0609380f68eff 0x160c24e83c707f9))) (q (q (w 0x9441b647838b2a 0x185630a80528f0b 0x16a3c3c53d0ad5 0x134a12ec26b04ba) (w 0x16ec15947898736 0xdec3ba478b8182 0x1e3e0c7870a8f1b 0x2f605f80bd0d7d)) (q (w 0x2fe1ff8587080d 0x1694201859d0555 0x101e2eb875c87ff 0xad23c8c3eb0801) (w 0xbdc151479384f2 0x6f415d479584f6 0xa2c18882aa8f2f 0x1e6e04782a28f33)))))) (q (q (q (q (q (w 0x105c20c83f10909 0x16f42a584d88f3b 0x184632586108f3f 0x180e32686030001) (w 0x1cd43d0c14f021d 0x1cd62c185890e5e 0x136a3d0c0470f41 0x16042c281cf0a9a)) (q (w 0x1e960fe81768f47 0x1e9e0cc81fd043d 0x167a3d4c525040d 0x2ec20a47ab8b8e) (w 0x1ebe2ba82a28f5b 0x13123d8c5070981 0x17ca265c4cb0b0a 0xa822f9c5f50b16))) (q (q (w 0x1ece0c385f584f2 0x19aa333c6970ccd 0x199e33384f909da 0xf261e783c90761) (w 0x19ae22284430821 0x1a5e1ea85190785 0x13160d484a50989 0x10423dac0cd0829)) (q (w 0x9e436447b7873e 0x1eee04a863c8f73 0xdd2235c0f908d5 0x1efe18687bd868a) (w 0x15aa3e0c32106e9 0x11c08247c38a6e 0x111c22482ee8f8b 0x1f2613c86ce8f8f)))) (q (q (q (w 0xbae178859705d5 0x1862178c40d09a5 0xb4073440d8c8a 0x170c1cf84188c33) (w 0x104c2c784188f97 0x14d40d484ca8827 0x184c326862a8833 0x1ea42f7461380a6)) (q (w 0xbac1778591052e 0x98c2fd874501d6 0x18ae2ea8345061e 0x1ef20b9c1730b3d) (w 0xbb2315c30f0c56 0xa44326c5d703fe 0x1f3618a864c8f7b 0x34420947cf8522))) (q (q (w 0x111c22185f08fa3 0x1f561f084948fa7 0x3a400086070c51 0x181e2eb82ec81d3) (w 0x16a314c1fd05d9 0xa923ebc26f04be 0x15ec25b47d98af6 0x1f762c984da8fb7)) (q (w 0xa8a3efc4a902ed 0x1c438247e18122 0x1c160e281e680e3 0xad2302c6050001) (w 0x17542fb47e38182 0x17ec3df47e58b82 0x439f86228f7f 0x103620680528e7f))))) (q (q (q (q (w 0x1f9e2e1839f09b1 0x2023f4c4a109a1 0x90c3d440818202 0x1d662d087588203) (w 0x1e8a3d4c3510fc9 0x168c36647a38a06 0x1cc614087308d9b 0x1d02392c2910e49)) (q (w 0x13fc262474189ce 0x13fe13687be898b 0x1b0a3c1c45f0f05 0xa4439746c389d6) (w 0x13fe27f862a8e5f 0x2315c3150e69 0x185c02940018c16 0x14e30d80528c17))) (q (q (w 0x181230bc64f0c41 0x192c31746058c9e 0x188632286428c37 0x14a000c6450001) (w 0x18dc31340538c7e 0x18be18a872e8c4f 0xf0a27fc5fb09fd 0xa5c00446378a5e)) (q (w 0x190e07980088c7f 0x137626e858d09c1 0x1012322c2790565 0xbca325c5890b3a) (w 0x3ac175464f852e 0x212397c70700b6 0xa641f780c901e2 0x1cd62d084c88193)))) (q (q (q (w 0x1efe075834f05d5 0x190e2ec864305dd 0x1f9613e827f0c11 0x1da359c5a10d65) (w 0x18fa3f5c03b07ca 0x129c2cf463f8532 0x170c1d147ed8b42 0x194a3f7c413082a)) (q (w 0x195a3f8c43b0872 0x194a32bc427087a 0x115232bc6570dbe 0x160c17746df8bb2) (w 0xa6432683c28fe7 0x7f430383c28c9b 0x187618a861c8feb 0x1fde091808301b5))) (q (q (w 0x79a3fcc5b50561 0x1db20bdc1bf02f6 0x1664208476d84a2 0x173e2e782d88ff7) (w 0x13ac3fec4a109a5 0x11ba3ffc5b9038a 0xdec25c446f8b66 0x1734194846e9003)) (q (w 0xcc4199860a88df 0x20160c382a69007 0x1ec2403c3290ef1 0xcec2f143838706) (w 0x1ec625480088677 0x136a404c3290bc5 0x11c419d480b8a7a 0x45c2f1433b8b9a))))))) (q (q (q (q (q (q (w 0x1cfc063480d822a 0x93c1928364818f 0xaac14482d48e7f 0x1db6194876c901f) (w 0x3e0f2800f03d1 0x1e5a362c2fb0d89 0x5fc25b47978642 0x204615e868082ff)) (q (w 0x1ac2409c1b30ce1 0x19e240ac6ab0bf2 0x10dc3504817857a 0x198a40dc6591033) (w 0x132240ec671063a 0x11e424c481f8952 0x4f609e860a9043 0x106a411c54b0d5d))) (q (q (w 0xd1c390441b8b86 0x5fe251817e904b 0x1b3a251c43d0d21 0x75426d48278502) (w 0xd92414c5c5095a 0x17b2127c24f0662 0x1da2415c5470ba2 0x44416d47698502)) (q (w 0x8d411881e48223 0xc9c0888366846b 0xc9e25286cc8223 0xcd619b83350c15) (w 0x15fa19bc5fd1041 0x6dc00445138a26 0x20b625486cc9043 0x2f2417c24703b1)))) (q (q (q (w 0xad40f4818904a6 0x16e40e2875f02f6 0xdd20bdc02f09e2 0x94e13681898636) (w 0x100a418c1c503d1 0x131c419c5850b32 0x1e6241ac5a1070a 0x1f0a41bc5a50162)) (q (w 0x18123e1c26f07be 0x2241cc283050a 0x5da41dc293052a 0x15e42f0483d8406) (w 0x23c17f82a2907f 0x210e17a83749083 0xff420080270729 0x1f640c784b8908b))) (q (q (w 0xddc1d947d9831e 0x9e419782b28767 0x9861398260908f 0x9ce14c80ed05dd) (w 0x24314c2970c51 0x1894062484984e6 0xad415880010232 0x213609a83669097)) (q (w 0x1fba427c59d0801 0x22428c0bb08da 0x1f62429c1a1036a 0xe6c26747d98122) (w 0x215e1c3874a90ab 0xeca42cc0bb0825 0xff21d9c4b9005a 0x61c0f5485b87d6))))) (q (q (q (q (w 0x17140ea82ba90bb 0x16343b9485f8526 0x4c30f48618b32 0x21961bb840490c7) (w 0xa823ecc37b0fb1 0x23c15348678fb6 0x95c0a0836c90d3 0xac40f082a090d7)) (q (w 0x1c22436c27906ca 0x105a437c32f0b6a 0xad426980bb0732 0x6d41e3839290e3) (w 0x14d426084c30ade 0x4a406b487384da 0x21d6134856681af 0x16f42f6812b0bdd))) (q (q (w 0x168439548778a96 0x11e42fc85ec8e57 0x16841e9839290f3 0x131426182290046) (w 0x131625285350352 0x136a0a3c14700b5 0x1f9a43dc5450956 0x51a43ec5450956)) (q (w 0x13ec193414782aa 0xa842bd84b8864f 0x220604582a290ff 0x2202441c57b0d91) (w 0x186c30548858fca 0x14340de81f28c37 0x180c31c837e910f 0x15fe2e5857e86ff)))) (q (q (q (w 0xffa301c3070da5 0x9140bb43ff870e 0x17641e142458482 0x14141cf84e08c73) (w 0x67400444e18b86 0x222e181868e9113 0x6ee00180070375 0xe5a3ecc4f70fb1)) (q (w 0x140ed4397803a 0x12ac2a284e2911b 0x11d42e985f0911f 0x36609180d89123) (w 0xb640b4822b0d7d 0x17ba1b1c14106c6 0x81a449c3490a9e 0x29400442078482))) (q (q (w 0x14fc2f048958802 0x3622d8c5b10662 0x60430440838106 0x19e417e867081b3) (w 0xfbc03f84048303 0x2d42cc840480ff 0xf3c1ca48978eae 0xf0a44cc4030802)) (q (w 0x129c44dc46508ba 0x225e3ab8391112e 0x17ba44ec0430209 0xeea44fc5d506a2) (w 0x1e221bcc37906fa 0x4321ddc4e90942 0x1ff23c4c31501da 0x73426d47fd89d2)))))) (q (q (q (q (q (w 0x28c00448a1895a 0x1d32452c0b51147 0x130a3a6c3850a16 0xbca453c58d0b02) (w 0xc1e08643040e 0x3ce0798299000e 0x81e095844b0909 0x1dc1eb80ff01e9)) (q (w 0x86410b821b05de 0x11400180290036 0x128427484b6808b 0x85e191882681ff) (w 0x187a10cc3850805 0x7fc179421b801a 0x128427488008c87 0x209e0fd82ec9003))) (q (q (w 0xdb419281410c15 0x924294432586ca 0x162c2c682418482 0x18e62eb86388b1b) (w 0x21f2064c09f0191 0x14cc1c1487d8a02 0x20f614b883c8707 0x1dca3bdc4a50ef5)) (q (w 0x16fc43c47738b8e 0x224e2fd889290f3 0x1d32274c4e90f19 0x1764079474d8b42) (w 0x1e3613d884081e7 0x1fd2420c5a1112d 0xc3c39747f5852e 0x18de29b86368e5f)))) (q (q (q (w 0x1312424c3151091 0x169444a44c589f6 0x20f6257883c912b 0x20ca262c2690989) (w 0x130244bc72b070a 0x1b7a454c5a11066 0x151429446df81de 0x432455c1ff0a5e)) (q (w 0x6f440548ad81de 0x211e2da88469017 0x9e42dc81c50569 0x22c644d8400915f) (w 0xa5c25681990f49 0x22ce39b86ce8f4b 0x22d60cf81b10011 0xf0a0a1c6130285))) (q (q (w 0x22de29986138a5a 0x22e60c6817d0c11 0x181a3dac3f30f69 0x3bc17746078a3e) (w 0x87a45ec5d91177 0x14b426148bf83f6 0x193e2eb864e9183 0x175c1a0820105d9)) (q (w 0x23160d182aa9187 0x892463c193054d 0xf2c2b348c98c6e 0x175444948cb8ada) (w 0x192e1c8864a919b 0x3bc2ec863f0e3d 0x24c3f2471f862a 0xa8412b88030fcb))))) (q (q (q (q (w 0xc0c1b68367054e 0x11a61df8468919f 0xf0a3fcc3390ff1 0x87429448d18a72) (w 0x18bc1ad82450492 0x12bc32785d7024a 0x11c1e187070e46 0x1c7c18a8297009a)) (q (w 0x1e2a10ec1fd000a 0x14c4468424584f2 0x193c23283c291a3 0x1438f83150216) (w 0x1f5c464464f83fa 0x874002871f11a7 0xc5417682f3024a 0x89a46ac29703fa))) (q (q (w 0x232246bc1a111a2 0x1c7c0fe821d00e2 0xf5a46cc315000a 0xb9c46a48db88ca) (w 0xb9e10e88d90c9e 0x87c2958179096d 0x7f4464464f844a 0x1c7c17387f5009a)) (q (w 0x3ac3eb8315000a 0x7f418a82e705d6 0x1e960e687a485cf 0xc54026821d0fe9) (w 0x1a0210ec0050e3e 0x19e435687f58f1e 0x1c4043810491ab 0x3ac3df82eb11aa)))) (q (q (q (w 0x67c0cc866d0fae 0x87446b8227044a 0xc54002871f03fa 0x666002871f0c6e) (w 0x23562bd85730561 0x1438f821d1191 0x1efc3eb81fd062a 0xaba10ec31503fa)) (q (w 0x772157c2b70aea 0xa043fc42b78472 0x1efe2ed835a8e3f 0x79a3fcc0790569) (w 0x71438f48c9831e 0x14ee106853a91af 0xaba04cc6170131 0x5043074617838a))) (q (q (w 0x1fee3fd84e291b3 0x6ce2d181b30f31 0xc601886110c15 0x762308c3230d89) (w 0xfbc00448dd82e2 0x23860d181b711bf 0xa9a30dc61b0395 0x169436c47e58fca)) (q (w 0x1df62d1877c8db3 0x1afa471c0490219 0xc1c31e48e582ce 0xbe4191836491cf) (w 0xca417b836691d3 0x226e44d866291d7 0xe1405f48ed8d42 0x19c425588aa91df)))))))) (q (q (q (q (q (q (q (w 0x19c2478c5d70d5e 0xf0447648f38a6a 0x14041f083b091eb 0x23e604882a491ef) (w 0x22aa47dc0870549 0x167a455c4ab0bae 0x9c200444d889a 0x6405f402787fa)) (q (w 0x23f60d381f3003a 0x198a47fc377017d 0xe3c265488b9116 0x1a3a480c539036a) (w 0x179c20a49038e2e 0x129429a872a920b 0x24261f586b2920f 0x1b2e0d484a50d95))) (q (q (w 0x76206bc0d70821 0x10d434e490b82da 0x1ab43ec86a08d3b 0x243633686990fb3) (w 0x167a487c5a90d61 0x1a04343871b0522 0x14043cf491185ee 0x15d436486ac8f3f)) (q (w 0x37414e82d68d93 0x244e2d686a685af 0x167a48ac54b10f1 0xe2c1e149178952) (w 0x246621d86aa8717 0x16b434088250d4d 0xff2412c5fd0b5e 0x1a841e1838b08be)))) (q (q (q (w 0x160c2ca85d10ba6 0x135c15d43fd904a 0xf1c02d871301aa 0x198a1e5c3dd0796) (w 0xcdc23182a305fe 0x17cc2a986d10796 0x1a1c1e1834708f2 0x174c34086af0d4e)) (q (w 0x165c2c185d50ba2 0x17f41fe8091104a 0x16ac2d685af121e 0x243219bc5750b4e) (w 0xf0c36887830f6e 0x17cc2ca85d10aa6 0xd1c23c87211122 0x16bc34086af0d4e))) (q (q (w 0x243c2fe85ab0b5a 0x246416b85a7066e 0xcde1c584c685af 0xaea1e5c5470bed) (w 0x1ea21fec3510522 0x137434383fd081e 0x1abc0e885030a96 0x169c17b89130d02)) (q (w 0x10021fec5af0b56 0x1ebc043808f1136 0x74443d84db0b0a 0x140c2a583fd0b4e) (w 0xb5c487891307d6 0x16ac35785af0d02 0xb5c16183fd8d1e 0x1aba207c5af0d02))))) (q (q (q (q (w 0xbfc32f44d78b56 0xbdc342465f8d06 0xbdc34346838d12 0x1654488868e8d13) (w 0x1a52368c5930b06 0x7442a584e10d3a 0x10ec35486a30cfe 0x16ac207890f05ae)) (q (w 0x1a02207c5af0b5a 0xbdc32e44e18586 0xf0a32fc65f0606 0x99c077807707ba) (w 0x18bc1778049006a 0xbdc34382911092 0x240c44582f50d1e 0x17dc2a885530d72))) (q (q (w 0x1a3a01ac88b08f2 0xd4401a42678d12 0x1ac4368891304ce 0xb5c2d485a7055a) (w 0x16bc3404035881e 0xd626b803507bb 0x21dc319873300b5 0x1f7443c455387c2)) (q (w 0x164c2fc85528c67 0x152c28285a709b6 0x140c2a584dc8aa7 0x198a2a9c5530742) (w 0xfac043808f0dda 0x154c20785750546 0xd416b81d1081e 0x1cf426d4553921e)))) (q (q (q (w 0xb5c2d3854b09c6 0x103c2c188788b27 0x7442a985850b26 0x243c2a582d7121e) (w 0x15d43f0869a8aa7 0x140c31945938b5a 0x128e21b84a28c67 0xb5c20786330b25)) (q (w 0xb5c0e8854b0b4e 0xf7401a890f0aa6 0xff43f0869e87bb 0x15d401a83dd0b56) (w 0xd62d782d709c2 0x12e216bc7a10c5d 0x1a640c7837b09ee 0xf762b986a10d5a))) (q (q (w 0xff61b2879703c5 0xd8a01dc03b00b5 0x10843484363826a 0x10b4349440f8d36) (w 0xe2a207c40f083a 0x75426f441d8fda 0x175418a82d68843 0x10b603a856685af)) (q (w 0x95c19244f78aca 0x15d439f81110c2a 0x53c02d41118ae2 0x152e2818874864b) (w 0x154e1c881b50e69 0x100c20087d30715 0xe443a545738b42 0xd601a86588b27)))))) (q (q (q (q (q (w 0x1bea2c9c5a10b25 0x17a42f5857310be 0x105441d859f0ba2 0x164c2d084a501a2) (w 0x169c487868107d6 0x244c35080350b5e 0x17a60a780e68ae7 0x18bc019c0a70066)) (q (w 0x222c48183511092 0x169c2f5c6d104ce 0x34448785af0b52 0x1dea319c0351226) (w 0xa8436a817911e6 0x1874317467f8aea 0x18143eb81110d0e 0x23cc33886630c12))) (q (q (w 0xa8436a817902fa 0xa8c04b8095011a 0x160c2c384150902 0x3442ba85a70cfe) (w 0xd431986ab121e 0x16bc34085731226 0x23b416b41118d1e 0x240c05583510f7a)) (q (w 0x1a84340888b04ce 0x16bc36482f50606 0xb5e0888035121e 0x243c1cf88610f3d) (w 0x44401a83f707ba 0x16bc34082d71226 0xa842f5867a85af 0x19ec34680d1031e)))) (q (q (q (w 0x169c08882d70d16 0x16bc2d685a90aea 0x2452088c035121e 0x11e406886ff0b2a) (w 0x444340890f1226 0xd2088c5af006a 0x198a088c111058a 0x1a0216bc6710636)) (q (w 0xd8a088c5af0222 0x444336431b80f6 0x44416380348223 0x21201ac5af0d02) (w 0xd426b411181da 0x29405c8008806b 0x1086256842087bb 0xfcc06989050109))) (q (q (w 0xc0c15344d7852a 0x75c1a682ba8ae7 0x2341b141d78b8a 0xd8e1c7802a811b) (w 0x1ca22bac1870e85 0x1b7a2c3c2910196 0x29c00445a787da 0x99c33c45ad8136)) (q (w 0x18ce38b86788bd7 0x1e541b2818d0119 0x63418d408d8e86 0x1d0c3ca82db06ca) (w 0x9ec2e6832911d6 0xe341e1467b8d0a 0x175c2ec84050012 0x1e84315862f0b2a))))) (q (q (q (q (w 0x161e055858705ce 0x1a1a315c67b0cd1 0x792237c6a708de 0x4ec3c2467b84a2) (w 0x1a163f282a08cff 0x2202344c3331099 0x22e4342468d84fe 0x4c409c860a8d0b)) (q (w 0x1a5612b88028d23 0x1a46348836d06ce 0x19b4343876d0ce1 0x27405680088d3b) (w 0x1a7e0d18820813b 0xaec176823f03b5 0xc0412883648d47 0xd9c32f86728d53))) (q (q (w 0xbb235cc13b0d8a 0x16a362c2bb02e2 0x19fa364c0ed0f8a 0x9fc10d467f860a) (w 0x86e15381eb04fa 0x1dfc1b386850d29 0x1a5609d83030d1a 0x50a351c6c50d45)) (q (w 0xccc0f5806180c2 0x1aa40c38785049e 0x412362c30104a2 0x95c0a146d1828a) (w 0x8a2376c36506ce 0x202229ac5350fae 0x177426846fb8b9a 0x51419245dd8aee)))) (q (q (q (w 0x23ac18d8364864b 0x9ec19485cd05b6 0xa8c150801105ee 0x10218dc27b05ee) (w 0x81c07382bb111a 0x167402c8055028a 0xe8c3b9879d0826 0x1e12103c0d10b8e)) (q (w 0x1e1433646ff8602 0x1c863a186868e2f 0x1c82394c6390e29 0x1cce3568721831e) (w 0xb0433c47358cda 0x16c01d85e88e7b 0xd9a01dc34f069a 0x23617b827b011a))) (q (q (w 0x176402c84850829 0x1a8a0edc1db0b2a 0x18cc402434d8522 0x21c2d681990ce2) (w 0x17a60978618869f 0x9440c386ff07fa 0x17a62f481ea87fb 0x186612881870dfe)) (q (w 0xec15d81db0699 0x66414885c7040e 0x23b42c3403b862a 0x1f3c18a80f90d42) (w 0x133401d867083b7 0x13bc30c84230d4e 0x63444286848077 0xdb412b88cf1006))))))) (q (q (q (q (q (q (w 0x198c103c13b06ce 0x18ca01dc03b1116 0x86c36a42bb83b6 0x19c210dc251030e) (w 0x13bc06e821b03b6 0x108c35341db81f2 0xb0415d81da8b0f 0x81c211866083b7)) (q (w 0x34415c81db1116 0x86a01dc42f0076 0x16b40cc866f0602 0x76e06e80f90156) (w 0x634302886b0c29 0xa8c153827d04fe 0x76c445824f0d12 0x10bc277803b010e))) (q (q (w 0x76e2d082188077 0x1e1201dc03b0cd9 0xec33c4219860a 0x1a0c315403b8582) (w 0x121409080e68437 0x10042018443075a 0x1bac1f583a3082a 0x168439942b98b8e)) (q (w 0x11bc06884cd0572 0xec217866d0436 0x197215cc2c10cf2 0x2ac3ca865f040e) (w 0x1992103c0870436 0x81e04382070f2a 0x2ac19486b90cb5 0xae410386750ce6)))) (q (q (q (w 0xee21782c10076 0x225a103c3c506fd 0xec34742b98a0e 0xaee18088048077) (w 0xdfe1c285070761 0x1a121d6c24f0d21 0xc0c1d683c58d1a 0xee01d86aa875b)) (q (w 0x16c237c0eb0da1 0x186600480490066 0x75c17a8633043a 0xc5430c462b8522) (w 0xa440eb8671043a 0x87644184b883af 0x1abc31583fd03ad 0xa442e380d109ae))) (q (q (w 0x198c33c803b0d4e 0x1a5433c403b8846 0x19c201dc03b03af 0xb0401d43fd8622) (w 0x1734194808c8077 0x86e10d8674811b 0x135e32d831b0cb9 0x236343808d0cf1)) (q (w 0xec33c831b0d0d 0x19e201dc66d0582 0xc6e0eb8663069e 0x86a1a7c0ab0cc5) (w 0x75c04684d70156 0x19b4160803b0636 0xee16386ab0d1e 0x1ac2046c0af0011))))) (q (q (q (q (w 0x9fc431403b8076 0x86e15082a704fa 0xc6e44c80290805 0x19ea088c3f30221) (w 0x95c00744d7838a 0x189441c800f881a 0x14fc23880c50c46 0x185c35a82850e6e)) (q (w 0xaaa206c1c50d9e 0xcbc20644718d3e 0x18842a0440d89de 0xbe434346198c6a) (w 0x1812310c67105f3 0x3143118625001e 0xa0c142811b0a7e 0x1b3c45986170d6a))) (q (q (w 0xbc2007c32f038a 0x13bc459861711aa 0x5b441742f1838a 0xd6a311c4df09b2) (w 0x334088411f823e 0x8c1ca41118532 0x18ae1c5840486b7 0xd9231ac13511b1)) (q (w 0xdaa32dc251060a 0xeea32ec2570272 0x26c08843bb838a 0x198605388e28cbf) (w 0x1784236853d0ff5 0xacc0de85790e6e 0x199605d85c3055e 0x11c2337c39f0f96)))) (q (q (q (w 0x168c054865f0516 0x16743d682b28ce7 0x14441bc467584ee 0xa143ed85e10972) (w 0xa0e2bc857b0506 0x19d21bcc42f0d41 0x67c38c45118b22 0x8c441f82b08ceb)) (q (w 0x7143f4467b845a 0x1b5c1cc88588d07 0x1a160e284ef09aa 0xa6407686430785) (w 0xfd614c83f48d1b 0x1a4600486390786 0x3d2209c0cf0825 0x10e434c4125824a))) (q (q (w 0x168420183850d2b 0x2ac445886c8d47 0x187a351c32f0d46 0x2403c81bf0016) (w 0x197c173884710de 0x63c2fa870b0bd6 0xfdc06e86710d5a 0x198c19786a9053a)) (q (w 0xa7434086a303ae 0xec1bc866d07d6 0xcbc178840c8017 0x2e0058586837f) (w 0x75e06e81bf0d5d 0x1a1a173c3130ce5 0xc9c34e440d8eda 0x19920ebc1d705ce)))))) (q (q (q (q (q (w 0x1abc173c70f073e 0xa2c18986d90636 0xfac05885a5065e 0x179c36884848cbf) (w 0x6c402486d90a22 0xfac2d2840108ba 0x226434e831d0162 0xcbc32f86af05ce)) (q (w 0xfac2d280dd037e 0x19e433181d70162 0x1ab40f0828283af 0xc9c15782b306d6) (w 0x1a6427c82190ce2 0x104420a839f0176 0xf3c1e1843f0886 0x170c200840308d2))) (q (q (w 0x19e435780b10b4a 0x6fc0eb80f90276 0xfac06e8681065e 0x19b41bc800b0076) (w 0x494179400b8b0e 0x2c347412585da 0x6fe42885e28017 0x21c055888b0c79)) (q (w 0x13bc178800e83af 0x17a41b5400f865e 0x1aaa0f0c2510316 0xc0436a400b8016) (w 0x96e12d88be8507 0x7ca157c1a9114d 0x19e218ec037034e 0x2a433143cf859a)))) (q (q (q (w 0x8960ff8224887f 0x8b40b380110d7d 0xd942fa80790282 0x21bc423868906ce) (w 0x59e13c832f0546 0x432234c1210909 0x1fbc2f3846911ea 0xe1c42380bb01ce)) (q (w 0xdc0d380490056 0x2ac0cc81110012 0xc0c445890304ce 0x59c1f583f705ea) (w 0xde401d800b0d02 0x2c16685870cf2 0xae0c985f48017 0x50a005c00b0d1d))) (q (q (w 0xd9c0338231101a 0x2e00586aa8077 0x1c24033822d11c9 0x1c02055c36506ce) (w 0x5e43cc4111815e 0x1d64470840282cf 0x1e4055422d870a 0x18aa055c0110c8a)) (q (w 0x8c62ca85d90bae 0x1962005c00b0d61 0x9bc30e44318862 0x2c21844698c5e) (w 0xbc27c81ea8863 0x179e2e286ae89f3 0x1a020e6c1cd0d5d 0x10522f4c32f057e))))) (q (q (q (q (w 0x14d2069c3f301a6 0xd7c218461d836a 0x8c1c944318bb6 0x1a0415f866c8c57) (w 0x197e0d187268c5f 0x199638f880b0bc1 0x1a1a218c4310d55 0x9541b4467387fa)) (q (w 0x1d021b4c3050272 0x45c37646898a56 0x2aa08bc24f06ce 0x175c1e1469d8226) (w 0x116c231868d8d1a 0x18e445d83c28d47 0x3b435181088d73 0x4ce099813c8d47))) (q (q (w 0x1d8a09ec1b10f31 0x1f8235fc2510316 0x45c2f146d184f2 0x1ae4231876e8db3) (w 0x6643e783150b5a 0x196436281530ce2 0xa4419086630912 0x10dc362c32f0d02)) (q (w 0x1a742fa46ff875a 0x1a7642383670c7a 0xa8a384c13906d9 0x8fc46e471984fe) (w 0xd6e1e9835a8e4f 0x1082399c3f711e9 0xd7c2f544218b8a 0x17ae2d1865e8b8b)))) (q (q (q (w 0x1912069c5c701a5 0x13ec4834645806a 0x1b2e27d86ca8cbf 0x19d2346c3150d19) (w 0xa4439643118622 0x1cb601a87928ceb 0x1a0a1ddc5bb0775 0x15c42ee44eb89d6)) (q (w 0x177618a86a28ae3 0x8b2341c3150d91 0x16cc178422d8b42 0x16ce2da866e85e3) (w 0x13aa022c0550089 0x16e434244eb8b72 0x1161de80448cdf 0xaca055c29f0155))) (q (q (w 0xa7e089880d0af2 0x6943cc46858286 0x149c0ba84b08d47 0xc4e189866282eb) (w 0x12c6232845d0d19 0x20f4294824703b9 0x21c47f41dd8406 0x7dc13f857e8a4f)) (q (w 0x72c31686310c0a 0x5ae01a823302d6 0x1084014c0290011 0x129427d877b0982) (w 0x7de12b87088397 0x142c38681111069 0x129c4604111870a 0x108601388a28467))))))))) (q (q (q (q (q (q (q (q (w 0x2fa2bfc0271129 0x22d4338460586b6 0x17340df87308c5b 0x18c629b856e837f) (w 0x1002364c0b5021d 0x16d433244218842 0x1c262ec838a8ccb 0x130239fc5d90b3d)) (q (w 0xa64004474b8a66 0x1dce140878a8edf 0x15fa3c1c46d0a21 0x20d23c9c599095a) (w 0x1bc01f801b0032 0x6e1c283b50762 0xb5201fc3810785 0x71c05e406f834a))) (q (q (w 0x2f615882b30392 0x1a020e3c2c10cb1 0xcbc32c83818582 0x8760c7821c8f2f) (w 0x1bfa3ccc2c70cd9 0x87237fc66d09ea 0x86e0c783ad0436 0xd7c00584310ca9)) (q (w 0x19e210ec5a90bb6 0x87416387970dfe 0x1ab419486870cb2 0x10c6350832f0d02) (w 0x196439e83ad0f31 0x71e0e386788dff 0x18dc3eb82250785 0x43c07780eb08c6)))) (q (q (q (w 0x17740048049020a 0x54c18a81990b5a 0x89635486630ce2 0x10c410e81c70f32) (w 0x17820e3c6ff0cb2 0xd9434385cd0076 0xd7c0e3873d04ce 0x16a4218821d0912)) (q (w 0x15b201dc6ff0cb2 0x2542b941c78a1a 0x1bfe20f86a68ae7 0x172c2a0473d8b66) (w 0x1cf423685e30bca 0x4c434c80530c8e 0x197412783670866 0x16a4340800f0d5e))) (q (q (w 0x1f5c1e9822880a7 0x23dc31183c30c6e 0xe7c239847b0b32 0x1a9c2e185b305ce) (w 0x10cc34c8501083e 0xbd417d868711e2 0x19c400786af00a6 0x16a40ef865b0d02)) (q (w 0xd9c14f86ec80a7 0x3a173c5a9049e 0x89439045418b52 0xdac39d8684844b) (w 0x62c128823503d6 0x1cf211ac4f50b52 0x18622d9c6af08da 0x173415883090382))))) (q (q (q (q (w 0x16cc2f187370b96 0x150424482e7046a 0x16a42198699044a 0xc2647883c2846b) (w 0x2ec22d846303c2 0x11b415986870faa 0x17842f285790b9a 0x2a42198699046a)) (q (w 0x198c0a982250cf2 0x13d402986810a82 0x14e32c821d0b52 0xf3a054c03b0d01) (w 0x16a418281e18d3a 0x4c433d8258844b 0x16a41b283670272 0xf3e1818678846b))) (q (q (w 0x19b41128235059a 0x19b42d481e0844b 0x8341668632846b 0x15e62ee80088a83) (w 0xb342e281990b5a 0x14ac0bc82290092 0x54c17a84e91002 0x2ec2d6871c89d3)) (q (w 0x19e42e286450332 0x19c433182cd007a 0x177418e80088b67 0x21bc0cc81bd0b5a) (w 0x140c16686790b8a 0x16cc34c84e90d5e 0x54c2a0867104d2 0x89411a866d0cc6)))) (q (q (q (w 0xec0298659043a 0x1a8435680a90862 0x14e16386808077 0x89632c80a9865e) (w 0x78211ac2c70cb1 0x1a0432c85a9044a 0x25c0b541e1846a 0xa9c2bd857d09de)) (q (w 0x1b5436281e3042a 0x50c33c805f030e 0xcbc199879700c2 0x1db412783650d0e) (w 0x94410e848906da 0x196a02fc1e10cda 0x25e1d686790f2e 0x17e0f0866d00be))) (q (q (w 0x16b427289010af1 0x66414886c50d72 0x1a0433c87cf062a 0xca419787970d0e) (w 0x198c0a9803b0642 0x11a20b5c21d0cb2 0xb0434386790ea2 0x1a0439b85c90b9a)) (q (w 0x5ac17381170db2 0x196410e84890cc6 0x23cc0f0866d0b52 0x45e02f86710076) (w 0xc9c357800f0701 0xeb408b400f8b52 0x17c338800f0cf2 0x196401d81e10cda)))))) (q (q (q (q (q (w 0x17e1e9862a801f 0x45e3c4804d0d19 0x1ca20b5c1790df9 0x434084804d008e) (w 0x78e2eb864283c3 0x1ce210ac32f0c5d 0xaaa0fac28703ea 0x113c378421d836e)) (q (w 0xf7c1378630844b 0x49c2278482846b 0xa1e23186aa84df 0xc8c34042e78cc6) (w 0xf4e0ca84b6863b 0x1aba037c06f0555 0x1143b544318d96 0x22f431b87d707be))) (q (q (w 0x3ac17681fb00b6 0x64c433404585de 0x118e2fc86aa87bf 0x11a629985070ac9) (w 0x1a02241c63d0d01 0x1a40844245848a 0x234426444b7821a 0x15062a3852889d3)) (q (w 0x1d2a07fc19301fd 0x117445645798716 0x16ce06086a68afb 0x19122e2c5330add) (w 0x1d6206fc36701be 0x188434745c98d3e 0x13e60c584f88b97 0xdb2101c20305d9)))) (q (q (q (w 0x181a2eec13b060a 0xbf415045f98e0e 0x209a30cc27b0326 0xd062c185890682) (w 0x15b2310c5d70b3d 0x175c38443e587ca 0x18c614687108c57 0x231a321c339037d)) (q (w 0x1d5c44446478602 0x312088c1110a16 0x31615a82b10232 0x3361f980cd082d) (w 0x2a1f9c44f0f01 0xfc4208875308fe 0x22438c400b806a 0x8c62d082308113))) (q (q (w 0xfc628085450acd 0x13a62d0859909d1 0x1b2232ec8d1103d 0xfe427446858092) (w 0x16fc2f743f987da 0x1a762e686ee89d3 0x1d4234fc5070e55 0xcfc16946c584f2)) (q (w 0xa4417646c986ea 0x89417746cb867e 0x89236cc007052e 0x40417682eb0532) (w 0x17542f785f10db2 0x3e21b800e844b 0xd9a36cc02f0e09 0x99416941138226))))) (q (q (q (q (w 0x14b42b246ed86ea 0xd142ea84e88ddf 0x13ee27d86ae89d3 0x15521d1c4cd0745) (w 0x13341d24555899a 0x129625286ae874b 0x1aba255c4ab0d5d 0x137c35744d989b2)) (q (w 0x136e26d86ae89bf 0x1aba26ec4dd0d5d 0x140435744e389c6 0x13f627e86ae8a03) (w 0x1aba287c4cd0a1d 0x140c35745058a0a 0x170e2e186ae8a07 0x1aba2dec5bd0d5d))) (q (q (w 0x12b435741d183a2 0x15162a286ae895b 0x1aba2a8c5510d5d 0xe7c357454d8a9a) (w 0x7560ea86ae873f 0x1aba0e7c1cf0d5d 0x1c3c35741d383a6 0x1c163ac86ae8de3)) (q (w 0x1aba333c4cd0ccd 0x20a435747098f46 0x1c463bd86ae8e1f 0x1aba38cc87b0d5d) (w 0x1f9c357471d90fa 0x131626286ae8e43 0x1aba193c3270d5d 0x1e943574729911e)))) (q (q (q (w 0x106e20d86ae8e73 0x1aba39ec8ab0d5d 0x133415b465f8cbe 0x1c4e38986ae856f) (w 0x1aba2a5c54b0d5d 0x188c35746e98dd2 0xd36266834c8c47 0x1aba116c22d0d5d)) (q (w 0x72c357474b9142 0x77626681dc8397 0x1aba3a8c7550d5d 0x199435747538f26) (w 0x17262e486ae8ccb 0x5d21f8c3f10d5d 0xd242f94175899a 0x35c20b44cd8a9e))) (q (q (w 0x135e27784d681af 0x2012357c38d11b5 0x8e40ec4755860e 0x1d660c9874083b3) (w 0x1dae1f585c30b3d 0x1c0fe81990249 0x8bc0318030824b 0x1f2408c87631192)) (q (w 0x71413c8035056a 0x46605887908063 0x2aa3bdc0c10e61 0xc1c46340ab8226) (w 0xbbe38382ee8227 0xa823c0c5c1113d 0xd9a3c4c27b05fe 0x140c26e4793865e))))))) (q (q (q (q (q (q (w 0x1e7641185ec8f2f 0x332056c0ad0439 0x29411640cd873e 0x51c27f421d8b92) (w 0x1e8e11c890a8f3f 0x138a3b3c50b0ecd 0x141c38647a58a7a 0x23343cf82248f53)) (q (w 0x2ac15942258bf6 0x9e401a85f50546 0x12dc38a81088157 0x169405c813c896f) (w 0x1d7c1d587fe827b 0x1c561c287008757 0xed400d88a90032 0x6628383850d3e))) (q (q (w 0x199200dc3ab0df9 0xe3420243ab8672 0x2d42ca863908ca 0x170c1cf84de871b) (w 0x1996138837489bf 0xbbc2a784e904dd 0x224c2c8830f02aa 0x17ec0a384cd0baa)) (q (w 0x1cba0a3c4ff02b2 0x1aaa0aac05900aa 0x17f4355415982b2 0x13362ff86aa84df) (w 0x1aaa0abc1570d55 0x1184355415382a6 0x117e22f86aa88c3 0x1aaa1edc3db0d55)))) (q (q (q (w 0x11e4355448f891e 0x11d623a86aa88f3 0x1aaa23bc4770d55 0x11ec355447d88fa) (w 0x123624686aa88f7 0x1aaa1f0c3e10d55 0xf9c35543e387c6 0x124624886aa87cf)) (q (w 0x1aaa0afc15f0d55 0x116c355445988b2 0x11ce23986aa88b7 0x1aaa0a6c14d0d55) (w 0x524355414b8296 0x5860b086aa8293 0x1aaa0aec15d0d55 0x124c355449d893a))) (q (q (w 0x125e24b86aa8927 0x1aaa24cc4990d55 0x126c3554495892a 0x121624484848937) (w 0x119a1f4c48907d1 0x12240b244678912 0x1226244860082cb 0x169a20cc5090831)) (q (w 0xc04015445d88ba 0x11a61ec846889d3 0x89227fc5b50d39 0xef42bc4225868a) (w 0x13c627886d8877b 0x6fa08ac115053d 0x16e405e41bf8b6a 0xa7e0af849c817b))))) (q (q (q (q (w 0x16c3a2854d0ad9 0x127409081610af3 0xf1c1e145a78926 0x15ba1dac3b7076a) (w 0x11e441545fd87c2 0x1cc24945ff8b7e 0xe7c2084073892e 0x13f4252872a8c03)) (q (w 0xf6c22f849289fb 0x1c7401f83b08d3b 0x1aae1f08473073e 0x2401f85450e95) (w 0xe1c2c783ef07da 0x1cae1cf83b08db3 0x1d7e1f181610935 0x167a3cfc5091059))) (q (q (w 0x1132228c45108a6 0x1c0dc444b8896 0xf6c24e444d8006 0x1ae035856888a7) (w 0x117c3d6c4590785 0x1ede09b82188f5f 0x18023dec0b10c61 0x11b4300c5c307d6)) (q (w 0x1e762de879c8f8b 0x167a377c5450ddd 0x1aaa3e5c2890bce 0x170c1cf84110a02) (w 0x116435946ab87d6 0x8cc19b46b387da 0x5342bc43378b42 0xe5a2bcc4cd02c2)))) (q (q (q (w 0x1cac24e83b70792 0xf84280839f0af2 0x1f3e22784848e57 0x1cf4226816f0051) (w 0x1d3c29685d70a52 0x5be25285450466 0x11362ec80ef096d 0x17f225bc2610ad9)) (q (w 0x5641ba45fd8a1a 0x15c1f4473d861e 0x1f561f3849a8fa7 0x37a3edc3e1076d) (w 0x58402d40df865e 0x1f5c2b547dd829a 0x13bc06086d68fc3 0xe7c33540c1838a))) (q (q (w 0xc143bb466b8b86 0x2f602e80bc8fcb 0x126a1d9c3b303d5 0x1ca23f3c14d08f6) (w 0x11d43ce47298ee2 0x1e7638382ec8ee3 0xf1e26083c70ac9 0x21523f4c15700b5)) (q (w 0x4430444ed89da 0x22411581690266 0xd941b387430f2a 0x22617b827b05b2) (w 0x4e00a8013054d 0x1c6200ac3230561 0x15fa099c50303a2 0x1c32003c5a5000e)))))) (q (q (q (q (q (w 0x24438541698a16 0xf840a9849c83a3 0x167414780d68457 0xbbc078805a85b3) (w 0x133437b40f18532 0x15fe12b883085ef 0x1d9a37bc32f0155 0x7c085470d835e)) (q (w 0xb2c32c401f8212 0x1d9e167866c8e87 0x19923cac3e10ac9 0xf8424e4665899a) (w 0x12b40e684de8ff7 0xd540a7868289bf 0x26c139872306a6 0x182a04dc5d5062a))) (q (q (w 0x126a139c255049a 0x16a1f1c15d07c6 0x20d2341c15d0296 0x234350450b8a16) (w 0xd1e1a386b0811b 0x1f6a3ffc3d50785 0x3c35047db807a 0x20161f084949007)) (q (w 0x1f6a404c3a109c5 0x114422a47db8a1a 0x48e09184549017 0xf0a310c4ab0c41) (w 0x12a40b4482188be 0x137e28284de82d3 0xcc42d885710bc9 0x81a29fc53f0386)))) (q (q (q (w 0x219c13e827f0026 0x132a009c2a110fe 0x151c3c0420791e6 0x16c63ee84988ae3) (w 0x17f2149c293122d 0xddc0b545e5899a 0x20961f0849a82d7 0x1b862d784ef0dc1)) (q (w 0x79a142c2850ff1 0x1da008c00d0022 0x1ee20adc15b04ea 0x162442741e79086) (w 0x1b9637287ee8ff3 0x209e25482970b3d 0x1ee23e7c1270f9d 0x10dc01d482985ea))) (q (q (w 0x20b600180f69057 0xaca417c0b1017d 0x14542894831865a 0x145623185fe8a27) (w 0x16941c380b90805 0x1076315841c8bff 0x80e2eb82970405 0x3a21d5c5cd0755)) (q (w 0xa8403e84410322 0xb6c0fa85e30676 0xbf413c80350e62 0x6740b4407d8b9a) (w 0x5a621683e881d3 0x1d020a4c1490fd1 0x18520c8c213041e 0x1a1a09ac1350282))))) (q (q (q (q (w 0x23c0894141861a 0x83e3c6868683eb 0x136a16dc3eb0c85 0x8fe0808205047e) (w 0x19c219dc30d0681 0xc343384235846a 0x10b613686708683 0x11062ea83450bdd)) (q (w 0x17562ea87230bed 0x124a2ebc6830935 0xf0a2f1c3e108c6 0xbec476464385ce) (w 0x6a60d486708fd3 0x222dcc5b910e1 0x1b343384835895a 0x23bc1f687fe8d9b))) (q (q (w 0x684338483f83b6 0x170c1d084dc8343 0x1d12421c7190a8a 0x15e42b7849908ee) (w 0xf8414f4847899a 0x212620f86a0853f 0x15e414f84430935 0x116c321484d87c2)) (q (w 0xdd2428c663109f 0x1ab2136c26d061a 0x1424157430d89ea 0x175e1f085d6855f) (w 0x19c242ac63f0b3d 0x14cc1e347c38f86 0x15e2299c4fb078f 0x167a42cc3e10a02)))) (q (q (q (w 0x1e9242fc8df052a 0x1e9638f85e1037a 0x212a430c28d1189 0x13ac356484b850a) (w 0x24243a7882090c7 0x1a9c28383850d66 0x10dc35085a10d32 0x10ec32c8863087a)) (q (w 0x19e2060c6590182 0xb2c34748638596 0x242435048678cf2 0x1ab4435c6a70d32) (w 0x1ea4349486d88ae 0x11b433786a50d36 0x13ac24f886d0916 0x7940bc842f0dc2))) (q (q (w 0x10e421181c509de 0x15fc03282570c6a 0xcb4195860f09de 0x10e4211839d0c76) (w 0x71427785af09aa 0x1ea2032c4ef0d6a 0xb2c33b870b02f2 0x1a94345869b0d26)) (q (w 0x127c2758065085e 0x18ec31380c500f2 0x37421c84d5073a 0x1b842bd85af0182) (w 0x71427786d70846 0x1e632e867080cb 0x1bac060c5bf0d61 0x2ec1cc842f0d42)))))))) (q (q (q (q (q (q (q (w 0x71427786d709aa 0x194337846d0bbe 0x19637085770b5e 0x460c780110061) (w 0x19c2018c39b09a9 0x59e35f86fd02ce 0x13ac356837f1091 0x1a9c018869907c2)) (q (w 0x1940e284ef0b5e 0x215c38a4031874a 0x154a12bc5a10b32 0x76020801d1066) (w 0x1061f085070add 0xa8431e818d1095 0x177c358418d84f2 0x19bc2bb846d08f2))) (q (q (w 0x19401885af0dc2 0x6340be82a08063 0x1c7c358417d84f2 0x62612e8188831b) (w 0x219a1bfc26f0d1d 0x6400e4399842e 0xcd4073805d11e6 0xe9435086ad078a)) (q (w 0x1ac41bf85f308f2 0x63c19081df02be 0x1eec3b286710f12 0x18f4043868f05fe) (w 0xc429e839905fe 0x2ec367871f042e 0x16bc0e28281056a 0x19c40c486628033)))) (q (q (q (w 0xe642f9876508fa 0x1a3c0af832106fe 0x85c14086cf0032 0x1c7c35880310a7a) (w 0x16cc32c4019838a 0x1ac41bf85f308f2 0x85c018853d0032 0x16bc0e282b50e3e)) (q (w 0x6614086cf0642 0x196200ec1c50319 0x62600c805d8876 0x71417f842302f9) (w 0x16bc00c818901ba 0x1a3a00cc1890732 0x17ec129417d842e 0xb2c33c87650ce2))) (q (q (w 0x640be866302a2 0x1b3c1908189003a 0x1d2400440198502 0x3341cf850509be) (w 0x87c338401d8b86 0x714008878e82fb 0x1b6c01380088023 0x7ec338418987d6)) (q (w 0x1f619c807c831b 0x2f619080bd0e0d 0xc20fdc3110ce1 0xc5c338421f8a7a) (w 0xad618a867084a7 0x19c2135c26b0ce1 0x9a433841a5834a 0x6d60da867084d3))))) (q (q (q (q (w 0x19c20d8c1b10ce1 0x69c338419f833e 0xc4629b8670834f 0xc7a18ac52f0ce1) (w 0x8a43384317841a 0x88611086708453 0x19c218fc5390ce1 0x88c338404d809a)) (q (w 0x89e11386708447 0x812104c20d0411 0x8340284205841a 0x6e610681b880a3) (w 0x19c2132c2650ce1 0x12433841fd83fa 0xcd629886708093 0x19c20ffc1ff0ce1))) (q (q (w 0x7e4338425f84be 0x11e023867083f3 0x19c21bfc7250ce1 0x1f5c33843998f42) (w 0x4061068100873b 0x19c21e2c7a70ce1 0x1934338425d84ba 0x135641b86708917)) (q (w 0x19c226fc8530ce1 0x83407944eb90e6 0x14be314867081e7 0x19c2298c64f0ce1) (w 0x23f433845378c6e 0x15fe3be86708a73 0x19c20d9c1b30ce1 0x10c433841998332)))) (q (q (q (w 0x16ce10689028863 0x19c22dfc68d0ce1 0x198433845358a6a 0x183e10686328bbf) (w 0x19c230ec61d0ce1 0x78433841e383c6 0x106620c867083c3 0x19c2258c4b10ce1)) (q (w 0x114338425b84b6 0x1be0378670808b 0x172a313c6310ce1 0xcec33845cb841a) (w 0x131626286708677 0x19c2314c6850ce1 0x152c33846318dda 0x18ce32f86708a97))) (q (q (w 0x19c2193c3270ce1 0xfe433846358e72 0x18de3e6867087f3 0x19c2092c1250ce1) (w 0x4f4338463b8f3e 0x8961068224827b 0x19c2326c7bd0ce1 0x154c3384117822e)) (q (w 0x26e04d86708aa7 0x602327c7e10ce1 0x1a8c3384181841a 0x5060a086708cbb) (w 0x19c2106c20d047d 0x9b4338423f91a6 0xabe157867084db 0x237a08bc44d022d)))))) (q (q (q (q (q (w 0x197e31382ab0362 0xff409e812511bd 0x67c46f46618b2a 0x6c41ff466f8362) (w 0x142411943ff8172 0x19de36a866c8ce3 0x16002820b0445 0xad40cc85df0011)) (q (w 0x20c204dc0ef0136 0x9438040c38186 0x23cc10384c11152 0x61c18388688447) (w 0x1a1613c86808bbf 0x1712345c7450e79 0x73c37445c587b6 0x2942bf468d8a9a))) (q (q (w 0x166c2bf4693851e 0x1e234dc0b90aa6 0x1f4c2b440798342 0x19bc15484028d47) (w 0x16243f9466f8b4a 0xc6c1ad82288d4b 0x2bc2c988570806 0x1b5e3f387448d6b)) (q (w 0x193a14fc4cd053d 0xfac37846e187b6 0x197431a83dc8dd3 0xca404446358b4a) (w 0x23cc38840898b9a 0x19861f686608dd7 0x18ac3ce826b0441 0x168440f81fd052e)))) (q (q (q (w 0x1f74136426b8682 0x63c3c446ed899a 0x1dcc34346f18d0e 0x198a380c6590d4e) (w 0x21643fd415982b2 0x1c7e2d188608e2b 0x100a392c4610cc5 0xe14088809f07de)) (q (w 0x1eec16b41118b42 0x198c46f84208e73 0x1dce0a986628e93 0x1b2e331830f0d95) (w 0x1a02089c0950225 0x10bc266477d858a 0x1ac41fb882b0d1e 0xe7c00583b48f13))) (q (q (w 0xf4286871d0b86 0x1c763b886b0876b 0x45a3b8c3eb03b5 0x2dc33141178962) (w 0x12c62a48324816f 0x22dc35687590cf1 0x152629583c1062a 0x15220d3c1a704b5)) (q (w 0x165c2cd85290516 0x80619282010962 0x96e15a8049034d 0x166c0e7850309b5) (w 0x1c5c47841cf8b22 0x23c40e7868f0c1e 0x4bc14584b10402 0xea0e7c32502a2))))) (q (q (q (q (w 0x162406e86b11162 0x8060e780a70b3a 0x12c615a818d047d 0x12c42a4c60f0e2d) (w 0xa2c1e1804b0e2f 0xc940a281cf025e 0x1d642a4809a8eb3 0x26e100828b025e)) (q (w 0x26c08184430e2d 0xa2c2c8854f0baa 0x5140a78325025e 0xcbc354409b8402) (w 0x19e2081c67d0cd2 0x18720a7c60f0cee 0x26c0a782b50092 0x1a3c0a2828b04ee))) (q (q (w 0x12c1b1409b82a2 0x2104005840e829f 0x164434685090746 0x53c1e1870d064a) (w 0x19e40538037035e 0x5440e7809b0516 0x2e0a9859b0b12 0x16cc0c985f50d01)) (q (w 0x1ab4148828b0cf2 0x26c12d81510016 0x11bc11f400b864a 0x43c082844905d2) (w 0xad402480a70016 0x26e171889c806f 0x41a0a7c72305ba 0x10820a9c10f05c2)))) (q (q (q (w 0x8c20141cf88c2 0x1a8411287cf020a 0xdc2ce85910b12 0x1a3c053800b061e) (w 0x110c02584668403 0x1f3a00fc01f020a 0x8041fb801f028e 0x29c005868f061e)) (q (w 0x8f4019805a803f 0x9bc06d873d0882 0x16440a7847908fa 0x2c05382990522) (w 0x39a06dc01f0d1e 0x29c094846f002e 0x19e442e866c802f 0x8e412584db09ca))) (q (q (w 0x1c1c02d873d047a 0xcc01680390746 0x16442cd80e7082e 0x167401b800b014e) (w 0x10c0ad40338516 0x1d141ba80e50e0e 0x26c3834039861e 0xe4019409b861e)) (q (w 0x12342478017090e 0x7c167830f08b6 0x5e005868f01b6 0x3ac019c4cd0d15) (w 0x7c04d80170212 0x2c053868f061e 0x16cc37b8680802f 0xdc33c86b106be))))))) (q (q (q (q (q (q (w 0x7e148828b002e 0x8c263850905a1 0x1b1426440398042 0xf0a06dc5890b36) (w 0x22dc06d838f0a82 0xb7c083844301b7 0x3962cb859b05c2 0x41422182e901b5)) (q (w 0x165c2cd80e5021e 0x29c2c4859b0072 0x7c34085b30016 0xa2c00b835f0cf2) (w 0x1ab200fc291006e 0x19e4340801f09d2 0xa441458017006e 0x7e29684c8802f))) (q (q (w 0x16242ce88570d31 0xf0c02586ae8073 0x17dc2ac855f0a8e 0x165c2c8814f0be2) (w 0x144435340db88ba 0x1ac43408423065e 0x5c00580a701b6 0xa441458679006a)) (q (w 0xd7c2d98802806b 0x5e426186ac81b7 0x9dc2cd86d30542 0x15641af85b30b12) (w 0x53c2f885f70aba 0x19e401a80db0d62 0x29c14585970b22 0xd600b80370016)))) (q (q (q (w 0xec35885470ba9 0x12c1e180430b22 0x7c2ce86df02a6 0x12c01080230786) (w 0x166c06e86df02a6 0x73c00b800b014e 0x16242ce8297006a 0x40c0d78670803f)) (q (w 0x861af85b3001e 0x1ac40a784630be1 0x165c2c880210047 0x73c00b800b014e) (w 0x19e42c4859d052e 0xf0c148828b006e 0xd400f845b050e 0x7c01d8022803f))) (q (q (w 0x162406e8035039e 0xa5c2ce85970b22 0x7e00b800b014e 0x165c2c8814f0795) (w 0xcc032866c8043 0x14f434082cf0a8a 0xa4400f868f02aa 0x26c14b80370202)) (q (w 0x29c005801f0d1e 0x1c6405d88ae8047 0x16c1748563025a 0xa5c0ec85910e5e) (w 0xa2c33c82910d02 0x126c03a82cf0cda 0x29c04d8375002e 0xdd4131800b061e))))) (q (q (q (q (w 0x29c347830f0136 0x1d12019c00b003e 0xcc233810901d6 0x1a3c187809b06ea) (w 0x2c00f83c1077e 0x1e243504033814e 0x42417485290a5a 0x166c2338489061e)) (q (w 0x841e083bf0b2e 0x8c053800b002e 0x133434740218066 0x84019801f0047) (w 0x54c02583c2803f 0x213a010c59d0dbe 0x1a84217803381f2 0x5c00f8021006b))) (q (q (w 0xe2005c0a70016 0x167414b81cf0872 0xa5c004800b0b12 0x15c4340400b8532) (w 0x198c11580330e6a 0x1ac423185f50ae6 0x1a1a00bc3f7001e 0xa84340827b0f02)) (q (w 0x8ac01985470bea 0x15cc331401f88c6 0x1ac43368187003e 0x3e18083f7001e) (w 0x200200fc37b10fd 0x170c1d040218316 0xde23984928067 0x1e4201cc473092d)))) (q (q (q (w 0x21c047803b8e4a 0x6343ee86308087 0x19619c81be8097 0x1d62d0845f0eb5) (w 0x115204dc5af05b5 0x1e9206dc4730dca 0x3962c785990b9a 0xf0a080c2910e7d)) (q (w 0x12942d18383109a 0x40e26683e10dde 0x1c52096c7650d0d 0x11cc24a4147899a) (w 0x54e3938528829f 0x5563d186a31215 0xf9c02d8477092d 0x1f741c58459108e))) (q (q (w 0x1684389854d0a8a 0x112c069415b899a 0x63619a855281a7 0x198a0dfc4cd0e55) (w 0x22f4331410f821e 0xfb422c8400839f 0x10043fc865e8403 0x167432f42258b4a)) (q (w 0x5a60b485648457 0x9e415081870e71 0x11e4358423985ea 0xef42cc8074847b) (w 0xe14283874f0786 0x20e212dc5a10d66 0x98e15888d507a6 0x9ca143c2b50cc5)))))) (q (q (q (q (q (w 0x16a437d40d981b2 0x129c2a284da84e7 0xefc1de42b189f6 0x18dc35c42d18b42) (w 0xa6408b4045808a 0xb6e2c1838c822f 0x47416ec57d047d 0x243148049021a)) (q (w 0xbd440d88a5022e 0xc041af82670332 0x11208ec3030cc6 0x2416d82e905ca) (w 0x4740cc88a5022e 0x45c0048049021a 0x66417a881b114a 0xc0c331835f04ce))) (q (q (w 0x12416e40458602 0x66445281170012 0x23b40ff866305ea 0x206c1fb8303008a) (w 0x436180835f04ce 0xbac0828723023d 0x16402a80eb0cea 0x11447681ff021a)) (q (w 0x45c004804905b6 0xbd440d83f7114a 0xc041af82670332 0x8fa022c3030cc6) (w 0x16fc07580090092 0xefc1e081ff03c6 0x2c180819905ea 0x99c1818663008a)))) (q (q (q (w 0x12c402d410d86be 0x7841e180eb009a 0x6642d6844d0732 0x226c01a400b8016) (w 0x198c18082f50016 0x1141af82670606 0x1a743d6400b821a 0x11e428a84630bc6)) (q (w 0x10f421586990d4e 0x3840cb80c6806b 0xccc12c8063054e 0xd9c13e827f045e) (w 0x1ac41d680df0546 0x10dc350800b006a 0x10ac21d8137011e 0x2c1b6808f0c8e))) (q (q (w 0x19b2022c6ad026e 0xdfc0d386810f72 0x12431482db0292 0x66445281170012) (w 0x11840058687056a 0x10dc35086ad0876 0x1ac404480450cc6 0x10ec21b86a1006a)) (q (w 0x35423d8414806b 0x149c37e40638b8e 0x1a6435386ab0c8e 0x10ec230843d0856) (w 0x198c01a86ad0326 0xd621b86a1008a 0x10f421d825b0d31 0xd601a84370d42))))) (q (q (q (q (w 0x442022c4750d61 0x1234422408984ae 0x1a82063c58f0b02 0x10f434c40d59056) (w 0x3362e180cc81bf 0xaba070c5e70265 0x169408c40eb91e6 0x4461458660821b)) (q (w 0x225208bc4a70319 0x2c2fa411991be 0x47e2c28752823b 0x1932056c5a30159) (w 0x13ec37741338b4a 0x63613885e48293 0xfd2092c2970249 0x141436c41998bb2))) (q (q (w 0x1e1f78006834f 0x11c20f0c59105b1 0x129429941ff8b3a 0x8fe0d0826a845f) (w 0x6fa061c5bb0185 0xa0400a41bf8d56 0x4562da8114802b 0x13b20b7c4fb02dd)) (q (w 0x133442642578b6e 0x88e2d0822284cf 0x19ea0eec4af03b9 0xa54069426b867a) (w 0x9f62e086b081a7 0x1ac214ac5d10d61 0x16f435842978ba6 0xad62fd86b0855f)))) (q (q (q (w 0x1ac216cc3510d61 0x151c35842db9046 0xb7e2a786b085bb 0x1ac2170c3450d61) (w 0x11fc35842e38902 0xba61ac86b085cb 0x1ac2180c3570d61 0xd2c35843038692)) (q (w 0xcd61aa86b0864b 0x1ac219ec3530d61 0x9bc35843458aa2 0xd2623e86b084df) (w 0x1ac21a5c5f30d61 0x17c435843518bde 0xd562f686b086a7 0x15521abc5db090d))) (q (q (w 0x176c24243598bb6 0xd762ed835c86c7 0x198a1bdc5db0911 0x3bc33140ed81da) (w 0xe36232866281df 0x198a026c04d0cc5 0x28c33140a18142 0xc6618c86628147)) (q (w 0x198a187c30f0cc5 0x2cc331415182a2 0x2d605a86628167 0x198a053c0a70cc5) (w 0x11c33140498092 0x5160a28662808f 0x198a1ccc45b0cc5 0x424331415782ae)))))))))) (q (q (q (q (q (q (w 0x41e08386628213 0x198a085c10b0cc5 0x3e407a4105820a 0x13e07c804e81eb) (w 0x5920b1c0f902c5 0x3e418b416581f2 0xb6c250825681f3 0xb7c1a843178a7a)) (q (w 0xf2e18a864e877b 0x12620e3c261038d 0xe820abc1570732 0xd141aa84e3047a) (w 0x3b40f143d38956 0xd8e094836283c7 0x2fa1fac51f0451 0xd42207c34f0e4a))) (q (q (w 0x1ccc38142d985b2 0x10861a78790882f 0xd3c220c7250801 0x11561fb8012889b) (w 0x106a22dc5010f29 0x1b8a20dc46d0176 0x1e5a22ec0c1047a 0x14041f2446185b6)) (q (w 0xfa603683e887cb 0x41411481bb01ed 0x1ba41b1860081ef 0x5ce25681728377) (w 0xd8e1d88397076d 0xf0a091c1290245 0xe5e14b8129852a 0xe841ec83d50ac9)))) (q (q (q (w 0xa5c14a82e30786 0x12b41a8834b09b2 0xabc3a281d9064a 0x1a621d8c2db056a) (w 0x118e35083d98866 0x1a04343877b0d4d 0xd5c24d44658cb2 0xbbc1b887d486af)) (q (w 0x110c22384490f8e 0xc2c266828b0786 0xaf4232444987aa 0xf9c1ab446f8596) (w 0x181c2fc87dd0686 0xa2c22483c11186 0xd0e266846f0616 0xd5e1f085010771))) (q (q (w 0x11be13e834706a5 0x11c62d184a50f95 0x11d640a827d06a9 0x20541cb871d0785) (w 0x123409584b688f3 0x140c157835506a2 0xf8426686f288f7 0xc0c02d447d8a1a)) (q (w 0x3543474303864a 0x19b4018868088ff 0x126c22183c28903 0x121e22c881a890b) (w 0x122628c83d50786 0x196224ac3051005 0xc144794499886e 0xb6c256c0d51006))))) (q (q (q (q (w 0x1a3c1e184810732 0x122416082cd0f5a 0x122628c853d07aa 0xf5424085790909) (w 0x14642ac85570a7a 0x122416482bd0ab6 0x122621586a6890b 0x128e25184330ca5)) (q (w 0xb2c257c0df0cb1 0x111423884648963 0x112408183c3088e 0x14b425284790e42) (w 0x40e280848507aa 0xd0c15783b10e31 0x40c0df853b057a 0x11f4280856d085a))) (q (q (w 0x133424283d507c2 0x10d434c41038962 0x1b0c29b43438cb2 0xec629588b70d5a) (w 0xec421ac2c90cd9 0x40c1a186a108b2 0xec636186ac8687 0x1eaa1a1c2cb0685)) (q (w 0xec433644458512 0xf0a224c52b088f 0x40c1ea8449062a 0x96c22c848508fa) (w 0x112646b86868207 0x1b7216cc27d05b1 0x1a9a232c23d0182 0x3041aa4485884e)))) (q (q (q (w 0x146424284b1847a 0x116434c83c30a3a 0x12de231881507aa 0x111a261c3d50c25) (w 0x12dc29585010a1a 0x111e3ff83150986 0xd241a580710935 0xf8440a866d038e)) (q (w 0x12dc1f088150ada 0x1ab40c581e480e3 0x136c0de830d062a 0x15b4125851b055e) (w 0xec425b83e1102a 0x111c18a852b00e2 0x1c92038c4c30ffe 0x2124353430d826e))) (q (q (w 0x1c603884590763 0xf5403883970961 0x111e34b8071902a 0x110c22c85d71035) (w 0x12dc03882df088e 0x128c3504071902a 0x128e22c8462888f 0x1a3c251815f1049)) (q (w 0x11641cc84ad0886 0x12b4011848700e2 0x8e03884590732 0x186a1ccc7b90ef9) (w 0x7944068487865e 0x93c3c281f70cb6 0xd0c347830504a2 0x15ec2bb86030cf2)))))) (q (q (q (q (w 0x62c361817f0d82 0x14dc03885a90cda 0x1c94356869909e6 0x14ac01188b708c6) (w 0x1e5c019871883ef 0x7840bb40338a06 0x100c22280b107ba 0x1a9c33c85a507d6)) (q (w 0x5e41bb842701fe 0xe8c2508741096a 0xce34c84f30066 0x12843fe83a90969) (w 0x185207fc5a909e6 0xd9c1b4824d022a 0xc14197826306ca 0x1a0407f80e0849b))) (q (q (w 0x1a3c01981bd049a 0xce34c84f30b52 0xd0c33c830707bd 0x13cc39281f70066) (w 0x1c4295869908c6 0x147445b86ad0a6e 0xf0c28f851b0a32 0x1152019c3d50046)) (q (w 0x1ab40c584f5074e 0x40c33c8307116e 0x11f4336853708d6 0x8c1e185190066) (w 0x1d040df40ff87aa 0x1c94350841f0d4e 0x11f4336818b01fe 0x22dc35685370a56)))) (w 0xf5401183c30a32 0xff8066 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220454363217924),(2,4787228078621724427730910991917100),(3,120960574726291),(5,4362575925),(7,497702676322282763787742650413),(8,257522661737780766182893494296),(9,31435797930625203016474660),(10,531460494117494822),(11,37887075060194534518159450406251831332),(12,56628808704041),(13,3800484182882397790244),(14,7933059328927998353510),(15,31435797935129352399659044),(16,3800484189480675549225),(17,130306960744544),(19,1098999269653364869),(20,108312969625746),(21,454896551404675117),(24,60480052191273),(25,130306960588896),(26,4362510361),(27,9445723878068265287776),(28,9445723878068264894560),(29,9002979498998067101724),(31,1053962173867958469),(32,9445795941158921568352),(33,73752408055763575509295125),(34,122610244370528),(35,79724055724060),(36,77524495597596),(37,348481215206562644354515578457495293394988),(38,112709404557340),(39,918813498284212253),(40,918813498284212269),(41,11342651446),(46,1245281),(47,116561655931021),(48,29015916919841163728584713),(49,968389380887797856),(50,7933045817576541085751),(53,8781713156155114659981),(55,4949383369092322121448491356160044),(56,130306959982688),(57,1153043565162668128),(58,1031441426750742624),(60,9003042552144851132460),(62,38386973706857394091696156),(63,9003002016999425630355),(64,121506639339669),(65,117658147291287),(68,1031441426146467993),(70,729667262273962068),(75,4685765753439768518680),(76,118780060956255684734894084),(77,7933059328375423197239),(78,99516675203221),(80,99515802738716),(81,117107988783132),(83,84122639835164),(84,761192458188496959),(85,292768064666525749),(86,8449455562006669238405),(89,99515802624028),(90,117107988668444),(91,117110136283164),(94,477902588271589569223071047684),(95,120960574849172),(96,16577650814),(97,391848905400533023),(98,688330328327437770552456183826),(99,611611296406903128170872504416),(100,959369535638675603),(102,968384431072108646),(105,74357940935341591244497043),(106,125358553686081),(107,74356870952116174965637266),(108,160948225182192931123197263876),(109,5071147160726824843026295984160864),(111,1638425),(112,129204898570342),(114,522470543092505875709088456759),(116,1031441426146468003),(117,135805055344684),(118,102814740275228),(119,120409073868828),(120,75564985015906321267056784),(121,986391685037711405),(122,981871590588432413),(123,176616994671336776666936687901183828524805379934486556),(124,864795044786577437),(127,130306960531552),(128,74357940935341590908985527),(130,6936696432327499284508),(131,8117288053044910587932),(132,8117414157133414563868),(133,8117414157133414498332),(134,990910129817165977),(135,8117414157133011845148),(136,959382731657486380),(137,454910295165739037),(138,69822679621663),(139,1058471820808724524),(140,990909028157898884),(142,35737819324452),(143,1022438075987828838),(145,9224362949183414722711),(146,9224353924940186279980),(148,138003340689534),(150,102258138521641),(153,7859159751646956953644),(154,1765464384605634593),(158,959369537114906668),(160,106115556130860),(161,29015916919841163728584720),(162,88521357598748),(163,990902431892947040),(164,1153050712592744550),(165,88521357598816),(166,106113677910112),(167,8117553798962056790112),(168,106113677860892),(169,619041959436878880845826687143),(170,39549320097733549837842482221934747745),(171,77379443796107671557111836),(172,106113677393948),(173,591806673962089726149930041440),(174,88520954880096),(175,106113677860960),(176,106113677795424),(177,7084274890716094791709),(178,5940563244048148340765),(179,40545247130214845263052974401778016297),(180,77380034168492422027870305),(181,108312969142373),(183,73753145997634154232348774),(185,75566940622992357526364262),(186,125359560679527),(189,255037713018363356992864854041),(190,6936768498718703976492),(191,486445941138989091),(192,98960140623917),(196,9003002018100078198937),(198,1062960025931423840),(200,463926291050405933),(204,9076897086833690108051),(207,99516876611628),(208,125905155678252),(210,99517145063468),(211,7859263345435784585318),(212,125905424130092),(216,99516876365868),(217,1031427131152957484),(218,125905155432492),(220,6641584561993418833965),(221,65894390228326215200850017),(223,8412683682045311631456),(227,9445804936813304160414),(229,73753182891128349166551142),(230,92919941062758),(231,8080529691580627828764),(232,382836208453320729),(233,96218475946086),(234,100616522457190),(235,7859177750651363319861),(236,819752450236145826),(237,1031441426750709908),(238,5071186779642752109867098759782503),(240,7932991764489032851608),(241,71031328720402175523913756),(243,5192774760820462191556908359786537),(250,454892702442692633),(252,96218744381484),(253,8707705475438841454636),(254,102815814148140),(255,73752924555641026247819410),(256,1098998719897043040),(257,1058450378654703779),(258,837765199679471661),(259,1044961020786016300),(260,1053944579064422445),(262,609136625364710828609026965549),(263,102258138390553),(266,815221355905015848),(267,463906499706937385),(268,292758717542432797),(269,2576123541720409793979214482186264),(270,1031441426146566246),(271,131398552182825),(272,8707709976289287110700),(273,8560320691627042742316),(274,8117526762519073554476),(275,8707709972990349377580),(276,8707709976288884260908),(277,73752334259830667542167596),(278,8449568162992671064166),(279,9445831974905622143078),(280,9261296970277437530260),(281,1099007517265797284),(282,1153049061714173996),(284,7121294439514395549737),(286,122609975935072),(287,71335072925421716334993452),(288,9224435015574619676847),(290,819702965098422297),(295,571992890830872617),(297,106115557138476),(299,495452590436966473),(300,1807988108998335512592),(301,125908377215072),(302,106114751643692),(303,11879702572),(304,11879653534),(306,106114751733804),(307,70125778116882415158607968),(308,11879653420),(309,572022027553480751),(310,9445602264933528240172),(311,141300197212256),(313,69825297129531),(318,16577388670),(321,292763116193030185),(322,531454995149791251),(323,103916398542876),(329,75566940623002805772673187),(330,16846250110),(331,16846119038),(335,990902431893364832),(343,16576921702),(344,1108014716318695526),(346,17248559230),(347,819752450236145767),(348,1062975420436652180),(349,292763115857453076),(360,1044961022799683789),(363,106115556016156),(364,9445858996500567613566),(365,16040050790),(366,16040943742),(367,16040452222),(368,106115691405438),(369,122609976205438),(370,122610245099646),(371,121509792972828),(372,105015642677374),(373,855787295844155546),(375,75564985015906321535549584),(376,4685936913316762279977),(379,8781713156154108223584),(380,102258943959085),(384,105015642808446),(385,106115691053182),(388,981896881502994476),(390,8154420200081172209689),(391,106115557187612),(392,15906480172),(393,103916399665180),(394,15906725932),(395,1076429586952806473),(396,106115557138460),(397,73752887671172173986570388),(398,100059920719931),(399,130307497500716),(402,106115691176062),(403,125906228920364),(410,105015911112830),(411,8560320698775345209508),(413,1103488024128643116),(414,105015911243902),(416,106115557187628),(417,8744752096420092616800),(418,131407411134566),(419,106115691372670),(420,122606217838688),(421,1153052361390276734),(422,5071211524843159262822410688315495),(423,117108257234972),(424,9445859000902036734078),(425,9445859000900962992254),(426,9445859000902036996222),(427,905331286368632928),(428,1076488965479981159),(429,125357748953229),(430,7047494005754975993983),(433,70126110207823587592184006),(444,1736801),(445,141300130111585),(447,9224218816401341014060),(448,12147957814),(449,1099004218328064201),(453,1053968221517553861),(454,121510330736668),(459,16845996158),(460,7121132318724238778409),(462,11879563308),(463,118210990497894),(465,13423403111),(466,14362927207),(469,74357498213433237096063031),(470,571992890361061405),(472,1753300),(473,4219238909301005619660455105863716),(474,64987179260187996836380725),(477,3800484190580187258921),(478,9445859000898815385726),(482,56826413396897592673140780),(483,77380255538428507475165389),(484,1044956623343788230),(485,9445804951657180807212),(487,98960409075741),(489,5192915902912079095493477020778592),(492,1638485),(493,14027432032),(494,117110136389781),(496,14027399264),(497,9445732875367754113120),(498,9445804932963335544934),(499,14026940512),(500,941364485729394785),(504,9445795944457456451686),(505,122608030015634),(506,71031328670858732473778220),(508,8449568168489088360492),(510,103916399665196),(511,7859218302291611263020),(515,8670839012738215633050),(518,837739354041720873),(519,959374483037880348),(521,999917328065093785),(523,1098998719897042972),(524,125907236102188),(525,7933045818124619472919),(526,609135718375319831090558361778),(528,9003002018100078125084),(534,12953460780),(536,1099004214502015020),(538,12953493544),(543,99516071190556),(544,9002970490149544919068),(546,75566866754954021060403381),(547,14228717720),(548,837739356591939625),(549,9076897086833958805682),(550,9002970490149880463388),(552,9076897086833690034331),(553,1153042464644530272),(556,121510733455456),(557,9445804952206466400352),(558,968391027940376672),(559,121510330736736),(560,891805646093008998),(561,1736904),(562,968391031161602144),(563,995415378645057633),(564,1153052361860161737),(565,995415378645057565),(567,9445858987704877244542),(568,9224403476630446973030),(569,122610245099616),(570,9224444015624162623584),(571,122610244640864),(572,1053954471447281760),(573,633900866759486182592355287136),(574,1071967225186164832),(575,125358554218623),(576,100066833317991),(577,100059585093652),(578,1753161),(579,2576118579079145427095417444876304),(580,1753113),(581,65893984296366659362512940),(582,122610379268192),(583,141302211256416),(584,141302076940384),(585,1153043565163184224),(586,954832944353353757),(587,1153043565162791008),(588,1245269),(589,1153043564357484640),(590,1153042464845856864),(594,15369789542),(597,15772442726),(599,1638552),(600,9445858996502446194784),(610,8449509609049883983916),(613,1062977070777794724),(614,17248559200),(618,7859155248047396692012),(619,3800322043399536713764),(620,9076870068534930620518),(621,9076870068534930358374),(622,1071984267951915110),(623,125905155538988),(624,12953395254),(625,9076870065234516426854),(628,454899300183744557),(629,5192901043400146058468975651069996),(632,3800358072196287201305),(635,1153052362330144913),(636,3726571092053426774041),(637,15638241382),(638,1062975420436652134),(639,69825297080375),(640,15638012006),(641,15637749862),(645,8449568162991865888916),(647,1049464070926041191),(648,8191322741061135614007),(649,531485786106380338),(663,9224227824150619906092),(664,465518653779889573236220641324),(666,8449455552659478118444),(667,15906586668),(668,574470677007600954012362383404),(669,1067481769849749549),(671,4685941425712683933737),(674,16040943718),(677,9445804952204318916652),(678,16040452198),(681,8707894651364685422636),(698,292766414929240105),(703,8449455562006669197356),(707,1753185),(710,1112518866104737967),(713,1031441426750316677),(723,77379812735492748596789344),(728,77379443800611274406346848),(729,105557210341421),(732,4990005140187646554269235078905894),(737,16577650790),(738,9445777926760680521824),(740,8449568162992671047782),(741,105565599014957),(743,3947882487940049682474),(747,9445732875369163464800),(750,436884901204434973),(751,238715522013962265),(755,16577388646),(756,815244449809965119),(757,1062977070777671843),(762,32989040255012),(766,9445795925764081000544),(767,959382182841196677),(768,999917329072070758),(770,8412706206640988389517),(771,8744815141316982169778),(772,218255339962372),(773,217706389553168),(774,224852409729028),(775,98960409075757),(776,436884901942714397),(779,463904850170945558),(780,55529297059885),(783,25388696716618210033680388),(784,74357940975869038209417318),(785,609136625364764877852272533606),(787,9002857884216949112876),(789,1130529414847176891),(790,99516876472364),(791,12147146792),(792,5192774760820905012537306947715116),(793,1031441426145919020),(794,7859155248047731818540),(796,16845996219),(797,1031423831812890668),(798,32989040254996),(799,12550824068),(801,1053963823470084124),(802,34088551882774),(805,8449599694786998206597),(807,9445804952206936621100),(811,14362935448),(813,292768063659778077),(814,9002853380617724395564),(818,7121298999746523037792),(819,109962437927015),(821,995415928602173542),(823,959374484917493804),(824,1099007517063979172),(825,103915996004396),(827,756637726304256045),(831,436884901003075613),(833,95668317397088),(834,12214247475),(836,130299040931876),(840,609140252437497739804618801284),(841,8449568155845845475372),(842,1638497),(845,71335072925418967153025068),(846,1153043564693397600),(847,1062975421309165769),(850,1103486374928408730),(852,292768064196681769),(853,968391031362732128),(857,1031444725486919776),(858,4949492315372598656696340502847532),(859,99517145063570),(861,97311141642300),(862,32989308690468),(863,3800484178484351311913),(867,436884902144081945),(868,5192774760216405200232447200198808),(869,9224241334399477825564),(870,1044961022799421484),(871,463904850171019305),(872,382838957366747161),(874,270245118056177705),(875,9445701354021337833568),(877,1098999269652897939),(878,1108007568553976006),(880,77380034168477575533035564),(883,12148170884),(884,968391031363125350),(885,1099004214166470700),(886,7121298999197102243884),(888,837725059585220637),(890,16443154516),(891,571992890830938165),(892,7859114700806403817619),(894,56631627382820),(895,1753173),(896,963872585039724599),(898,1031441426146426982),(899,106115691405456),(900,134701919838310),(901,30240126828564),(903,1071984266945257574),(904,1099008066819752038),(908,1108014716520022118),(909,16845856894),(911,1031427680908894356),(914,121510329843740),(915,100067035119783),(916,609137531025688538342926655524),(918,30240126844950),(920,69822948237334),(921,121510733455388),(923,69825297104947),(925,35738288791561),(928,59380540940324),(929,12953493528),(930,12953460894),(931,9003002017000365596873),(932,9003002016997143773212),(933,9076870068531105128550),(934,8707921674611717644457),(935,1099007517265797316),(936,1108014716520284262),(938,238715522013962260),(939,8560320698775009304709),(942,9224241334949502181530),(943,9445732875370438467680),(944,3837386668332997222436),(945,3800484172986323378212),(946,32439150157865),(947,12953264168),(948,531457195314110505),(949,75566866754954021261688934),(950,571992890763747369),(951,102816351010948),(952,1031442526463664276),(953,88520954478620),(954,486445941273698372),(955,292768064666312729),(956,292768064599203865),(958,12953264182),(959,436884902009765917),(961,7932906160905968402487),(963,1153051260939010159),(965,391847256133091353),(966,32439150026777),(967,454893802491289620),(968,1098999269787607188),(969,571992890830938144),(972,12282175528),(973,270245118056046617),(980,1031448573777617060),(982,1053963823135424608),(983,128657693253728),(984,125909316288644),(985,270246217769132073),(986,1108007568553484435),(987,292758717542408217),(988,454896551404675113),(991,7084410011900531949695),(992,9445602263833278414911),(993,1153052360249057324),(994,968391031362732127),(996,463904850171043881),(1000,999917328065290393),(1002,1153043561136136288),(1004,8412670100868289601561),(1005,905332388095271008),(1006,106114550341728),(1007,8449410519962276364451),(1009,4353823444802960932889),(1010,292768063659679769),(1011,9445701354021337686112),(1012,8634071568197569978427),(1013,7416383839136856023180),(1014,75566940582470409327886514),(1015,999917328870736022),(1016,13423018081),(1018,819710661075738644),(1019,117659959255191),(1020,120960574709908),(1021,1153042464376094816),(1024,463926292661215268),(1025,116556755902524),(1026,999920077045497952),(1027,571992890763616281),(1028,74357719574409956944035942),(1029,5071211541165059937815837818896562),(1031,604172774547398091968487817364),(1032,12953493558),(1033,125906229436460),(1034,17248010336),(1035,12953509940),(1036,1736729),(1037,1736856),(1038,103915995889692),(1039,9003074083389556687011),(1040,1053963823471042656),(1043,75566940623002805772705955),(1044,851235858601648169),(1046,981886983952621701),(1047,990909029164687513),(1049,124808865546388),(1050,124804368728166),(1053,12282388612),(1054,1058448727910678691),(1055,8744810659159509377172),(1057,1058473469204021350),(1064,128657692295196),(1066,75566940623001156505264260),(1067,9002970490153102155909),(1069,1098999269787607236),(1071,5071211541165059897263096381726852),(1073,12953264180),(1074,9003002017000365129797),(1077,1031445266718949448),(1091,7416383844085396471847),(1100,73752887671172173986431108),(1101,128657693253660),(1113,4685936917165052977193),(1115,15906676954),(1121,8670839012738215592111),(1125,1153052362061488304),(1135,117112149655684),(1139,247727119583649812),(1140,292766415063482413),(1142,128657692196892),(1143,1031445275242733716),(1144,129205166456876),(1145,15906676780),(1148,382835108740366361),(1149,81917173448740),(1156,1031445275377049801),(1157,819750800968704165)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2481075,get4 s2481075 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2481075 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x196c0f2817f090d 0xdb409c8131049e 0x13d40c582510e82 0x13a43404103860a) (w 0xb3407081318cf2 0x4e427387748273 0xf0c01e83b906ee 0x19b428683e107aa)) (q (w 0x1a3c06a87250206 0x14dc45b86ad01fe 0xcc29580710046 0x3f403d86088067) (w 0x954108860b01f6 0x60c0ca83310666 0xc143a0836706da 0x3843c9868080f7))) (q (q (w 0xcc32c813700f6 0x1c9418281030cda 0x1ab407f868f01aa 0x8c45b83c30a6e) (w 0x115c29583d500e2 0x159c24885688047 0xcbc35d80338046 0x151428180e10d02)) (q (w 0x1ee22f84590786 0x9441b68137012d 0x1ee392807b0cda 0x10f432c839910c5) (w 0x1a3c266845b0d32 0x11641e1854500f6 0xbda04bc02308be 0x1a3c04b866d0a06)))) (q (q (q (w 0xf0c2a2802300f6 0x37a03dc45f08b2 0xb2c266865908b6 0xc1c18286790d1e) (w 0x1514392802300f6 0x1ee22f84590786 0x81204bc6d70ad5 0x904393817105b2)) (q (w 0x116c1a883d30a52 0x2054157829508f6 0xf0c2a284ab00f6 0x1ee011845f08b2) (w 0x8c40a845b07b1 0x118a070c07b0d42 0x35434784cd08b6 0x1ec259802301c2))) (q (q (w 0x1a640df86fe81c3 0xb6c06a868f0866 0x12cc03d86a101c2 0x14f415e848080f7) (w 0xfdc06a868f01c3 0x1d8c40840fb8966 0x19e407d856b0496 0xfdc06a868f0226)) (q (w 0x634336818b0966 0x8c06a868f099a 0xfdc1f0807b0966 0x8ec1a540fb90a2) (w 0x8f42eb82df0ad6 0x10dc20f86590d4e 0x8c07d881507c2 0x3f61e4836281f7))))) (q (q (q (q (w 0x19e43b286cb0d0d 0x120406a868f057a 0x14f4291852505ba 0x101a07fc66d0966) (w 0x1d940938687061e 0x15ac24d86790e8a 0x40e2668159057a 0x62c1f082510765)) (q (w 0x1a0412587608227 0x139c07f81030ad6 0x1334336818b07ee 0x139c089868f01ff) (w 0x143433683e10942 0x205411e849a8207 0x1a3c40d80d50ee6 0x40c1d280ff0227))) (q (q (w 0xfdc1f084b30a1a 0x44c0c680fe8207 0x8c08180fd074a 0x11ac1f0807b0966) (w 0xfdc07d83bf0782 0x15ac070867881f7 0x8c1d9824b0bbe 0x1c941f084a109ce)) (q (w 0x19b40c580fb0d42 0x38603d83a5099a 0xecc0c8801310c5 0x3ec1f084a109ce) (w 0x1ec1d2866d0316 0x3f634c80e10cb2 0x3fe32c85df0cd9 0x1a843ec80fb0d31)))) (q (q (q (w 0x19b425980ff0e4a 0x25c07040ff8cb2 0x1964266802307c2 0x25c2788698812f) (w 0x62c34084810a7a 0x40e32c807b0cda 0x1c9408185df102d 0x19b434c80210d42)) (q (w 0x1112089c65900f6 0x148407f86790dea 0x40c04b83c30a46 0x1a841f5845f08b2) (w 0x196408980fb01c2 0x1d143c38480812f 0xf8407e87e7058a 0x25c2668023074e))) (q (q (w 0x33c3f740e180f6 0x159c1f5848d0e8a 0xeec29e86a70aca 0x133401186810902) (w 0x12cc28786990cda 0x8435082c501fb 0x19b403d80e10d32 0x3b40844097812e)) (q (w 0x4dc166865881c3 0x40e2f4836681ff 0xbec18286350d0d 0xeaa089c0ff0206) (w 0x1bc343859b0b22 0x169415f835f0c6a 0x11b43008488824f 0x21405d82b30e6e)))))) (q (q (q (q (q (w 0x6ac35b88df01da 0xbe414582ab0336 0xb343178659024e 0x17a42d285a905ea) (w 0x19b434c8113016e 0x10040d380be824f 0xb3432c813f0e4a 0x44c05b81270206)) (q (w 0x13d4279866d0d32 0x3542d284e509ce 0x73441e41038d5a 0x1a0400486b70e02) (w 0xafc1f7803f070e 0x8043c88401017e 0x2dc32c813f0e4a 0x17a41b380ff059a))) (q (q (w 0xc4c15541138b4a 0x1adc19787010273 0xafc1f583ef0d02 0x5c605b85a50b3a) (w 0xddc042872500fd 0xcbc37e80ed0d8e 0xaac31781790d6e 0x77c2d2828b0626)) (q (w 0x1c94402407f816e 0xd9c363846d025e 0x1fc343832904e6 0xb34089865902e2) (w 0x3fc10a836680ff 0x9ca03fc1df00fe 0x1bc34387010f06 0x1a042d4835f0cba)))) (q (q (q (w 0x14ba037c5a5057e 0x176402b80550f7e 0xf1429b8311009e 0x2dc17d868703f6) (w 0xafc03780b907ba 0xd7c0c88361059a 0x5c4220405585ea 0x169407f813f016e)) (q (w 0x154093406f8cb2 0x92c1d381df0a1a 0x18bc197806f06d6 0x1ab406a807f059a) (w 0xb34257405583be 0xd6c087405580aa 0xaac32d831280df 0xc6c343828b027a))) (q (q (w 0x1a9c1f5889900ca 0xb04340832f0846 0x2c402a866d0b4a 0x196c09e407f81aa) (w 0x26c39288990d0e 0x154336810d07d6 0x2c41608681065e 0x1fe03f80d50b4a)) (q (w 0x1212042c1150285 0xe9c25783a700fe 0x12841d283b280ff 0x18e422f874681ff) (w 0x1c94112410d8b2a 0x1962089c0b7103a 0x2dc01d41158856 0x5ac201403b8b4a))))) (q (q (q (q (w 0x492093c5a5101e 0x49c1ee8081029e 0xe7429882f300d2 0xdfc031817500b6) (w 0x19cc08682d5088a 0x201c10c86870dce 0x17fc250803b026e 0xf8435383eb0d56)) (q (w 0xd7c32c843b022a 0x19b435680d50b4a 0x1fc34c810300aa 0x59c066862c8103) (w 0xfac201837709aa 0x1f1208ac0b10b4a 0x4543438273042e 0xec340832f0cb6))) (q (q (w 0xbc4280403b8582 0x14dc16085690d02 0xd9429e824b07c2 0xca42e682fb0bc2) (w 0x14ac2c641258b52 0xbc43df84bb0c42 0x3242458377065e 0x19bc340845f0f5a)) (q (w 0xb0411281790c5a 0x19cc14584d50222 0xd7c08981250d0e 0x1a9c2d280b10402) (w 0x1cec042403b8076 0xcbc0e0865b06d6 0x7ac0f282c10d02 0x37401d82510316)))) (q (q (q (w 0x1afc0dd86a68077 0x105c16086810846 0x2c42d282510bba 0x45422481ba810b) (w 0xb0434084230d4e 0x32605885a5082e 0x184435381150d0d 0x3241c080850846)) (q (w 0x1a64040803b010a 0x40c02a866d00fe 0x6ea01dc0d50d5a 0x10f432c40558cd6) (w 0x20d4225407f8162 0x180406685c30c7e 0x2061f588570376 0x962037c06f081d))) (q (q (w 0x9e4061826b09d2 0xd9403382c70d02 0x1a9c00585a906ce 0x19642798699076a) (w 0x19b4273835f006a 0x19b4054867909ea 0x19e401a865909ea 0xd4005821a80cf)) (q (w 0x19c37b86810f32 0x19e400580350cb2 0x3541fb803b0d5a 0x19e161868e8077) (w 0x1c940ac8605021d 0x2a613c84e0810b 0x2414c80ed05dd 0x11c02487070a5e))))))) (q (q (q (q (q (q (w 0xcfc12240c385ae 0x29c08740c98642 0xad41a840a78092 0x12c41d040cd85b6) (w 0x54c271410389b2 0x4561578345052a 0x1c0434383230d1d 0x49e16d8350824b)) (q (w 0x9a097c0350cf1 0xa3c004859d0b12 0x4bc14684370d42 0x1b1c3bb8724826f) (w 0x50e09b84370d42 0x10dc350813f0619 0x53e18e8686827f 0x4bc144828b0286))) (q (q (w 0x92c1fa817c8287 0x1de43f4836b0092 0x4fc21b8687029e 0x4dc144828b05ea) (w 0xa3c00481b10286 0xd9a024c12f051a 0x1241af85cb029e 0xa2c1448137027e)) (q (w 0xd242094049825e 0x4de2d78052825f 0xabc18183970199 0x154c42f84de827f) (w 0x126a0a1c4a70342 0x22620b3c15f099a 0x78c20b8403007e 0xf9c09f416b8006)))) (q (q (q (w 0x5c616d856d1196 0x43a0bac5af0fc5 0xb6a0bfc38d009a 0x14020c1c53d0062) (w 0x6462b7856b043e 0xd420cac3a10c45 0x24c06c419b85c2 0x18f408e832d0116)) (q (w 0x1ba049c00b0156 0x1bda037c725069e 0x9bc0b840d98016 0x1f420b8c2710a06) (w 0x34422e41a7847a 0x6fe1a485d68357 0x4fa0e0c25f073a 0xad428083e51196))) (q (q (w 0x1c6c19e83bc839b 0x39c11e87f683c7 0x1c6c16c40e7892e 0x8163e183c283ef) (w 0x8c1e182dd0c9d 0x12741a4804505ce 0x41a108c3e10936 0xd240228287105a)) (q (w 0x125c037835b072a 0x1dcc40a87fb08a6 0x856207834f0e4a 0x85e157829507a5) (w 0x7e0c784f5003d 0x1a8400f80170d31 0x1a3c005818f042a 0x44c33c40178d5a))))) (q (q (q (q (w 0x205410883d8803f 0x1dcc00b801f0d42 0x1ca41e140178cda 0x114c11e80450742) (w 0x1ec1578815092e 0x62c27a86990042 0xf8407d849c803f 0xfca00fc815003e)) (q (w 0x41c02d800303c6 0xf9c1a480c7072a 0x127424b845306b6 0x1c941a7840f0ff6) (w 0x1a3c128801f0d42 0x5c3b986ad102a 0x78c02d40178cda 0x125c1f38349018e))) (q (q (w 0x8640a8453093a 0x1bd405b87910911 0x10dc35087250cf2 0x5c3478659006a) (w 0x16602c81be802f 0x12c2063c4ab0229 0x12341e540fb8b2a 0xf0a08ac2dd0692)) (q (w 0xba432781bf8622 0x11d41a58297052a 0x8161e582048423 0x86e14a82dd0961) (w 0x48c24b807302c5 0x86c1e1829708b2 0x8f422e83eb0d3a 0xfc18883d680e7)))) (q (q (q (w 0x1a410282dd0786 0xf840908163008a 0xf4429d403f8ff6 0x14041ab871908b6) (w 0x124a091c2af05b6 0x1c429b821f808a 0x48a120c64f0477 0x1b82016c02d01fe)) (q (w 0x105429b83c3019e 0x3042588595052e 0xe8a067c21b047a 0xb6c24087d10bae) (w 0x3fe11e853d05be 0x94400f80e30829 0x3fc25880cf0b2a 0x1ab437f80c1047a))) (q (q (w 0x196440a86a10d1e 0x47a00fc6a1086e 0xabc27182170f5e 0x1ee433c40e38742) (w 0x1af434340ff8d5a 0x1fea091c81503ee 0xc5c34186990f5e 0x48c40a82dd05be)) (q (w 0x3fc34081ab0d4e 0x5c33c83cf031e 0x3fe356868f003e 0xe8428780c70785) (w 0x15ac2b383e107b6 0xabc3a840c7902a 0xe841e185630776 0x16434e849b0d32)))))) (q (q (q (q (q (w 0x31c1ce814b0692 0x1ab429b80cf0d4e 0xab42d280b10402 0x82063c183102a) (w 0x1ec0f186830ff6 0x205435686bf055e 0x48e28084da8043 0xaac014816d01c6)) (q (w 0x47c41786db0ff2 0xa0436782af00f6 0x8434380f9029e 0x205415680b10b4a) (w 0xf0a010c6ad0306 0x8411e821b0d3a 0x2c41008815018e 0x1a3c00f80ff0b4a))) (q (q (w 0x8607f8381002e 0x150a063c53d03ed 0x208401f40e38a2e 0x114108403f808a) (w 0xba402d83e7040a 0x1eb424940f98602 0xfe1f0803f0d3a 0x117c22987c302c5)) (q (w 0xd441a583970692 0x3e4010801f002e 0x3fe01082d481f3 0x3e607f827d01f1) (w 0xb7418b803f0d31 0x5c03986a701f2 0x20543568021003e 0xf8401681ea807f)))) (q (q (q (w 0x13e40f28699037a 0x62c27a865900e6 0xfc40a82510d5a 0x5c347801f0042) (w 0x1141a940178cda 0xb6c02c81c6803f 0x64c0e8402187c2 0xf8411d85fc805b)) (q (w 0x5743ea403f84d2 0x16c1d1812e81f3 0x33c07c82df05b6 0xec440a823d007e) (w 0x2c05540f9802e 0x10dc07c86588157 0x205401040f98d42 0x19e4307802a8043))) (q (q (w 0xb1c166813081ff 0x1ab43478017023f 0x1a8421b865901f2 0x902097c21501f3) (w 0x163c1a48401091a 0x20541a8834b0b02 0x16c1f382408263 0x1c6c098833d066a)) (q (w 0x38c2e74131902a 0x12840e482570a86 0x53c00a81bd08c2 0x183432481310d0e) (w 0x65c15180870116 0xe8418b85f5030a 0x2c2d782ad0d4e 0xb6a071c69904f2))))) (q (q (q (q (w 0x38c23280cf0746 0x19e40978815007e 0x3e434780170d5a 0xfe34786ad01fe) (w 0x14a067c2cd002d 0xfe00b80cf007e 0x1962067c6190d0d 0x1c35b403f807e)) (q (w 0x1e4409283130556 0x19e439285a5016e 0xfc06e8049006a 0x1e00b868f01f2) (w 0x1c40a80730911 0x1e01f80dd01f2 0xd4003862f0cf1 0x1a3c00b81df007e))) (q (q (w 0x4241d780e6800f 0xd3c037840f093a 0x1c94003815904de 0x1c16b811305a6) (w 0xfe3ee8374802f 0x1bfa039c45f08a5 0xf8c1ec40e3847a 0x38e137830301c6)) (q (w 0xc41a28851092d 0x9741a4834b0a7a 0xb5c35080e306ea 0x57c156826f002e) (w 0x1ee200bc66d000e 0x19e4170868705fe 0x1e3a071c6590596 0xd141a840e7812a)))) (q (q (q (w 0xc41e182af052a 0x125c29e845f08b2 0xdd412e83490696 0x38c07386a11052) (w 0x57c1658679002e 0x9bc356866d0cb2 0x6043dc4017800e 0x38e33c82e10d0e)) (q (w 0xd2c1a4874503cd 0xb2c33c80e30306 0x57c336826f0d5a 0x5e00b8659000e) (w 0x38e0ac82d706e9 0x5c003877d0cb1 0x3e63af80de802f 0x122201fc37f007d))) (q (q (w 0x3e418140ff847a 0x60c1a540f984de 0x1a0407f80f981f2 0x5c336800704de) (w 0x50438d803e8227 0x974071878d041e 0x19e41a380170692 0x1c1378113057a)) (q (w 0x56447d817e807f 0x1a8415082f505fe 0x1a1c1e1827b11f2 0x11bc38d8297052a) (w 0xaf433c818f007e 0x1ab4003826f0226 0x5a01fc0170cda 0x3e434040ff81fe)))))))) (q (q (q (q (q (q (q (w 0x16c207cc66d04de 0xf0c04b82df07b6 0x11bc1a58297052a 0xfc07f80f9068e) (w 0x1c13786ad002e 0xbac14c80f4802f 0x1c6c1a0804b05da 0xc3c1ba403f84de)) (q (w 0x7c01f40f582b2 0x18c4176814d0b22 0x1c6c13783410096 0x8d40ab83c2803f) (w 0x1a9c0f8823d0436 0x11c1f3878b00ee 0x9e4167865904de 0xc8400b82c90cf2))) (q (q (w 0x1c1b783710606 0x1ab417080cf041e 0xb3c32c82c90cf2 0x38a01fc007002e) (w 0xbd4015404b84ca 0x9bc025815906ea 0x83a015c67904e2 0xfc0158679003e)) (q (w 0x1a0416482cf0cb2 0x239c3568007002e 0x196401f802b011e 0x5c16482cf0cf2) (w 0xb0c34086ad000e 0xde4003c007002e 0x1284157859e802f 0x4f4004401f893e)))) (q (q (q (w 0x892015c3fd0266 0x4a01fc81d0162 0x2c0c784f50872 0xfdc00386ad0cf2) (w 0xa2c0b5802a8027 0x2c42d2881d0456 0x1ad4171839c8057 0x215c1d085370a22)) (q (w 0x6f42cf84e30dce 0x5415783450956 0xac0a786870032 0x8ac399889b052a) (w 0x2c42d2881d007e 0x202200ac6810b5e 0x12e2015c59907d6 0x188400f88ed10ca))) (q (q (w 0xfe38d82af07ee 0xfc2cc81230055 0x1a1c0de81830516 0x1afc47481e5055e) (w 0x169400a82510316 0x1ab427a86810162 0x12e41bb8402802b 0x44426a801f02f2)) (q (w 0x864343871b0516 0x1a0400a813b0c22 0x13d400380b10b4a 0x196400982c10d5a) (w 0x4e336868f002e 0x4e009843b000d 0x135200ac2af024d 0xf4443401f834a))))) (q (q (q (q (w 0x10e430f8699050a 0x18f40bc8197030a 0xb3433c800b023a 0x9a41fb8659026e) (w 0x1a6400e85868057 0x144c2a1401d8872 0x31426984d10816 0x14340f981bd0e5a)) (q (w 0x1a643208625007a 0xcac21c86090002 0x5e40cb81850116 0x9e408e863d0156) (w 0x128432c81370016 0x7c33c400189ce 0x7430886870002 0x14c13486590056))) (q (q (w 0x1c3568659002e 0x1c21d868f0026 0x408f86ac8003 0x1a3c003805d0026) (w 0x1a02009c2cf0003 0xa84109866d0ec6 0x16e200ec1930e82 0x1a1400e401f87d6)) (q (w 0x4c16286ad0cf2 0x4c336401d8002 0x7416580008027 0x7e060801e803b) (w 0x76003801d00b9 0xc943a281cd0d31 0xae16d82af019a 0x33201ec71b0335)))) (q (q (q (w 0x1864343871b05c2 0x1ab400e82af0002 0x17400082cb0cf2 0x11c07b401d800e) (w 0xb84192830304ba 0x14dc00e800105ae 0xc0c023810f0e66 0x54416b842d06ea)) (q (w 0x7400b834f059e 0xd1426d403f8002 0xfa023c2af0956 0x1a01fc001056a) (w 0x196201fc03f00ba 0x1c2c27040138026 0x14dc03482288097 0xd4c09082e502ca))) (q (q (w 0xdd421286a70182 0xad406e866d04ca 0x5e438d82e10682 0x4c047804b041e) (w 0x19e400e8001000e 0x42009c66d007e 0x7c353401d89ea 0x12840e2801d0776)) (q (w 0x5200ec27909ea 0xbfc343871b05c2 0x63c13c801d0542 0xad432c877d0cf2) (w 0x5c01f80130876 0x1d0c00080070d5a 0x6003843b0002 0x63c27a801b0021)))))) (q (q (q (q (q (w 0x1ccc2278108800f 0x4e12580f48023 0x56000803b0d1d 0x6e02e80178ece) (w 0x1a1c1be80bd0cc9 0xa8430c86fd05ea 0x1a8439287fb0d32 0x5640c9827911f2)) (q (w 0x1a3c33684e1099a 0xec356801b0cb2 0x1ab200ec0170002 0x21c042401f805a) (w 0x51c15082f50e16 0x2a40c9801f0d42 0x1ec000803b0d1e 0x1a3c33684e10d5a))) (q (q (w 0x5c00e801b0cb2 0x5200bc0010076 0x1ab406e80070efa 0x44300401b80ba) (w 0x1a84008c6950376 0xc3c04386a7085e 0x1a1434382a50846 0x43b28193058a)) (q (w 0x540a8801b0d5a 0xc1f9401b80ba 0xc3c1ad8395020e 0x1bc207849708a6) (w 0x1a6421986a1069e 0x1ab404b84cd053e 0x6c347877303be 0xe000803b002e)))) (q (q (q (w 0x1a1c125830f0d91 0x1fec34c876509f2 0x5640ef8097099a 0x6c34780030cb2) (w 0x4356803b002e 0x1ecc34040038cf2 0xb3c162866d060e 0x401d868f0006)) (q (w 0x19640fa86ac802f 0xe33c80170006 0x196400182cb0029 0x1cc4072841a802f) (w 0x5a00dc33909fe 0xe7c00d401d8876 0x7e00c86868037 0xb600182c90029))) (q (q (w 0x15aa01fc437002d 0x62c018853d0d12 0x5343a288110d5a 0x25c26683e10ff6) (w 0x1a3c016866d0d5a 0xc00e80010076 0x14f412b86a68097 0xddc125856710b6)) (q (w 0x1d0437e84f90a56 0x128402586990a1e 0x62c00b8097099a 0x1bd4356802d0cda) (w 0xec347803f0d42 0xe001801d0002 0x25c001814701bd 0xec3478017005a))))) (q (q (q (q (w 0xe00086ad003a 0x13340ac87250ff5 0xce404d8700802f 0x11fc000401d8d0e) (w 0xdcc0f7817c805b 0xe9429c83b7009e 0x58423982470486 0x51c24e849306b2)) (q (w 0x8c29b8311062a 0x5c286818d08fa 0x1334216800107c2 0x19b416784af0006) (w 0xfe000803b0d1e 0x12e18a85450a95 0x12341ae82490c9d 0x1a600180010256))) (q (q (w 0xc16b877300dd 0x884188804e80df 0x5840cf81f902fa 0x10b43fd81190fba) (w 0x94c1ff8017099a 0x7600e8680809f 0x1de05180b50011 0xfa03dc6390185)) (q (w 0x196404786ad0fea 0xcec086837e810b 0x1bc41a0833f0dda 0xc356803f010a) (w 0x5e2578017095e 0x13c1f080230321 0x1a04257842d099a 0xfc0018679057a)))) (q (q (q (w 0x3f41844017802e 0x1c1c1f3849d08b2 0xfc0ef86ad04da 0x133400b815f00e6) (w 0x218c35686f10006 0x5c162803f002e 0x14f41628480809f 0xf0c2b583f1010b)) (q (w 0xa7c1f084590046 0x10b42668073009e 0x57c01f81df0006 0x1c1c136403f802e) (w 0x1c9414f806e809f 0x5e00a803f002e 0xfe3b3802d805a 0x19e43be80e70d59))) (q (q (w 0xb4165803f005a 0x5c350403f8932 0x126201fc03f00df 0x354347866d059e) (w 0x1ea00bc001002e 0xa7c1ec404d809a 0xf841ec40738932 0x1cc011806902ce)) (q (w 0x10b426680e3058a 0x1a624c803f0006 0x200424e88f110a1 0x63c1f387eb0d32) (w 0x1334431804d009e 0x1ab424c8069085a 0xfc0ac8003002e 0x6c405982aa802f))))))) (q (q (q (q (q (q (w 0x1bc00b802c807f 0x5a016c42f002f 0x108c00b404d86f2 0x1a9c1a78010809f) (w 0xb5c01681510d42 0x13c00b80010006 0x1c33c40118cb2 0x4435686810596)) (q (w 0x196416286590ece 0x4421d80168023 0x17400b4011802a 0x13e1e683e8805b) (w 0x1a1a034c8630059 0x42d480810036 0x1a400a401b802e 0x1be3b3802c80d3))) (q (q (w 0x113c32283210d49 0x6ec300801b0176 0x6e00b80010dd2 0x1a62039c439002d) (w 0x5c21186a70036 0xb406e800700e6 0x1ab400186f10682 0x1a04008806900de)) (q (w 0x5401682c50d1e 0xec0004003809a 0xb9419b40018006 0x9d41f2890b0742) (w 0x136c26c835500ae 0xb6c15a813f072e 0x129427d82d1055e 0x56c2b340038002)))) (q (q (q (w 0x133427d88f3085a 0x207440740078002 0x440985a1016e 0xb443a884788023) (w 0x415784a509f6 0x192c18f87ac802b 0x15fc00481170d36 0x434985a10c4e)) (q (w 0x427d8232802f 0x410e80de8037 0x11641f6880a805b 0x42d08297008a) (w 0xb601686788077 0x1722022c3270001 0x1dac2cf83a107de 0xb6c168839709b2))) (q (q (w 0xabc25285a109f6 0x18cc000404d8002 0xb440aa84da80af 0x13ec47982db0dd6) (w 0x415784a50b42 0x15140ec803280d3 0x68c08c87af1086 0x129427d8337036e)) (q (w 0x1684100821d059a 0x22019c0010162 0x1674147828d0b26 0x8b2037c001009a) (w 0x1072039c0010162 0x100c20b86870dce 0xfac2e180650b26 0x1bc211867f0d4e))))) (q (q (q (q (w 0x2c42d083270066 0xb3433680730d02 0x1964431868f0002 0x402016c02d0cf2) (w 0x42d0803387da 0x1be422883c280df 0x20ec3a8809f0196 0x23cc1d085530396)) (q (w 0x168427d82d10c66 0x1ce00085e7094a 0xe1427e874f107d 0x1ee00084fb0b42) (w 0x2040c5a10001 0x168c000408b870a 0x26e0d68000812f 0x2055c5090001))) (q (q (w 0x1b3400040b391e6 0x2f625380008177 0x2061c4a90001 0x132400040c58996) (w 0x33626080008197 0x2067c3910001 0x12fc00040d5897a 0x3961c7800081c7)) (q (w 0x2073c3890001 0x68c00040f78a0e 0x3f60db800081f3 0x207fc1af0001) (w 0x131c0004101833a 0x4263ab8000820f 0x2086c7ed0001 0xe0c000410f840e)))) (q (q (q (w 0x44e27580008223 0x208cc8b70001 0x6cc000411f8e9a 0x48e48480008243) (w 0x2092c38b0001 0xae400041278b26 0x4be29a80008257 0x2098c5eb0001)) (q (w 0x207c00041338832 0x4f62348000826f 0x209fc62b0001 0x1c4400041478462) (w 0x53626280008297 0x203cc0790001 0x13ec00041518fbe 0x55e477800082ab))) (q (q (w 0x20adc7050001 0x1294000415d87f2 0x58e3d4800082c3 0x20b2c69f0001) (w 0x1d3c00040ad815a 0x5b631d800082d7 0x20b7c16f0001 0x524000417d8a16)) (q (w 0x5fe19b80008293 0x20c0c6b30001 0x13f40004185878e 0x3a607480008317) (w 0x20c7c1ff0001 0xa4c0004191904e 0x65e21880008327 0x20cdc1db0001)))))) (q (q (q (q (q (w 0x20fc000419d90d6 0x6860d08000833f 0x20d1c22f0001 0x10400041a58aa6) (w 0x3ae07580008083 0x20d5c8130001 0x6a400041ad8afe 0x6be0da80008353)) (q (w 0x20d8c7710001 0x88c00041b38b8a 0x2260448000836b 0x20dbc71f0001) (w 0x19c400041bb8dd6 0x71e11f8000837b 0x20e4c2b10001 0x45c00041cb84b6))) (q (q (w 0x1d603a8000822f 0x20e6c2d10001 0x11c400041438286 0x63d8800083a3) (w 0x20406780fd020d 0x76e40b802c83b3 0x5fc2a680330411 0x75438781770036)) (q (w 0x179c0b0808101f2 0xce02281550512 0x19b40e886390819 0xcc0ec82bf11be) (w 0x5840aa8045039a 0xa240ed804d0d1e 0x12ba016c02d0cf2 0x17640c8403380ae)))) (q (q (q (w 0xc3c077810a808b 0x170c09f8854809b 0x108c03e86a70d0e 0xfb401681610102) (w 0x32407a407d819e 0xa8c021801d0d4e 0x196434082790102 0x9e436a866d04e2)) (q (w 0x1f4266802d0087 0x5fc040810702b6 0x326340816102aa 0x134177806d0b4d) (w 0x1a1c09f863f01de 0x133406482f505fa 0xfdc476807d02b2 0x5fc00d8681005a))) (q (q (w 0x2040b08107019e 0xc1c3cd401b82aa 0x1964019801b009b 0x6e016868104f2) (w 0xa40b588ed017d 0x18e43b581910532 0xeac3858687010e 0x108c35383eb0b86)) (q (w 0x5840e6808107ee 0x1a02036c17902aa 0x10e0e584cd0086 0x210c00480f30785) (w 0xb4c0f681090202 0x10c17a82fd0d0e 0x1a0414e806d0396 0x1340aa8161039a))))) (q (q (q (q (w 0x9e432c80330036 0x137200dc02d0d02 0x11dc1d0805b03a6 0x23c40e386908067) (w 0x2040aa81cd0166 0x15c032868702c2 0x1a9c1f581270b86 0x1b543b340438846)) (q (w 0x5fc083807d060e 0xb413c81610102 0xb3c0dc404d82aa 0x19434386390322) (w 0x49c2e1829d0102 0x10c21186a707d6 0x15602a812280b7 0x5540e6805b0099))) (q (q (w 0x154016804302c2 0x1c021c4230d4e 0xcc046404d8d02 0xe424b83e70ab6) (w 0x8c10085a70db6 0x554266814b02fe 0x57c0b0808107ee 0x3540ca403382b6)) (q (w 0x103c210858f02ae 0x204167844d0e4a 0xc1c150403982c2 0x5e434082790072) (w 0x40433b40398066 0xd3c04f8307011a 0x10c02680330072 0xfdc00d868104f2)))) (q (q (q (w 0xd4347401b805a 0xb400d86590067 0x1a0406c868e8073 0x11a00dc02d0036) (w 0x49414a834502a6 0x5840408537019a 0x86c1d040438352 0x73440a801508f2)) (q (w 0xfb406d401582c2 0x46414b802a808f 0x62c32c80350d1e 0xb941d0402b874e) (w 0x5a41aa84d90232 0xb6c0aa81a3072e 0xac1578161056a 0xd434780390102))) (q (q (w 0xa015c659005a 0xd4347802b02e2 0xae01c8659005a 0x1d94343806f0231) (w 0x19c2f381610cda 0xac02b818b006a 0x34c09240398cb2 0x6842a28029009b)) (q (w 0x7340dd8169019a 0x179c040816102aa 0xb401c87f08053 0x1560b783c28073) (w 0x1a1c0aa81cd00de 0x1c347405b8eca 0x1e01680350072 0x62c066804d0741))))))))) (q (q (q (q (q (q (q (w 0xe62f3808102c2 0xa742f3816100b5 0xd434782c30cda 0xb401580070102) (w 0xb1400d40078cb2 0x15c014402b800e 0xdec00380730166 0x15ba014c02b0036)) (q (w 0xe740c4848f091a 0xfac03181a1082a 0x1cc05981bb01a2 0x1c2f3808102aa) (w 0x1a014c01b0052 0x7540e44035858e 0x112c0bf83c30372 0xfac20a81271076))) (q (q (w 0x179c003808101a2 0x5540b081cd006a 0x5540e68054809b 0x1bc02ac08102c2) (w 0x1a3c33685750d0e 0xa4016829d006a 0x58400d85e70056 0x2404f819a8037)) (q (w 0x10c0d081af07da 0xa6003850102b6 0x1a2015c76f0ed5 0x10e040819700ae) (w 0x2200ac1550029 0xfb40cc8045024e 0x6c02140458102 0x10c01480148087)))) (q (q (q (w 0xb3c00140158036 0xe82001c01b000e 0x224084874b0056 0x58426c80070102) (w 0xa402280548053 0x1c0b082db02aa 0x14a2014c71b055e 0xb940bf83c301c6)) (q (w 0xa6c04f87b50806 0xfac3b58173041a 0x136426d83970742 0x58416d8155039a) (w 0xae15780070102 0xaa014c29d0051 0x53c354866d0112 0xb414e868f0052))) (q (q (w 0x5400d80070006 0x1e01281b88007 0x6940a180390011 0x6ec38784d9072e) (w 0xb6c0aa81cd0166 0x6c157808102c2 0x1c03d40158006 0x136402683a102b6)) (q (w 0x58416d81550e1e 0xb414e8035055e 0xe00d8003002a 0x1e087805f0451) (w 0x5613c81870549 0x1964340866d0122 0xc1bc401b8d42 0xa6001881a804b))))) (q (q (q (q (w 0x169a015c0250319 0x140c266802307c2 0x200a015c0250056 0x19e4347802d8016) (w 0xae001802b006b 0x9401580210051 0x8400184468043 0xae0018035059e)) (q (w 0x58416d88150205 0x6141cb4039855e 0x160c0b082db102a 0x8401580398072) (w 0x15ba010c0250a06 0x13341f0842d0166 0x10e28080250057 0xf8413381490c85))) (q (q (w 0x11628084cd053e 0x10c01080030035 0xd401280450cf2 0xc231401b8006) (w 0x55401c401b8036 0x1fec038845a8043 0x1dcc01082db102a 0x6c35084370cb2)) (q (w 0x1b4200dc003004a 0xb3c32c802b060e 0x8600186a10a06 0x17c1c983410009) (w 0x4cc025814d0e12 0x133408981b30166 0x6a4281800302c2 0xb4347802104ca)))) (q (q (q (w 0xc1c15140058006 0x1a3c0548095000a 0x6c01286a10d02 0x160018679005a) (w 0xc016802b0d1d 0xc1c3d940218a02 0x86340866d0042 0x55421680b3000d)) (q (w 0x1d5415281790006 0x25413c80210472 0x1a84340868f0cda 0xc012802d000a) (w 0x11e2002c6790036 0xe41f0813d0292 0x1e16d8155102a 0x382002c025000a))) (q (q (w 0xb2c014401b8142 0x15141f3806a8043 0x464173885100a2 0x3b4079801b020a) (w 0xa2c0db80ad0012 0x125417c843f0ee6 0x200c17a81550176 0x584010868f1036)) (q (w 0x1600280250006 0x6e14780a10359 0x160128005000d 0xa4419f830f039d) (w 0x39c0d780c48043 0xa41628004804b 0xac00180348057 0xc1bc80068057)))))) (q (q (q (q (q (w 0xb0401440038056 0x237a001c003000a 0x2040be840501fe 0x47a002c0e90116) (w 0x1444d87330232 0x6fa002c0e900ee 0xfb446f81a5022e 0x1e04084050b32)) (q (w 0x21c03b801500f1 0x1a9c0ce81b10e66 0x19b413c81c502ea 0xe9c32c86790d02) (w 0xc002808b0102 0x1d74041834c802b 0x51c2c78003061e 0xa619f8081080a))) (q (q (w 0x226c05e831502c9 0x1e0458077000e 0x1c06181a102c5 0x2f43038164800f) (w 0x22c0d880291136 0xa6187833f0522 0x410181110785 0xa405a80770146)) (q (w 0x1a1c19f830f0042 0x19e433680070eca 0x160408005002a 0x1e04083ef031d) (w 0x226c05e811902c9 0xc6400384050e66 0x14040808b016e 0x22002c42f0d42)))) (q (q (q (w 0x2cc07b8131004a 0x30c01f8008800f 0x5600d80970b36 0xd3c095816b033d) (w 0x8607b80810116 0x16002842f0d42 0x1432c81cb1031 0x1592014c2cf004b)) (q (w 0x133407b8023010a 0x14012829f07c2 0x6d2002c0290006 0x18f4183802581ee) (w 0x140d880870116 0xb1433c83790d02 0x92014c05d0596 0xa42c340258116))) (q (q (w 0x59c221846a8053 0xa7c1f080f70792 0x72a002c029000a 0x18f4270402b8052) (w 0xd61838659011e 0x15bc01180370231 0x13341f087e70e8a 0xac40c403781ee)) (q (w 0xdc1d240398cb2 0xc01c8029000a 0xa63f880058056 0x1d22015c0050d29) (w 0x1434c40378102 0x1a1c3b2866c8073 0x1a043d9866c807f 0x30c080817e8087))))) (q (q (q (q (w 0x9c24b803708e6 0x9e04083eb0e4a 0x1b740de84730785 0x6a432a81b30102) (w 0x194421980ab01d6 0xe8c06f86570ca6 0x10b401584cd000a 0x111a01bc7670006)) (q (w 0x13340558027000a 0x9e015866d02b2 0x19e401380350cd9 0x9e3b386a7006e) (w 0x9c00284090cad 0x1425740278ece 0x1f240a087c0806b 0x57c3be80030032))) (q (q (w 0x4a01bc42d099a 0x1ecc0f28321060e 0x13bc0c381c50f92 0x77c01f877d0006) (w 0xd433c8037099a 0x1042009c02b004e 0x1a9c11e80c101f6 0xc018853d084e)) (q (w 0xae2428698804f 0x11a01ac2cb0025 0x4dc0ee812507f6 0xaac05280d70b16) (w 0x4c185828b012e 0xc00283a307d6 0xfe21a8012806f 0xdc01180db0231)))) (q (q (q (w 0xaac05c80a50012 0x78404b830b0c72 0x1d400283a30026 0xa01bc00307d6) (w 0x13dc07840458892 0xd0c1e180d51186 0x1e4410084030012 0xdc15480f901fa)) (q (w 0x1d4022830b0c72 0x10dc35083eb03c2 0x25c00283a3099a 0xc429e81df0026) (w 0x10a435380030cb2 0xe401f80290cb2 0x15aa014c0350d02 0x2cc2168229009e))) (q (q (w 0x4c00281ab04a6 0xdc3b4817a806f 0x30401e86870502 0xc429e85ab0d4e) (w 0xc01c8429056a 0xc6014803f0cb2 0x10a435384651031 0xc00283a30072)) (q (w 0x1a0401480310cb2 0x1600982bd006a 0x196400280330cf1 0xa6002868e8027) (w 0x5b400e83dd0cb9 0x72c0098097057e 0x2dc09c403180ba 0xcbc3f28033812e))))))) (q (q (q (q (q (q (w 0x19640248681003a 0x4c04d8031057e 0x76014805d0396 0x4400b88070ce5) (w 0xca008c0050cb2 0x1a1c0f581790f6e 0x1fc008876d04a2 0x199c34c866d005e)) (q (w 0x72c0148049003a 0xc009865900ba 0x2ec40e80148023 0x46008881a8027) (w 0x5e16e829508e9 0x1d41e183970219 0x1a9c00880c107d6 0x12406f842b0302))) (q (q (w 0x206c32c805d0052 0x4200ec0dd0023 0x8434c402f859a 0x1a52010c4390022) (w 0x14a012c011004a 0x19e4336877f0126 0x840128029060a 0x26409a40318022)) (q (w 0x7ac13f81c3001a 0xdb414182bb03ca 0xfdc33c800b030e 0xa4012825109de) (w 0x19fc001801d0062 0x2e0188029004a 0x1a02006c02f0cd9 0x2c41608121003e)))) (q (q (q (w 0x44001800b003f 0x84347813b0432 0x2e005800d000a 0x6f40bf81251065) (w 0x2ac00580810402 0x14c08e80288043 0x4401081790cf2 0x1e4401540218cda)) (q (w 0x9600581cb0102 0x5c16c812d0229 0xa5416e80270d02 0x1a641d683c3102a) (w 0x94392845f0cf2 0x80401481cb0746 0xc010800b0102 0x21c1638482802f))) (q (q (w 0x5c1a78029079e 0x8633c866d0022 0x4433c81d7002d 0x4a40c94025800a) (w 0x1d4040827d0076 0x57400486810016 0xa8c13b82a702f2 0x19e41d680250002)) (q (w 0x2bc04f8021079e 0xa400b8087069e 0x21c33c87550022 0x440108017069e) (w 0x2006c00d0003 0x44001800d003e 0xdac08d8060802f 0x185c45981e90cb6))))) (q (q (q (q (w 0xb0434081c5065e 0x2c29f801704a2 0x3401484ef0002 0x5e0088003003a) (w 0xe8c34c80270701 0x2c00b81cb102a 0xc008800d0002 0xde2005c6a10003)) (q (w 0xb433c400d8002 0x761638010802f 0x4200bc001002d 0x704020401f834e) (w 0x8600888150166 0x34014801707b2 0x8f41d240178016 0x20541f087db0926))) (q (q (w 0x102012c0110006 0x16401282610046 0xb41ec8011102a 0xde402180010016) (w 0x5c33c85b30052 0x1a1a002c001000a 0x15ec13d84cf018e 0x7c35386d50736)) (q (w 0x13bc00783a30d32 0x205400e86790cda 0xa41bc860f1006 0xc00b85ab000a) (w 0x1600080110016 0xa005c2c10021 0xadc001400f8746 0x760008802802f)))) (q (q (q (w 0x119a00fc4d70005 0x402f40258002 0xe00c80028057 0x4200cc1450021) (w 0x424a402d887e 0xc605380108003 0x126a008c09d0021 0x4141e083f3004a)) (q (w 0x15842b1820b0062 0x8a407282370032 0xac0048227025e 0x2cc00380130196) (w 0x5400d81b70242 0x6ac0168097103a 0xbc0024007800a 0x7f400b81508013))) (q (q (w 0x484008800b03f6 0x1a02008c1ab0516 0x1a6401380138016 0x7440a8021001e) (w 0x34008868705f6 0x2400380050cda 0x1a02003c0290166 0xaac0bc866d003e)) (q (w 0x1c04b828b0626 0xa4002802d0012 0x1a1c0018680801b 0x2c004800d0cda) (w 0x8c10f4003800a 0x3dc1f085650232 0x9c34c400b902a 0x20540c1800b001e)))))) (q (w 0x19b418282510efe 0xc01480010012 0x28013000e 0x0) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h56 h58 h60 h62 h64 h92 h126 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3935 u62 62) u126 126)
  have u67 := (R (R Z3936 u62 62) u126 126)
  have u33 := (R (R Z4099 u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u39 := (R (R Z4128 u62 62) u126 126)
  have u103 := (R (R Z4129 u62 62) u126 126)
  have u120 := (R (R (R Z4163 u56 56) u62 62) u126 126)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2481075 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1064,(R Z2166 u108 108),(R (R Z3313 u124 124) u126 126)⟩,⟨(R u65 Z418 65),(R u57 Z1248 57),Z2427,(R (R Z4048 u62 62) u126 126)⟩,⟨Z685,Z1511,(R u120 Z2679 120),Z685⟩,⟨Z869,Z1749,(R u121 Z2930 121),Z869⟩⟩,⟨⟨(R u65 Z67 65),Z1124,(R u44 Z2228 44),Z3413⟩,⟨Z472,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u57 Z2490 57),(R (R Z4138 u62 62) u126 126)⟩,⟨(R u71 Z740 71),Z1553,(R u101 Z2738 101),(R u71 Z740 71)⟩,⟨Z897,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u121 Z2980 121),Z897⟩⟩,⟨⟨(R Z190 u67 67),(R u71 Z1169 71),(R u37 Z2291 37),Z3821⟩,⟨Z503,(R u92 Z1423 92),Z2588,Z503⟩,⟨Z778,Z1581,(R (R Z2829 u39 39) u56 56),Z778⟩,⟨Z922,(R u101 Z1901 101),(R u121 Z3038 121),Z922⟩⟩,⟨⟨(R u7 Z339 7),(R u120 Z1215 120),Z2368,Z3972⟩,⟨(R (R Z567 u28 28) u140 140),Z1479,Z2645,(R (R Z567 u28 28) u140 140)⟩,⟨Z804,Z1608,(R u120 Z2903 120),Z804⟩,⟨Z971,(R u120 Z2054 120),(R (R Z3233 u64 64) u191 191),Z971⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R Z1073 u69 69),Z2170,Z3322⟩,⟨Z443,(R u121 Z1265 121),Z2435,Z4070⟩,⟨Z701,(R Z1525 u62 62),(R u120 Z2686 120),Z701⟩,⟨Z876,Z1754,(R u121 Z2934 121),Z876⟩⟩,⟨⟨(R u65 Z71 65),Z1128,(R u44 Z2232 44),Z3445⟩,⟨Z478,(R u92 Z1328 92),(R u121 Z2523 121),Z4148⟩,⟨(R u71 Z749 71),Z1557,Z2748,(R u71 Z749 71)⟩,⟨Z903,(R u44 Z1820 44),(R u60 (R u57 Z3000 57) 60),Z903⟩⟩,⟨⟨Z290,(R u71 Z1175 71),(R u101 Z2311 101),Z3825⟩,⟨Z520,(R u92 Z1431 92),Z2592,Z520⟩,⟨Z788,Z1588,(R u120 Z2836 120),Z788⟩,⟨Z935,(R u101 Z1933 101),Z3105,Z935⟩⟩,⟨⟨(R u71 Z362 71),(R u120 Z1221 120),(R Z2379 u126 126),Z3990⟩,⟨(R Z621 u5 5),Z1490,Z2650,(R Z621 u5 5)⟩,⟨(R u1 Z817 1),(R (R Z1630 u64 64) u160 160),(R u120 Z2908 120),(R u1 Z817 1)⟩,⟨(R (R Z995 u28 28) u148 148),(R Z2059 u103 103),Z3240,(R (R Z995 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1088,(R Z2217 u108 108),Z3353⟩,⟨Z456,(R u121 Z1274 121),Z2475,Z4105⟩,⟨(R u7 Z707 7),Z1531,(R u37 Z2703 37),(R u7 Z707 7)⟩,⟨Z881,Z1758,(R u121 Z2938 121),Z881⟩⟩,⟨⟨(R Z163 u3 3),(R u7 Z1139 7),(R u44 Z2236 44),Z3519⟩,⟨Z482,(R (R Z1363 u28 28) u155 155),(R Z2537 u97 97),(R (R Z4167 u62 62) u126 126)⟩,⟨Z761,Z1562,Z2786,Z761⟩,⟨Z907,(R Z1865 u108 108),(R u57 Z3010 57),Z907⟩⟩,⟨⟨(R Z296 u69 69),Z1193,(R u101 Z2320 101),Z3940⟩,⟨Z529,(R (R u92 Z1442 92) u124 124),(R Z2616 u179 179),Z529⟩,⟨Z796,Z1592,Z2843,Z796⟩,⟨Z952,(R u101 Z1937 101),(R u121 Z3142 121),Z952⟩⟩,⟨⟨(R u71 Z368 71),(R u120 Z1226 120),Z2392,(R (R Z4015 u62 62) u126 126)⟩,⟨Z637,Z1497,Z2657,Z637⟩,⟨(R u65 Z849 65),(R u92 Z1638 92),(R u57 Z2919 57),(R u65 Z849 65)⟩,⟨(R u92 Z1016 92),(R u121 Z2102 121),Z3260,(R u92 Z1016 92)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1107,(R Z2221 u108 108),Z3386⟩,⟨Z462,(R u121 Z1280 121),Z2485,(R (R Z4112 u62 62) u126 126)⟩,⟨(R u7 Z722 7),Z1538,(R u101 Z2729 101),(R u7 Z722 7)⟩,⟨Z891,Z1765,(R u121 Z2942 121),Z891⟩⟩,⟨⟨Z182,(R u71 Z1161 71),(R u60 (R u44 Z2240 44) 60),Z3632⟩,⟨Z486,(R u92 Z1373 92),(R (R Z2565 u58 58) u178 178),Z486⟩,⟨Z772,Z1566,Z2798,Z772⟩,⟨Z911,(R Z1870 u108 108),(R u57 Z3014 57),Z911⟩⟩,⟨⟨(R u71 Z330 71),(R Z1205 u56 56),Z2356,(R (R Z3958 u62 62) u126 126)⟩,⟨(R Z541 u67 67),(R Z1469 u157 157),Z2641,(R Z541 u67 67)⟩,⟨Z800,Z1598,(R u120 Z2887 120),Z800⟩,⟨(R Z964 u67 67),(R u120 Z2049 120),(R u121 Z3150 121),(R Z964 u67 67)⟩⟩,⟨⟨(R u1 Z389 1),(R u57 Z1239 57),Z2414,(R (R Z4032 u62 62) u126 126)⟩,⟨Z652,Z1502,(R u60 Z2667 60),Z652⟩,⟨Z864,Z1724,(R u57 Z2925 57),Z864⟩,⟨Z1050,Z2152,(R u120 Z3298 120),Z1050⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1067,(R Z2167 u108 108),Z3317⟩,⟨(R u65 Z424 65),(R u57 Z1250 57),(R Z2430 u103 103),Z4050⟩,⟨Z693,Z1512,(R u120 Z2680 120),Z693⟩,⟨Z871,Z1750,(R u121 Z2931 121),Z871⟩⟩,⟨⟨(R u65 Z68 65),Z1125,(R u60 (R u44 Z2229 44) 60),Z3424⟩,⟨Z473,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u57 Z2497 57),Z4140⟩,⟨(R u71 Z742 71),Z1554,(R u101 Z2740 101),(R u71 Z742 71)⟩,⟨Z899,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u121 Z2981 121),Z899⟩⟩,⟨⟨Z284,(R u71 Z1171 71),(R u101 Z2304 101),Z3822⟩,⟨Z512,(R u92 Z1425 92),Z2589,Z512⟩,⟨Z780,Z1582,(R (R Z2830 u39 39) u56 56),Z780⟩,⟨Z924,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u121 Z3039 121),Z924⟩⟩,⟨⟨(R u7 Z340 7),(R u120 Z1217 120),Z2370,(R (R Z3978 u62 62) u126 126)⟩,⟨(R u92 Z578 92),Z1485,Z2646,(R u92 Z578 92)⟩,⟨Z805,Z1614,(R u120 Z2904 120),Z805⟩,⟨(R (R Z991 u28 28) u148 148),Z2055,(R (R Z3234 u64 64) u191 191),(R (R Z991 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨Z35,(R Z1075 u69 69),Z2185,Z3323⟩,⟨Z446,(R u121 Z1268 121),(R (R Z2459 u64 64) u176 176),Z4071⟩,⟨Z702,Z1527,Z2689,Z702⟩,⟨Z877,Z1755,(R u121 Z2935 121),Z877⟩⟩,⟨⟨Z87,(R u7 Z1132 7),(R u60 (R u44 Z2233 44) 60),Z3469⟩,⟨Z479,Z1339,(R u121 Z2525 121),(R (R Z4151 u62 62) u126 126)⟩,⟨(R u71 Z751 71),Z1558,Z2753,(R u71 Z751 71)⟩,⟨Z904,Z1822,(R u60 (R u57 Z3001 57) 60),Z904⟩⟩,⟨⟨Z291,Z1182,(R u101 Z2313 101),Z3854⟩,⟨Z522,(R u92 Z1432 92),Z2593,Z522⟩,⟨Z791,Z1589,(R u120 Z2837 120),Z791⟩,⟨(R Z943 u3 3),(R u101 Z1934 101),(R u57 Z3116 57),(R Z943 u3 3)⟩⟩,⟨⟨(R u71 Z363 71),Z1222,(R Z2380 u126 126),Z3994⟩,⟨Z628,Z1494,Z2651,Z628⟩,⟨(R u1 Z823 1),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u120 Z2909 120),(R u1 Z823 1)⟩,⟨(R (R Z996 u28 28) u148 148),(R u121 Z2093 121),Z3253,(R (R Z996 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1091,(R Z2218 u108 108),Z3382⟩,⟨Z457,(R u121 Z1276 121),(R Z2482 u108 108),Z4106⟩,⟨(R u7 Z710 7),Z1532,(R u37 Z2712 37),(R u7 Z710 7)⟩,⟨Z882,(R Z1760 u97 97),(R u121 Z2939 121),Z882⟩⟩,⟨⟨Z178,(R u7 Z1141 7),(R u60 (R u44 Z2237 44) 60),Z3545⟩,⟨Z483,(R (R Z1364 u28 28) u155 155),Z2541,Z483⟩,⟨Z764,Z1563,(R u120 Z2791 120),Z764⟩,⟨Z908,(R Z1866 u108 108),(R u57 Z3011 57),Z908⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1194,(R u101 Z2322 101),Z3948⟩,⟨Z535,(R (R u92 Z1444 92) u124 124),(R Z2618 u179 179),Z535⟩,⟨Z797,Z1594,Z2850,Z797⟩,⟨Z956,(R u101 Z1938 101),(R u121 Z3143 121),Z956⟩⟩,⟨⟨(R u71 Z369 71),(R u120 Z1227 120),Z2409,Z4018⟩,⟨Z644,Z1498,(R u60 Z2661 60),Z644⟩,⟨(R u65 Z851 65),(R u92 Z1644 92),(R u57 Z2920 57),(R u65 Z851 65)⟩,⟨Z1019,(R u121 Z2106 121),Z3261,Z1019⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1109,Z2222,Z3388⟩,⟨Z467,Z1282,(R Z2486 u108 108),Z4132⟩,⟨(R u7 Z723 7),Z1540,(R u101 Z2732 101),(R u7 Z723 7)⟩,⟨Z892,Z1773,(R u121 Z2943 121),Z892⟩⟩,⟨⟨Z185,(R u71 Z1163 71),(R u60 (R u44 Z2242 44) 60),Z3651⟩,⟨Z493,Z1393,(R (R Z2567 u58 58) u178 178),Z493⟩,⟨Z774,Z1569,(R Z2804 u126 126),Z774⟩,⟨Z914,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u57 Z3015 57),Z914⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1209,Z2359,Z3962⟩,⟨(R Z545 u67 67),(R Z1470 u157 157),Z2642,(R Z545 u67 67)⟩,⟨Z801,Z1604,(R u120 Z2888 120),Z801⟩,⟨(R Z966 u67 67),(R u120 Z2051 120),Z3211,(R Z966 u67 67)⟩⟩,⟨⟨(R u1 Z392 1),(R u57 Z1242 57),Z2415,Z4035⟩,⟨(R Z676 u142 142),Z1503,(R u120 Z2674 120),(R Z676 u142 142)⟩,⟨Z865,Z1726,(R u57 Z2927 57),Z865⟩,⟨Z1051,Z2161,(R u120 Z3299 120),Z1051⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1070 u69 69),Z2168,Z3319⟩,⟨Z436,(R u57 Z1251 57),(R Z2432 u103 103),Z4056⟩,⟨Z699,Z1514,Z2683,Z699⟩,⟨Z873,Z1752,(R u121 Z2932 121),Z873⟩⟩,⟨⟨(R u65 Z69 65),Z1126,(R u44 Z2230 44),Z3427⟩,⟨Z476,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u121 Z2516 121),Z4141⟩,⟨(R u71 Z745 71),Z1555,(R u101 Z2742 101),(R u71 Z745 71)⟩,⟨Z901,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u121 Z2982 121),Z901⟩⟩,⟨⟨Z285,(R u71 Z1172 71),(R u101 Z2307 101),Z3823⟩,⟨(R Z515 u3 3),(R u92 Z1426 92),Z2590,(R Z515 u3 3)⟩,⟨Z785,Z1583,(R u120 Z2833 120),Z785⟩,⟨Z926,(R u37 Z1911 37),(R u121 Z3040 121),Z926⟩⟩,⟨⟨(R u7 Z341 7),Z1219,Z2373,Z3983⟩,⟨(R u92 Z580 92),Z1487,Z2647,(R u92 Z580 92)⟩,⟨Z806,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u120 Z2906 120),Z806⟩,⟨(R (R Z992 u28 28) u148 148),(R u120 Z2056 120),(R (R Z3235 u64 64) u191 191),(R (R Z992 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1076,Z2188,Z3327⟩,⟨Z450,(R u121 Z1270 121),Z2463,Z4073⟩,⟨Z703,Z1528,(R u120 Z2692 120),Z703⟩,⟨Z878,Z1756,(R u121 Z2936 121),Z878⟩⟩,⟨⟨Z141,(R u7 Z1135 7),(R u44 Z2234 44),Z3500⟩,⟨Z480,Z1341,(R u121 Z2529 121),(R (R Z4156 u62 62) u126 126)⟩,⟨Z754,Z1559,(R u120 Z2780 120),Z754⟩,⟨Z905,Z1848,(R u60 (R u57 Z3002 57) 60),Z905⟩⟩,⟨⟨Z293,Z1184,(R u101 Z2316 101),Z3866⟩,⟨Z523,(R u92 Z1434 92),Z2594,Z523⟩,⟨Z794,Z1590,(R u120 Z2839 120),Z794⟩,⟨Z947,(R u101 Z1935 101),(R u57 Z3118 57),Z947⟩⟩,⟨⟨(R u71 Z364 71),(R u120 Z1223 120),Z2382,(R (R Z3997 u62 62) u126 126)⟩,⟨Z631,Z1495,(R u60 Z2655 60),Z631⟩,⟨(R u65 Z840 65),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u120 Z2910 120),(R u65 Z840 65)⟩,⟨(R u92 Z998 92),(R u121 Z2096 121),Z3258,(R u92 Z998 92)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1097 u150 150),(R Z2219 u108 108),Z3384⟩,⟨Z459,(R u121 Z1277 121),(R Z2483 u108 108),Z4107⟩,⟨(R u7 Z713 7),Z1534,(R u37 Z2714 37),(R u7 Z713 7)⟩,⟨Z883,(R Z1761 u97 97),(R u121 Z2940 121),Z883⟩⟩,⟨⟨Z179,(R u7 Z1148 7),(R u44 Z2238 44),Z3602⟩,⟨Z484,(R (R Z1365 u28 28) u155 155),(R (R Z2562 u58 58) u178 178),Z484⟩,⟨Z768,Z1564,(R u120 Z2792 120),Z768⟩,⟨Z909,(R Z1868 u108 108),(R u57 Z3012 57),Z909⟩⟩,⟨⟨(R u71 Z320 71),Z1196,Z2325,Z3951⟩,⟨Z538,(R (R u92 Z1445 92) u124 124),(R Z2619 u179 179),Z538⟩,⟨Z798,Z1595,(R Z2858 u103 103),Z798⟩,⟨Z958,(R u101 Z1939 101),(R u121 Z3144 121),Z958⟩⟩,⟨⟨(R u71 Z370 71),(R u120 Z1228 120),Z2411,Z4025⟩,⟨(R Z647 u69 69),Z1500,(R u60 Z2662 60),(R Z647 u69 69)⟩,⟨(R u65 Z856 65),Z1656,(R u57 Z2922 57),(R u65 Z856 65)⟩,⟨Z1028,(R u121 Z2109 121),Z3262,Z1028⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1121,(R u44 Z2224 44),Z3390⟩,⟨Z469,Z1288,(R Z2487 u108 108),Z4133⟩,⟨(R u71 Z733 71),Z1543,(R u101 Z2734 101),(R u71 Z733 71)⟩,⟨Z894,(R (R (R Z1787 u3 3) u33 33) u39 39),(R u121 Z2944 121),Z894⟩⟩,⟨⟨Z187,(R u71 Z1165 71),(R u60 (R u44 Z2243 44) 60),Z3665⟩,⟨Z496,(R u92 Z1421 92),Z2583,Z496⟩,⟨Z775,Z1571,Z2806,Z775⟩,⟨Z917,(R u101 Z1891 101),(R u121 Z3036 121),Z917⟩⟩,⟨⟨Z334,Z1210,Z2362,Z3964⟩,⟨Z546,Z1474,Z2643,Z546⟩,⟨Z802,Z1605,(R u120 Z2890 120),Z802⟩,⟨(R Z968 u67 67),Z2052,Z3225,(R Z968 u67 67)⟩⟩,⟨⟨(R u1 Z398 1),(R u57 Z1244 57),Z2418,Z4041⟩,⟨(R Z678 u142 142),Z1505,Z2676,(R Z678 u142 142)⟩,⟨Z866,Z1728,(R u57 Z2928 57),Z866⟩,⟨Z1054,(R Z2164 u108 108),Z3300,Z1054⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z1072 u69 69),(R Z2169 u108 108),Z3321⟩,⟨Z440,(R u57 Z1253 57),(R Z2434 u103 103),(R (R Z4063 u62 62) u126 126)⟩,⟨Z700,Z1517,(R u120 Z2685 120),Z700⟩,⟨Z875,Z1753,(R u121 Z2933 121),Z875⟩⟩,⟨⟨(R u65 Z70 65),Z1127,(R u60 (R u44 Z2231 44) 60),Z3430⟩,⟨Z477,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u121 Z2519 121),(R (R Z4145 u62 62) u126 126)⟩,⟨(R u71 Z746 71),Z1556,(R u101 Z2745 101),(R u71 Z746 71)⟩,⟨Z902,Z1818,Z2999,Z902⟩⟩,⟨⟨Z287,(R u71 Z1174 71),(R u101 Z2310 101),Z3824⟩,⟨(R Z519 u3 3),(R u92 Z1428 92),Z2591,(R Z519 u3 3)⟩,⟨Z787,Z1586,(R u120 Z2834 120),Z787⟩,⟨Z932,(R u101 Z1932 101),(R u121 Z3041 121),Z932⟩⟩,⟨⟨(R u7 Z342 7),Z1220,(R Z2376 u126 126),Z3987⟩,⟨(R Z594 u108 108),Z1489,(R u60 Z2649 60),(R Z594 u108 108)⟩,⟨(R u1 Z814 1),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u120 Z2907 120),(R u1 Z814 1)⟩,⟨(R (R Z994 u28 28) u148 148),(R u120 Z2057 120),(R (R Z3236 u64 64) u191 191),(R (R Z994 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1087,Z2214,Z3328⟩,⟨Z452,(R u121 Z1271 121),Z2464,(R (R Z4077 u62 62) u126 126)⟩,⟨Z704,Z1529,(R Z2697 u124 124),Z704⟩,⟨Z879,Z1757,(R u121 Z2937 121),Z879⟩⟩,⟨⟨Z161,(R u7 Z1137 7),(R u60 (R u44 Z2235 44) 60),Z3501⟩,⟨Z481,(R (R Z1362 u28 28) u155 155),(R u121 Z2532 121),(R (R Z4160 u62 62) u126 126)⟩,⟨Z758,Z1560,(R u120 Z2783 120),Z758⟩,⟨Z906,Z1857,(R u60 (R u57 Z3003 57) 60),Z906⟩⟩,⟨⟨(R Z295 u69 69),Z1187,(R u101 Z2317 101),Z3868⟩,⟨Z526,(R u92 Z1437 92),(R Z2615 u179 179),Z526⟩,⟨Z795,Z1591,(R u120 Z2841 120),Z795⟩,⟨Z950,(R u101 Z1936 101),(R u57 Z3123 57),Z950⟩⟩,⟨⟨(R u71 Z367 71),(R u120 Z1224 120),Z2388,Z4008⟩,⟨Z635,Z1496,(R u60 Z2656 60),Z635⟩,⟨(R u65 Z843 65),(R u92 Z1637 92),(R u120 Z2911 120),(R u65 Z843 65)⟩,⟨(R u92 Z1010 92),(R u121 Z2100 121),Z3259,(R u92 Z1010 92)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1103,(R Z2220 u108 108),Z3385⟩,⟨Z460,(R u121 Z1279 121),(R Z2484 u108 108),Z4109⟩,⟨(R u7 Z714 7),Z1537,(R u37 Z2716 37),(R u7 Z714 7)⟩,⟨Z884,(R Z1763 u97 97),(R u121 Z2941 121),Z884⟩⟩,⟨⟨Z181,(R u71 Z1158 71),(R u60 (R u44 Z2239 44) 60),Z3613⟩,⟨Z485,(R (R Z1366 u28 28) u155 155),(R (R Z2563 u58 58) u178 178),Z485⟩,⟨Z770,Z1565,(R u120 Z2795 120),Z770⟩,⟨Z910,(R Z1869 u108 108),(R u57 Z3013 57),Z910⟩⟩,⟨⟨(R u71 Z321 71),Z1199,Z2329,Z3952⟩,⟨(R Z540 u67 67),(R (R u92 Z1446 92) u124 124),Z2627,(R Z540 u67 67)⟩,⟨Z799,Z1597,(R u120 Z2886 120),Z799⟩,⟨Z961,Z1957,(R u121 Z3149 121),Z961⟩⟩,⟨⟨Z386,Z1235,Z2412,Z4026⟩,⟨(R Z651 u69 69),Z1501,Z2663,(R Z651 u69 69)⟩,⟨Z859,Z1712,(R u57 Z2923 57),Z859⟩,⟨(R Z1049 u5 5),Z2117,Z3263,(R Z1049 u5 5)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1123,(R u60 (R u44 Z2226 44) 60),Z3412⟩,⟨Z470,Z1305,Z2488,Z4135⟩,⟨(R u71 Z739 71),(R Z1550 u126 126),(R u101 Z2736 101),(R u71 Z739 71)⟩,⟨Z895,Z1799,(R u121 Z2945 121),Z895⟩⟩,⟨⟨(R Z188 u67 67),(R u71 Z1167 71),Z2276,Z3756⟩,⟨Z499,(R u92 Z1422 92),Z2586,Z499⟩,⟨Z777,Z1580,Z2824,Z777⟩,⟨Z919,(R u101 Z1892 101),(R u121 Z3037 121),Z919⟩⟩,⟨⟨(R u7 Z336 7),(R u120 Z1212 120),Z2366,Z3965⟩,⟨(R u44 Z553 44),Z1478,Z2644,(R u44 Z553 44)⟩,⟨Z803,Z1606,(R u120 Z2893 120),Z803⟩,⟨Z970,(R u120 Z2053 120),(R (R Z3232 u64 64) u191 191),Z970⟩⟩,⟨⟨(R u65 Z415 65),(R u57 Z1245 57),Z2420,Z4043⟩,⟨Z682,Z1506,Z2677,Z682⟩,⟨Z868,(R Z1734 u33 33),(R (R (R u57 Z2929 57) u58 58) u185 185),Z868⟩,⟨Z1058,(R Z2165 u108 108),(R u120 Z3310 120),Z1058⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
