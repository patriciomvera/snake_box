import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2478461 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 136353804124246) (lf 548883) (lf 548883)) (lf 16711688375) (lf 15504023779) (lf 3424599)) (node (lf 3288473609) (lf 46734412161093) (lf 132506789159081) (lf 14228185172)) (node (lf 14966579351) (lf 647239) (lf 2056419) (lf 123156577386536)) (node (lf 102816082665643) (lf 136903762026697) (lf 3211543) (lf 136352327729216))) (node (node (node (lf 9592613182895642705925) (lf 138553901154406) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 137451705688218) (lf 1612349146718330950) (lf 3506535)) (node (lf 14161240211) (lf 8412670172895966150788) (lf 59930162339885) (lf 94568200896536)) (node (lf 8265006124671490523280) (lf 123709085556937) (lf 16980599003) (lf 117659287601196)) (node (lf 130304007577741) (lf 1810525) (lf 3424553) (lf 16107044931))) (node (node (lf 40134926082057) (lf 69823216705591) (lf 66528037642343) (lf 3424633)) (node (lf 6715326495144419672198) (lf 128107132035271) (lf 139104127393965) (lf 138548666662936)) (node (lf 56628003282983) (lf 119311307530437) (lf 210015244632126) (lf 117659958689846)) (node (lf 16040452263) (lf 121510330736797) (lf 3522875) (lf 138551887888456))) (node (node (lf 647199) (lf 1581121) (lf 128108608659657) (lf 1277959)) (node (lf 837756402579759250) (lf 1925315) (lf 9372026984762365821102) (lf 15436316774)) (node (lf 26940786647049) (lf 122609976631495) (lf 3424517) (lf 126456320278586)) (node (lf 132503030849705) (lf 140202699579551) (lf 3424585) (lf 16912449615)))) (node (node (node (node (lf 1335429) (lf 126458870415456) (lf 1335429) (lf 1335429)) (lf 2040001) (lf 15504007331) (lf 3277151)) (node (lf 14026940557) (lf 55530236715013) (lf 1630363545496281130) (lf 15301640199)) (node (lf 53328528793625) (lf 1695943) (lf 1024121) (lf 136350717116456)) (node (lf 129205167022243) (lf 9150562459341049888920) (lf 3473689) (lf 13423370312))) (node (node (node (lf 1613957) (lf 139654083887216) (lf 1613957) (lf 1613957)) (lf 68723839311917) (lf 131407277777123) (lf 3260783)) (node (lf 1745049) (lf 98531217821735768159698950) (lf 139104127639781) (lf 10201096216)) (node (lf 11476983971) (lf 132506252353681) (lf 17114816699) (lf 131952938975276)) (node (lf 129754184654988) (lf 68725987057749) (lf 3309867) (lf 16912449603))) (node (node (lf 6198790635083801870468) (lf 106115691405487) (lf 66527500754985) (lf 3187075)) (node (lf 153933775577110) (lf 8560226109437932765320) (lf 69826572574827) (lf 12215091254)) (node (lf 88859811084653856798556166) (lf 121510599237829) (lf 140204511707358) (lf 131953610063926)) (node (lf 35737416622121) (lf 9298167940976811278492) (lf 3375425) (lf 14362001487))) (node (node (lf 1302673) (lf 1441187619047702576) (lf 132506789404841) (lf 11543085063)) (node (lf 14832345243) (lf 5436448837) (lf 13577312605488510992464) (lf 17046929534)) (node (lf 10920940888539839889416) (lf 999917878962077846) (lf 3383707) (lf 139650460008506)) (node (lf 8855301943827497287824) (lf 1843297) (lf 3162443) (lf 117661971955796)))) (node (node (node (node (lf 1335443) (lf 139653010145376) (lf 1335443) (lf 1335443)) (lf 16711688361) (lf 13134568226422339960868) (lf 3440993)) (node (lf 11879587985) (lf 117111747322053) (lf 15772442795) (lf 16107233392)) (node (lf 53330676293657) (lf 53331750395977) (lf 1024085) (lf 102266124582956)) (node (lf 33538393350181) (lf 14967087323) (lf 3244315) (lf 14362001475))) (node (node (lf 581639) (lf 69823350956091) (lf 1044962122311188646) (lf 3375473)) (node (lf 954848893111255172) (lf 8486466157489704943750) (lf 132507057823949) (lf 13892780056)) (node (lf 24741763391523) (lf 14430150867) (lf 139105000063196) (lf 102266795671606)) (node (lf 7449468967) (lf 139103053766869) (lf 3359031) (lf 13893173320))) (node (node (lf 42334217707533) (lf 105015911309471) (lf 66527500738601) (lf 3383707)) (node (lf 10805780631) (lf 745551) (lf 69826438324271) (lf 1597596)) (node (lf 127005875364007) (lf 990910679573217476) (lf 1148555359906676926) (lf 105565599039546)) (node (lf 35737416605713) (lf 69825498701911) (lf 3506497) (lf 15301640271))) (node (node (lf 1433735) (lf 12953575601) (lf 136905372803301) (lf 12483354682)) (node (lf 2080595991) (lf 14832771277) (lf 13577312604388730732592) (lf 105564391079976)) (node (lf 15637815465) (lf 136903762043093) (lf 3162383) (lf 12885549120)) (node (lf 170427993604118) (lf 1585320401457250336) (lf 3391821) (lf 131955623329876)))) (node (node (node (node (lf 1089541) (lf 138553766936676) (lf 1089541) (lf 1089541)) (lf 1414164371881812010) (lf 127558718603460) (lf 3539297)) (node (lf 1812127763) (lf 125908377182341) (lf 68727060930661) (lf 16912539772)) (node (lf 123705863938193) (lf 53331750363153) (lf 16712016089) (lf 109962706092076)) (node (lf 90673421238059478307651620) (lf 14967070931) (lf 3227943) (lf 15301640259))) (node (node (lf 1630343) (lf 69823350956079) (lf 62129454243941) (lf 3506545)) (node (lf 47830836387863) (lf 12101532526851584983048) (lf 132507057627309) (lf 125354526933016)) (node (lf 55528088969221) (lf 14430134419) (lf 16980476124) (lf 109963377180726)) (node (lf 11745452199) (lf 139103322218701) (lf 3506487) (lf 125357748158536))) (node (node (lf 95118293049477) (lf 140200551833775) (lf 62129453998121) (lf 3506559)) (node (lf 1270064574955216914) (lf 1679555) (lf 140203907735783) (lf 14228357204)) (node (lf 22542605918217) (lf 188022327394326) (lf 3227907) (lf 116560715481146)) (node (lf 62125695639569) (lf 140202833862875) (lf 3227975) (lf 16107044943))) (node (node (lf 927837191354318982) (lf 1630403) (lf 136904835899561) (lf 13422878792)) (node (lf 10671579287) (lf 15906611405) (lf 1085498367919587504) (lf 11274936360)) (node (lf 58827831877675) (lf 136903762043081) (lf 3293455) (lf 123158187999296)) (node (lf 1581239) (lf 1013431976714764448) (lf 3211601) (lf 123159664394326))))) (node (node (node (node (node (lf 548899) (lf 138552827412566) (lf 548899) (lf 548899)) (lf 16711606425) (lf 15772459235) (lf 3490135)) (node (lf 5435957257) (lf 55530505183301) (lf 8855486620552901755048) (lf 14362402902)) (node (lf 14966841503) (lf 778319) (lf 2056403) (lf 125355600674856)) (node (lf 102815948431523) (lf 136904298930377) (lf 3375385) (lf 138551351017536))) (node (node (node (lf 1122437) (lf 139653412798566) (lf 1122437) (lf 1122437)) (lf 137451504222362) (lf 1612349146718330918) (lf 3539303)) (node (lf 1286291) (lf 1630279) (lf 132507057873125) (lf 100065759117336)) (node (lf 1335331) (lf 132505178579145) (lf 16980598971) (lf 123156845821996)) (node (lf 96768634470540) (lf 53332555817045) (lf 3457321) (lf 16107724912))) (node (node (lf 79791760605864921497911300) (lf 69823216705583) (lf 62129454243913) (lf 3449251)) (node (lf 7895918115861830975622) (lf 128107668906183) (lf 8855504637150434525356) (lf 139648178307096)) (node (lf 56628540153895) (lf 14564368595) (lf 210015244501054) (lf 123157516910646)) (node (lf 16040583343) (lf 139103053717661) (lf 3195197) (lf 139651399532616))) (node (node (lf 647215) (lf 35738356260913) (lf 128108608659625) (lf 1278087)) (node (lf 981871590655615122) (lf 1925339) (lf 1974385) (lf 16107405424)) (node (lf 57727112224777) (lf 999917878962176198) (lf 3449251) (lf 131953878499386)) (node (lf 132503030833297) (lf 8265145767599913156766) (lf 3457353) (lf 16913129596)))) (node (node (node (node (lf 1597573) (lf 131956428636256) (lf 1597573) (lf 1597573)) (lf 1384601) (lf 15772442787) (lf 3318163)) (node (lf 10805715081) (lf 55531042086981) (lf 16040960235) (lf 15301927012)) (node (lf 53330676293663) (lf 1827023) (lf 991333) (lf 138549740404776)) (node (lf 1053937981860438178) (lf 9150593986187708924056) (lf 3490073) (lf 1597519))) (node (node (node (lf 73735) (lf 138555109113976) (lf 73735) (lf 73735)) (lf 1423205656064114732) (lf 131407277777095) (lf 3285391)) (node (lf 1286277) (lf 127008023060679) (lf 130307900350637) (lf 13087473688)) (node (lf 15235080355) (lf 8855446076609906966728) (lf 16846250171) (lf 136350985551916)) (node (lf 3288719399) (lf 123709890978005) (lf 3391789) (lf 16913031292))) (node (node (lf 7379454317793297612932) (lf 106115691405471) (lf 57731273269289) (lf 3219847)) (node (lf 153933305790472) (lf 8560262138234951729288) (lf 69826572574823) (lf 12483526714)) (node (lf 127004935774371) (lf 14832836821) (lf 140204511707326) (lf 136351656640566)) (node (lf 62126769446959) (lf 1826911) (lf 3408193) (lf 14362992726))) (node (node (lf 1433745) (lf 1441187619047702560) (lf 136904835915977) (lf 11543830572)) (node (lf 10805813389) (lf 6241787981) (lf 13577312605488510992432) (lf 94569274638376)) (node (lf 10920940892388331929608) (lf 999917328870719638) (lf 3178761) (lf 12885450816)) (node (lf 1499191) (lf 53332689952801) (lf 3195211) (lf 123159530176596)))) (node (node (node (node (lf 1597587) (lf 126459138850916) (lf 1597587) (lf 1597587)) (lf 16711491737) (lf 130307766132963) (lf 3473761)) (node (lf 14027071633) (lf 125907840344261) (lf 9224444023324234498218) (lf 16643981319)) (node (lf 53330676293649) (lf 62128917192781) (lf 827477) (lf 105564659515436)) (node (lf 33538393350157) (lf 14832853203) (lf 3277083) (lf 14362894422))) (node (node (lf 1122439) (lf 35738356211759) (lf 1071984270166769830) (lf 3441009)) (node (lf 1237015) (lf 1646665) (lf 132507057823917) (lf 116558433779736)) (node (lf 55528088969251) (lf 14698586323) (lf 16980590828) (lf 105565330604086)) (node (lf 11879702699) (lf 121510733455517) (lf 3408183) (lf 116561655005256))) (node (node (lf 42334217674757) (lf 140200551866551) (lf 57731139051561) (lf 3408255)) (node (lf 10805780617) (lf 876623) (lf 69826438291503) (lf 13423050824)) (node (lf 6715398561535624495238) (lf 1761367) (lf 3162371) (lf 13087752250)) (node (lf 62126769446957) (lf 69825498701855) (lf 3522881) (lf 15302516836))) (node (node (lf 1433759) (lf 565315) (lf 132506789388489) (lf 12885426183)) (node (lf 10805829787) (lf 15906513101) (lf 132507192107241) (lf 11274838056)) (node (lf 1400875) (lf 123709622509769) (lf 3211535) (lf 13893107776)) (node (lf 1396149973036613654) (lf 1585320401323032608) (lf 3440973) (lf 136353669906516)))) (node (node (node (node (lf 2483101701) (lf 139653278580836) (lf 2483101701) (lf 2483101701)) (lf 1414164371881811994) (lf 129757741859012) (lf 3391845)) (node (lf 1237139) (lf 7822338331541218279556) (lf 62129722662957) (lf 17046757502)) (node (lf 7084274890716363292816) (lf 62127843385361) (lf 16712007896) (lf 11543371820)) (node (lf 90673421238059478307602444) (lf 14967070875) (lf 3260711) (lf 15302418532))) (node (node (lf 22541666164741) (lf 69823350956063) (lf 66527500755045) (lf 3539313)) (node (lf 47832447000599) (lf 12101532530700077023240) (lf 139104127590605) (lf 126454038577176)) (node (lf 1368103) (lf 8043744303020015894674) (lf 2089087) (lf 12214460470)) (node (lf 12819226795) (lf 123709890863261) (lf 3522871) (lf 126457259802696))) (node (node (lf 112711552966797) (lf 140200551833759) (lf 66527500509225) (lf 3539327)) (node (lf 102815008792731) (lf 1794255) (lf 140203907735727) (lf 14362574934)) (node (lf 57727112241189) (lf 1540282755446259734) (lf 3252619) (lf 117660227125306)) (node (lf 62126769446929) (lf 140202833862871) (lf 3342663) (lf 16107823216))) (node (node (lf 1187857) (lf 1728707) (lf 128108474212521) (lf 1105999)) (node (lf 12819095707) (lf 14832738445) (lf 8892402629997261095088) (lf 13892911144)) (node (lf 58827831861283) (lf 136903762043033) (lf 3326223) (lf 125357211287616)) (node (lf 1499305) (lf 1013431976714698912) (lf 3375445) (lf 125358687682646))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 139652339056726) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1581225) (lf 15369789603) (lf 3539287)) (node (lf 5436219409) (lf 55531042054213) (lf 1925227) (lf 15033171975)) (node (lf 1318945) (lf 909391) (lf 1859795) (lf 126455112319016)) (node (lf 129204227498147) (lf 136903761928345) (lf 3408153) (lf 139650862661696))) (node (node (node (lf 13221568645) (lf 136355548954736) (lf 13221568645) (lf 13221568645)) (lf 35738222026797) (lf 1612345848116068390) (lf 3391851)) (node (lf 1745043) (lf 56630687899719) (lf 139104396091627) (lf 102264782405656)) (node (lf 2617548835) (lf 132506252353737) (lf 17114816747) (lf 125355869110316)) (node (lf 129754184655018) (lf 68725987057755) (lf 3506473) (lf 16643981379))) (node (node (lf 110511187435657) (lf 69823216705567) (lf 62129454243881) (lf 3473785)) (node (lf 1253401) (lf 8560262142083443769540) (lf 9298240007368015970476) (lf 11275567144)) (node (lf 56628540137507) (lf 14832804051) (lf 1720444884026638398) (lf 125356540198966)) (node (lf 1450033) (lf 139103053652125) (lf 3277117) (lf 14227767375))) (node (node (lf 9961593105864873607174) (lf 35738356260897) (lf 136905372803303) (lf 11274616839)) (node (lf 981886983952621714) (lf 1053962173398220994) (lf 62129856716849) (lf 16644276344)) (node (lf 10920688686960707141640) (lf 999917878962176150) (lf 3482023) (lf 136351925076026)) (node (lf 132503030800529) (lf 9371954918371161129118) (lf 3490121) (lf 17046683727)))) (node (node (node (node (lf 1204359) (lf 136354475212896) (lf 1204359) (lf 1204359)) (lf 2039977) (lf 8634112179769926238370) (lf 3375457)) (node (lf 11879456905) (lf 46734412128261) (lf 15906726059) (lf 15436144742)) (node (lf 35736342700049) (lf 1958095) (lf 991317) (lf 139649252048936)) (node (lf 1053944579064422562) (lf 6376104027) (lf 3522841) (lf 14227767363))) (node (node (node (lf 188423) (lf 139654620758136) (lf 188423) (lf 188423)) (lf 1564735) (lf 1071984270166999238) (lf 3309935)) (node (lf 1745053) (lf 7896134315035445444742) (lf 139104127639725) (lf 109961363914776)) (node (lf 15235113123) (lf 8265082710607389065360) (lf 16846119099) (lf 138550008840236)) (node (lf 7449485359) (lf 139103322218715) (lf 3178801) (lf 17047249022))) (node (node (lf 1155085) (lf 140200686117051) (lf 62129454227529) (lf 3416479)) (node (lf 1261025489527685128) (lf 8560262142083443769480) (lf 69826572574767) (lf 12886179904)) (node (lf 127005338443943) (lf 14564368581) (lf 140204511576254) (lf 138550679928886)) (node (lf 35737416605737) (lf 53332690034775) (lf 3440961) (lf 15033172047))) (node (node (lf 1695889) (lf 1441187619047604256) (lf 136904835915945) (lf 12214255623)) (node (lf 14832345229) (lf 5167947789) (lf 13577312605488510795824) (lf 100066832859176)) (node (lf 10920940892388331913224) (lf 123709622509781) (lf 3227913) (lf 13087801408)) (node (lf 170428463505446) (lf 1585320401457348688) (lf 3244363) (lf 125358553464916)))) (node (node (node (node (lf 1597603) (lf 131956697071716) (lf 1597603) (lf 1597603)) (lf 1116998272919339160) (lf 1062977070778040516) (lf 3490145)) (node (lf 14027202705) (lf 125908377215173) (lf 1941613) (lf 16644104312)) (node (lf 123705863954589) (lf 53331750395921) (lf 2039929) (lf 11543273516)) (node (lf 59927477755949) (lf 16846135515) (lf 3326235) (lf 15033172035))) (node (node (lf 1237127) (lf 35738356211743) (lf 1071983720075411622) (lf 3457393)) (node (lf 30238247673875) (lf 44535120437257) (lf 139104396091597) (lf 117657945423896)) (node (lf 24741763391493) (lf 14295916691) (lf 16980590812) (lf 12214362166)) (node (lf 12819243183) (lf 139103053766813) (lf 3424567) (lf 117661166649416))) (node (node (lf 1207006482650996740) (lf 140200551866543) (lf 66528037642313) (lf 3441023)) (node (lf 1269787) (lf 12175328519692063703106) (lf 110620845065368920025317422) (lf 1278031)) (node (lf 1384489) (lf 188022797295686) (lf 3187075) (lf 109963645616186)) (node (lf 35737416572945) (lf 105784551419033653416149022) (lf 3547567) (lf 15435874383))) (node (node (lf 1695903) (lf 581699) (lf 132506789388457) (lf 12886007872)) (node (lf 10805829783) (lf 14832738501) (lf 132507057856721) (lf 13087604776)) (node (lf 32438747504683) (lf 136904298930391) (lf 3244303) (lf 116561118134336)) (node (lf 12819292327) (lf 1013431976714764496) (lf 3457357) (lf 138552693194836)))) (node (node (node (node (lf 4630585349) (lf 131956831289446) (lf 4630585349) (lf 4630585349)) (lf 1414164371814563866) (lf 129757943210180) (lf 3359079)) (node (lf 1269907) (lf 8412634141899923931268) (lf 68727060930605) (lf 10470227992)) (node (lf 8265006124671624773784) (lf 62128917192721) (lf 17114833147) (lf 13892943916)) (node (lf 130304007577771) (lf 14698569883) (lf 3375401) (lf 15435874371))) (node (node (lf 22541666230281) (lf 34638576148527) (lf 57731273498697) (lf 3252619)) (node (lf 84023517546408279781031942) (lf 12101532530700077006856) (lf 139104127590573) (lf 131951596797976)) (node (lf 30239321546787) (lf 1744981) (lf 69826438225983) (lf 13893025846)) (node (lf 16040452267) (lf 139103322218653) (lf 3359035) (lf 131954818023496))) (node (node (lf 918828891648401540) (lf 7084410014100092207262) (lf 132506789404901) (lf 10200743943)) (node (lf 102814874558611) (lf 1925327) (lf 140203773485287) (lf 15033663584)) (node (lf 26940786663433) (lf 119311441748167) (lf 3293443) (lf 123157785346106)) (node (lf 91882494582086001678942224) (lf 140202699612375) (lf 3375433) (lf 16643981391))) (node (node (lf 1140957193) (lf 1859779) (lf 136905372803273) (lf 1695879)) (node (lf 14966579355) (lf 15906480269) (lf 1085498367650955440) (lf 116559507521576)) (node (lf 10994736874783114616866) (lf 123709622493385) (lf 3457297) (lf 126456722931776)) (node (lf 1499289) (lf 1013431976446263456) (lf 3391829) (lf 126458199326806))))) (node (node (node (node (node (lf 1106053) (lf 125359358771296) (lf 1106053) (lf 1106053)) (lf 1581209) (lf 15772475619) (lf 3211615)) (node (lf 82209907429036952849055752) (lf 46734143692805) (lf 7449960491) (lf 15033491552)) (node (lf 35736342749209) (lf 1712335) (lf 16779067602) (lf 131952670539816)) (node (lf 102816082649251) (lf 8265118743802991411352) (lf 3424537) (lf 13422362691))) (node (node (node (lf 13221601413) (lf 138554572243056) (lf 13221601413) (lf 13221601413)) (lf 68723839311931) (lf 13208364209916567142438) (lf 3211631)) (node (lf 1286297) (lf 98530627489893313900199942) (lf 132507057873069) (lf 105563317338136)) (node (lf 2886000675) (lf 132505178546321) (lf 17114816731) (lf 126455380754476)) (node (lf 129753983303820) (lf 53332555767885) (lf 3522857) (lf 16644595832))) (node (node (lf 110512261177481) (lf 69823216672815) (lf 66527500755017) (lf 3506553)) (node (lf 18143619768329) (lf 7969930299079227113608) (lf 1957999) (lf 11544002604)) (node (lf 56628540203047) (lf 14295916741) (lf 1720444884026638398) (lf 126456051843126)) (node (lf 35737416622125) (lf 8265136760400524181660) (lf 3350935) (lf 14228774996))) (node (node (lf 1187975) (lf 11806208975238779502624) (lf 132506789404873) (lf 11275395112)) (node (lf 10805813403) (lf 1679437) (lf 62129722499121) (lf 16912711804)) (node (lf 10920940892388331929636) (lf 972895731106496662) (lf 3547567) (lf 138550948364346)) (node (lf 7084346957107568115856) (lf 9371950412022486253726) (lf 3539273) (lf 17047347326)))) (node (node (node (node (lf 1335431) (lf 138553498501216) (lf 1335431) (lf 1335431)) (lf 2039961) (lf 59930162274341) (lf 3408225)) (node (lf 14026940553) (lf 97926090784102505085681668) (lf 16040943787) (lf 16107044871)) (node (lf 53328528744465) (lf 1712209) (lf 1024101) (lf 100067101294636)) (node (lf 1417261) (lf 6376087579) (lf 3195163) (lf 14228676692))) (node (node (node (lf 319495) (lf 139654889193596) (lf 319495) (lf 319495)) (lf 35738356244535) (lf 1071984270166999206) (lf 3342703)) (node (lf 1745029) (lf 8486430125394151096454) (lf 139104396091621) (lf 10201194520)) (node (lf 124256223805603) (lf 8855446076609906966672) (lf 2072701) (lf 139649520484396)) (node (lf 7449468971) (lf 123709890977949) (lf 3309873) (lf 13422420040))) (node (node (lf 24740152582149) (lf 105015911309487) (lf 62129454227497) (lf 3359103)) (node (lf 153933775577096) (lf 647245) (lf 69826438324327) (lf 1278019)) (node (lf 127005875298467) (lf 14832804037) (lf 140203706269886) (lf 139650191573046)) (node (lf 62125695672361) (lf 69825498701915) (lf 3473729) (lf 15034081376))) (node (node (lf 1302663) (lf 1441187618913386528) (lf 128108608430249) (lf 12214919222)) (node (lf 990879889489084556) (lf 100344827939109294114897932) (lf 13577312605488242360368) (lf 102265856147496)) (node (lf 11879653543) (lf 119311441764553) (lf 3178765) (lf 109964048269376)) (node (lf 170428463505430) (lf 1585320401457348640) (lf 3342667) (lf 126458065109076)))) (node (node (node (node (lf 873787397950718084) (lf 136354743648356) (lf 873787397950718084) (lf 873787397950718084)) (lf 1531963) (lf 129757943210210) (lf 3514795)) (node (lf 7674638256168252833928) (lf 125908377247941) (lf 62129722712165) (lf 16912449543)) (node (lf 123705863938201) (lf 62128917192777) (lf 25233924200) (lf 13087637548)) (node (lf 59926403915789) (lf 14832853147) (lf 3211559) (lf 15033983072))) (node (node (lf 1368199) (lf 69823350956087) (lf 1908841) (lf 3482023)) (node (lf 30238650343447) (lf 12101532530700077023300) (lf 139104396091565) (lf 123155503644696)) (node (lf 55528357437477) (lf 14698602707) (lf 139105000063196) (lf 13087719478)) (node (lf 16040468655) (lf 139103322218709) (lf 3473719) (lf 123158724870216))) (node (node (lf 95118293082253) (lf 140200551866527) (lf 66528037642281) (lf 3473791)) (node (lf 50029859659795) (lf 1695949) (lf 140203907735787) (lf 1695900)) (node (lf 26940786663461) (lf 188022797295638) (lf 3195139) (lf 13893058618)) (node (lf 62126769446953) (lf 123710025195735) (lf 3178821) (lf 15436734566))) (node (node (lf 1695919) (lf 1614019) (lf 136904835899593) (lf 1597575)) (node (lf 12819112095) (lf 15906480325) (lf 1085498367919587536) (lf 109962437656616)) (node (lf 32438613270563) (lf 123709622509721) (lf 3260687) (lf 117660629778496)) (node (lf 104465886920854) (lf 8302034753247350751392) (lf 3178833) (lf 139652204838996)))) (node (node (node (node (lf 4630814725) (lf 136354877866086) (lf 4630814725) (lf 4630814725)) (lf 137451705688234) (lf 1892455) (lf 3457383)) (node (lf 10403111059) (lf 8412670170696942895236) (lf 62129722466349) (lf 92369177608216)) (node (lf 8265006124671624741008) (lf 101553901283135817486237712) (lf 16980599019) (lf 116559775957036)) (node (lf 130303739125901) (lf 9224371956933029675162) (lf 3408169) (lf 15436636262))) (node (node (lf 40133852274697) (lf 34638576148511) (lf 57731273498665) (lf 3375481)) (node (lf 118209782210711) (lf 119310502125765) (lf 130307497500845) (lf 136349643374616)) (node (lf 30239724216359) (lf 186923151433796) (lf 210015244632158) (lf 116560447045686)) (node (lf 12819226791) (lf 139103053717709) (lf 3391803) (lf 136352864600136))) (node (node (lf 647185) (lf 9371810785588483047582) (lf 136904835916005) (lf 10201653272)) (node (lf 120409073885339) (lf 1794243) (lf 8855513644349823500462) (lf 15302099044)) (node (lf 57727649128487) (lf 122610110881991) (lf 3350935) (lf 125356808634426)) (node (lf 132503030849709) (lf 140202699612319) (lf 3408201) (lf 16644694136))) (node (node (lf 2214731785) (lf 1613893) (lf 136905372803241) (lf 14227767303)) (node (lf 12819095703) (lf 663631) (lf 1085497268139327664) (lf 117659019165736)) (node (lf 96218878664867) (lf 136904298930389) (lf 3490065) (lf 131954281152576)) (node (lf 2039991) (lf 1013430876934635680) (lf 3359063) (lf 131955757547606))))))
set_option maxRecDepth 524288 in
private def p2478461 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdc0a943e586160f9219dc27b06750a7613b829c853f09dc14f44e1861a1382206c27d08190f9e18583e687c70c2c1f142b184f20ac2156c27905590abe13c82ae809700cc0254945837a2512471c0e911c5233e18588ce90e700d4439465186160c1c328497386d61f2a4b8c3db07f125be155842c92db02ec1ab45778aee01924b5c5290aa1155e2ab80048ca30fdc3e74627850a0ae22e0c185034916f62ea85c083c719442de41df83c6077c03c45eb8306087a2c8c52b043d156606c80050ab2164216ac2d509aa17ac325862692d30e541c8854c906f1d5c41b4967896610724b2c0e30441258e200843492c313742a5495f827607b24aec2ab06d115de315857685e30bc419745e989b217a44a1495b872a0e5c11049558eba1da41e8875a92a325444aa42a184ee0a824acc46709b213f243ac65110e9255e18683090865255627e84ff05f2122c172495385ea0bc4162495184ee09e4162494f8cce116c33c425984b2096c03c494d861a0c1c27e494b880210b24a4c4730829251e2008942906f19c403c47538a521d4c41b4945891e062a1e6c3cd06a9154e3248553000915b631e856c9287136421646018812141a2b1c3ef0ac618024a0c37506c917be2f782d4927f24a449ec85304d524ee06688f104dd24e624a8536926f123c27d4935839a2132499c61107e524c6117892f84ce24b64298928925702dc05a8848925302ec0f745878c86161a2c6c0cf0acf159c2c645738ae60192493c51d106a24963fb8839815a1ba22b4c569017620e2491c5cd0b6a23aa2d1c46b0a3515962b285a2909b213428b492185e60bc429c491f8a26206a48ec84b02d9168632185a09167117420b48358a3a1eb43f388b30a26206c25d851f1069246e43f83f2911f08bc0a188eb111e05aa48cc16d04da212e42585a0857b0c5c08882bd04da245e42585e0922b0c5c1f945ed8bda0b52489c6c3014e1ba2488c11103ae01040b6890f819e168c31b8588906b14e441a86e8921b044406448f3813e23ca485c285067d242613f833e920f0e0c482c4770a35240e02080ce9203118c20b48ff852e106a47ec13502d923ee112826891f3016c0d4423d827e08f40f648f78a060a441b7835091eb06e4094818c91e703e4072458b8c2e162a420c5010806210429848f19096161a477c459062e0aea476c40105561184218412188d60482475c14303d923a6016802f03e1239e21f814302cd239622f842e82d3050c22581689117222c29982f5116517fe32885fe91c7027446fc39701c521c6438850d0db2142c36f88df0dc20a5436984470a2d21c628686d90a161b7c368866311c621c420d48e391be1b8428586df0a121b9c25786e30882145a46fc50b0dbe100446f851691c3100414a84610831237e28686d90a161b7c28486e7086e106420b8295095e1b4c22a86e291bb135c25284f691b70f5c19b836291b308dc13441e183c201e246bc403082917a6280854a864f0c9c03c45558aaa17a416a48d583b60c7427848d384420e6c2a848d1891613840e181bd043d222e29c8535094a12d444541218556228c2828430823b0474034812080ff020403f826c919f03f41cd83e4919b09040f748c1918201e406d8251044123060c088c091970a5420a48c985560daa463c6b3118b02b434e48c38bd60b52460c24f043d22fe1128766917b095412b8078917704ec09748b987b6153245bc1830445092e2918529105d0926124824a91630f442a140f78442088c07b88b0916b11f428d432186420ffa459c51f11171484172461d91161872458c1bb00f122be2008414915b12f420b48ab88021062454c4af082d229e17b82f50a61229628e853091470aac1b3484d909a09ba125c24b00f1186e326861a914312dc29945638ac618422c7c64b0b1d16ae32685aa913f12f4299478f8f1e005a44ec6810f8e01e244dc7530ce2005a2cdc62b0b35226622f851a90af08bc42b4897897614e417a8414912b21e4306484390b61ecc28987b90f121ec428887c1112a14cc29a84a910852256280851f0a420b94449c4bb1123106c17a8538911f21442ce488d81fa038a445c6510c6116c62d886510b05222603282d50ae6192c2f548878a0a0d0420c488588e2146a441c3c30a69220628e853290ff174430ac6170c2921f6198836690f713ac29f886f90f218c2435c64f0a8121861e8886a8c9f218432745d38ba621bc2a145bb8ace16ea43cc6510c9d21de29185068c83190c32048758c3a108a439c0f9013e0302438c405014a02bc00b486f8ace196a436c3c30a6d21ae11b80bb0a8607bc434c6550b6b190c2da48678caa190c30048658666141a431c11104d9218632885c890bf0cc41b145db80ca010c2b886490ad515ee2ed855f80ca157c2bd485d8966105a42dc0ad0da52166328861c90af07340a1826710ab07b4429c5c910a319442d8484f84d62136320884b8c861732424c00500ca155c32585728ab700142acc55b0ab1211e19b836a908b159c2e94843906a1b4a2fec64d0bf921061d683b905c920fe034806b04b920f600282d50ab218f42f6483b895e14ca194c32903ca13f241cc5b103dd16b603281dd0ae219242d648378a4a149c17241158232045403c42e185c2005a41ac3b5078a0b92419c29506a120c63b2872b104a089411781d304d1) (ReplayFast.packedGroup 6 0x23a405a80b70d9e156202ec78b01aa0b5c036807505b6017407780a301c9035616380d50e221d6435280f1046e21ae41a853481e3073429a85390a3a147c2908927130a12d425d82f305fa1d8c3af80ef026e028c07280fd07f61d74088891104da1d542e4837910f225542a140d581aa1a84354865d045e23ec2e4887903c6214411285350a72249c24a886b119a23cc04c80f1026a156206ac0d5058d263e088890281ab08bc29a85390a02147c290892701aa21442da85c90caa23ec2a183cb0bea12d417983fb131d17d600980150be90356117892911d6233447481ed016a02dc09d813f01aa1c8439383750e4604444c98379131e19ac38c499388ca12d42188013002a09e2335c5cd0b0e240a06ac8fb0b92173c0f188790a8203542a142c793260b1c01a80390cd619c40e68225045e09a42e4885112521a0c1b385030a69264e35086a5039a089411782690b92214447586bb0a72226424a86b9026e23ca303c42d0be714141b140d5860a0734112886b043203541c7817901de036402685930b1e17cc2bb860709aa00f40868087063a0f524c8c459092a13c24c7c8fb0e461ca408881d704d923ce0e6822510d609a406a85cb01de16ac026819a90d707341128269043616fc2e5432190a223aa163c1eb0a6a14e428085030a3a147c29089270a3608dc163886b0eaa0104190875b017624a42dc858b01950c864c789910202028c06042c7920a11f423584c305ee0bcc19082fd01de028c47980e5119e0d9403482af00920b1a435c23703d621ac42885b50b9219542a183cb07f226444c983d10e4623ee0e688fa93271c843fc81cd10c5264629c836506c621cc15480ef0e2e226417e84c290d708dc49488eb119a07b4059813b131e1c8415687fd039a089421a8269098e21aa4c7c53906ce0d9415487171132130c17982fd07fe233c077478b83d61e2a4c6c5350a72147c29084c112ed1b4612086d11199262e29a85390a3e14842608989802a004c32149878a6a14e428f85210982261600a80131135260e00a80130c3d260628d897d104211ac3e0497d8a6a14e4281851f0a42249c26088cd002a004c059862904f20d9a461c04111dd197e00a865e8f171b1436386c90f161a744be88c292f304fc4bc479387121efc1c5804107f611643c9816d0b4e196a4bfc2090ea125f63728737839a1e3c39b838306f21b2c36e86db022224c239bc1cd0f1e1b2c11782690b92214449486db06ea1b7408887368ab3086410d854302ee0e3c2ac478b8f16230a4bbc015002618f23cfc9770f3d25ee01e803b10a21b424bcc13d125525de482820912eb144c3bd4933892a14e2461c7ab0dc91eb606585b111991eae10486cc8f4f16e42f883588f47161c499479f84121dba13ac3010af609d23c5c6c90f1e1e2a3cdc46b0dc11e5e0e984f08f270f2c1ed854310591e3e36382250d951e2e3c586c70d961b9436281cd045e09a42e4885111d6168c370478b8d8e1b2c372869d0d8a1b4c0e68225045e010413485c90b9a21442d088eb0dc21c5c371845902da04dc36f878988be10043c3c419082e0bdc14d47378e6e08bc3888755039a0104137876d91e2033a39bc26b0b92173442885870192033c01d8041007a1e1c3d786d18da224ac09e81ec8e2f119428d46f5826e05b2368c13f03d91aae26e842c8d371be437988488d0f060c2c880148d0314b41cf467d8806141a33dc2530cef14a410f4663872e14b4111465f802618aa326c0130c69005e34880168c971a1c32546498d321922321c65f0c8518f634a863c8c6f19bc31b46358cea18d2315c6810f1d18a6341862a8c4b1a34314461f8cc6189230bc68b0c3d182e34d86168c07199c30545f58cd6180a2e3c6790be90b9633e82e4856319ec2e34279807209e2157c30905610ab618482ac85530c241574275860209d2153c301054d09d613a82a8854f09d415342e58cee0b9200ac01505c9002e00582e48027004c17240178f46005a325c797002d19263d580168c871aac00b463d8f4e005a31bc737002d18d63b680168c571e4c00b46298f3e005a312c6d1002d187e3cd80168c2f1eb400b460b8dea005a301c717002d17d63c480168b8f1e2c00b42df85be005a13cc279002d09ee13d801685b30b6400b427784ee005a13ec27d002d16562e3859480cb182c03240058c1600122f9c62b0c51166631e85988bb318f42ec45d58c96230a2abc64b0aad170e32585c28ac319242b045a78baa169a010c6430041178632185e08913193424445758c9a15d22dfc64d0b7d15c630b85708be3185c30145e58c2e17922bcc6370af1021e31b80868bc718dc31a457f8c6e187a2bec6370bc51226312848885df17cc17745798bea0bba2bac5f105dd021e2be80868ae315fc04340658af201922b0c57100c915762ba80648043158401040058aba00124a8c94d12a1244622c8910925700b449542d5860a0b52445c2771115234618688d091a714b44694857844a215a2edc02b0bb5210613e884082430de40904149805e052218fc2ff063d135618284d487ab0c0c1ea428f84e60a3a021c02b00850aa601882a8854f00c415340bd805a02f2178c30705e125ae129896a853709dc14d404980660122196c30706590cbe183832e86570c1c19540c3806a030a060c0350181137e18684de82a7)) (q (ReplayFast.packedGroup 6 0x23b421681c109c2122c20b479f90ce0d523cdc3a3074e17ba3c9c495098e13aa3c5c2310c9f09a4327805c8eef07fc351473786320c44028464d8a261ae20cbc4010afa178c27884ef092a131c20a842d04fe0a8c15b405d89961502010c05d0042065c41545a98bc218ca1f5c14308490bbe1bc8904832f08243c1402180ba00844bf876482fb002c4c2410988d610ba010c1090fe60084120886a8043065c010882502c71f7c29c84a5096a04c42908534826b12dc29c40218fe61afc043872b039e008440687df0a6a14e428f8521026212ec179881707f60ffc09b83cb0f26150c1b98655100216d44944131801625da043c7df010d00860988933004104c63ef872b010f03544c6405380ca15dc2d4859302fa036410e4051879e0f4c444404f807a043c06740218eda1f7434987a50262214443c81ed0a86150409e83cf0992233405a804f0da204d4010404f839e00f4087831d019e16240438051009e20f2010c8cd016e1b442af803b0bde0c4c1d38053051a008417741318c62160c0e7876d0fba1e9439b81350262193408786d1125616d43d6865502c6150c1f584f08e6f16743b68513102e1cdc32d85bb125223ac0f68801103e04ec47687bf0ed7010422c816c8e6f18c42ce85830fba1e942a1854107a2131c2658801103e100439b816702da13c409e803b07d6193239bc43708b210b415587be8ce7144c40b464d819e032401e892a8213017408487368c0f1c7439484b50beb002c2fa45e78026185a084c1090482065e493853482130824326877510d604243bc8775032e1dfc29c84af12e9065e38981cf032e24a43bb85e706ea11641ff83f912660c3c1e584f110de150a0cbc713039e16dc2da85e30caa150c1e583f907f60e0c187876f132214e2084c77510d61c4c0848773032e1dfc30388eb03da1df409d85390a6a129425a85010a42002c4c946078b7216d42c586550a860f4448185e78eee1dd43cf83790edd065e33981cf0eda065a084c7730a7214d428f8521124e04243bf84b5093f0054009800b0c69065e24f892911d623340f687770efa02cc09d81210ede010422c83170f16179c2b285e3010e05b40cb84f08bcf1624481449f8b7216d42c586551206150c2a0876f07960f4426384cb0eee1df41bc82ab08d6181a084c76d039e1dc43b586730212043c2af849f125223ac46681ed0da21ddc13a877d0166031c09d813502421dbc22c88ef02da169c2f3449f839e1dc43b585b70b6a178c32a85430a820f3c1e883eb098e132c26487770efa17bc24f84f1086e1164227876f0ef60aac4a5464d841214d42908539098212b43b980d5002a19323c5c041119a02dc13a80cf07aa23ba3b6c13f099a07b443485408e6f08243534651921a25ec067405d80ba07ac130821481cb02ac051863c80bb01743b380e50e5a1b0411788fb0b92214449488030b9a161c328837906ea1f044c7880e8ca308bc47d85c910a223ac41087f5113218b6289881881cb0394373428788d6057e1bc851a81cb02ac3fa822f0d821f843d4869701ca0a1c49488eb100620841bc83750f82203c020811102be20bc31682bd104e119405189030c921624204857d10ba250c40c82a308a60ae20d0c05700b60cb427e81a109ed0af602081d708b20af2316c27f050a206422f88aa82bf0444020822f02be18263b6826c850f1b042dc858b050e203c1ba838310061f0405d84878082032a1c6c5010a9106be2a0821d035e121c032862d09a90a1e2dc858b0d82044414380bb12190a1e2c5880306f20e32072c18f045e1b043f187e10f521a5c072892911d6200c4c088210082146c44c8465086e2064413828503ae0af440783f907960a1c1ed882e850f08bc4758929119a07b409f82870ba609b2072c22f0d8216e4428858b0be21724072882f0a36182440783f907960f6c4b688028c13044413681d7104e11f41c6c9030f8103962da8655045e03942a1880f07960fe2143c041016e08bc1c6415f808208bc0f6813f119a02dc475892903aa057c3688275050d0f562be858881cb16d432a822f0a86150442885c90b72162c2d985bf0d821f8434b811107a60f3c13681d5039201942bb85a90b260f5410e848702fa048c051864880bb017407285dd8eae03544c340e581ca1ac406a898a8ab3028c31544f5816623321eac0d9016a0322143c0cf050e16242be82b8871b0434368857704ea0a1c30482b90bba177c43c85fd0a860cfc1c683d481e30c4c44440e58a6a14e428085030a3a147c2908927092a130425b84bd09ea035407880e489eb08bc185830706121f6c1fd81d70f9e044413685c910a2233449480b312e503c61178013002a005c30b81d7089e03c413c88cd125223ac0f680b30c52189409d837506d610d41f2807309c10396117851b086e039418583090ca21f6c1b1811103ae1f2c163c92d04d903961178013002a005c0eb80e501e316dc42885b50bc6172432a84f104da150c187811107960fec32540e5925225f2002c0050b5205f206ac5350a72147c29084c10015017602e80ab0d96017400c869d0d8e1cdc06a89270a6208bc47d85c910a223ac49485cf0bc6073428d80e50f3608bc47d85cd0b0e1b7408889030da5039621b849507fe0fe418784f509e220a41ed87fe81ab08bc47d85c910f2078c428878f119a) (ReplayFast.packedGroup 6 0xcc41a845c38ae6170c1154985880e141a078c31d01e125fe23e815e92ab214c0f9487f90fe09b2486c3cb0a91226e24d84ea8ecb0e042d145dd8bba1c423afc4210eab18842f883548ea3147c29946a5839a283a338c1d7046e248c46c43438686180644d86ca868728ac1a18a2c86af285c2754343868628cc37783570ec628a43ac85130ebe117c23b87610eaa287c3ae820f04121a9451287508b13214442c89c086af0d0c2388a3086870d0c3528357041e1d921abc50d01521d621a1ca2b145a0d0c3b18357041218043a8453d8222075c020831708b2033c2c485870bc6173430884ef04da14f41f8460194661bbc0eb851b140a0dc41bc875d0eb21d540888513062e289422c89030ebe1d840cb858886af26143ad8a330dde02ec300851d0a360d5c2dc858b019601043aa838312190d5e28d875b017628cc377867103de07c4116813b028615343b083cb081210c41ab82ad0c0a0e0c2b3890d8eba24344bf46018eb602ec3b486010b7207bc11b897e8c031d6c05d8a330dde162c2f880cb12aa01043aa834d8706146a1a1c51b069a1d9c3ab83430eb2144c20a875e8687146c1a6876714661bbc1b8834306fe0d2c1c0875b0eaa010451986ef03fe082405687310ea214e44bb80bb096a18021a6c5110a1e1d643af834d080a1062519c20d14571d942868a2a94631d7c2898a2a945f14742834a2d8ece1444515c759145302b4365488b90f222c220ac4af0a66222c2808414944f23ac429826c944b11140eb8111122218ec11684c709961da441a854a944717341334a1f8eae287c290851f123a05f4510c3b90a71287e29a8533075a247250ec3b70a69286e2be861292db075c3b5491d8eae12a425d817c8f4f0a943d34753909605aa300c757019a160c42881ef03e208dc0a187690ec21d4c300426f923a09ba4aac75b12aa25b250cc4751151285e2f185ce90bf0dc442f41e581ba17ac32440dd81ba08820f0c1e503c115ee28d846508fa0aa20a0c423084205042bd82a68383070426f4a1581ea0302509c14311d6109c2bf85b6853b0d44014829c942306240974a0f826e239c190859c941b16e42f883568c47109431185bb11d5282e29f886f09d127060a18423098e27040f64a098b0e18424c8c5ff10f20d544c8853e940f10c421681c102a528161ba851a9407101442e43ff864a0e0c1ff497186ea25c23d3c7a703e127ce37080ab13e5280636480ab0c6d16a617f83010f5a16a415d49ff848227f645889fb90d224a24fcc24113ef23ac434805c93eb028c30549f38dc2028c31249f1880221724f7c2a3057515660558558847f02dc11f49ed89ae14942a446618cc21b3c44449eb839a27a6088826e93cf13442a049e583aa043413749e38dba028c055864a93c30bfc18183ec93bf100423084168d131f443cc8689111127764ca8521097626a24edc3370a0d23b612081ed125204ec476880291fb00ec47e49d981b2086a4bcc1ed12f207ba4ebc10d0ab904e601d813902d9248605586488043008449089d58a1a1fd2092c16d024a05aa11fc23f03dd274e3f180150016004c32449218042248429c85350a3e148432f84bb13a3142c3f649cf898e25ba4e6c5210cbd272e088826a8cbf1f1c32f49898a42147c358800b1311179e4e485e6938f12dc26089c6939312bc25d89c78fb600540058013002d179e40a87d3096a005400585e68b1f12dc2c749c58e5212bc39249c38dc612bc36f49c1845a152a44dc0a30156226a4dfc03d021a033a4c4c6b10a3e14844c449bd91f200524ddc0a30156190a4dcc23111f526de1d183ee936b00b401580cc9243143401047ad85fe0c1427742eb85d60ba419f458f897a20522c0c27b04fa141a2b8c2ff06060fc205ec099017a16042c780d887f723ac0d743e788c21eb20ecc4bd0a6d043e08781d885fb0c14181853e83b300f40ec831d0ae109161e982448487090c26685408043008437786fd0e161c240ff89b510d61bb434f853b05fa14e429a851f0a4226a425a84c10e0e1bac112859a85fb044438086c50a7214d428f85211352248417e83ff07f603bc1ba80fd07cd26a637d89a8936b082437849b3898e10ba4d8c8cd135f16c448649ad8156180a2cdc22f04d6172442881e310f223340f68219043625cc2a18541016a02dc0d88127071e03640a4859b0b2526ae28987029353002c00a80130c0525ce118805c804300844b989a78e9a26960ff882a8cd70444335826a933b07fc3a648e983ae0444474826e92e725cc4ce49a3899614fa4d0c3f109ca15124cfc0b30191125e264849709d50916122854292930a4c4a4499d8fe614d428f87df0a4204c429c84bb0ce5266e1498461082921ee22284cb10f52666039806903d1265e43784ea932b147c254853692e700844b9899383fe1cfa32fc00b0cbd127e3b9849e9307002c4c140bf817e0d9a4c8c2a3098e10b24c6c5c910f215124c5c239047615724c3c5fd121525ce0108972930b07fc398497383fe25ca4c0c231116125f628986de92f7122c26f497782221b724b9c5390a6a147c2908933097622aa499c73d002a002c00986369223075c08888e904d923ce2fe833e8c770c5c277863b0ace240a05fc0bf07ca0d8a477c40108be105a474c5cd0b0e263a455c5130e8920f62168431038213823d6c2ab0802))) (q (q (ReplayFast.packedGroup 6 0xb6c16e8ad30fa6179c2598aaf08e21c74100873d00da21543f3406d80ee01b4183830b061a153c27e827103cd2156238894b0fae050c56c81cd045208dc42a88d8840311c40aa807700da08040f3894c95a72adc3ed8ad715a607fc23287d70e3a2b540e68ad984121dca56ac73d0e3a0c2c18682090ee6283c116823715a92b4e0aa807700da2b4a4abc30900ee0c3421689570812054a56bc7db05b6271428784a6956f2adc37d4acf8fbe0b6c16e85090a16179c3f1494b86120c344a54ab7959e1f8c1068ab695ab153c3f34acf85b60b7456785e695a7253410481e6959f142c10687de956f14243ef4a6d814e1ac247fc3c5076a0052435c3bd0a69219e1c1837505591c0e28787ec8d0f219c13644e18a1e1c0a097c05b0a1e015e02d80ad10d6060c02b812f14d906de0db84e080b702b4435818300ae04bc0d38ad10c5a1fd202bc86b00b6015c34348c18a46220a097c12f034d097e25f88fe84931c040eb880a825f12ac56740578306003c435805b00ae005412488bd08162adc29580fb118204bc12f4ad1898212b400a435b8e021bdc37f86ed0e0a1a7c1e882a501760d6a567c4bf00292b0e38086f70dfe2b0c3824acd959a2b3c409844510292b3e21f844f10392b36381870708721c12565cacb089e11643dc4acb902a114c3de4ac986f60e141564ac78a3a2b1629982f90a692b0e3838a990e192b0612081ec957f001c00785c6957b0ec41df8932916f12f4290853690d7037c29688b68cef148c4ca8537097624ca126c24d0ced025e1de886a809713f417984f88047025c011804a8313062455b4abb896a24ca077c0df01dd016602c81a8956f14ac1114ab58a5a037c1104591891a16424c8c53314a60ed425289328753129429942c3846e08c439885230e9a14ec161850f15650b0e55b83d1022208dc11887310a461d34295852d126614ec28082750e920b0c1f7860d10f2268c55a846113210b0e1d482c2956f08dc11887310a461d3429d8ab715761d1417785090e952aee11b82310e62148c53d4ab98106033a55bc805046e1d0255ac823046e1d1a559c81b046e1d122e9c5d313952ac645a87f0955f12c425189d2944716845114aa7845a08bc2a685290685188e0a1843f0c451bd622986f4947703342d881f29467146c23e847108ca0aa440c820f03fe290428987f4936704ec4d944a78972129c4e9468181be1a02508c40b14211cde01b8039086518ee22c863a85eb0c0c39b429f85ea0a7a4e4c305147503c617f80f0827b00bc09e4051860601422a9c2730aa5271e0048a328cc31b54330499b82aa008234dc6650d35022e23e808a8af700e42bd45c189561702459c40111652526200899a84eb12c44a44031806209d2303c9c50c0d156605685589377029c4dd49c5895a271a3abc4a91391163e2c789c48d57101c35545f58e3a17d20bec75702f904c63ef8130837714ac0dd4a2b807228aa157c039055d0aa601c82a88c3b1f9c0058aa6884f187421343d587aa0332556c4ad0a652aae47880c89553050c3d34aa78fce0054009860a954b17341364aa3895a14e21f2c10307320f92550c5230442237c29b43ed87420fb246bc47b11ad277629c89dd0a692a7e2548532953b1004216883d091623ba156c03905592a6e1e285389533110c265875e952f10240a5842e952b0c6408983f295270f441aa432d89f213f41798093065929e636f80ab14f12a4628e854d151f15240e184df091614ca546c35f0a912a2e05280af0c852a2605686de950f143c36f48498a261dd2061c0ad0dc5027e04f80c289a708e42698540865f0bcc197449989322122542c0ab0d992a0e056861e9503144c4034a7f928a154253ec74514f7143c3a64a798c2e028c36f4a778a46088253ac3a10a6929ce287881494e31dd40e9871e94df143c536c5110fd929ae1a880a504ed29a605186cc94cf136c2a54a658a1e1ae2531c5110d812986288878294bf0c34185854894bb1dd452dc0ad0d990b0e39f80f9815a1b22061c0f901850a8621782c30869009601282a093071b5c4c1475f854a0f443af429d86620db41db829c94b31f7c25484bb0261295e3ef84b5094a04c20ddc5230a5a274a097c1bb037e04ba4edc52713b5211e16f862904f200d44234a5585ca004c00a827b04f218a41ed836b06c60ddc06045538aa6175c14749f188ba27c2529c3c5096a14da193c95911120c9a4a3c45d128d222626c85490206152a424c439132d032e0658604827f133c444413d827e04f44244101820203023d3c0bb0f4d29462328a48949f0f6c1b183690a060ce406080ff0a9929061988a3092a3050c520805c81170e0c19282c5059a0094024808b011a0ffc1fe839112a129362dd89289497044445880cd0ace196a524c4d90bd2250c2198409037e054a523c14303e129162a1889507dd290e19883711461290643481f28197159c065499780ba132c4cb4a3f90f2017251ec38111691e8e3d180ce94771334264888890cf23c4066446d88da10ca1adc54310ce0d6a1a6c47d069928e61148268946f053c0fb42f5853612ec17a8a358a6e140420b4a33880a106420b84bb053528c61b383630202026c0604a2d89ca1502515c2af06f20aa22b7c4a911dd01562b0856f00a928a618b83f0944b09b450b84ec943f08e40e5826c9383) (ReplayFast.packedGroup 6 0x2cac20082a3083209fc014833f053e17ec1f385ff15261ad259fcaff167b143435f4b3b8982127a59cc4bb0a6d2cde2918534965f15045978542966b00ec06749918a4626420a0c98d088a0502599c535158a2cca454c523115103be1da80ee9667256c1e34b3185160cfa189c3a706260fca4d0c26d01f60f4c4d04b2f87a62722596ca530a6a14cc1da84a515a92bce1e284c10a6d133e428887903da1504267814893ef27dc2a04af1879e2bc2454c53511522b145794a6d880629b2454c3a9101521c6372884f909e21c2234c46911512a663a387490e822a6439c4797889a126c18b879691531004454410b87a6042a4fbc26d07e606b40324113822609b404283f2914712f429c8aad0a3e227a317c3050606151226ac23713ed0c56516834281c7087c071822285ab22843a440f181e2135416a862f062a157a27ac4f506c907be0f788a293732c844dc87668e231cb4113871095ff02a457f4b2b88be10042b7883c8f3f11ac0848431098e0a8c3cf854481f727242a040e381f6038a0a0c4cb03ae0f441e9826d0616172418b831d10b205024c6c1d7099626341364aff841e2bfa516cac110d2150a4c8c535158a14cc1da88e5894a197a04cc8cd158202cc09d836906ca0aa428288e4800b0264002495d902a228439245af855a00220eec9910a6901960428065145a16bc0ee41d18226074413648cf90a225740f7c0b303dd0f964ae88a3119e0f92041c08307e52bbe2008aef07cd297e1d88a5e90ff075c43f8a289653202c593c47108292c962308b23880222b24afc95f085d002622f80089643073451c4b1f8a6a2b1429983b5094a26a2004c401140e00243c44731846e08c439846458ce61fca2efc5df057115f62be864496372c6c289850b0fe52c7628687ea9637205c28687ec963303a41114b178a6a14cc2c88aac962b0b6c14d44938806124a589c7fd0ffe2c460eb878a961f0e7419d4b0d87a21ff21f2c3e504412c2e57c87f295ff2bfc5744b0990b21092583c0770db126de1e789b6960b12dc0d44b0393020a9432c85f115252c06285881295ff029c28686d889a7150426984cf00a12bf605386dc95f7029c36c4af98a2220aa57bc50d0dc92bd645084b70a3e148429c83c505312bce1da8298959f12945674af18a8609941f7404580660112577c4af08e6105a4eac50913a92bb60038628931715744c581c904d92bae39089810e21042e08583ee95d3029c3724ae7815a1fca54ec45f15392b9605280af0b012b8e014841895ab0b6c00a8ad495c31494293801492c314944b04adf8a4e0f742a84add8a52037256dc54906be10b256cc52707ba152256bcaad0dc92b5603a86428c2f0b6c03a80150c2d1f4e16d87d290ab1b1442a86ea95a71c8c256829889ef14742a5409589ee025427c4045808a01e2568c3e30aa12b3e1da861c802714d456285330dd2004c39745f386e611bc15585f308612ade260818a955f0ed41e28932955b0ed41e2813094db12a420d41a3843a05cc0d14a5f877e0a6252ac527149b0a5c20c4a1786da0a5c4e04a0d866e0e7a325c2db00ea0054314429980ea0b6c00a864a852f0a6414b89bd85ca01d400a827692af01d400a82db0c49213626c846709ed115e0eb84571099253601a803906cd252e154836291ff249c44148bd8fd60ef436c48bb8a6a12b41da865e90ab0ed425689a8908314742a44833917605aa3f3c5e909b207d421947df8a3a220a080c10106c50dbe198836e80db01b447f412f80da04ba02bc06d00ad1f5e0368ad080b701b402d47d380da2952193c06d064d1056036841483c301b40f047cf80da26f206ac06d01a90056036801484b301b412c47cb80da22f20efc06d03bd1f1e036884081ef01b407b407980da01e208ac06d0229004e1da84ad0c39002e036895b0026002c17285808f630cdc52c477380520d421b7c36f10651cf628f852102611a0619b86808df7147c55646d788e228121abc4c706ad1ac6415880f06ea200a2edc58f0e5a12cc41343c18a4614da1d9c37912b90dee3fa86e707820ecc4e9407787860ec41df898280db01b403b87de86732934302430d87a22832185c7d304d901b6106806c80ef01dc36b4307803a176a16ec01b0bb501b603686fa85b702ac4c142d783ae09a2036c2db05ba0b5c4c1806d0fbe01de056850d0f8d01d6051898280db0b6c16e82d7130607fc18387cf00ea1f2c03682090ee6075c39e8077046e29b4184c92d10c501d603682090ee60c2c186807506f20dec3d886b1122208b42a787e7046e253203ac30906160d8c0ff820f00e90c1e184830b03fe083c18387cb06ea01d41b14307841e1ac410481ff00ee1cf43b98155060e0e0c28c87b112ae2aa43eb430780da08dc0eb830706160ff408282c682a704a40a94075861201d418583388fa7285c277407780ee1f9a036c7d300da083c358433986d20ce406047db90aa218a036c7d300da1f6c183830d09ee11fc232847d0df61f5c3d8894b0f962aa44a6c1ff0e79252e3e98519018a0c2403a830b06c60da419c81ff0181222e152862280ef01dc03a830b061a153c52f852904b9215644585c88fc708dc2e947d38fbe14243f1850d0f8e01b416d82dd05ae14e41e189828e3b17cc21a4271828607ca036c06d159d08061b480b303e501b655b81550fb6)) (q (ReplayFast.packedGroup 6 0x148428f83c5135100be0ed831d123609b200ec111003a00ac0ff866c803b00bc1a18111010209b452283d3079e0c0c042860d0c32183c42888790ace17f42a080cf067e06b400e82730aba15b40ff80430b5a1b4418a813d8a42147c3038064808709cc00e81d713920a040214085841a04441f9802f068602041368a4507a60c0c0ff8085027a1bb42d681ad035615044348ac0827b0444040826d148a0f441e983cf06060f2c0e485770b2604f428085030a42147c3038065136202cc05a80d9034a05ec0b941a5964e105c3ff851906c905ce0888a4502e6144c3cc413d87a60c0c088826d039215dc2c983cf063e26c405a80d9027a05ee01d80cf0b0621440f1887907f50216088826d148a0c0c0eb86ed04ea26c432d8653016a159c2fe8085019e007419f417387a60c0c36885b30b6a16fc32a81af09a60b9c2898616827b0a2c0b9811104da0c7c0e283d3079e0c0c0e4898b0aee164c06c813c82e71c5445087a0827b17641e883d306060b5409e85b30b6e16d42df857f0caa06bc10e84d302e60c441538425087e25742c78b27034a1ca2042c3f304da29141e983cf0606072c0eb831309ca139c2af869b0de609d42f7865302f61222040ca4507a6174430a802c80cb1b245578538805f044417a848100ca00bc04280810f450ba650480ce80cb148c334820d114219940eb868e805f0bd4291821703fe0834088831f005e183430c860f10a221e42b385fd0c5e033c19f827305d100be088857107e600b44e5802f0dd6228438381cb122a019432d86530ace17f40678307067d0ba600e8a450a820f3c0d682e90aba0a042b68979008500be29781c90b8500b61f989b70b92172c2e688790bfa161c0c9402b805a00ac0178a3a89f70444240c3d314890c7e376831583ae074217ac11104da042e2e485cb0b9a174443c85fd0b0e185408583f315720fcc4db819285d318bc07d82d4832726d431780cf067e0bac139819285ab07444bc828b8dd6228438341d185aa1c3a018c031046208b42868343038f148c58b86e4832b14d429185dc806300c457b4193856a2cbc2394031853e00c428687a50d262094043872b03a6044413685c90b9617342e888790b56161c30a89b7062606541d08b370a720d0c24a8b2f044a064a0cac1110ba2185418989b70b9221e41f9831d165d021e04380518df62ab2018c03100a20e8428683150c89064e0cd807d019d014614f81111312138c028865b0ca6196442285fd0c2a272c13681130ae2042c1f783f30a1a07140c985d50e56071c2b085f705d60c7a0c9c3d110021e941e582f505d21caa028c29f022200c42bc858d0c32183c42289cb04da14340e287bf0902175439581d1044a064c0ca81c70686148c52980510a860f2c1e888010d02295c0988541098e13ec187857504fe0a2c46b881680a31e940888989148a22c41e580511002121434081308bab12dc0d480ed02c5163608884e3136e042c1f9858d0b9617342fe85870a1a0bac3d2862f0222262455c84728b1b04441f9830f07de0f441e5810b136e18bc4c484e3139609b408981c50a1a1e943df880108e61204173858d044a0d0c291868114ae04c429b879f16311636085862f02aa27da2bcc29f0222262401885d50c32183c30988450bfa272c136850d05ea1cac0c9819503a229142c68311050215e22eac29f0222262401883ef07e62a54188850d0b1b1e94269881f08d2191217ac8a31216205a174c225038e0d0c17a85230d0212145298130806300c4286870884eb042c4fb4031853e04444c480310c1a18643078879108a17f4136850d039a07240ea858d0f7e09d41d083a70bf109d63df829f0222262457f82e90a860f2c1e882751662205a174c72b096e1e9452282e900a214dc2428aac8b1b0a7c018858d0c3100c614f8989006217242e688790b0e14344c785d507420e9c027894b8f7e17e62a1853505d30f4440087a50a02150426984c705d2207a2eac29f00621734286811107e6042c2e488790b0e263c3d285cb0bfa26dc2b8898909c60bac0278473863e17e42fb85d513ce158213ac7bf08e61cac13a885d0bbf100c556438b839a1bd2174c46712dd09d629a89950a02140c29082e908e609d442e85f485d30e2c38c87b513e2252a018c29f00620e8417485de8b1b159c4c742e9895e14e2018c11104da07540e485711312138c08583ef07e6158418785f700620c7c174858d0bbf1434322458d838a12bc2c6847309f6131c2a088f30ca5163628687be80630444136830f00820c444d0858d00621e942858798806315042638311008226240ea81c9061e0f440e681c509a600c454984b709f610dc2868817050a261c2ef4a938a1a1caa4d0c11104da07540e284af15262682596c50d10012a4e088858d8b1a196a4d0c9890a82131c27d845d0a1a1e94269881e93131434349493784da076c4d0479f894a24da340c3b50d010a7e57f829f0d7a1dde34e85ff965a26241e28475896a14e218ac4af08ea28d214fcaff167e083434f8aff0d6e2cfc14f869d074226ec055864d025317fc2718995080a07fc35184d50d7623bc595878909760aac4c48ad50d6a141c1e8879f073a04ec0948223062917fe11b87768bf7135435d429f967e2bfc14f820d0d3d0a7e59f8aff0c9a2bfc35b84e303fe1a8c26a86bb08be) (q (ReplayFast.packedGroup 6 0x6bc431816102ae033c2d88ac082531444078808103fe1d3408887a90fc200b402786e7035e06944e5886303221cb200fc04f022205940bd80cf10c6160c2c2885110f217f40e8801f067d03c657f81ff0d46083434f8511010200b434e812906861b042ff86bd09aa1aec0eb833d13761024078826d11f60414350899b01db03b41da806d0fae06140d340f18eda135435d86af0d5219742e485cd10a221e42f088cd1582260412285410a8602cc09d815b02b21ad426384c9079e048421a80f113de1ab2094c53b15fe07fc351820d0d3e1444360869d0bfe1af426a86bb005a0cf44dd80ab00b61a8409b86b911de12a4036812880e722545144003874201cc1d183a7000502061188343005a14441168081010a14340e3421d8c2a15c2040c237046214ec1a1820d03fe1d3437686c9045a29dc06f80e9010219dc09b8ab2804f12cc238841d11f206a4013829a835b1c3c36480a3025e28020b2c04f02c205ec43141418452089c0b2402d8a76098419e80010282144410681ff005a08dc3a64193825e29e2016c141000207fc0d68aff0e161d344fe8803005a064c413891109aa06c63e082871041064e37383a103fe1d343858193039a075439681a5043a00820c9c70b0e9a04443d487e1036100b63d4870b03fe1d34115811109f6064c41381d7005e00b413641938f5207fc3a6822b13fa200c5198519032508ae088860d0c32214443c88450ace218c59a81d0843b1b9c39684e30fc21ea408881af10c6071428988190bb603ac0d44217847e21a412241af8b9217340d785871669064e3738193039a1cb428988191406259c05180290c9107460ea813c839704bc42e80ab014609f20d8c26d0b9217342c38650835f21444bc419389f604441f989b704da17342c385cb0bfa172443c8111009e064a0d6c0010355014e029872a83572bfc53141a5825e068e051892080a7014c37241958a2202120b2c6e50e56014c1a141418002275457c40d98a121b92065c22706850216286882a80a704bc072400180a6000405e820d010902f611b81ff0e8502160008053053e2bfc04281ff0e861c040e686dd0d0a1e543e6852f017a0414086810701961d74010822511f60e841da83c50b92172c14c885103c621e42fe8485047a1b4410d8543067e157c1c7828d0bdd032e38081cd0e861b7405e810d115213544048a811152138c29187430e021e543e68b2b08020a8c43b80cd01b21fe405d80cb06b200ec30285bb12f1036619b856f053103361e28b38819702ec0658358817b1e543e6826d0b92173442885870b4202f401e803b12f102f6066816d02ca02cc05d813b02861fe440481210f6e1dac2298b29100d02e6555826c810b1c0436e872315ea202c0ff874309aa202412480bd020a0434083808501b202e413440d98dba1c8c57a880b0d0a1f342978541099a15dc2e2822b042e00841da83c50df60a62042c65b0b4e021205ec4d5101209b405cc5cd0b4202163b587b7164a2a02029c00100631434406401d80da11d400a400180620a7c00e8001045a08dc118834314ee014c0ff86c901be19dc4554001822202e41a1822504d617242e685d103c621e42c38615048a22c44db800103d6032405e821a80030444112826b0ba218544db85cd0b0e26d42e488790a82091431781e310a2000403288cd1582086410d81b102f202d406c85930b2a15dc041804f0f3608343794065810a1d24290851f15760192000c111044a09ac2e88615136e17342c389b50b9221e42a082450c5e078c12183130002013c2cd820d0dd900064e485770002164c4ec40b98a4602e4106811f009e044429181cd04da044e53a817a817302e443085230222074c13685cd0b0e033c06480b302e600bc18e804f007e0e8429b8495144a132c10680fb8dfe1bdc08987048173148c05c81ff010902e608881d304da02e4027820d03fe1bb205cc1110b9a161c06485d10c2a0c4c4db89b50b9221e41068523016618bc08881ff0e6a1bb40a080fb12221d1c05c873902261d020bdc5d10c2a0444240802c82e704442e68587019202dc2e886150a4629d4016413d8c5e25e208fc707163e1b12042c74903ba1b2200ec031003a08b411b8231068602062918a77013a07fc38785eb1401014e07481ff0d910076018829f003a014c09e8073009e0834040404f8222013c0ea8587154901ce08881db04da17242e688790b0e22c44b985430796033c064804f007e02cc10686f70e0a0ecc37f405395fe0a7c018801d07460e9c1d0813d0006083410b81110a5e2bfc010811d01ce00ac2e485cd10f2161c45889b500a6024408f8073133204d40f3402b8102085c088826d038a07fc04289ff0056014c32d85670b76033c0ae8ac080a7150c1e5805302e614844e2853882e714dc45089c5141a1ffa029c541098e150c38a872915d6134c393897f08ca0cb2001c11102e617242e681e310f2161c31782450a82090c4da84c913920004001805282e70444297826d143e07140eb81ff041a085c01086650dda1b1437586f30df203ac4d880b7016a2cbc2bb865b0b2616f406c81a2827b0e840ca4017825e028c055801682270de41f2407f8d8a1bac09780a313590076088801d010601fc1748112810717342e885870c2a020c0674085827a0742040c6c50dd61c1c45084b70a72) (ReplayFast.packedGroup 6 0x354382417b8a4627742998ac5075a12a44d440d58f16074c10b86ea816326ac012c00102f6241c014800102f60e0c2d18025018a022c566833d01620d0c1188191044a071c1de886b0a72147c29084950c0e075c4cb8727037603543eb80750c49064600083830b46144c4098b11102902c629181730a6a14cc56283ad013a12b40584025800205ec483800102f60e0c19e8191011615ec0124191805200040bd823f034a06440e341a586860e0c2d181a503230e0c053851b08d607fc0c8423f8a4605cc29a8533158a0eb404e84ad041e2b5204ec4c3091a088c04e80e282f70004014817b04570cf40d1801d0455068e10b81a306861e3c11283bd10d6265429c8521047b12ec2fa422b8a7604a40d18343034a0ef443589950a72148425d875700ea0b6c00a81d70f16189210bc4bd0376227c3e3841b0a3e148458a41a38a4605cc0d141a58dc62c44370417b82f6000401484e30a26069428f85210bce288430b41d192521b6a0d5c52302e614d42998ac5075a1294058c07505b602c20bdc17b035600040148513102a074410b8343044a1b7c39283bd10d606ec55185210c2d085e0b986de83a3075c11b800111b21b7c2e483bd166e21ac42888790686140c4668543016602ec1e589410ff5071e3c781bb038e064e29a81930a65071e28f8521130506ee1dc84c10a7106ae28981aa835f08b4398852314ee087c29a8533158a0e5c2468932835707fc3a2417b841e05ea0d2c5330a6a2b1425283ad0c2d0076238801c82f700a43bb817a825304a444c4193895a064a0bdc001067a07fc0bd8181041e06420d1c5330a6a2b142548193875a260a0c8c6bd0bf61a8a0c0c5af06ea22620bdc20f0c9905ce1de8b3682cb2aa44104029800200a428880d306a6083c360870b067a022c3e081ff0e9a2aa441085af0c59034e28a83e90d6228cc4014025864a0e0c23e82c5059a034c012895307fd022e1c1857b0115058638c81cb01462afa0abc6db0e42072c50180a315d9048e33786c903961c3a078caa90e89026637080f10e4d015e08389d6805306ac28881230a2a00041f4853b067a055c0ff874d0a26206402b85c910a221e4014834311da15042a189290b5e131c1e586b10131015e29d8819018a209c38581d704da041437380291372008439683af0776274c25588ee80531b9c40c840108be23bc20c82f70052028c0ad81bb0f12015c28383e7098a0b8c19d415b83461b9a0acc1a50e59055e11b899c829323bc3c9842e802f08a411387290686005c37141278432049c0a4412990ce2a72091c5110e16209c41084d51339047e020816a822706a40d3818103d1042e17e886f0f5903ee3858827104213543a640f1825e27ca01fc10d007e24ea067c50f1025032636f81930e49020e0eb864e810300c4412405b8452014a027c3b90a61010e57486be8063058c1dc83ad0262295c3a8402f83a6226a00fc81f086e10f42218817104a007625787c7082d006e15284cb08861082001c2e30a562592000c0030062000c000820d0e01000600180310006000400e8137100e14ec0ff874300360554288880f16522c9c26a880911de117c20084a909760a6400f8343005b23ec2e4802b90a221e456089b30a81007e290887711a20e742178a77044606fc0a9401d803a000c288880f0e460cf40ff874300362bfc35b815506861b7457a89e31016092426a880901da266c082826d0b9217344288587119a2b044948903016604ec3fc81210f6d007600185110e46007402d89e2803b000c36e401b800608dc3a181ff00610006001853b04c20cf40008511101d000e286802d0a220204001801d003e021408889890f4a1f7438486e501ca048c0fd874b010e1cac01585c90b9a00bc43c858707460e9c06480cf016a006c2ab855b0b2e17b42a084d1099d00be088810a805704444e5819104d9007e130833d005a14440408003003a2bfc04281111312013c00f83a107460e9c015899b023a03ac01785c90b9a21e42c389030a1a1e944a58b2f104900be4e58863038a06440eb850d0e562c14412402b805a0204001801d0a22021400f83a1166d007e027811113120594240817b019e272c43185830b0a161c0c881d710f217f4308862f15e20cfc1f983ef0a1a09cc17584730e5620942698285103e27c440b401d95fe2cf4001c01f041a03c401783430d8a07fc37682170df21bcc33285110e160444040802d15fe0cf405180ab0c0600742cd802b044a000a00ec6c5023e1c1c28f8521003900be078808103fe083400f86ed13fa144438581110a76148c08f807f03a602e413680b30b9a05cc2c38083063a033c1d0803f0a6e03ec24a84cb144900ae088802f02f6287c2b0856b04da29141e7802b0c1a186430788790ace17f42a080cf00860cfa015c111005e05ec50f8915062624dc32d856705ba033a00fc0f102260d0c094811103fe08340408511005a098457f833d02ae007c1d083a713360474073802b0b921734428858715820564067402b809e218c47d81d70055055e027866d0e6a01940eb88630b9205ec43c83a3074e2cba089c12901e202040168523022629d400fc11102ca007c067827311e61612089c0f1010200b402781290a4607fc10681131396218c0c8831e825303c40ff80810a2200b43d487e10e9a04a41a18111009e))))) (q (q (q (ReplayFast.packedGroup 6 0x8c405881b70186075c13485cd0b9e16842f1808301aa1ce2041c1d70802117c0208459010502c6113823106fe0aa40a480b10e8e20740eb88d90b9221444668929016621f408a40b1844e05ec058414986fe2212058c2a90e921ef40a18aa905360b74589408382d604ec0a4401b856a049c02b81ff003608a407c885b01060264058807e81070dfc22f8401010503de05686c68163135455481510dae030a00dc37f110a006c1bf8898810710641a3834f01ee141a00dc01b0e0e1c1437684cb046e150432d884511b2074c03f401b8186075c00d80830f761c9c3a3804108b2236405780a50b9a18942d08183080a20ca041c4d501061c3c11680af014a18dc2f5825f0a5614b4499401b83ae127400d87bb0faa1e743a38459046e23642e485cd0b9e21442d085e311fa13c418d8978803712740eb82a909aa1114265887b0e7213ac1e5863110be216400d80b085bb0f2c42f42b5841a0b740938057056a0d0c1188227004a1ecc3f5866b0df90ad615a80250f661fac37e81ff05d611c433582290e3e1b64501855885bb049c02b82f50686089c10681ff004a1ecc37e873f05ba1fc436b818105e50bd610681ff05ea0bf601286fc85eb0bac36b8181004a1ecc39f82f38fd22aa43f742eb804a1cfc3f882dd04520ba60a2871e85bb075c33880d50fdd0ad611b81ff004a1cfa14fc5c904d5087617e87cd0cb2044410e403f88a609a401f85c90b9a21442d0813912f109be0e6826e824f0a7c09382a1815a1b9a14fc50f1512049a128c77314d507ce0eb88c3122e218a0aec0ad049d052e0a5830d061205740f9424f8d921b4c36e82438082052a11fc3cd074a158a10bc3f114360aea0f7c7010dfe1bb41e887e283b702b436241b786fe1c5a0c8c0ad0db9054605686da829f143c3fa414b846e02ec52541458db204bc2ac4127804a046638187f4822b075c3fe80d50e8103de281852b0a5a03be14b835081ab08dc200845f11b2172442888790a82131c4af4089893604dc2e585cd0b9e186c2d085e3082205b415a84f080af015c0548088818f19c40eb84990e8902260c88afb00af0644463401f8a1a007a014c491025a103200fc08901aa0cf40128709003e00a40e98118805314ec271829f01aa03bc01280890e121d2c0008029003e1b9407b8343077a08dc02b865b0cb221142dd85e5106209b44668ac1059a031c059813b102e045425684c102620f5c19b85f306d61efc151844d0c4d045629b81150a3e148407281b70f9d015e29d84e3053e0354077802501121c243a580010052007c07b8343083e0cf4121805702331cac1668644822b14dc28f852101ca045454b4057868608dc3ee869309c6063c11288310b36172402b885103c6166409340f78dca0ef434a852300a614dc0c788d1028a046407380f6828b0ef42918537028a0394204814b10ee10d4508836106ba130c17983f6828f233c0f783cb0a0a273c2a241458802118c43b87b1082d007e06a808901de0094372874b00020ef440f8237053e1c243ee87a509c60cf400f834312e6196c42285bb03b620c44668ac1014605140a3892b003218f43228995097a09d451a811582e21f3a00fc0d501de00943a580010dca0ef440f84cb005208dc2918537092a014c0e9805d0cb6195c42285e304da13ac2768105003e10e418787bf102e0dcc10b8a58805303bc012874b000208dc14f80890e1203542718801017600a437283bd022a0d0c46688510b9220c41668672822b138c29d85230a6e23443728801017603940a5811508de10cc151833906b10456156843308c619ca014c025100203bc012874b053e08dc014881e81df0094044809f83f61c22044c089053e05540628261004a0852044c50d05ba0004012829f03ae035429780c5067a1a541748089013e1b941de899b020a045413681510b92173443c85870a8615041e584c701de240c3df40ef85560dcc38e409f8d2a000414f81d701aa14bc062833d0dca0ef44cd8105022a09b40a885c910f215042638673080210d411f842e8113009400080d50a46022437283bd0a6e144c17588168113035429182e9004a1a54000829f018a138c29d833d013e094412780790dca0ef408a853711a219cc2008a5910ee03bc1cc80e501120fdc0a782a10711027e14f802501aa0ba4062809e85d30b740008025053e075c06a852f018a0cf440f82e9068625cc32d88450dca09b41de810513350bae52c83d70d010ba606a8523004a207c22282dd0002075c37283bd0a6e12544cb409f813e1b92050c0a1161d027e53b809f146e039216ec23105ba0d0a173c2db002a160216ec22d0002009416e850d01aa1b9429183bd156a03344ca813085bb0094286867285ab2b8c3c34127824e2b02166c46316450a7e2868190817b02f44084247848e1db214dc24114590a36460899085170be442a42818a3a14d213ac3b5116d097e202825e84e70edc52f4245896e129a0dcc8670af5054e0dc8152847f1184156421787ae0fda0edc10d03b609b202dc05b0685069604c87608323009435f802515d105ee1138b1081ab1444012808481631bfc26a8740805327ec02e4025841a000401480b1003a02c4012802900020cf4383820f0d3e05ec1a1823101aa0e0c2d182ef03fe1c1437f86ed13f625ca06ac17b06861c1c29d81a30252) (ReplayFast.packedGroup 6 0x54407c823713fa0642024c00501960124470807f01960a8411382290686143c064408f8a0a1024128407f83fe032c0ed8057018a001400d807f1006209c3a681d7016101fe02b80c5000a006c06181d700ae03e411b850f11b224b43fd404980ae031400281ff0036032c1c082af00fe031c23b829505960b1404780af009101fe07d8057044e08a41a180f9034a054411b80bb002e254403f40c781f6138453980818102031c06740cb80ae049c0ff80250fd21bf439f82370176032c0a5829a8197009439f86fd00ae0014062801b0472075c26a87ef14de035417580ca807f009401f40b1846e24b413440838e7e08dc4e585d30b920f2c46783210fdd020629d823714f62aca039c0ad150d00ae28786e68037083404540058056001400d80010fe5019602081a2803700ac00d80050fe6007c040402d839a04dc48c402b827e00161068004803b1234111400581de0074002801b00ca0dc4442805702f6031429d80ad00e602c41a181ff14860aa422f8401115a00b43c789cb0b9217342e7802b0b42178c39c80830e9102c619880b110ee290c20082a880e70dc41db80730a690196002801b164e015c00d801d000a04940bd853b00ca00943f887eb03ae116418b81f302220c2c15184cb153a1fba092c53b0dae04a411581ff007f1fbc3f884d50e7d00160778005003a015c062803f06e21c5c0ff80be807f00fc002817b0036015c09283430486010401287ed0fd604440d1871f026a22840d5c3950a3e197c1e286d88347089411d41258a4614cc2528535004a0a34583403f803600745028437000a0dd438b8057018a04940ff8025047e1ecc0d587ef0e7e1c7c0208343039a223a002c05702f6001401f80ad036e1b4a01fcacb00ca08e4020801f03ae1fb433f878d0fd6218c0888317057a173c48c887f06160a0c20785e307a60f3c46a89c8800b00740bd801b00ae00fc1a1837503fe0014092c331053a0edc1a882f70a71001601283e91596019439f87ed0fe219fc3c68005044a1b6445e871f10d62a8c0dd89cc800b091c0eb804111b217242e685cf011221440f185a10bc6233410c821b0272049424b800480cb1ecc00f87bc807f05cc2918a1d0a6a2b142998025075a197c256809c803b05ec00d8057007e01941a1801d01df00940ed86fc80e7140c28f852101dd0076593801d00e6216c00e81b700e706bc121401d803a08ac156853b00e607fc0568b2b038e1ce43dd84d50f7901ce156853b04722a740d18b110fdd019629d8065004a1bf429182ad164e28745958ac280cb148c593806500e61ed43de87b703fe075c184873880e72c9c03282ad0a7607fc5958217153207bc3ff8aa91039019650e822b0a6a2b1429983ad0952197a01fc17b0036015c0328343043a216c10e803f00e6093c37f870102220f444c08a450cb60e8442281350dd60894135424f815a07fc12786da80e700fc13786ff0e0e1c041e88981022201ca137c03f043a06de056804112ee18240eb86e2807f087405681ff00ca1b1401f81b7038f1b6c3648aa90dc100fe0ff86e3159601040eb85a90db61b7c36781c70d9202ec01f421d818a090c10e838704dd0a6e01287ea84df06bc38b80250fd21fac58187ee835f08e401286fd0fd206bc3f54243804a1eca11fc1bb1142147c4e6423b839a288c37a4239804a1fc210ec21d004a1b6443583bd0a3e148429c84b50cbd08761f480650a5e031401286fd0fda1fc456581d70db222f4435899b0a72147c29081050cbe09b426080890e3d06be1e8811110fd01960d7833d0a4628740ff8065043a138c1468ac50a6614d44bb84a5076201d416d89a9002a192c30385c7008202ec0e68686843b148c0d78a1d03fe019410e86f70f6a1ef43db81d70611087629181af143a07fc032821d0e0209243fc804101761a1c118c0ad12ed087610e870704861ffa10ec53d13fa1bfa0f7c53b1586085c26a8111161a21fa032c6ed0e721d043a1811107a221fc03241af818a07fc01286fd0fd21cfc3d98aa90fde06bc1c387eb0e2e04441e8887f0fe106be291886b0db102fe1548a4281630cc41b8852310ee100415480bf076e02c20bdc01b046e07fc0d7401b803620ac288814882bb04dc13741498fe604fe05686e4824f00943fa401b8036048e01282a10fe9006e106801b056a049c02b80c50292048c1a181ff027e290c44c82a8805b08c43a18701005a1c8a09fc22703de22640bd4123818a07fc091833114860aa422f84010a0e14ac2968a4c824707fc44c80c5027e0d6c10b815107a222c42e9865b045216ec4948a9908e2048a09fc21d046e08ec11c86ed0e721cd433687410e861d1c0208111027d02fe198894d055221f442f80bf01360e4429689c10ee6141c20282768293006c15a812700ae0dc40a4815d068505ee1138231042e272c2e985c907a221443a088eb0ff905760ed82270462064408889cb0b92173443c85871302240c3da414986e20ab40ff8149018a05ec1ad81ff02ba0dc40a842178f6e1fe43a18aa9101105ee1b8821d055a08dc11d82390dda1ce439a866d0e821d0c0208111027e1d1c0a4c45f080210b447788870832122c283852d052d04fe1e882a5089608fc10b875f06220c6409f411586fe2902058c33111b619f450b401b841a0ad4093805700360d0c0ff81db044e)) (q (ReplayFast.packedGroup 6 0x9610f8add04422ad4012833b01b6141c1f1812d14fd01ce28880cb1339002e28685111056002c06381ff045e1d32005c5111056200c11680730a2208b40ff874d0a96002c1178767043e06f424784c711720994131820d0e16035441384df0c760a1c3e0400b81f2002a089c4b5078a229207cc50d01f1043e2a5853512d2042656285330916033a050ca77043e2ad4050848f037a21dc096818b15e6033a07dc48f037a137a066c0cd0c8903e607c822d006220d40ff854b0dca14d4299848b155903e60188835045a15342a580fb068608bc07c40fb94ee087c1cd8ac5091e033e17280ce81f31b2429a853309162aba073c0110256141c1cc833a8017143400580e70a222692073c5110e9a032e288822f0ece031c1a9822d067a1b9c040802581560792005c00b045e00943a081ff16590096065800b045a08bc286802481bb0f7419b80e7073d033e03a82e6804b033c06e81ff0dca00c441a81ff1172203401289e90b9a161c0fd870911d21efc08885cb0bfa267c0ff84e303ee03e417183dd15be0cdc46481c081f30cf432280cd14b204c429b83a1121229b2077c44f026e059a06ec031106a13dc2a683dd158e14cc2458932819f00c441a80cf03fe20942a683dd14ae14ca067c031106a1d2427b854d09ae0f74563893281971434288800b045e269a039c8031172203a036c3dd0d01002e1a1800b00da01cc06587f9022207ec0ff86ff08ae2002065c06d0a22031c11680ef0a22203c08881ff1056115c0fd870a80e71444063822d00e6200c10f84f7158e14d4247895b0c9501ce0058511018e08b4077806d0a22031c288880f0e9a08d411987e10d2e08b4062821f044221cc042820d02a61c2c47481d700e61f044f4855d024217242ec882110b20a9c22283ea80db1444063822d00da200c56285330a6a087c24680ca80db144411680c71171002e1168511019e031c005806d104e1ffc077876280db1444116810901ba07fc03640dd818e1d9c2a6854b07ba135c562817c80db1444063822d067a03740ca400b845a144406780c7067a03e441387490ffe1d8c10f84f7158e2a9c29a848f00160f7403640f9845a144406780c7067a042407c834301f603562a584d709b2131c2a683dd01aa0834088810f158e14d400a800a821f25fc3e088210e16240c0a1844b10ea160a07cc22d0a2203e408440dd8a9a152c29a8ac501b9042606388030eb60a04562853312b6129432540f98a22031c07c834281f71d342a6854b05022b141ee84d7155e0f1a07cc22d032a03be53b854d0a6a0f8447140dd87ba135c005806d80da0f1a06ac80f0a9a152c56283dd09ae0a62067c0c71172200c3ff8ac50a660a0425280cb875a192a063c51d0a521d9a061c465128502f60f0847f09fd02c61ba8a4e811f071c369408b87362232041c12f015627d2040c529156a03742a5821f06762514096850680e726fc47889e4803b14ac00e405780ae280c0ad82270c01015e3888229117d013633386c50dde072c375403f805200c62868000805b0034003864280532bec35940178a121fd2000c017027e0002012c1d7013d000600b87f3003e209401280310001009600b813f002e1fcc57c8017841a00940ed8005002e0bbc02b8073004a00141c08017015a25dc4bf81ff018a290c155803f05460cc4014804d03ae00b443183430b92214443c8a3f0a861d1c1e584f4809b20543a48623103900b6566826103ae218c2e485cd0b9e17444288879147e16842f1879d0e8e204c09c813d00f600f408788d5005a013424a81130e4d00fe01f880a802f0014012838100e6015c0ff808301021c5c00b808b011e27f43ff88e103ae0c240eb88630b9e178c2e685a10b9221e442885d10ff61e440eb811104c2113c09c813d00f600f408788d5005a013424a8721034e06a40d981e8811f015c3a0874903ae1f6a045c057000a00941c081ff00e6020c04080170e2e1fe41248743125a08c41364017804a01cc00b800500ae14ec1168237017a1cc4161866f043e054c0458abd080e123c084408b87021c5c04783c111a20422041c7010dfe21843764081804a001451e8025015a015c0ff807312ee020c040808b01621ffc40e80bb061a09c2058c1d709aa218c49687fc81171d043a4874707a22632041c53b0ff202f412482c70e85020611b86c8807f202426a8742805301cc00b800500ae14ec11680bd0e620b0c10f802910ed00960ff8073000a02044bf837900ae0bf4012803f0fd61cfc558846b046e075c43185c910a221e40a3408180ae005c17e8073053607fc01287e90e7e08dc4ff83090686075c0e685230472228438f4073802e001402b80c50706022c2d1807305fa07fc01f407387060edc50e85030a3e1484024c77306a20a444de401782460014024801705de01ca03fc2ab1461005e00b8227068608a401282e8802f015c002804906f2005c0ff80250dfa020c3f54017800a012402b80c5003601fc1138229002e0d0c04080ad0d8a07fc07c84d501320aac08a408180ae0314002801b00fe005c00f822706861bf40ff82eb14dd01fe002804900ae031403f8081055607fc08a408180ae0314002801b009201fc17781ff09c20204061407f804a015c06280050036012429d86fd0fe201fc3f783e714dd01fe33889928093032c02481ff00ae) (ReplayFast.packedGroup 6 0x181c2528728803b013401888350a6a0ed42998ac7019e03a400e40518dca014c3848031009a20d4012800b067a025c050880d104a04440eb826d0b92214402c880112521d2c0368343044a1cac02880c680db094c039405980620134012852f106a014c19e80c500b20d0c11280850e550166026806d0062025c406811100a61c2441a80a1104a002c0eb826d0ba2185419e8261019a033c02c83a107de0f2c041867b091e25aa041c0c5042901664ca864480a70834372804d02aa00c40058097013e20343a58053016a2002029c04d00a6021c395405380620134012883500a60cf4112834300da191423d8a59024d014e018804d106a00940298343044a1cac37280a30ce62bcc34a84bd04ea049c09881710b820164170405383f61b9402687bf006220d4005833d012e044c029880d104a074c088831704da173c2e885e30c2a1e5c48a8817074224e427880e5086e271a02dc33707ba0d92026c511105607fc288882b009a209c005874d0dce083438581d700b6200c05d89290b7221442c585c9090e1f0407c8863101d016e413870b03ae1d3400580db101e04444888a270361015e0eb8a26809b144c012804d01061444415870b101e206423881ff0e9a016c4bf88030d320094373805703961cb40e6808f8176044405b405b905622144078111004a020c19e80c50f820e1c385804103fe1d342388699004a1b9c02b81cb0a521cb406f81cd1042112c0a1890f02d50136041804d105607fc069404d84c208a411383430192016c48386d708e207fc05c8157009a06b4047809915520582041c20d028220aa012c50d0049009e041872e804b0094018882d03fe00c40128511105e03744088125105204a438688e90f860444005826b0b9221443a780271252208c4028aef123d04a60188025041a20b206ec02501b904960188025105a07fc01880250e9e002c0948811022214444178835041a2284386872f039a099c2e485cd10a21684494880512fe1f0c02086f50dd2049440d4129806200943a7833d069a1f0c106870d0252201455488230302247a094c0310dae247a082c0790f96299a061c1050e2e030c26c835f03ea153a025c4650e2e030c26c80df02de2b6456d804b080e033a058c3db01622814215884082470f6c54788b8809f013c1ed89ed11720d4c12b87d3075a14d2027c4b5009d04860068007001e211c17240258242048c0058977109e1b940ff800b12ee213c37280250d9204a413585c90ba2214430a84e300621b744bb883500160cf429a8ac507420f1c48a83910da62a4414381d0825325dc00588710d9200c4012883500160cf4371820d0d8a14cc29a8ac51142270c1e386c707221a942a484d90dc1048e0908122824f14dc2ef8416824700942898031106a14d41da83a1158a14cc0058125100e185c088848b0245049601888350a6a0ed456285330952033a091c26b0ba2185448683ee8227138c05081dd02260a04299820d076a12944d482db0bce01d400a86070d4a189413c8a50824300c401280970a1a1b940ff80d58062025c19e820d01aa25f208ac6c7158e064a06ac6c5018a241c06a81810da602c40e3408f841a1b140dc80c50162023a082c4650fcd030e38b846509b210cc217835f071902e60dc8a5108fe136406187370bd211b41948501029a1f2c444825c804b06540ff8024816f002c05c40258a221b9c0ca800b0e9a04144078111022a0094413891104d61f042e48851004e2084235892902be200a013c00b11d5009608a8511032a1b9c082880f0e9a002c012802712fe200c05ac0bb135e24a2013c76702aa203c088833d04c20314013871708ca1364528838715b20d7c06f854f0a02149441f842f11ea274c0df804b03ce068412281a6804f1f04020874d0f521f8434b800b067a20840a1844b10ae23ac51d888f0e5a16dc2dc80b7016a07140ea81c9004e15942c58573103205a459a81330aad00960ca81150a221b9c082880f02221d3434c803100160cf4125812112fe200c012825502460c9c0e2892e8247200c05d81110016208449e8270824300c4288824b032a04540aa86e7020a203c088800b067a03143e081210e2e037c1c3412180821b9c3a688210286112c09081cd02b104863a98266822b14440ca820d0e1504163a6800b041a1c2c06d8803017624a42dc858b090e03e43e040db8e161d3419e80c5140a0f6c05884370546035440c862310420a1c21587c115b2152402082850a0614944a089d301660eec06d810512e103e6483862c81a71c2c3a680c501a606e400d8a5102ca1f02047c155018a06e400d8a51011d037e38b846509b22a3452440db87aa0ae206ac90703020aa2005c031001614444178835067a08b406f80d50ed2004c06d80f903fe20b2009c225002503e6018800b01be2044288882f0222036c07c811503f61c3208ac457105212bc25b881b0e5e114449a40f98062002c288882f106a14ca06fc00b01bb00c4288882f012e1ba206dc03100161d3c11787690a2220bc41a822d067a036c06aca771666037c56280d50a65036e018800b0e9e08bc3b48511105e05cc37440d58b221872065c8a7097622ba039ca7701b62ad403940c783b21912050c1630a660ed452b400b81f2002a042c0e501da14dc01080dd0fad01ce0508ad08017144404280730015))) (q (q (ReplayFast.packedGroup 6 0x6560828865013d064e0ca8779101e064c0008afd0d6e002c3f588ff0db906560c982091019064e0c88b1c82e312bc0a0404984e6012204ac54b0a9213e404a810302de06d40b8825c81c700b408e80e915920e141018213138e04ca04fc011030604bc07140038006027a05ec0030179063600182508317000c5724189800609f20c0c00305bd05f600182e082f7000c13d417380060b620b8c00304b105be00187ca82d7000c0ef4079800601e20b4c02d01d210620b3c01d15fe190a059c3710165040630f8643001602b431540b382020d9a02ec003048209ec13e827910a221e456088cd11d624a409d80b300ba18a41b584c70796151a07dc22f144d036e20f80fa81a3034406d40b7816e036a02bc05701b5026620f809882cb107c4bd40cb8196036a061c0c301b5012e02580da82c7107c0e341618b46036a0afc2cd01b5056e23480da8013002406d415992c2036a0abc84d01b505563f380da82a3107c566414d8f12036a0a5c9f101b5052620f8a2a828f292406d41419166036a09fc76501b504f644480da82731c5c06d4135928e036a099ca0701b504c64a480da8257277c06d412991de036a093c6ab01b504960cb80da82470a1c06d412192b2036a08fc8e101b5047644c80da822b0aac06d411389ba036a082c40901b503be21580da81d3117c06d40e588c6036a038c46b01b501be23380da80cf107c26f405d886a036a01cc42f01b500de21880da806b136406d4033880e036a016c40101b5003e20f82a8801b117406d400788ca036a001c00f001a001c00180e8803b002c00e40038006082434a401d8ab2187a001c0030a2e019c038806f0a1a227428486990a161a2c01c8033086e007414a82c905960df401682f1065e28d2016c437095e107200ec5090d32142c3458679129e1154223869108d21a32001c00f001a001c28486990006182c140806700e201bc286889d0a121a640078007001a0f0c30f40038c7e21e4033807100de143444e85090d32142c345801d0cea00d434680030a82131c016400381de01c40378067001e00341168241106e148c53b80e50006087c46f81d9031500d642c885100ce01c4037850d113a142434c850b0d1603bc00682050cce23ac0a18449045a090421188370996148c0728691095e2a8200ec01d0c7d00b601c803712c5007643c80ef046e1504263826100ce01c4037850d113a142c345851503d60074346873708c602a410a401d90f203bc2a183cb10a2142434c850b0d1600e4007803511d60174333869104162864016850512520072077c66f00e201bc033800f000e00340fe802d03f203bc31a40f9801600fa077c00b15062272074c635001e001c006861f001e029c016800b0ab10396038800f10da087c55a8591156e0b9206fc01503190376294854b0a9a03744a2821e81bb0044045822081b71b8406d80dd01be208206ec209103e0394370888301b90396104881f01ca03a454d86e081d312ec58040df8412037a072c5210a3e255a06fc509103d037628687ee81b7036c05386ba81b71df400580ad0fdd0356284878281a31004480409b81a2026c50a40d38a161ae2066c50508160122064c50b0dbd031e172801505b601d413b827b06a102fe250819b05da104205cc4ad167502de20088990682141a05ac35f055902c628687808143112c08f409f8f9604142a680fd044102763bf809d0ede11f428d809d0ede0e043ba877f08fa027c3bd8511082a1e0a04fc09d0ede0e04424409d94b61dfc04f877b08e20acc5428a690139027e2898a5c813b18d420282d4813314a410f80fb0a95025e55487e8811f231401f408780021fdc00586c2810b0e0448240838a7214d429087d680ff0dc4156407386e22702036c1cf01dd016611788ea80af14944c240538a4e0e7a028c6d915e622ec299404f845e09ac2e4885103a1009e106800b0291004e00980270d89013651e83710e2e02fa013c20d00261b92012c50114a9006e10686fc8027002c009820d015a1bf2009cae7001700c400d802500161da4113882f106a004a005c01b00621ba42868031003620b40138835041a21ac02681ff0062006c40881110e1a20a40eb800b04da172442889110f8603143a780571252208c402846b05560de403f83e50a0a21cc5038189107901365298535159e14ca013c01b006200944178229004d006e286801a8047089c365401d86d61a0a00dc01b003a00c40268835004a14cc24a8535158e014c00583430f1e0894450889f095a045436286e30dbe260c4bb81d7089e0e4413683570a91006e00e8031009a20d40288535158e0cf4062810f04aa094c011804f00360f1c1718393072e21dc111812d0316228436e801d00a61b1436486e30db6075c047401b8a6614d4563801b120e0eb404e84ad019d013e143804f12fe0f1c1c88a90804700c4026883500a2043c00e85330a6a2b1c029833d04c203140118059078e0e1c1c883930a36152443b841309e610a42414059809a00c441a8051021e094c06a402384a609542998535158e0d4c027811d078e0b8c1c8839713b6088c090812d0f96062c450819f033a0cac011404f809e02c4091401d809a00c441a80250a6a0ed4435853307422b1c029800b003a0d0c112828b15a6044402c81d704da174430a83ef079604242a44059938a) (ReplayFast.packedGroup 6 0x12c432f4063836207241564061840614d202fc1ef0cbd015601f883a800b001402a405d800a25e202bc0050aa901260028560807f249c01f80010a42147c2808049040a1e0424f8479112d0126024803f0a42140402b820914b2224439e40578a4600fc1a189270002148428f8781093e1bc4399809d097627e40944049924e00fc00081f903fe1e0201fc03f0a02224a01fc03f0a42147c286865e807f249c290851f0a46140414b803f009210dc20d84bb123a01d400a82db1352059c24f820901522a2c0fc8a590c6e145c02e863e8093147c29082970a02106201fc51f0a420a5c280841b097601d400a82db02ce081431a40218a221cb200fc0a7003e00fc02b80a3015618d4053833d0042018405180ab0c6a03ac02484e3013a1e0406a87d700be069a024c04901722982010ca61025e03b4297802080c325d413a8a60809303ac0d48049034d017e271809d0f0204bc0bf818501be017c04180d480bf0f1406a4049933202440244057807e0834058403f814e007c05180ab067a002c01f86430d861444360851d01da0764326404982fe01e200fc6a100161c4a002c0050fc2007c28887c480630cc402b802d032d007e05686d48023149c19981eb03ee063400f839f002202a405680f301c2046c03c81870499007e0fb809303e900161828301000a039408580310ee2037400f87dd000203440ff87e50a361be439d81dd086e2a9c509401f80621dc408580e5003e1f6402481cb00e203e43f281dd13d9012608580310ee2039402f81dd0fca03e408580e500be07cc00f87d901ba001419889c104fe01243d7844700c1012602481b9094a14c2030c30105fe06cc28b405f8216007c3ec80dd0062039400281f703ea024c0f0800f06d203d402f80ad0152046a02fc10b01ba07dc018877105a60b44167806300c2017c3e2800b0d5e045c33040dd80621dc408580e503ca07a40db40718216076c06e401f800a042c07284e3003e1f9428e81dd0a9a15240e18165114a072c10b401f80621dc416982d1059e018c030805f003e01c2018c00502621f6408f82090fba038c1818031134504c608581310a3e08aa098c10b0752070208fc10b01ca1f94493888103ba070424585488217042c08f82050ee1047e08580d1023e191c30a81a50465047e08f800501ca0b4c16882cf00c6018402f85170a1a142c22387c50d120dbc3d7411f800a0b4c16882cf00c6018402f83a113c2143430887c50c820efc1d885170a1606ec21b84470d12100c0df87ae821704c43ec811f0df2042c01881bd10760862098c6f902160c0c17f8031028e06f431c85350c2a0fb2018c0050062195a08fc6f9021600143ee811f02621f620a3c00506060c1417f89a309d21f9424a888082630c1418082ff041207fc3b8873b03ae050c21384ee823f1f740728209041e07fc3b886af001601343e2410b81ca0014224844b088a1f743d7897f0fb103963e4800501ca068c31085f106060c041aa40e581ca1f74002811f0fa210fc085411f823e1f640728b270fb9047e07287dd000a1114085c20d0df103963e4800506060c040d780e3800a11043ec800505a60b44167806300c2017c21b843b082a1a22018c57f0345001600280310fb901c63e280ad0cc1001600287e505a60b44167806300c2017c14080710f8a144c34482090ee2002c07186ae8097083428e804b000e07fc156814680e30b4c16882cf00c6018402f83c30cc100c600287e50a3a085c56285330a6a0ec410e81ba800b039428582d300be018c16782d100c21a24072800500621ebc0b887d900e2125429082310a6d03963ee800104121dc2068c20d0fb901c6181830505fe1154505400585a6017c03182cf05a20184344802d000a1be4072841901a20bdc25481ba800b00c4169805f00c60b3c16880610d121ebc18082ff000a1dc40b887d90412081c22c810a800b00c4169805f00c60b3c16880610d121ebc002845b00e205c43ec410b8fba1abc02085170afa0aea038c10b03ae074c37c815f0e3500c60d680310f8a01c408f8218806304c40188770835b04c43b881ad0f8a002c119c6af05a60b44167806300c2017c0538660835b0b4c16882cf00c6018402f88ff0cc101c609887710fba01c4107851b0d5e0e040d64131826208243ee422b8a4206ec0ed8474826304c429a8ac5045606ec118c3b1042d08ae0988533043b12a410c41318a3e14840dd81310433142c3e842178a1a1f120e0c535158a03760f781ba8187072c29a408181020372025c0c3009502262268088809307040244215845227aa0dcc1c10371080e0e588bc83fb0fa41e441fb87d20f8a0c8c3fd032107de1fc819083eb0fd40c841f387ae06420f7c3ad032107ae1d5819083d30db40c841e586ee06420f0c3250321077e1ec819083bb0f6c0c841db8772064208bc117032107461de819083970edc0c841c986ea06420e3c37f032107061be8190837f12a446541bd86060c1428e853f0fc904c625d813081f303e43e241bb802a01d416d82b08373140c28f85210091045608a8036836f06b435741b38afa0ada0d8c383032106be3aa81a2835b002c3e241a5822215c20d1c301060a10820d0ca710fe101fe09f807f0a3505560aa8146833f0c8c0ab419d822a28c20cbc9db052d064e01a854a832306443f585110325)) (q (ReplayFast.packedGroup 6 0x30205ac529016902e605c820900161b34104801e8173083c104801f0d3901be037877a81271454107807b0123082404887750412024a048c20914b5006e000801a804302440104037806e008205ac1950041027e04f802081631f5c01040ab84be0082051c16b0041028625680208133063c0f340978352008204ac4b90041019e0e180668127007c3664091910214d40f780b880a3088410f80db11a601442a8408f811e07fc35f408f8d3a02b428686b28113012435f808901a5012610486a7011e249c0244089807600bc0f781db15a90126024869c810707140e684ff010312cc010407d845a08bc06e834280f7021c000883880e3002c531406f80161ae2036c105031100de05780a5069600dc0c1866303fa0be417d81a680cb1d143dc822f0579018e009869e80bf089c1bd404f8222013a02ec0ad03f9016626d84fd036a152a02bc09300d900f626b803d13d9014607e81fa8093074429a40418a9200f62a5810303f500ee01f8534804300ec01e8020800f001c03f8154807b1b1c0208725015a00f2020c6c7007e14cc29a83b5095208f201ec5130e3d00ee07b871e800b0cc4002403782fa06040b981fd018d00d60f4833100a100b619a817a803714541078839010d005e117893e800b07740e483628007000c00b802d000a00fc562801a805b001401687f5005f00fc54f402d8a12000a00dc65f0db200261da85348007003400280030fe601ec39f801b0eea068400087f7041a083c359802f005a03a408e80350012048c3f480bb007604cc01b812b02d204ec17b8ae101ce2a9c4aa886280771fcc01780050012047415f8168801300343f8801b0eea00143f9807b00020834017811d006a03a410786b30dfa1fdc00181a10e7e1ecc0048459062e02d40928aa70b9e218a01ac06303620022017c7f3041e1acc00d877500f61cfc0028001041a1bf43fb800d000606840a1802f012224143d9800f0f4e02843f4859d03ba21445538200805f1fcc10786b300361dd403d873f0002083437e87f7001a000c0d0871f00521d6404c8111045a289a014c22f00b2214c47d401b84121fca006c005012e003439f81ff0035003601487e9006a0034002802f08e2072428d400d80521fa401d87f312fe1ecc01a87f501561dd400680030e3e083410786fd0d6607340a182151096028201ac055000900a6014800d01561dd400280030e3e02ec01d87f3002611c428d8091028601543fa8215006a172201dc0a3000900d642881f0805f005c3f94019807e14ca006c029000a00340ad87f5041a006a006c005001a006420a87f480331bf4062800500061c7c28487f3041204740ff87750e7e021c09a803500c608542e4801900e2149c56c81930fd208b42b440198282001600289d10fe5001657d80030e3e001410487750a2a000410686fd0fda138c35980190f6601041c585a50b16143c3fa89270dfa1acc4c7805e803300141048775041a1bf43f686b30032000c38f81cd026e25fc3f481ff0e7e239c05d859d10a2291a00cc0050a2a08243ba80010fee083437e80030e3e001c09c81ff02aa1cfc031801912fe01bc3f4802f045a08bc0c985290eb100be2b485c9042a1fd40588281076a1b6200cc0050a2a08243ba80010fee1fb4025814e800b27443f98019023201f435989d100021fdc3f980270dfa1fb43f8844f00061c7c09b805d0eb208940e9849b0cfe1e34017803b0f6625b42cf85ab0c3606640cd80bf082205d4144803d00ca04340838004807b1fb44e887f300ba1d6411789928077000c38f81b103fe058439f822f141d00be2278137044a074c24d811113d205742e485cb0b9e022401e803b03c616ac30d85e3033202fc208802f02ee05e40ba8553051e131c2eb84f700ae012411680d7043501f64e8820f0fe5017600087f70a521fcc3f880030e3e074c04a86fd15f61acc36c81ff0e7e017411487f50502018408783b5022208b412b810904da022450785490f66048c0fd405d80061fc40ff873f0a521c7c0e9805d045a020404c8123010627a404487b280bb074c3c682d7089e04dc24d85c90b96173442885ab0b42066c47e816d00fa017204ac02704161aca037c03500de067c04a85270a4a197a06ac227045e248c16b405183ba0d8a001c0510fe6000c3fb80010031000e02887f30006006610487748007006402888810fea035439f80df0fe2000c0098028800701443f9800314dd037e0a2875901aa1cfc117801900a21fcc44087f5044e083437e8a6f0296221410788eb0d66214404885c91395035603d8051802e006429981ab0a71006600c87f5098212b4028865e8033006400dc5090fe5006653784b30fe207fc39f801b000700a40a287590a2a1e341048775044e000c11782d70b92214402e88eb03da24a400c802d01d204ec3f4811502990346033854880f707fc3f940518a420142001c0010fee1fcc03d80d10eb205bc06e85290006026406a40dd8a4e08841cd854c81a300043f980270dfa075408680d10fea089c0ff873f045e03ec498814b023a05a43f487f104fe048c0e482bd0f6503560ac8129097e197a068c927113d02c625a88e480bf1fc42998535158a129402f40ab84121fcc4e882090fe6028e284809780aa1fd2048c1b103920242049c5890b39024604b87b2810707742a640718946) (q (ReplayFast.packedGroup 6 0x8e57f80110026007e1048026801b008c00f81530019009e013801b006614d40178ad6804f004400d8b0a804300cc013802b019d0036010800c805f00bc0064033807e003200cc019001900c6065800c805b03a4006402b89520032013c4bb00190006000801c801b00440068002803f00cc0118038801f0e44007400d8a26003200dc50d0035004e0018511002500160028042801b00340088b1a801b0034104877a800f001c271801f00161e02012c00b0035007652e801d12e9003e007806700490076530803f00762b14017801d093d003e2a4800e804b153400740238226003a010c51f0952124a00fc6bf000e1af2006c261001a007c053806e803f02b43f6401d876a003200dc0110005004e00f878280130024006400f924a143448980c5001e01ec3c24011815a0032007c2091059003600686e501920044373800f0db2004c03b803a8027004401786e68023003406c400f95ee003610781ff001a1b1400386e300261b7c00780110d3a006c36c813f0da6001410481cf026e1b343b585a10c661e5c015851d0185006e00d869c8027003c008869d00261b6400dc00b0f55004e074807f024e05a401280b6801f004434e82090d9a002c36c80130dce143c36f8085001a003c3624013800a1b2400686c5000e1b8c28e80130dbe0214007c023001e290a009c143088a015a008c5150dd200043d5400d84221454366802704261a72003c4e30a2a001c104809d00021ba42718209013a001c1078515015a021a003c20f000e000c2718209013a002c00386b309c6082404e800d0a22007a003c1ff015a013400884e30412027428a88c5004e00c4003400d83fe14ec006804d0022138c104809d0a2a083402588ff006100362718209013a00340058776802328f410782090026138c04e8323006e1474008897f0036005400680090041004e10784e30412027451e802d000a007423e851d00b201e428d83850412237451e801309fe083404c40138a3a04f42718209013a145425784b5002600541ef854d045a096c00b86a5041a018a00fc6c100161fd200eca3d116a0e14104801f003a004445a837900360e14034847d147a138c104809d0a2a00f40ab80bd09fe052403180a305920a4c00a800d03fe002c00b807d00aa1b044918b20807b12bc01bc8b509c6082404e8385147a00b6038800c803b22d42718209013a0de4008801b070a11f451e8515011a048427f802d096202042578015003a020c0ff8017001a01f400586c1124628e2016c385147a082400fc0130a26003200ec06900d6011402380628023007c4218011041e08340ff801d0a22003200ec4e30412027428a8063000e071c02688850a1e0072008c02d041e08342718209013a1c2c360800b0006001c0e3800f03fe2904008402d841e138c104809d0a3a02240058060803f06c445a401d8ff603c435c401b85c6149401e4015802a013a002c209000a000c00f86cd000a000c005801f041e1a7200bc7330e7e002c351401380de1fb2002c20914b6001428a801a800b145400e804900da004c002820f006e0cc4028802d03fe018c0568041147a005a016c503015e027c01640518a2a083c01388c4808314540184037803a141c01b806d0a2a083c00980ad041a07fc0318041009a0142020c515014a083c0578101041a018c57080ab03fe02b429483430026001400b80b3001e23dc17d88c5012e044453e81c501f500de28a820f003a01240368013000a00dc02082f7012a01cc02985070a5202b410681ff002e018a029c0050a2a01b400e8049041e010404a803705ee01cc00985030316083404f81ff00c602b400b404180821494570804f80ea0b6c08040418a0e033c198848b008100de00e804905f200da024c52710c900de036805d0009007628a820f0a0a1404009833d000a0294056818b080a102c0ff820d00c60124027804d003a02cc0a888c5006e0a8c088834314fa08bc02f814316120a7a027c5010a2a062c024820f041a018c0ff812d081602b40528013000a013c028ca3d0045013e00b80510446095404580d08093220414083b1016100c6011806280231d3400886c080471b4c0b1869c803b0dc428280b3001e03341ee805b10e6014a00bc6e70686008c364801701aa1af200bc04f0d91004e0ff8013002e05a41a4811c802f2a242878048802700140248515003a02b436480a90d3a044400980b50686005c36d804d06620dc403986e3033a09fc018850f00c9005e1138016803b00740548a8a803b02bc052801c80db0cf444087df050202845834049815a145400080af014a01b437389270a6a0d14517402180161a72002c209012614ec1078005124e030c0248021006b002c00140058172000c05680050dcd00464018aa90f81001604980b90006071c0088005068614a404f818a8023077c0084005800a1454106820f0122018c05c8003015a071c0ff8227006a04e408e86c9045e1b8c16b85c910a224a4532403581220014106820f0172000c0e380ad03fe1b2428a80630a3608bc06a8035013622d4371409b95521b4a01ac6bd08e228f435c888b0d59001604980b9000602b405d81ff000a003c01a86da800b071c28d86db000a077419882c10322026c1b240bb812602e400181c70a3602b410781ff0db6001407781dd0662153c1b280ff014a) (ReplayFast.packedGroup 2 0xaff003e0044009801f0012003400d8011006a000435f8003000e0014019808f041a005c34f80290686006459b800b0041001600d8005004a003600f801c80030044001801f0a1a0002005c00905c6003a004c011004e1454016802300662bfc00f801d0002000c005808f041a00c400680090029))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478461 : (runProg 6 (evenMask 217) (s2478461,get4 s2478461 0) p2478461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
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
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h44 h58 h64 h74 h90 h92 h123 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u89 := (R u92 (R u90 (R u74 Z1317 74) 90) 92)
  have u94 := (R u92 (R u90 (R u74 Z1326 74) 90) 92)
  have u82 := (R u92 (R u90 (R u74 Z1328 74) 90) 92)
  have u122 := (R u92 (R u90 (R u74 Z1330 74) 90) 92)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478461 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z4144,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u92 Z1427 92),(R u121 Z2516 121),Z3719⟩,⟨(R u7 Z340 7),Z1723,Z2692,Z3922⟩,⟨(R u71 Z749 71),(R u37 (R u7 Z1971 7) 37),(R u121 Z2939 121),Z3992⟩,⟨Z1051,Z2263,Z3424,Z4076⟩⟩,⟨⟨⟨(R Z61 u10 10),Z4160,(R Z61 u10 10),(R Z61 u10 10)⟩,(R (R Z1496 u89 89) u94 94),(R (R Z2615 u49 49) u59 59),Z3791⟩,⟨(R u65 Z431 65),Z1763,Z2772,Z3941⟩,⟨Z810,Z2048,(R u121 Z3137 121),Z4009⟩,⟨Z1118,Z2329,Z3510,Z4095⟩⟩,⟨⟨Z161,Z1566,Z2652,Z3860⟩,⟨Z540,Z1850,Z2799,Z3958⟩,⟨Z924,Z2145,(R (R (R Z3233 u59 59) u61 61) u64 64),Z4042⟩,⟨(R u71 Z1174 71),Z2373,Z3596,Z4112⟩⟩,⟨⟨(R u7 Z315 7),Z1606,Z2676,(R Z3897 u14 14)⟩,⟨(R Z646 u69 69),(R u101 Z1899 101),Z2856,(R Z3975 u14 14)⟩,⟨Z982,Z2207,Z3332,Z4060⟩,⟨Z1215,Z2427,Z3654,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4148,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u92 (R u90 Z1433 90) 92),(R u121 Z2529 121),Z3754⟩,⟨(R u71 Z364 71),Z1728,(R (R Z2722 u49 49) u61 61),Z3927⟩,⟨Z765,(R u101 (R u71 Z1997 71) 101),(R u58 (R u57 Z2947 57) 58),Z3996⟩,⟨Z1067,Z2273,Z3436,Z4080⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4164,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z1515,Z2621,Z3822⟩,⟨(R u90 (R u74 Z482 74) 90),Z1791,Z2784,Z3946⟩,⟨(R u65 Z849 65),Z2057,(R u121 Z3144 121),Z4013⟩,⟨(R (R Z1128 u82 82) u94 94),Z2341,Z3524,Z4099⟩⟩,⟨⟨Z188,Z1581,Z2656,Z3866⟩,⟨(R (R (R Z569 u10 10) u28 28) u44 44),Z1867,Z2808,(R Z3963 u14 14)⟩,⟨Z940,Z2154,(R (R Z3258 u123 123) u128 128),Z4046⟩,⟨Z1187,Z2379,Z3614,Z4116⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1628 u28 28) u64 64),Z2680,Z3901⟩,⟨(R u74 Z685 74),(R u37 Z1906 37),(R Z2880 u64 64),(R Z3979 u14 14)⟩,⟨(R Z994 u28 28),(R Z2221 u123 123),Z3341,Z4064⟩,⟨Z1233,Z2435,Z3661,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4152,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u92 Z1438 92),(R Z2564 u49 49),Z3760⟩,⟨(R u71 Z368 71),Z1749,(R u101 Z2745 101),Z3932⟩,⟨Z777,Z2022,(R u58 (R u57 Z2952 57) 58),Z4001⟩,⟨Z1087,(R u101 Z2304 101),Z3445,Z4087⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1557,(R Z2644 u123 123),Z3826⟩,⟨(R u74 Z488 74),Z1817,Z2791,Z3950⟩,⟨Z865,(R u121 Z2093 121),(R (R Z3205 u122 122) u128 128),Z4034⟩,⟨(R u7 Z1148 7),Z2361,Z3572,Z4104⟩⟩,⟨⟨Z263,Z1591,Z2662,Z3881⟩,⟨(R u74 Z573 74),(R u37 Z1879 37),Z2821,(R Z3967 u14 14)⟩,⟨Z961,(R Z2164 u122 122),(R Z3263 u123 123),Z4050⟩,⟨Z1196,Z2388,Z3618,Z4120⟩⟩,⟨⟨(R u71 Z328 71),(R u92 Z1637 92),Z2684,Z3908⟩,⟨(R u7 Z716 7),(R u101 Z1933 101),(R Z2885 u64 64),Z3984⟩,⟨(R u92 Z1014 92),Z2252,Z3382,Z4068⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R Z2460 u44 44) u64 64),Z3672,Z4136⟩⟩⟩,⟨⟨⟨⟨Z35,Z4156,Z35,Z35⟩,(R (R Z1469 u25 25) u61 61),(R (R Z2591 u82 82) u122 122),Z3764⟩,⟨(R u1 Z398 1),Z1758,Z2764,Z3936⟩,⟨Z799,Z2029,(R u92 Z3098 92),Z4005⟩,⟨Z1098,(R u101 Z2313 101),Z3501,Z4091⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1562,Z2648,Z3831⟩,⟨Z500,(R Z1842 u44 44),Z2795,Z3954⟩,⟨Z880,(R u121 Z2106 121),(R (R (R Z3210 u94 94) u122 122) u128 128),Z4038⟩,⟨(R u71 Z1167 71),Z2369,Z3578,Z4108⟩⟩,⟨⟨Z290,Z1597,Z2666,Z3885⟩,⟨(R (R Z621 u5 5) u14 14),(R u101 Z1890 101),Z2837,(R Z3971 u14 14)⟩,⟨Z973,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3321,Z4056⟩,⟨Z1201,Z2411,Z3645,Z4124⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u101 (R u65 Z1698 65) 101),Z2688,Z3916⟩,⟨(R u71 Z742 71),(R u101 Z1939 101),(R Z2907 u128 128),Z3988⟩,⟨Z1032,Z2257,Z3388,Z4072⟩,⟨(R u92 (R u90 Z1421 90) 92),(R Z2484 u128 128),Z3690,Z4140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4145,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u92 Z1430 92),(R u121 Z2519 121),Z3722⟩,⟨(R u7 Z341 7),Z1724,Z2696,Z3924⟩,⟨(R u71 Z751 71),(R u37 (R u7 Z1973 7) 37),(R u121 Z2940 121),Z3993⟩,⟨Z1054,Z2266,Z3432,Z4077⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4161,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R (R Z1498 u89 89) u94 94),(R (R Z2616 u49 49) u59 59),Z3792⟩,⟨(R u90 (R u74 Z472 74) 90),Z1765,Z2780,Z3943⟩,⟨Z811,Z2049,(R u121 Z3138 121),Z4010⟩,⟨(R (R Z1123 u82 82) u94 94),Z2330,Z3512,Z4096⟩⟩,⟨⟨Z164,Z1568,Z2653,Z3861⟩,⟨Z541,Z1852,Z2802,Z3959⟩,⟨Z926,(R u74 Z2147 74),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4043⟩,⟨(R u71 Z1175 71),Z2374,Z3599,Z4113⟩⟩,⟨⟨(R u7 Z316 7),Z1608,Z2677,(R Z3898 u14 14)⟩,⟨(R Z647 u69 69),(R u101 Z1901 101),Z2859,(R Z3976 u14 14)⟩,⟨Z986,(R Z2217 u123 123),Z3333,Z4061⟩,⟨Z1224,Z2430,Z3656,Z4129⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4149,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u92 (R u90 Z1434 90) 92),(R u121 Z2532 121),Z3756⟩,⟨(R u71 Z365 71),Z1729,(R u101 Z2729 101),Z3928⟩,⟨Z768,(R u101 (R u71 Z1999 71) 101),(R u58 (R u57 Z2948 57) 58),Z3997⟩,⟨(R Z1072 u69 69),Z2275,Z3437,Z4083⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4165,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z1525 u14 14) u26 26),Z2626,Z3823⟩,⟨(R u90 (R u74 Z483 74) 90),Z1799,Z2786,Z3947⟩,⟨(R u65 Z853 65),Z2058,(R u121 Z3149 121),Z4014⟩,⟨(R u7 Z1135 7),Z2356,Z3528,Z4100⟩⟩,⟨⟨Z191,Z1582,Z2657,Z3868⟩,⟨(R (R (R Z570 u10 10) u28 28) u44 44),Z1868,Z2811,(R Z3964 u14 14)⟩,⟨Z947,(R u74 Z2156 74),(R (R Z3259 u123 123) u128 128),Z4047⟩,⟨Z1191,Z2382,Z3615,Z4117⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1629 u28 28) u64 64),Z2681,Z3902⟩,⟨(R u74 Z689 74),(R u37 Z1907 37),(R Z2881 u64 64),Z3980⟩,⟨(R Z995 u28 28),(R Z2222 u123 123),Z3351,Z4065⟩,⟨Z1341,Z2444,Z3663,Z4133⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4153,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u92 Z1440 92),Z2568,Z3761⟩,⟨(R u71 Z369 71),Z1750,Z2748,Z3933⟩,⟨Z778,Z2025,(R u58 (R u57 Z2954 57) 58),Z4002⟩,⟨Z1090,(R u101 Z2307 101),Z3446,Z4088⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1558,(R Z2645 u123 123),Z3828⟩,⟨Z493,Z1818,Z2792,Z3951⟩,⟨Z868,(R u121 Z2096 121),(R (R (R Z3206 u94 94) u122 122) u128 128),Z4035⟩,⟨(R u71 Z1158 71),Z2362,Z3574,Z4105⟩⟩,⟨⟨Z266,Z1592,Z2663,Z3882⟩,⟨(R u92 Z589 92),(R u37 Z1880 37),Z2824,(R Z3968 u14 14)⟩,⟨Z964,Z2170,Z3317,Z4052⟩,⟨Z1197,Z2392,Z3619,Z4121⟩⟩,⟨⟨(R u71 Z330 71),(R u37 (R u1 Z1666 1) 37),Z2685,Z3909⟩,⟨(R u71 Z733 71),(R u101 Z1934 101),Z2886,Z3985⟩,⟨Z1023,Z2254,Z3384,Z4069⟩,⟨(R (R Z1366 u28 28) u59 59),(R (R Z2461 u44 44) u64 64),Z3674,Z4137⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4157,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1470 u25 25) u61 61),(R (R Z2592 u82 82) u122 122),Z3776⟩,⟨(R u74 (R u65 Z415 65) 74),Z1760,Z2766,Z3938⟩,⟨Z805,Z2030,(R (R (R Z3099 u122 122) u123 123) u128 128),Z4006⟩,⟨Z1102,(R u101 Z2317 101),Z3503,Z4092⟩⟩,⟨⟨Z155,Z1563,Z2649,Z3832⟩,⟨Z503,(R Z1843 u44 44),Z2796,Z3955⟩,⟨Z917,Z2112,Z3211,Z4039⟩,⟨(R u71 Z1169 71),Z2370,Z3579,Z4109⟩⟩,⟨⟨Z293,Z1598,Z2667,Z3886⟩,⟨Z628,(R u101 Z1895 101),Z2841,(R Z3972 u14 14)⟩,⟨Z974,(R (R Z2195 u44 44) u59 59),Z3322,Z4057⟩,⟨Z1202,Z2414,Z3651,Z4125⟩⟩,⟨⟨Z334,(R u101 (R u65 Z1703 65) 101),Z2689,Z3919⟩,⟨(R u71 Z745 71),(R u101 Z1940 101),Z2908,Z3989⟩,⟨Z1041,Z2259,Z3390,Z4073⟩,⟨(R u92 (R u90 Z1422 90) 92),(R Z2485 u128 128),Z3707,Z4141⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4146,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u92 (R u90 Z1431 90) 92),(R u121 Z2523 121),Z3724⟩,⟨(R u7 Z344 7),Z1726,Z2700,Z3925⟩,⟨Z758,(R u37 (R u7 Z1974 7) 37),(R u121 Z2942 121),Z3994⟩,⟨Z1056,Z2269,Z3433,Z4078⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4162,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1502,(R (R Z2618 u49 49) u59 59),Z3803⟩,⟨(R u90 (R u74 Z476 74) 90),Z1773,Z2781,Z3944⟩,⟨(R u1 Z814 1),Z2054,(R u121 Z3142 121),Z4011⟩,⟨(R (R Z1124 u82 82) u94 94),Z2332,Z3514,Z4097⟩⟩,⟨⟨Z185,Z1569,Z2654,Z3862⟩,⟨Z546,Z1865,Z2803,(R Z3960 u14 14)⟩,⟨Z932,(R u74 Z2150 74),(R (R Z3236 u59 59) u64 64),Z4044⟩,⟨Z1182,Z2375,Z3602,Z4114⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1609,Z2678,Z3899⟩,⟨(R Z651 u69 69),(R u101 (R Z1904 u69 69) 101),Z2869,(R Z3977 u14 14)⟩,⟨(R Z991 u28 28),(R Z2219 u123 123),Z3335,Z4062⟩,⟨Z1227,Z2432,Z3658,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4150,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u92 (R u90 Z1435 90) 92),Z2537,Z3758⟩,⟨(R u71 Z366 71),Z1730,(R u101 Z2736 101),Z3930⟩,⟨Z775,(R u101 (R u71 Z2000 71) 101),(R u58 (R u57 Z2949 57) 58),Z3998⟩,⟨(R Z1075 u69 69),(R u37 Z2278 37),Z3439,Z4085⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4166,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1553,(R Z2641 u123 123),Z3824⟩,⟨(R u90 (R u74 Z485 74) 90),Z1813,Z2788,Z3948⟩,⟨(R u65 Z856 65),Z2059,(R u121 Z3150 121),Z4015⟩,⟨(R u7 Z1139 7),Z2358,Z3545,Z4102⟩⟩,⟨⟨Z247,Z1583,Z2659,Z3875⟩,⟨(R (R Z571 u28 28) u44 44),Z1869,Z2815,(R Z3965 u14 14)⟩,⟨Z950,(R u74 Z2158 74),(R (R Z3260 u123 123) u128 128),Z4048⟩,⟨Z1193,Z2383,Z3616,Z4118⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z1631 u28 28) u64 64),Z2682,Z3905⟩,⟨(R u74 Z696 74),(R u37 Z1912 37),(R Z2883 u64 64),Z3982⟩,⟨(R Z996 u28 28),Z2250,Z3353,Z4066⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R Z2456 u44 44) u64 64),Z3665,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4154,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u92 Z1445 92),(R Z2588 u122 122),Z3762⟩,⟨(R u71 Z370 71),Z1752,Z2753,Z3934⟩,⟨Z788,Z2026,Z3052,Z4003⟩,⟨Z1091,(R u101 Z2310 101),Z3449,Z4089⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1559,(R Z2646 u123 123),Z3829⟩,⟨Z496,Z1831,Z2793,Z3952⟩,⟨Z876,(R u121 Z2100 121),(R (R (R Z3207 u94 94) u122 122) u128 128),Z4036⟩,⟨(R u71 Z1163 71),Z2365,Z3575,Z4106⟩⟩,⟨⟨(R (R Z269 u5 5) u14 14),Z1594,Z2664,Z3883⟩,⟨Z599,(R u37 (R Z1888 u5 5) 37),Z2829,(R Z3969 u14 14)⟩,⟨Z970,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3318,Z4053⟩,⟨Z1199,Z2404,Z3620,Z4122⟩⟩,⟨⟨(R u71 Z331 71),(R u37 (R u1 Z1672 1) 37),Z2686,Z3910⟩,⟨(R u71 Z736 71),(R u101 Z1936 101),Z2897,Z3986⟩,⟨Z1025,Z2255,Z3385,Z4070⟩,⟨(R u92 Z1372 92),(R Z2482 u128 128),Z3675,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4158,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1473 u25 25) u61 61),(R (R Z2593 u82 82) u122 122),Z3784⟩,⟨(R u74 (R u65 Z418 65) 74),Z1761,Z2768,(R Z3939 u14 14)⟩,⟨Z807,Z2031,(R u121 Z3132 121),Z4007⟩,⟨Z1106,(R u101 Z2320 101),Z3508,Z4093⟩⟩,⟨⟨Z158,Z1564,Z2650,Z3854⟩,⟨Z519,(R Z1844 u44 44),Z2797,Z3956⟩,⟨Z919,Z2117,Z3231,Z4040⟩,⟨(R u71 Z1171 71),Z2371,Z3589,Z4110⟩⟩,⟨⟨(R Z296 u69 69),Z1600,Z2674,Z3895⟩,⟨Z631,(R u101 Z1896 101),Z2843,(R Z3973 u14 14)⟩,⟨Z976,Z2198,Z3325,Z4058⟩,⟨Z1205,Z2420,Z3652,Z4126⟩⟩,⟨⟨(R u7 Z335 7),(R u101 (R u65 Z1704 65) 101),Z2690,Z3920⟩,⟨(R u71 Z746 71),(R u101 Z1941 101),(R Z2910 u128 128),Z3990⟩,⟨(R Z1046 u5 5),Z2260,Z3395,Z4074⟩,⟨(R u92 (R u90 Z1423 90) 92),(R Z2486 u128 128),Z3708,Z4142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4147,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u92 (R u90 Z1432 90) 92),(R u121 Z2525 121),Z3752⟩,⟨Z360,Z1727,(R u37 Z2716 37),Z3926⟩,⟨Z764,(R u101 (R u71 Z1988 71) 101),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),Z3995⟩,⟨Z1060,Z2271,Z3434,Z4079⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4163,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1504,(R Z2619 u59 59),Z3820⟩,⟨(R u90 (R u74 Z478 74) 90),Z1787,Z2783,Z3945⟩,⟨(R u1 Z823 1),Z2056,(R u121 Z3143 121),Z4012⟩,⟨(R (R Z1127 u82 82) u94 94),Z2340,Z3515,Z4098⟩⟩,⟨⟨Z186,Z1571,Z2655,Z3863⟩,⟨Z551,Z1866,Z2806,(R Z3961 u14 14)⟩,⟨Z935,(R u74 Z2152 74),(R (R Z3237 u59 59) u61 61),Z4045⟩,⟨Z1184,Z2377,Z3613,Z4115⟩⟩,⟨⟨(R u71 Z319 71),(R Z1627 u28 28),Z2679,Z3900⟩,⟨(R u74 Z679 74),Z1905,Z2875,(R Z3978 u14 14)⟩,⟨(R Z992 u28 28),(R Z2220 u123 123),Z3339,Z4063⟩,⟨Z1229,Z2434,Z3660,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4151,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u92 (R u90 Z1436 90) 92),Z2560,Z3759⟩,⟨(R u71 Z367 71),Z1734,(R u101 Z2742 101),Z3931⟩,⟨Z776,Z2011,(R u58 (R u57 Z2951 57) 58),Z4000⟩,⟨Z1076,(R u37 Z2291 37),Z3443,Z4086⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4167,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1554,(R Z2642 u123 123),Z3825⟩,⟨(R u90 (R u74 Z486 74) 90),Z1814,Z2790,Z3949⟩,⟨(R (R Z859 u82 82) u89 89),Z2061,Z3158,Z4016⟩,⟨(R u7 Z1145 7),Z2359,Z3550,Z4103⟩⟩,⟨⟨Z259,Z1590,Z2660,Z3880⟩,⟨(R (R (R Z572 u10 10) u28 28) u44 44),(R u37 Z1873 37),Z2817,(R Z3966 u14 14)⟩,⟨Z958,(R u74 Z2161 74),(R (R Z3262 u123 123) u128 128),Z4049⟩,⟨Z1195,Z2385,Z3617,Z4119⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z1632 u28 28) u64 64),Z2683,Z3906⟩,⟨(R Z702 u94 94),Z1931,(R Z2884 u64 64),Z3983⟩,⟨(R u92 Z1001 92),Z2251,Z3372,Z4067⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R Z2458 u44 44) u64 64),Z3670,Z4135⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4155,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1447,(R (R Z2589 u82 82) u122 122),Z3763⟩,⟨Z386,Z1755,Z2754,Z3935⟩,⟨Z797,Z2028,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),Z4004⟩,⟨Z1095,(R u101 Z2311 101),Z3500,Z4090⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1560,Z2647,Z3830⟩,⟨Z499,(R Z1839 u44 44),Z2794,Z3953⟩,⟨Z877,(R u121 Z2102 121),(R (R Z3209 u94 94) u122 122),Z4037⟩,⟨(R u71 Z1165 71),Z2367,Z3577,Z4107⟩⟩,⟨⟨Z287,Z1595,Z2665,Z3884⟩,⟨Z612,(R u101 Z1889 101),Z2834,(R Z3970 u14 14)⟩,⟨Z971,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3319,Z4055⟩,⟨Z1200,Z2409,Z3632,Z4123⟩⟩,⟨⟨(R u71 Z332 71),(R u101 (R u65 Z1692 65) 101),Z2687,Z3914⟩,⟨(R u71 Z739 71),(R u101 Z1937 101),(R Z2906 u128 128),Z3987⟩,⟨Z1028,Z2256,Z3386,Z4071⟩,⟨(R (R Z1393 u89 89) u123 123),Z2483,Z3689,Z4139⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4159,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1495 u89 89) u94 94),Z2594,Z3789⟩,⟨(R u65 Z424 65),Z1762,Z2769,Z3940⟩,⟨Z809,Z2034,(R u121 Z3136 121),Z4008⟩,⟨Z1112,Z2325,Z3509,Z4094⟩⟩,⟨⟨Z159,Z1565,Z2651,Z3858⟩,⟨Z538,Z1846,Z2798,Z3957⟩,⟨Z922,(R (R (R Z2139 u10 10) u41 41) u44 44),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4041⟩,⟨(R u71 Z1172 71),Z2372,Z3591,Z4111⟩⟩,⟨⟨(R u7 Z306 7),Z1604,Z2675,Z3896⟩,⟨Z635,(R u101 Z1898 101),Z2855,(R Z3974 u14 14)⟩,⟨Z977,Z2201,Z3328,Z4059⟩,⟨Z1212,Z2424,Z3653,Z4127⟩⟩,⟨⟨(R u7 Z339 7),Z1712,Z2691,Z3921⟩,⟨(R u71 Z748 71),(R u37 (R u7 Z1962 7) 37),(R Z2911 u128 128),Z3991⟩,⟨Z1050,Z2261,Z3397,Z4075⟩,⟨(R u92 (R u90 Z1424 90) 92),(R Z2487 u128 128),Z3716,Z4143⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478461 ok2478461)
