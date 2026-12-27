import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2292490 : Store4 := (node (node (node (node (node (lf 1161964990027055108) (lf 864795044787617948) (lf 1085498367919390896) (lf 14362001492)) (node (lf 118209782161559) (lf 119310502125705) (lf 3408153) (lf 118209782161559)) (node (lf 53330676293661) (lf 122610110881991) (lf 3482023) (lf 53330676293661)) (node (lf 35737416605713) (lf 9445746397715736690848) (lf 123156845821996) (lf 35737416605713))) (node (node (lf 42334217805837) (lf 140200686117039) (lf 1711436586065690716) (lf 15033401440)) (node (lf 972865490711134344) (lf 6241787981) (lf 3309881) (lf 972865490711134344)) (node (lf 123708011454617) (lf 14967070875) (lf 3383707) (lf 123708011454617)) (node (lf 3959873587) (lf 7584145509) (lf 126456051843126) (lf 3959873587))) (node (node (lf 5435957261) (lf 106115691421857) (lf 140754602934462) (lf 5435957261)) (node (lf 18143888187405) (lf 778319) (lf 3490125) (lf 18143888187405)) (node (lf 11141415048) (lf 121510666272924) (lf 102264782405656) (lf 11141415048)) (node (lf 450585) (lf 68726792478765) (lf 12885549120) (lf 450585))) (node (node (lf 46731190542357) (lf 55531042054213) (lf 3326211) (lf 46731190542357)) (node (lf 2080595991) (lf 132505178546321) (lf 3211615) (lf 2080595991)) (node (lf 6936768500368374268044) (lf 1843297) (lf 109961632350236) (lf 6936768500368374268044)) (node (lf 33539064438813) (lf 140203907735783) (lf 123158724870216) (lf 33539064438813)))) (node (node (node (lf 188423) (lf 69823216705591) (lf 1007699) (lf 16107044948)) (node (lf 1253401) (lf 972888033719779464) (lf 3277083) (lf 1253401)) (node (lf 123705863954589) (lf 122060287959190) (lf 3252619) (lf 123705863954589)) (node (lf 12953460911) (lf 7315693637) (lf 11543740460) (lf 12953460911))) (node (node (lf 112161729937549) (lf 140200551866527) (lf 1711436585126035516) (lf 1015908)) (node (lf 50031738724379) (lf 100344827939109294114897932) (lf 3547567) (lf 50031738724379)) (node (lf 1417381) (lf 68725718605909) (lf 10200743943) (lf 1417381)) (node (lf 12617810068) (lf 843849) (lf 105565599039546) (lf 12617810068))) (node (node (lf 14026940557) (lf 106115557105825) (lf 141304358904001) (lf 14026940557)) (node (lf 85837127663781805736280084) (lf 1827023) (lf 3342673) (lf 85837127663781805736280084)) (node (lf 32438613270563) (lf 69825498701915) (lf 10201235480) (lf 32438613270563)) (node (lf 94905178124558541550665754) (lf 68726792233005) (lf 123158187999296) (lf 94905178124558541550665754))) (node (node (lf 10537345173) (lf 1638597) (lf 3178761) (lf 10537345173)) (node (lf 10805829787) (lf 6107603027) (lf 3408225) (lf 10805829787)) (node (lf 3288719403) (lf 1585320401323032608) (lf 10469802012) (lf 3288719403)) (node (lf 68723839311917) (lf 140203773452463) (lf 13422788680) (lf 68723839311917)))) (node (node (node (lf 9740205138888510980100) (lf 69823216672799) (lf 1666398938913718322) (lf 14362116182)) (node (lf 10330320810210796666888) (lf 745551) (lf 3211553) (lf 10330320810210796666888)) (node (lf 88521223381137) (lf 123709622509721) (lf 3375485) (lf 88521223381137)) (node (lf 11879686289) (lf 6913024071) (lf 12214362166) (lf 11879686289))) (node (node (lf 647215) (lf 9371810785588751483038) (lf 1720444884832075838) (lf 139653412798566)) (node (lf 102815008792731) (lf 14832738501) (lf 3162439) (lf 102815008792731)) (node (lf 15503581351) (lf 68725987057693) (lf 688135) (lf 15503581351)) (node (lf 4228309015) (lf 7449976939) (lf 117660227125306) (lf 4228309015))) (node (node (lf 11879587985) (lf 1153027620231053472) (lf 141304291655872) (lf 11879587985)) (node (lf 6936696433977169445004) (lf 62128917192781) (lf 3424597) (lf 6936696433977169445004)) (node (lf 128655344124075) (lf 105784551419033653416149022) (lf 126454038577176) (lf 128655344124075)) (node (lf 104466222637226) (lf 131957302050988) (lf 12885917760) (lf 104466222637226))) (node (node (lf 1237015) (lf 127008023060679) (lf 3260687) (lf 1237015)) (node (lf 12819095707) (lf 1531274456545771540) (lf 3228003) (lf 12819095707)) (node (lf 16040468655) (lf 123709890961617) (lf 139648446742556) (lf 16040468655)) (node (lf 106115557187757) (lf 7584211053) (lf 14362001487) (lf 106115557187757)))) (node (node (node (lf 13490135177) (lf 140200686117051) (lf 8389615675) (lf 139652339056726)) (node (lf 119307817394313) (lf 1925325) (lf 3309873) (lf 119307817394313)) (node (lf 123705863938193) (lf 119311374549144) (lf 3473789) (lf 123705863938193)) (node (lf 12953460881) (lf 15973802150) (lf 12214501430) (lf 12953460881))) (node (node (lf 1433759) (lf 4362592289) (lf 141304358756543) (lf 1433759)) (node (lf 12550660251) (lf 14832738445) (lf 3195211) (lf 12550660251)) (node (lf 11879637129) (lf 123709890977949) (lf 16107044871) (lf 11879637129)) (node (lf 12752183446) (lf 16040943787) (lf 131953878499386) (lf 12752183446))) (node (node (lf 1269909) (lf 680003) (lf 3227907) (lf 1269909)) (node (lf 1302559) (lf 132505178579145) (lf 3408215) (lf 1302559)) (node (lf 90673421238059478307602444) (lf 140202833862815) (lf 94568469331996) (lf 90673421238059478307602444)) (node (lf 1548349) (lf 69826572574823) (lf 16107044931) (lf 1548349))) (node (node (lf 10671562903) (lf 1646665) (lf 3211543) (lf 10671562903)) (node (lf 14966841503) (lf 1540282755446358086) (lf 3244399) (lf 14966841503)) (node (lf 16040452263) (lf 9445746397716005191888) (lf 11543273516) (lf 16040452263)) (node (lf 103916399599773) (lf 132507192107185) (lf 15436734566) (lf 103916399599773))))) (node (node (node (node (lf 4630618117) (lf 1564735) (lf 9445818464107209818288) (lf 15033172052)) (node (lf 12282224791) (lf 972891882211819716) (lf 3490073) (lf 12282224791)) (node (lf 87045020344130017658339344) (lf 119311441649815) (lf 3359091) (lf 87045020344130017658339344)) (node (lf 11216124835161333678096) (lf 9445746396616225063072) (lf 11543543852) (lf 11216124835161333678096))) (node (node (lf 95118293082253) (lf 140200686117023) (lf 1711436586065690684) (lf 139653010145376)) (node (lf 972865490711117960) (lf 7315529805) (lf 3359035) (lf 972865490711117960)) (node (lf 123708011454609) (lf 122060556427418) (lf 3408255) (lf 123708011454609)) (node (lf 3959840803) (lf 843877) (lf 131953610063926) (lf 3959840803))) (node (node (lf 5436088337) (lf 141300197744829) (lf 1153061708313116862) (lf 5436088337)) (node (lf 33537319477269) (lf 909391) (lf 3178833) (lf 33537319477269)) (node (lf 11812520072) (lf 123160135041180) (lf 105563317338136) (lf 11812520072)) (node (lf 532505) (lf 68727060930661) (lf 13893107776) (lf 532505))) (node (node (lf 46730922074117) (lf 55531042086981) (lf 3350935) (lf 46730922074117)) (node (lf 6375596059) (lf 132506252353681) (lf 3293535) (lf 6375596059)) (node (lf 8707709976289488486564) (lf 1585320401457348688) (lf 10469670940) (lf 8707709976289488486564)) (node (lf 68723570860077) (lf 132507192058031) (lf 13422592072) (lf 68723570860077)))) (node (node (node (lf 319495) (lf 69823216705583) (lf 1007667) (lf 1015892)) (node (lf 1677910037) (lf 972891882211819656) (lf 3326235) (lf 1677910037)) (node (lf 106113677910169) (lf 118761685827734) (lf 3449251) (lf 106113677910169)) (node (lf 16174686383) (lf 6778560549) (lf 139649520484396) (lf 16174686383))) (node (node (lf 112161730035853) (lf 140200551833775) (lf 2089087) (lf 17046683748)) (node (lf 1270064574955225115) (lf 14027432133) (lf 3178821) (lf 1270064574955225115)) (node (lf 1368103) (lf 68725987057749) (lf 12214255623) (lf 1368103)) (node (lf 1499191) (lf 925797) (lf 12482797626) (lf 1499191))) (node (node (lf 10805715081) (lf 869299194305052832) (lf 141304358772929) (lf 10805715081)) (node (lf 85837127663781805736230924) (lf 1958095) (lf 3195219) (lf 85837127663781805736230924)) (node (lf 58826892337187) (lf 69825498701911) (lf 117657945423896) (lf 58826892337187)) (node (lf 94905178124558541550600218) (lf 110016382146554406048989228) (lf 12885721152) (lf 94905178124558541550600218))) (node (node (lf 1253525) (lf 1671365) (lf 3162383) (lf 1253525)) (node (lf 10805829783) (lf 12470404365078758056002) (lf 3440993) (lf 10805829783)) (node (lf 7449468971) (lf 123710025212121) (lf 126454307012636) (lf 7449468971)) (node (lf 68723839311901) (lf 8855513644349823500462) (lf 139651399532616) (lf 68723839311901)))) (node (node (node (lf 10268844169) (lf 106115691405495) (lf 8523849851) (lf 126458199326806)) (node (lf 119307817394327) (lf 876623) (lf 3227943) (lf 119307817394327)) (node (lf 106113677893785) (lf 119311441666201) (lf 3391869) (lf 106113677893785)) (node (lf 16174686381) (lf 7449927751) (lf 109963377180726) (lf 16174686381))) (node (node (lf 9961593105864873607174) (lf 9371806279240076607646) (lf 1720444884831944766) (lf 16107143280)) (node (lf 12550643867) (lf 15906480325) (lf 3227975) (lf 12550643867)) (node (lf 15503646887) (lf 68725718556749) (lf 14362001415) (lf 15503646887)) (node (lf 11437260579116744491030) (lf 7449960491) (lf 123157785346106) (lf 11437260579116744491030))) (node (node (lf 14027071633) (lf 1153027620096835744) (lf 141303352131776) (lf 14027071633)) (node (lf 8117414157133615939732) (lf 53331750395921) (lf 3490133) (lf 8117414157133615939732)) (node (lf 1417261) (lf 140202833862875) (lf 131951596797976) (lf 1417261)) (node (lf 104466222637210) (lf 130307833036972) (lf 139650862661696) (lf 104466222637210))) (node (node (lf 10256632915856673923078) (lf 117661570236615) (lf 3293455) (lf 10256632915856673923078)) (node (lf 14966579355) (lf 1531270608053633044) (lf 3424613) (lf 14966579355)) (node (lf 11745452199) (lf 141302345474265) (lf 100067101294636) (lf 11745452199)) (node (lf 106115557187741) (lf 7584194641) (lf 819279) (lf 106115557187741)))) (node (node (node (lf 109961364504713) (lf 106115691372719) (lf 8523833435) (lf 15033204832)) (node (lf 720660063086346376) (lf 1925339) (lf 3359031) (lf 720660063086346376)) (node (lf 123708011454621) (lf 6107586587) (lf 3506557) (lf 123708011454621)) (node (lf 16174817457) (lf 130857387475110) (lf 117659958689846) (lf 16174817457))) (node (node (lf 1695903) (lf 4362575905) (lf 140203773386943) (lf 1695903)) (node (lf 14698373275) (lf 15906480269) (lf 3293515) (lf 14698373275)) (node (lf 11879620745) (lf 123709890863261) (lf 85772107743256) (lf 11879620745)) (node (lf 12282282134) (lf 130857723322538) (lf 12483264570) (lf 12282282134))) (node (node (lf 1269911) (lf 811075) (lf 3252619) (lf 1269911)) (node (lf 2214846487) (lf 132506252353741) (lf 3424599) (lf 2214846487)) (node (lf 95119232770189) (lf 140202699612375) (lf 100066027552796) (lf 95119232770189)) (node (lf 35738222026797) (lf 110620845065368920025317422) (lf 13422420040) (lf 35738222026797))) (node (node (lf 12282175639) (lf 44535120453701) (lf 3227927) (lf 12282175639)) (node (lf 1318945) (lf 1540282755446358038) (lf 3285391) (lf 1318945)) (node (lf 16040583343) (lf 8302034753247350751392) (lf 109962706092076) (lf 16040583343)) (node (lf 12953559213) (lf 132507057660081) (lf 16107044943) (lf 12953559213))))) (node (node (node (node (lf 4630683653) (lf 69823350956087) (lf 1153054011731607728) (lf 819284)) (node (lf 14429905047) (lf 7969930299079227113608) (lf 3195163) (lf 14429905047)) (node (lf 88521357631641) (lf 122609976533143) (lf 3391859) (lf 88521357631641)) (node (lf 11879702701) (lf 106993846205060452603936802) (lf 126455380754476) (lf 11879702701))) (node (node (lf 112711552966797) (lf 105015911309487) (lf 1711436586065559612) (lf 15435874404)) (node (lf 1269787) (lf 5436448781) (lf 3350935) (lf 1269787)) (node (lf 8264866511433774596240) (lf 1810525) (lf 3441023) (lf 8264866511433774596240)) (node (lf 1548453) (lf 6913040457) (lf 12214829110) (lf 1548453))) (node (node (lf 9731940489) (lf 141300197744817) (lf 140203706269886) (lf 9731940489)) (node (lf 51131384602653) (lf 1712335) (lf 3244369) (lf 51131384602653)) (node (lf 11812503688) (lf 1826911) (lf 109961363914776) (lf 11812503688)) (node (lf 171528109342744) (lf 68727060930605) (lf 12885590080) (lf 171528109342744))) (node (node (lf 46731190509573) (lf 55531042021381) (lf 3514795) (lf 46731190509573)) (node (lf 4228112407) (lf 8265082710607389065360) (lf 3318163) (lf 4228112407)) (node (lf 8707709976289488486540) (lf 1585320401457348640) (lf 117658213859356) (lf 8707709976289488486540)) (node (lf 68723570860061) (lf 140203907735727) (lf 126457259802696) (lf 68723570860061)))) (node (node (node (lf 581639) (lf 69823216705567) (lf 811091) (lf 17046683732)) (node (lf 2214797335) (lf 972891882211803272) (lf 3522845) (lf 2214797335)) (node (lf 123705863954585) (lf 122060220711062) (lf 3187075) (lf 123705863954585)) (node (lf 132504104607919) (lf 13134568224772871192612) (lf 102266795671606) (lf 132504104607919))) (node (node (lf 647185) (lf 140200551833759) (lf 69827243663423) (lf 131956831289446)) (node (lf 1270064576834289691) (lf 15906513101) (lf 3195205) (lf 1270064576834289691)) (node (lf 10847144907794593103878) (lf 53332555767837) (lf 12885426183) (lf 10847144907794593103878)) (node (lf 4228309043) (lf 827465) (lf 109963645616186) (lf 4228309043))) (node (node (lf 11879456905) (lf 1153027620231151792) (lf 141303419248833) (lf 11879456905)) (node (lf 88521223348365) (lf 1712209) (lf 3375445) (lf 88521223348365)) (node (lf 58827831877675) (lf 53332690001951) (lf 123155503644696) (lf 58827831877675)) (node (lf 94905178124557991190806554) (lf 132507057873069) (lf 126456722931776) (lf 94905178124557991190806554))) (node (node (lf 1286293) (lf 1630279) (lf 3211535) (lf 1286293)) (node (lf 12819112095) (lf 46734814781461) (lf 3490145) (lf 12819112095)) (node (lf 7449600047) (lf 123710025212113) (lf 131951865233436) (lf 7449600047)) (node (lf 68723570745373) (lf 9372022478413690945710) (lf 688207) (lf 68723570745373)))) (node (node (node (lf 110511187435657) (lf 106115691405487) (lf 8389615723) (lf 131955757547606)) (node (lf 88520954912905) (lf 12175328519692063703106) (lf 3522861) (lf 88520954912905)) (node (lf 123705863938201) (lf 123709622395033) (lf 3416479) (lf 123705863938201)) (node (lf 106114751766673) (lf 131407143297191) (lf 12214460470) (lf 106114751766673))) (node (node (lf 1302673) (lf 1581121) (lf 1720444884026638398) (lf 139654083887216)) (node (lf 14698127515) (lf 13758931085) (lf 3293511) (lf 14698127515)) (node (lf 126456052433063) (lf 51132995575837) (lf 819207) (lf 126456052433063)) (node (lf 104465886920854) (lf 16040960235) (lf 12483067962) (lf 104465886920854))) (node (node (lf 7674638256168252833928) (lf 565315) (lf 3187075) (lf 7674638256168252833928)) (node (lf 8117414157133615939724) (lf 62128917192721) (lf 3539285) (lf 8117414157133615939724)) (node (lf 90673421238059478307651620) (lf 140202833862871) (lf 10201563160) (lf 90673421238059478307651620)) (node (lf 103366643761306) (lf 131957301805228) (lf 819267) (lf 103366643761306))) (node (node (lf 10256777031044749778950) (lf 126457663258823) (lf 3326223) (lf 10256777031044749778950)) (node (lf 12819095703) (lf 1531274456545656852) (lf 3309933) (lf 12819095703)) (node (lf 12819226795) (lf 123709890896033) (lf 102266124582956) (lf 12819226795)) (node (lf 12685107373) (lf 141303419363565) (lf 1695844) (lf 12685107373)))) (node (node (node (lf 24740957921293) (lf 106115691372703) (lf 8523833403) (lf 126458870415456)) (node (lf 972865490711134356) (lf 128657491869900) (lf 3424567) (lf 972865490711134356)) (node (lf 106113677861009) (lf 104576584825608357357961242) (lf 3539325) (lf 106113677861009)) (node (lf 16174686353) (lf 15503769766) (lf 123157516910646) (lf 16174686353))) (node (node (lf 113261375897744) (lf 11806208975238779502624) (lf 140754603065566) (lf 113261375897744)) (node (lf 981886983952629915) (lf 663631) (lf 3342667) (lf 981886983952629915)) (node (lf 96768164659336) (lf 123160135155916) (lf 94568200896536) (lf 96768164659336)) (node (lf 104465886920854) (lf 1941613) (lf 12885450816) (lf 104465886920854))) (node (node (lf 10335994004) (lf 1613893) (lf 3260675) (lf 10335994004)) (node (lf 4228128799) (lf 132506252353737) (lf 3490135) (lf 4228128799)) (node (lf 130304812884133) (lf 9371954918371161129118) (lf 102265050841116) (lf 130304812884133)) (node (lf 35738222026781) (lf 132507192090855) (lf 13422461000) (lf 35738222026781))) (node (node (lf 14429659287) (lf 5436416071) (lf 3277079) (lf 14429659287)) (node (lf 53328528777241) (lf 1540278906820018198) (lf 3309935) (lf 53328528777241)) (node (lf 1450033) (lf 9445746397716005191840) (lf 11543412780) (lf 1450033)) (node (lf 12953559197) (lf 1153054011731837136) (lf 1015887) (lf 12953559197))))) (node (node (node (node (lf 73735) (lf 34638576148527) (lf 1153054011597390000) (lf 15435874388)) (node (lf 118209782210711) (lf 936859236700815496) (lf 3244315) (lf 118209782210711)) (node (lf 106113677910173) (lf 122060287959238) (lf 3424627) (lf 106113677910173)) (node (lf 106114751783085) (lf 6778806341) (lf 131952938975276) (lf 106114751783085))) (node (node (lf 112160656195725) (lf 140200551866551) (lf 14020088513050138345532) (lf 16107044964)) (node (lf 32437673631771) (lf 7315497029) (lf 3522881) (lf 32437673631771)) (node (lf 1351717) (lf 53332555817045) (lf 3506559) (lf 1351717)) (node (lf 1351829) (lf 925799) (lf 139650191573046) (lf 1351829))) (node (node (lf 10805715085) (lf 141300197744801) (lf 141304358904033) (lf 10805715085)) (node (lf 51131384569877) (lf 1695943) (lf 3260753) (lf 51131384569877)) (node (lf 32438747504683) (lf 53332690034775) (lf 10201194520) (lf 32438747504683)) (node (lf 94905178124558541550665770) (lf 68726792429613) (lf 117660629778496) (lf 94905178124558541550665770))) (node (node (lf 1243008891927830532) (lf 97926681079912863791333380) (lf 3547567) (lf 1243008891927830532)) (node (lf 6375596055) (lf 5839167571) (lf 3375457) (lf 6375596055)) (node (lf 8707709976289488437388) (lf 1585320401457250336) (lf 123155772080156) (lf 8707709976289488437388)) (node (lf 35738221912093) (lf 140203773485287) (lf 131954818023496) (lf 35738221912093)))) (node (node (node (lf 1122313) (lf 69823216672815) (lf 679987) (lf 123159664394326)) (node (lf 2214797333) (lf 647245) (lf 3178785) (lf 2214797333)) (node (lf 123708011454623) (lf 123709622509769) (lf 3219847) (lf 123708011454623)) (node (lf 12953460909) (lf 1892455) (lf 105565330604086) (lf 12953460909))) (node (node (lf 647199) (lf 7084410014100092207262) (lf 1720444884832075870) (lf 15436054630)) (node (lf 10671595675) (lf 14027432077) (lf 3227973) (lf 10671595675)) (node (lf 12282355879) (lf 68725987057741) (lf 13422362631) (lf 12282355879)) (node (lf 3691405335) (lf 925769) (lf 12482936890) (lf 3691405335))) (node (node (lf 14026940553) (lf 1153027620231151776) (lf 141304291786976) (lf 14026940553)) (node (lf 121506572181645) (lf 53331750395977) (lf 3391829) (lf 121506572181645)) (node (lf 128654538801323) (lf 69825498701855) (lf 10201366552) (lf 128654538801323)) (node (lf 105015911211163) (lf 132507057627309) (lf 131954281152576) (lf 105015911211163))) (node (node (lf 10537345173) (lf 98531217785703672605851654) (lf 3244303) (lf 10537345173)) (node (lf 14966595743) (lf 1531274456545771588) (lf 3514795) (lf 14966595743)) (node (lf 11879702695) (lf 123710025212065) (lf 10469998620) (lf 11879702695)) (node (lf 12953559227) (lf 1974385) (lf 1695828) (lf 12953559227)))) (node (node (node (lf 13490069641) (lf 106115691405471) (lf 8389615707) (lf 14362312790)) (node (lf 119307280490633) (lf 1794253) (lf 3178801) (lf 119307280490633)) (node (lf 106113677893777) (lf 123159866687688) (lf 3441021) (lf 106113677893777)) (node (lf 132504104607917) (lf 15973802182) (lf 13893025846) (lf 132504104607917))) (node (node (lf 1433745) (lf 4362592317) (lf 141304358887615) (lf 17046683772)) (node (lf 120409073885339) (lf 15906611405) (lf 3162443) (lf 120409073885339)) (node (lf 11879637157) (lf 68725718556701) (lf 15435874311) (lf 11879637157)) (node (lf 12752183462) (lf 15906726059) (lf 126456320278586) (lf 12752183462))) (node (node (lf 1237141) (lf 581699) (lf 3195139) (lf 1237141)) (node (lf 8117414157133615890572) (lf 101553901283135817486237712) (lf 3359063) (lf 8117414157133615890572)) (node (lf 90673421238057828838834188) (lf 123710025162911) (lf 139648178307096) (lf 90673421238057828838834188)) (node (lf 104466155389082) (lf 1957999) (lf 15435874371) (lf 104466155389082))) (node (node (lf 10256777044239291965446) (lf 126458200178887) (lf 3277077) (lf 10256777044239291965446)) (node (lf 14966579351) (lf 1761367) (lf 3211631) (lf 14966579351)) (node (lf 12819226791) (lf 141302345474209) (lf 105564659515436) (lf 12819226791)) (node (lf 12685107357) (lf 132507192107217) (lf 15435874383) (lf 12685107357)))) (node (node (node (lf 24740957888517) (lf 140200686117047) (lf 8255135803) (lf 131956428636256)) (node (lf 972861642219094152) (lf 5436448837) (lf 3506487) (lf 972861642219094152)) (node (lf 123705863905425) (lf 14967087323) (lf 3359103) (lf 123705863905425)) (node (lf 132504104607889) (lf 130857387475110) (lf 12214632502) (lf 132504104607889))) (node (node (lf 1187857) (lf 106115691421873) (lf 140754603065534) (lf 1187857)) (node (lf 1286173) (lf 647239) (lf 3457357) (lf 1286173)) (node (lf 11812520100) (lf 123160135155868) (lf 100065759117336) (lf 11812520100)) (node (lf 532535) (lf 68726792478821) (lf 109964048269376) (lf 532535))) (node (node (lf 1220629) (lf 46734412161093) (lf 3318163) (lf 1220629)) (node (lf 6375612447) (lf 123709085524113) (lf 3359067) (lf 6375612447)) (node (lf 130303739076749) (lf 9371950412022486253726) (lf 105563585773596) (lf 130303739076749)) (node (lf 68723839311931) (lf 140203907735787) (lf 117661166649416) (lf 68723839311931))) (node (node (lf 100615985504407) (lf 5436416069) (lf 3293463) (lf 100615985504407)) (node (lf 53328528777233) (lf 1540282755446259734) (lf 3342703) (lf 53328528777233)) (node (lf 35737416622125) (lf 9445746397716005126304) (lf 117659287601196) (lf 35737416622125)) (node (lf 12684992669) (lf 1153054011731837104) (lf 17046683727) (lf 12684992669))))))
set_option maxRecDepth 524288 in
private def p2292490 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x15760fe855c8bdf0d2c21744e389ae147c17c84e3085d145603083370a2a142a2e1c19703f6094a245c48b09791486324842481bf02a406f45158a2e134417a450f8a2e134417740e780da15aa06dc0db01ce0d92286c4f706a1142e20c81e50ca913d61ef843c87970824218429587960a5427a450983fa07ec2ac4259857a0b041b1425584b20954177450780be192a282c5f30baa14d433344ef84a613bc127450187ae1c8a27dc5ef05390c9e07f836884b7096c0d08590863b0c9c1b242a185420a7c17a42a7854e0bd2062c0c505e1037e174832706920c7206ec0dd01be10ca278c2c3058210ba12dc25904b611d2179c2f304ca115a277c21d0d7d1396273836489c709b41eb839688ab0b5c22a84c289bf165c14e44dd885e196417c44cb87b612cc12b44c78b860a72168c2d10ccd13061a28364897f051c32243e787ce0e5a252c0bb03a509de110864c84eb0b1c13b4273858e09ca137c2c704e9095e15f825704dd122e252848a852b139414a403389ca00ca25dc4e509c512d627284b4800313ec00044b989f6131a1c2c5090709124e284849288f7142423d44b38a1212ca175c50f05d512c628786aa88af143c22b445d8a1a1172254c50d0961125625484948823142c208446f8a2a11ba235c4ef08d511ce27784dc85531404154431d8a420c72208c507082111be2828410870b13c41c2431d89be0c72175c4cb05d50aa625f82a888d71304154429589760a52019c47300651176235803287b711bc019400188ba000201dc2c30971004601d869c800f001c008412d875a1902039c00900e5002e005812c85d70964175438584b60e1216bc2bd05ad099e12a826686a30b0c1ed42e585820d42137c00d04dd01de004807680eb002403a4171859605c2164c2c90d950b1616282e48e5305cc09a43eb85960faa1aec2c906b90d7e164835e87db0b2c1f640f3859203ca393c21f08920942392c6e108491c8e1388396851309c4144447188e200ca22bc4570001128e29084a2890f02140dc44758a4211d222cc0ab0002116424344b9852a0f6c25c850f09ed19463288706810f021c0dc47218dba109238fc3150e3b0064051471b84e21732247c44907c20ffa13dc36304f60be2081c033020611ac286848e8e3300dc01a82328e2f0f9c21f471588261092238c4fb08e11c4e1f08404868302fc1a0471185ce0bc2350c1b9036e01fc350470f80f6026a386c12f036d19761eb865c8e17087410d803c8d0706643414709845608b401e470780260152342c38705dd134e269868508511c16212840905dd1c0e136870185ce0bf237fc3c7078a189a1f4c29b06790d0e09883e907310cfe1a18297067d1bf605980d28df704c41f183988df3067437bc01702851bd62098432895f142425746f38b9e0eac2e546f1826612b600c81428923040c256850f09211bbe1f083968ddb1064375c331084912f625e8294891b06ec0dc817709191ba6184828106191b9e37186b108491b960fe81a88513006414446e386560bc2370c40905e11b7e21386dd8d620bc20c3c195030e00f2241c685090511b623680328db70b6420346d9826606da36bc08503751b5617382ee8da702040dc4653821a194a368c0810375135e29084d68d9f084c0e946cd823a066412846cb81de1b26028803c8d8f1b042b046578cae128a362c3a30ad11b0e0c5803c8d830eb42b446bf833e063401e46bd85c200f225bc07d061105c602881710079115622a84b705291aee209842281e703cc190835c8d730b9c17d46b7883a071a205c40b08651ad61f2818b08091ace08981150b911ac628b84d18a161342357c189049605dc0a146ad84e20c32355c4b90529076e0ed85ba842f085410b46a9869610ca34ec0e903a60754076869c8d4f089c0dc46a58a3e1442351c221044600f2350c12f00791a7e0c581428d3b05d401e469b8252064c0a24699845a06e234bc13302811a562098693878e108a348c06b01351a3e20c84248d1b04a40fd847e8d17087c21f468982c2058c15d8026842f085c01e4687831e04a40a241b5825e06d2342c4ef0a351236076803c836b086c0da446788ce1232341c18900791a0610c81d288ff01ac0d4445f88be11fa33fc28b05120aac135467d84e20e7233dc32d05e9121628784848cf3063c094813c8cef19dc0c781930b9d19de2bb819b0b0d19d609485828ce70b7414544f38a1613ca338c5cb0242186a337c19b0b9519b60cd84048cd7147c2734669841210ca333c033052a11b428784b889db13bc276466586ca144e289851509d1198e03d81b88cc31584196810106c9147e290851e8cbf0d2c1b2465d868a10ba24ec50b0939196e099839c8cb3149426dc50b09b5140e20884250a06195e29085108cab0cdc2124653823e00f2326c21f0c99194615c802a88eb140c20844698336042c128401180660044235850d08d1118e019846308e9193e19883648c9b088c0cd803d0026190a325c25d05e5119623284d28c931454289449b8a42126a323c07b03751916000803308ae143c236445b8002116622d8458894f119c25344cf8a2a133a321c1350285118620c842283f30a5425e800108c611820e7c19307fd05960fc81cf02c919061d181330bc918fe09981428c7b18ec31283a70c4d18ee1d583a30c5918e62cf83ab0b45) (q (ReplayFast.packedGroup 6 0xab42e3831700d617141738019069606ac044809b01f610d42af832d06ca139c17c84d70d7203940e2807308be128221ac0190e8d0ab63a985cd06260ea42df40f380f61d4c079877d00320ab430986070e8e15ac21a862e855b03cc156834b07461842156c01907461d1c30882ad0c16158c209875e855b18a4209832b055a05b23a3c06f0e8e026a3bec0f3062d1dee33085e50eeb0eb4312466187520e8c2f140f38ea60c4c0dc826f01e619841a286dc8cc3080c33086070ee70ea42ee46618cc215ac080832d0cd6104c31746618ee6149c27683a90cc11dce37a83a90bd103ce03780f28ddb004c088809a886b07ac0b64105820a1bb217cc4e709ae147c17c83930869031606283648ed30d2c3afc10103d61d2a3aec34b0819132e15f84ca8a67002400687010a651d4e0998646893f0b9c2918527099e11cc24f474782220fa2079c08500ba03cc36e474185c21c4a03fc07f0d3106f609981bd02851cc608e810b00791c661e1858286b70d6c21e470b80fa027a384c01300791bb6088803c8d7f01a404d46bd8a0218fa358c4b308f912ae00a803c8953095c25484aa8d571be401e46a384da1d7a350c50f0e291a0e34186270d170eb42f34683875e0eac2f1465d87c20ff20b8c1710d15057e1f0839882b7057c0ad40d782be035a329c15f0d050f6e0af83da81d3057c07441bd82be06f2322c15f0ea517e60af87748beb057c35e459782be1d02280c15f0c8913be0af84ee853b057c14e418782be061a26fc15f0e1512ce0af8708891b057c351447d82be1a821f4c15f09190f660af86be864f057c329421782be085a13bc15f04ed00f60af803c85f70d2c17d42d585aa0c9a063c05f0351006e00d813c8187031c06183648777044c12540c581860312165c6b108410b1e03786e4855b08ec11b866a853301ec04f415f858e0b2c1cb815f0be9089609481a883e7049c0d4416586961aa43988364826b0e3c09a415f874617e20adc1f30d56085c3b940d78ede089401e40d58c6a18cc05bc4130d5100a614c83e88047008c2cb874108fa167a012c405055a0ffa011c029032e092c0128029032e0f642cb8217004603540b280b7079e0f3426f40258052065c1ec85970966092c38c806d0b2e035c06986e5004a03c40ad815f007a05ec05a83bb09bd00a62cb80290a0117be0a381ca805300a41ec806d01a6067c215824b01661c62238c32b05e90abe0cd824a805301b41ec80d701a600a415d82af015e165c35f803d049605ec200402987b200a406b43d988e2113408d806d067617bc2cb86bf032e067c1ec824e8bdf11c408d844d04a511c62cb84710a03169c259c4490ed20f6c08386be88fb1bec1d185a088e316742d28413064a165c39f859f033611c421085110a3e0e8c2d083ad0df6164c3a0824b04061aa421885010b3511c6094859f078e15ca1edc253049e067c35143d981e200a406843d5899e19243a343d18ef6074a03bc47108fa01da13dc013013505b61958413084a144428f85ef09ae0b9c1a582f90a2e1344177851b09da09ec354816d0d720394161800906ca0d8c02183db0966095c14f845d09860f6416b42d187a20a641ea42bd857a0b42289c1eb0a2507360d181cc883f079437640df883e037a008c0350021073620c81490399190618a8640894b0cdc32e40bb81760a6c252875d03a91dee0ea8215029d1de60cc874e8eef084c0db467d826619f23bac70b010e00f2112c12f044a06da367c6cf00b606e23b9c24d049e06243a047578eae148a3b8c26f0db91dbe0dd80f5036d1db6209842e858b0ffc20282ad00a60b123b5c227087d1da6129824d04421d023b3c2e7066e018436f43018dde0f8413983010879144e19881010a251c1626786490e091d9607e83310a270da428984288ec704bc11581b68cbb106436f430784e21c8c32e83068d3b0acc203408b8696022a269c0570371023e030833709a60bc2046c061066e1c82045c2e70116023c046869d0dc508e611c866481170cac1b284e709d2135c26786b901161c423b0c2b304d51d7e1eb839a8d3b1a7435c475d82ea053a1c6c21304990bb6210851709e60e3417685028eb70d2c26b851f0d7206c435447538e161d4a3acc1ff03511d4e3a9803c8907120c04843ed876a0fb23abc6490d291d560d0820903651d4e04181b88ea300640a2474f802e05123a6c3370e21013609f804d02811d2e19886648dd7104c37546c981fa0d2c32740e981d21b223a4c1e103911d1e3708420837b06640c4870b007a01fc0de4161814603ac04f415182ce05841e681508e83045c3a043dd87ba1c8a3a2c19b027d1d0e1ee83988e83041c01e473f80da06a239ec44d05ba101235ec7130e721af239dc11304a505c610f824f049a1cbc0b8473987c210f407c843e8e6f005c14347358aea0f1c2da466b886619ac1b2473380c6115a398c20301f6092a397c0eb03711b9e173832b0dcd199633284248e5b016c069472b826609d236ec0850619127e276827b05dd0e7e1f0839e893b0ac413542fb893e1274239852505f51b2e09981ba8d87028402b80a2881b0b9c17c42d185aa0b42204c40d07190bee17d84090d511aae08b819904a51a7626784d88c9b163420c85a48823104428b464b80c20cdc36e850a82e705cc0a74645833a1b0a320c2dd0519) (ReplayFast.packedGroup 6 0x145c05284a30a3e13440e681c9039610c420783b3028e0d4417984f68403181c19b80770966148c243821f0c62080c26f86f50ef20d143b840e9810206ec21a8313025a189203bc5cd0386154407480770c3a1d8c3588327002604f6035870e81d317340e186310942173203bc5cd06c203a403b860681d318c42e68489098a18bc2e681eb06621ac400980e9024e04a431285850c0e0f1c14c84290a26145c166823b04ba1dec133828681d31ac400980350ec602fc14b806b00f606a4353805d0136080405e80e905360c8409e83eb08790a5e2e681c30aa21ac4009829706c2114c0ce813d097e01ec3538200827b189409484bd025a04f214bc5cd038615441b08453052e13162b584bf80de12ba14bc62f0c4a070c2a880bf0d6200d40ce806b044a16141e3851300f6198c02e82cd0d4e10dc05e8297080112be03d86ed0d6112260e185508903072432b842284cf0c4c13a4005800a099a0a0c01902810ad615a826a88cb01f418543cb84a6093408e8216878b10740e486b7014e12fa181c757016d0b1612682530e6205ec16242a5883a0f2a150c3370842146c030846505e907de20c847481c713ac32f40ad83ee157a048c3c5008307b4214400f81fa0cdc03085c10b7a12cc27483690c9e003c26a84d108ce145c24480cb0a16196421280e3054a1054056400f80c20cdc17a80fd0dc2109428e84670196000c25984e906d2010412e86f30b8e0a841668481038209fc2c785bf001e1b2c2e683a707460b5c13384af0989003e0388091001e0a3418182868967133c3248724841b08340e480e30865082e0db86f9096505ae10581c702d610c214bc29705360f4a3bec0790d211dd62e585d10aee16a41e384608ed316740df85c883b7076c2e8857703c616a239ac4250852106439a46fd823e1cc403343c3878618121cfc133073d1bce030874c8d370b84203448b84ba0a1a056c48b015917c6076822e85e71ccc17944b985d20bc2244c32d0191103616082bf857e10342f843238a020c8a1dcc4b9091105ce1dc81728cb3105c32c44f183ee1bf2265c4f1082617f20a4c1a302921ada191c01700a9077e37a83450645076e0ef81e903b512862508549099618140df8599075a1bcc2ee45ab87561822265c42b046a019c03b8548897b006434d440b883a029c1a7840b0e910f061e483c10979038619482e90e410026070800884b716ac20e825a84730b0c11c428986260a221edc44907b5003600684ca8e9f047413d474783f60892378c63d0de21a0a0c2c185007919ce03887008cab04a40fa847e89bb17c417382bf05860b0426e46418386128231cc50109a604bc09f4083810602bc02e44d38a021d3c01e44a189a61d1c38d81bf0c721d6403b859f075a1c7c18a80190ce61904138825d09420b9c3b4855b08be104c32a4769822a01bc051463987de18e23a3c4d30e8e1d7e0df85a08eb306fc2d14747837e0e8c2cf471f837e164a38dc1bf0a7d134e269871b0e3e1d4c03b86f30bc91c7e3a987748cab0cdc2878654866b0cd413182ee8e37134c1d480770746178c379c3150daf006414c46a38ad2160c072c12901c919560f5865489a7155426984130de6154409981bb0ede01c438d85530a021b5c09f854b0252153c29e81e90d2a144426b851f0e021a8c218471b8756153a379c3a30a9d196619484248a4302e401e44d389a61484102807700d6167c1d185a10c720eb437d8593064e1c7a290c4d30406198a269c2050a7e080c0db854f02660e8c2a8431b863602b211bc4d3035101de03b842b046a019c0e1854c80ef10ac11a82368013002403b44f38cb2102a184c085061108de0e180670aaa0cac0df82370a7e0d2c2a5854f07460eb42a8867d0a891026204842088ef0ba4055441b88360d2421940e580de1d62033c0670ba603940df85a680cf019c2e480e5037e1672033c0e500ce0b4e2cc81bf0b89019e03381d901ca11dc2e8816d0b8e0af418982d2857b0af42df447783b2117c23b81bf0656148223bc1d908be05b423b8313094306fc2cd4477837e11da22fc1bf0b49102628b823b89e6134420482ee80cf039422f80670476174437982bd0b7e172c250857703da1c6c0b685c68e37104c0f686eb0a220e8c28f83070b991bce2e8832b0826157c03781a90b9604a42bb83c708420e8c1d685110b9a16fc28f875b060e171a11dc45f037e019e2c785a508261bcc2ad875f0476019a379c5a5065601bc0d481290ae607a4290c16d0b3608ec11b445f88be14840df85d1057a16fc18980190b8e1bcc0b681ed0d3615da290c58f00ce0c4c23bc593075a167a22fc4770a4217442af8413065601bc0d485cb025215dc1e38421075a14442df875b08bd14860df8476894304a423f44778b1e16942ad806f035204a42b9859f03d205b42cd83ad0626164a169c0190b9619fc1d1871a857b0eb42e5423b868a12da11cc2bd06a200ec27f82d308c5077e2c481df0ae908de209823b046e08e211dc4130dea19ac291823b0a41019e2d2859b08261da2000c00108ee019a130c58304c215ea22fc3130b8d039622f801301ca01ac03d83e90139117e072829980d60a6221ac06b05f3020404fc09f013a012c1f442ad859a0da2072c0e50ea618c40e2c3a30c55039607280f38ea618741d1861a81cb01ec07987530b9a))) (q (ReplayFast.packedGroup 6 0x5aa106c41d041911360ed8774864700d4191444b81da1cba1c7c449071d111e01b86fc86c30d8422743d186c2114218bc361062d04961b08124867b0d8419e438186c2114a1aec36106b90cfe1b0833e80530e04014437b86f600a21bfc37f00510df61be802886f30de40144383870600a208fc11f0051048e091802882130424014410d821a00a2087c10f00510ce619c802886ef0ddc0144121824200a2188c31100510c3e1878028862b0c54014437586ea00a21b8c37100510b8e171802885bf0b7c01442dd85ba00a21b7c36f00510db61b6802886af0d5c014435986b200a21a9c35300510d561aa802885b70b6c014433b867600a21b9c4470051045608a802882330464014436b86d600a2197c44d00510b3e1b98028852f112c014411b823600a212cc32b04b108560cd84ac837b0b3c1978368821707c4085419183e206540838597030e0854126418588920f42079c191030900a607980290c3503ce07984e28053138c0de80288397072c14b402989c600a43b4818f0252186c1d687510bc1138e2a684e30a9a00a40e185c90e8e186c02b8581874614da0a8c04702a111a60c781fb049906f61d183ad037a1782014c0290a9a11a40e185c889c707042ce44698c360e8c271859d08d2159e29b85f507360214139448988921222271c02903821532234c61f0756186a1edc3a7026613ac02684de8053186c01483db01e507de0d081f687b70e8c1d683ab0bc2187c00c84490336050c2718131091a11a401e40f381e61da21e8c3db049a047424643cb83de0f2a033c19b079500a62c0862100ce08d430185670d6607f403785f703c616cc05983d10052034a2fbc6210c46019c301856700de07f430d85810d2a145c28884d7046a1acc1d685e10c1e0064192872d0bed119618984648c07160431081ed0c46180c30d83370d2a144428b84d70c1f18842c0861b078e180c03383a307560eb430f85e103360f8400c81450e62049c0d3823b0efa028c04d825d007a0c4c038856b0e06183a303c07b00d61d3c26f81b88bef1acc35f41bd803206f21cfc39f09aa006413945f582661be426f84ea8bcb0ab421f42cb866e0b2c379446584e211922ebc2ad0879173605d8232860b0c1405045b7842e074a0e5c4eb0026137a0b7c1cb04950146127816f01d6014401e410b832a0f2c085818685a3054c16845a1842e00f4008824a878b07841e2458587861822011c58f0ab6008c2d140dd869e03741b2456b85c21cda1c7c3e50442110a04ac38f012901de377807682bf057c03b439f873e01da2a8c75300ed14de365807689d71b6403b44e38e8201da26ac6bd00ed131638b8076897f197403b4289851201da0dec1bd00ed12e633e8076891f1ab403b4307860e01da180c30100ed12262fa8076886b1c8c03b43dd87ba01da20bc74300ed102e34b807687db1ce403b43eb89c601da1f3c48f00ed0f8e1f3807687c31bec03b4343868601da1cec71300ed0e6e32d8076826304c403b4395872a01da138c27100ed0e661f18076826704cc03b4397871e1ca21a4c39b00ed0ca61cc8076864f0e7403b42f3872e01da162c38f0c790ab61f0807684eb0e3c13a426f871e09ba14bc63f00ed09de0f7868084cf0ca425c4247838612820ccc199042d0916195868e8403044c00c831301450656129824f032a085a070c41701c107361278253033e085a04ac2e1006e10141f6869a80ef02542e680770ebd063620e8668812b025431683ab0c4902560e6861d031a154404a863103361134090827704a102560e6861d012a07ec2c2862f03de16dc0ec80770b42189410484190d2a144428f819b08620eb41eb873d0bc9073604a862f03fa15ac0c6855103f616140f785b703b201dc2d0841f0a3613b4288851f09460cc41f78419034217dc2eb8537039a18c4104840b0d6e1bd40b58431029a0d241a8823909fe0da407f8462839b066c13b844908d21b34128803d01f60ab435a40e78446194a04ac0770b42070404a85510c4a073410080e70c76094c3988177095a0b12100c12101ce094a0e6c095048a091c03b85510c4a0eb42f280190d5e190a0c4c1890499025631280950aa2063603b81c10b41025630381cd01f601dc08981210e6215ac30e8189065a02542c2847f024e18bc1e381ed0852145c28d823b09da09741b4863d0ef60b340c680190c260c4c1464095823a044c0948747012a1a243948678831b0634126844906ca0d2c31841cd8c4a039c12541cb83a602c432940e7833618ea03bc07701ce16dc0f782130d9d039e073862e836b094c127821d0ca5038e26880e281d31d143bc812f0c89039e07385170a3613b426885110a3e106403b863d0ef6066c0da8551039603a430980770e4e18c40e68203016e10c430e83d70e79073603b87270c6203a4309824b04a207f4226856b0d9218720e5c077036a15440e5812f043606da0e5c0e90c2601dc2cb856b0de6181a0dac07b00d600640da87310135039e20c80e70252161431281e30d25039e073850b0c0d03a6074848681cf01dc2b580e70dc903a631780e90aa2181c03b81cb039a1b940d4856b03b2018410041cd81ce017c0e58077042616dc31781e50401072e0d3862f00ee087c31882130b6e1064101862501d2154430385d70a6e04a42c2808503c61a5402e83ab0a22) (q (ReplayFast.packedGroup 6 0x1d6c266851105de0e2421040b7858610ac00c81a705a6136c29280b701aa0eac31442d386961ae43ae807104da0c9c09887310d21069e00c82c30696066c1f082150ea21cc409581a7013601c435c82fb09e606ca161c1bf03820d2c215860b0a92002c2e2860508261bd41b0852303360f843248731075a177425e87510afa069c18181e3078e07b42d784210ac60c942784277829a051c148404380860d8a10dc32f024209420f8c19b03e20cbc12641f1865e0332024c1330eed01160248045050d034629085b6814b03442ab81c3014a174a0e2c4df0e1a17e2052c0a5075618aa052c635038a02942f541c583e207142fa41f9878e10a20f8c0d10aae07042d341cf865e170a068c0a50bd60064315860d039e134428b81f1062a0eac1d186350396077c25e85a70b1606fc2e987310c6e01ac04d83c70082016c068857080830cb402041f585ba0a320e7c0a50bd607c405285eb062a073c12e80190c560eac1d183890c6a12f40e581df0b4e07d42b8806f020a026c02d80d1037e174a068c10500de07f40cd80d301a2092c15c80f50b9a0cf20fac4bd0b161834189861905ce0c5400c832d0e22017c31b81ed085206fc28885d309ae1cc404d877d00e200f417e826d0ad5073e05285eb0c1a07c40e7863683e3006431583a3075618d40ef806b02c2028c223803c83bf04c434f41cf862a0c4c19586d50c31072e099876f09a902961d6862a810704cc20b406980f601a43768083007901d608c803c804f0d4c2eb400b84ee089400581cf0b89002e013857d0c0a09dc112860b03be15240cd81cb079616642d7800b0c1a0ab40c283e7004a0f4c27a83e3098a0d0c24682410912004c180830504e5002e20c81e303420fbc10486950a22126c251851f02d605240e3818d054a08340a683d706a2101427c847b0926002c3aa8075075a0d2c05241df838216642fa81de839f070c0df854909421664306819d80fe14dc040839e812b067404a4195821616620c7c1e308c105d61d686048023093412780110ca5059e1c6824f0896194a0a8c06b0e15033626f81230369016605481f8808f0934127810f0ca5009e305802700b2011c06681510b0903362e280270b0a03340238163825204cc0c9813e819b033430481c30a9212f43b940cd8786009a052c2dd0bb9011e2cc81bf0b8a07ec01383bd025211a40c7804704a5009e13b80270b8a02940e18549097a177406684a10c1903361d482ad039d009e0ca80a50586009c304404782ce058c0238174804f065c0fd81290e8e059c2e18047019a009a0cac2c3032905d60768174832b02943048605075a17740c986da814b029430540c7825207ec39f40a584ee02942cc81950c1a031c2e286050386152425e81df875a17720cac059032a05460c9812903f613bc23484df043605420cac2470b8902960c980a506121832052c35b014a07042a484a10b8a04842e140a580b216bc052856301ca042e0e08548814b08240d080bf03ca107c19f844f0a22029428f81de80b301642e2810b0a9201642e28195038216620cac21303ea0654126844b030d016602c81f084ef16ac30242258746181202cc0590882086411382d280b3016411283790ed60b4a112c5c503e3091c30640598c1601642344191821e048c01e405980b209dc30680f9030e080c1a281f5082606540f8819101f6158c198866a80b301640fa8224873706fc2cc4379887604a40fa81d300b206a2145c2dd05150d6e1e783cd09f50c260df81c10b8a15240fd818482eb05d401e42d9880e10dc20042c98a0210120f8c1f1032a0934091821685870eac30242c186420d7215fc32f0246043c22842b1896a13f2016c02d07890a560168454852700b41e041f9805a07e2004c02d0011040e0168102852300b4333428f805a0a52142c02d09610966016846282e300b42364033805a00ca0afc02d08b9001e016800680ef0b7c1424031849e094c10e8186805f14f40e18576805b01dc1498291051e00c4017802d07461412063c1fb02e101de2f98077075617ea03bc5f300ee0eb42ed407780ee0c242f685fd05820b0c16c82dd04b2139c26b851f081a1db41ee835b0bfd01de2f685fd00ee12042ed80c70bfe104c26584dd0a4e0a0c2768258818f0c241ce83ed0a0101de03b825d02be17f42f6832b04b213a4267870505ea0764063415f84d617cc18485ed0bfa0ac415983fd080e0ab41cc85ff082613741d685db061e057a03bc5f3061217b42fe82c105860eb42ed83ab0bf601dc1358761055612fc20385ff082610bc29384ed09ba0964138830f027619fa0afc38305920de203bc5f3075a176c2f685fd02be0b7412c84e709ae147c20684cb04e201dc2ff415f861217b4160839b057e136c29284cb0bfe0e7409b815e873717cc1d685db04e20a242a381c107361652141c271061e0a0a184c29305220a3c018802f005a0c242718596861312042ed85fd0bda096427384d70a3e103426585ff0b3a17040e181bf0a8e1654369831308720c222cec5ed0bfa0964273851f099617fc1498291051e00c4017802d0892165e2fd83ab0a09153618884b689c717b41b9832f0bfe19042e0448185260a441478031005e00b41d685048273101409c834886b70ab41ad829c88a70b742034451807a0f641cc8404889f1064240416b883a) (ReplayFast.packedGroup 6 0x8041214045846a19dc2c3802f00be00b42b980610a7a01542c5804503de0f2c1978005017615fc03e874f00ba085c2d080b9055e07441f0835d072e12dc04c8142808b00bc030853d046a15d4022850a80ab00bc030853d066e08d433b8587089206141e581d90e6a011628884d7008900be0168573005e015419583d509b207040df853d008b15dc2c183ab075a0e8c2c3857b0032077c398806b0efa026c01e807100fa0b84191857f056a1c0c02240e18ca604ec3be405580aa161c1d5858280ab01542c580e1048e15da070c0550b16104c017802d0ae615e40cd832f047e0944129820303b207bc28486bb01c205d42ba83370a22145c29181a1054a063436f84a309a20f5c17386b7041a0bd420283b305ca0b74270857b04be0a1211fc02d048a15ca02ac02d0ae608fc02a82458242090e0e0853c80ab08fc0cd80550afe0b9c1b9802f04a2094c10c81d90a1212942ba423f805a040c2b94055805a15cc02a8103837e15da02ac37306aa00b42b9819b071e06440e082510a7a123418882e300a901de08a832f020500be38c80770b0e08fc29e83bd005a15cc2bc81bf0aee19dc121832f0242095c1e582530af615d40ec850901c2142c28b84d1075a00bc1474243848608fc29e857904c200b42b980050afe104c266851f0b060eb41d1857b06260c1a121c587047e14f401685730b16090c13384d10a2e06fc2bb8677089206141e581d9048a15d2133c2430af20986133802f08e20e2414742438b16161c1b9823f0a7a0ef40168573037e15dc33b812104a212341718406847f00b40e0857280ef0efc2c1402f86660a9a016c02f0af600b41d68674805f00bc016826909d500be135802e806f0cbc127827d049900561738315006e005403b8507014500b62be802f005a080c10f821309be162c2ba841d04c208fc12185090b12142c288851f08620f5c14583db0b0d0a2e202804f02890986017802d042615d42be8589035201ac036853d0ab214541358260805b00b411b405180a2093213ec10f07b100b6017802d09d600bc1d38587033600bc2c481ef0aea15f4284864b07520b9c0a2857b0afe005c0e2426b89be033c3bc8269874619d2067c133019d095e1978452844b0e9c275402f844a00bc12b867500f6160212bc02f0aee070c250858b0b0601fc1d586390b0d08962bd8577048e00bc2c586b100260eb41d4867508150846173834b07d500b6303853c803f007c00e81a10059083e109848684170cbc0c88250812b137c1218094840b0b8419141bb878e1d9a0d8c0fd09061baa08fc133036e033e10e84df0ca61bda03bc03d0956047c03b80a104da19ca02ac11f0026015405181b1019e0e0a05ec019062a0a2a040c0a9014e0a42021c04300d3020429b81bb037201ac09782f9062609bc17c8311010201a402e86dd01e20c8416086a70179010e3238133040a1844021807b0d32083c13486390415083e102804304d60aac159807b037204cc308813705b2082e1d08614840b081402186b1002601ec14c806b01360c5c08f4205840a185430883a10aa1081602186b104161cac2b540438c0e171c0218618836319441c141ad82da18a2016c1490059069e00c8315014105d619b84b2821b047c086803c82b7047c16f802882170dfc1be82dd0631040e037824f04a6034c07883d8818b0b741c140c38186070429d40c3800a06fc035855f02421b1c05bc3150e39010e04484a0800b02dc1088209040a080c1a5842b01860314056810305ce07040d681b10d72136426b84e7000a042c2aa4005899e104c195846f00860d942488004821717442dd856f0226056a081c0c5016e082410282030856042c05685630b5e171400583bb06c2074c05883d8818b02dc104820504060d2c21581b102060cb435c80c509ae17442dd84e703de00441b2836101f60aba081c0b70362030c10782110c160d2c20983310206139c27484d70a3e192417f876d08420ec41f8839304ae0ac41a8410386620d2c02183630206135c28f82ff0eda0e4c00641038826144421083f305460b5c261853102bd030e061810302ea0316198841306960b9c0b6875b099a139c0624103818602dc104820504060d2c2e885bb03de05d419683af0c6606c435c82af09ae03ec27240c38d8209f405b8103044a069c2168209040a02b410182af022602dc1078211040a0d2c0e085290a92155417380c284fb02dc0818225034e10b405b82050ba214b4107821106961714173808b018705b43ad80c2844b040c05b8209040a02b4101834b0856149c23984ed03621ae417f827d06ce03ec15783d10015069e05b8209040a02b4101834b0eda17442dd856f03a602c41ec83bb03821552081c0b704120ebc2dc842b06c20ebc05b82050b9e08240568203002102b608181ef0159040e2ae85a881870cac26684e70dc6010c1b280c30205056e0ad824b03360d82021c04306c902de0d38225016d069e05b83a3034e104c31441a785ce02dc1a586a90a46149c23986b90eba06bc1c8846e816f02dc0d3841301a9069e05b82c305ce0d2c354875b0a46149c26684e708e61ae43ae81af08de069c173849f095200120d3c32b01ab17a41d68628800b0bc41778363070e0a7c00240b785860b9c0df80b70b9603542e840b785860b9c0e080b70a9e155406ac4130656)))) (q (q (ReplayFast.packedGroup 6 0x147c0c683450382150c2e38313096d050e0e0858e80ab015404c4051836e01440dc40e185b61a72065c06101fa032a063c6050746070c2a48551073502ae1b980a4811b1044211407586aa0292008c08d0c4e01ac0c781a90c52181437f832b002210a428884d7075e0e9c2f18465003218440d6807506861cc4070809b049601c421b870104da0bca008c06b0c52063c04681ed03c602642da8113002205bc1b0408d80d608d433880638c4e02dc1d785e2809b0064189815080130a3430881c10b3e00242da81e303ca031c04c4009841e0a32003c28d0a9e00d40f881ab0856181429a85d5035a18440e28007041e16d2003c03f0656104c212851709a2146c27685110a3e037425180030132045c15782030836001c20781a305e21ccc02f806302e2063c22c85ee800f05ac05581c88007104c19584250a3613b4288851f01ba145c268851d08ce128c28a808d00c203f420781750192032c0b580090006001a01ac28d0c0a104c12383ef0a6a17540ec81fd005e07bc04c85b50a160234288851d081e0ba417384a30a3e1254106816b0c22071401f803502be096424b8293030600840938639009a198409940658b3e0a34197860505ce080c0cd825f0a9e01942f182150032050c0bb81dc84bf07042cf4065851a066c1978605051201660ec8629082614d42ea81ef04d207f403b85b50132054c350872103420194288825f0946147c0e38059076610c2148c2e1080109de1cc81770691099e13382d6804305640aa802104ed06760f7819c851f0b74202414385ba02f400c8405072a050a146c2470b950a2609082528103071c3a48147010106c6137830c800f001c0d8427f89f213f422d84bb00ca1c44172426b80be01bc388832d013100060d18000847b134424582ee82eb0cb40ba84e906d209fc17a4027804e02920fcc1150131073600986c28237046c04c419d865e073401b4025804a053a061c1e903f1026604c80c30abe070c29d86c50ada091c2b8819d04d5030e362856d0336030c2b882ad089210142f2848d05c21b1a061c23d0a760a242ad80c30aca1b142b483ad08ca158211ec28904790a2e20983d7073210c4101820a851315b436285f50d8d0a0e1a3831c84fb0394229426b837e156a11ec1c10ab502ae055848502e1073610b8123039908660f681d0837707b40dd406783de019a0d6c1ad0c5507fe021859a83f7070c2a241dd826a050a0edc3a3075600b400a40e381c61c420c4c58f038614fa0b1c1890b9500b60b1802c81e703cc0164031806200b20a9c1530e6906660a981da832f054c226417382a605ca0c9c4bd0059063e3a3802c8177054c05d41878b8600b20bec18700590576343802c8057054c015414f82a60f4a094c153029d047e0ae802c81cb064c0164049825200b2020c1ff005900be0fd802c802b00bc2a982c5002a070c2e78049031d00be00a82c5005e173c12386350eb2089c275402f8c4e010409083ad005e179a020c015002201041b0401183de0f2c0cc8010808300540f786090c66047c16280e50ada08640be802d0082145c26881970686017c39881a901c2092a0bec6550029047e37f81058d1a00b200ac11f002a07042a94015820a0054035812104d504160828015058a16e408f81a10c1203942b6832d02fa18d431984190a16145c0e084d10aa6065c02f83430c4e1a0c398801901460c4c30a82e70d0a140a0cbc0e50ada1d3433d861504ba0a243414105820a16e20bec11f0b721824072856d058a176429c817d083e18ca0bec32d0342144428d84a30a3e037c276813b02d6083415283b306a208e427f836901fe096208fc01500fe168a082c0e50ada0794319407f8d060b1408f40158b7203942b685cf03ba005408082470c1218cc1c0863503860cb420c841f0cca154c0df851d068a168c253844104061bc40be823c802b173c2dc8015048e18d200ac0e50ada18cc31386090386142c2a985110a2e135c26881bf0b46010c03f87630d620eb408680150bcd03960728553032e0412063c0c70059065e31380e50aa60e8c0e085a309d6033e067868282df08640b7418f8382168a082c1c30b9d0396037863304fa173c30385a30226041407281fd058e00b409386270dfe038430483bb0e76063c05b868a831f0cac1b083ad0432179c2dc83130832078c0d0818f0c2a1b9c28b819705d909f630481bf0c82168c257863484d702dc3414105820a028c00c8682820b044c08285cf048e18d43b1875884d304840e7c1cf0059099e12c84c884c312842a1424589be0932121c2dd057d025604a80ce847f0a341878274830b0b740c24077864a0cdc2b481fd00ed06f600282090342078c20c87150a22146c1d483af0946147c2768149038e0724106841b086205ac0a6803b06a206f427c84f709fe0e14242825908ea03fc23b82ea84030c7c01441d1882603f41a5874a832f0e1c11d41898386153a047c1ed011d061608680288277068410486b682070cac21040e7832e00b203ac0750e6208840c440b985ba0a0a04cc3ab0ad101d612780e704a501660f0841d0e92052402c4055821201d2022c131095900be03580b6805b16242be802d0ae6040c2c183ab0b0608d401685730b0e19dc02285590a1200bc39d8242805f1564017805f005a15cc19784490b1600142bf83ad0af6) (q (ReplayFast.packedGroup 6 0x178c0de85b5042e01ac03e874e8043004c003854f00f6172c2ea85350042086c018802f03de07f42da83310c0e167c00281bd0c2201342f14031800e153c03d85cb0062181c2cf4031800e153c03d85cb0042086c12587310026001430880070a9e013433083e0804301ec337401380f6172c0cd8013000e153c018807b0b9605c403385b50096107c28d84ed0662094407d8731034613041134013800e153c018807b0b9605c403385b50096107c28e84950a22128c0f2841907de175429a8203035603dc2cf803f023a067c0d08187038e0724009814d028e02a4053808100660f2424c81450306049c010404b82e207f4089824f04a6083c1ec403180f6172c0b8804b01ee00c40cf811a809701ec2e5819b043500c603d85cb024209a40b880f7033e0b8c383802b05760ae4201817706fd002603d807f0b95001e03d85cb0062001c19781c100fe167a003c1c10b3e00c4044804b05261814003808b0011012e03d85cb02e206ac1128626808f16dc058803c806307040184035830a101417181108063167c0238031009613ac01a82c4809701ec2e58035058a033a023c04700f6172c0d581b709d604bc0c88051012d011e03d85cb006207bc2da841903fa076419880fd0cca0d140e0859f055601ec2e581fd03de16d40e0859f03b200bc10c8611038a00fc063403180f6172c04980310b6a084c12f40318382024c03d85cb0b3e137c01f803103c6012c02381b5022e0864063c0030c09024e03d85cb049a07042cf84eb00a3066c162404b80f6012c2e5403180f6172c018804b84be06ac0284031808e01ec2e581c10b3e00c404985b5018e07940e88611038a012c0ae40c78062041c08b817d0489011e12f807b0b96011c03d80cd0b95024e109816680f703cc04981e7046a031c0b1828d0c520cdc09f81530a2e06fc2cf86470cc604bc0d6803d0026010c17382f700f604f429b810d00a609d4330832d0479027e0ba81b8812708d40b18235023e0a340df859f00f606e404f81ad012609ec08c4179812604f20b9c1dd036d053e0b981b681e708d40b180f30c4e053c0c9802d0752178a079c0f3029f06fc2cf40f3829e08d414681ad02c60fbc07986f0829f08d43318162827f08d41468163037e167c0ba8662823f01bc0b1411181ee047a049c09302220fa209ac01b05a1047e0c281710451025e0d5822104a1011602287308083091c2e8402980ea08b2013c02f03e1006e15b801b004e0fd41da83f907ee04e409f814502f2053c0568079021a00a4037809704020d02014c02707f20adc1da8139027e05e400d83f507ee053c0568079021a06a40208341063e00a408f8135030904e60a780488237046c0fe82528247117c2e840f7841e078401e4027803603dc330802681ef028404a807881430b74197866c812b0c5404a407982861c6c2a140278036009c19780ab059e0ddc0a1826100f2025600c849d03e901e60a18261039a01e2013c0270536006c15b809501420fec1ba82e306e20b7403c82b304a501e60a1826100d6027403c807d007a09cc0988348814310140cd818b0a02050c130810d023e00a407b8357034e02841398138823f050c1308315021f0a3412380e5875a16fa04ac22d04520db407c82c8804f0adc01382b7029e039400d8049027e04c404a80ad8322073a04ac143051a091c2a185d1015a11fa013c0ab004e0a7200dc2b7023e006c0418123029e039200dc2ad00360e8c0b1401b823e0ab40cd81f10562006c10e8095024609bc087831f06d6095c042830a824704cc09f410f83e20ab408f801b0482137c171832f0052025413786dd0631006e0cd832f04a2082c091810f025e18e400d42b1865e06ac128820b06de068c113411f856207c408f82b7029e0ac40f882b705360ace1a081fc85630ab415b8049029e058c1d18082855b0adc156802d0106053a156c04305ee09d405e8660855706ac11542a787320e5435542a38412128c28f816b02760524152814d08ae143214fc185069108fe0ba8228824b0b9c00682fc801f07b4007411988fa077401e40e181c20dfc14c84c681c3046414b837e81af0b7401e850101ae005c070823e81af1404070856a81a71be406b40bf817e0492015c0bf0055026606980988083010404c41098212026208cc11901310a6619d8098852f0ce404c4107820e026208bc1170131044608880988227044c04c41fd83fa0262036c06d013101be0378098816302c404c40af815e026205ac0b5013102ce0598098852710ac1b04231885608c2119c42b04650966215835c84af10ac1af40a5888a0292116c43d014908ae22080a4845310fc052422788860292111c3590149088614b80a4843f08a4052420f844602920f0c2210149077611580a4835b08b405241ab843e02920d1c3e5014906361ef80a4830b0ab40524177887602920bac227014905c622480a480430784010408183c2020200fc1e1003d01de1958076801f070c00740cb865a032a0b7c3150309025610f809482bf104c218415b8336095a0a8c31502b5050e0e18142822b031c2e240ad8b1e17140ec80ad022a07042a140ad813201041d680ad0b7d045619b83ad0b7e04542e383a308c9045600c800505ce0c5435083ab04ba07d42e740ad83b207042a18099015a01bc0a88005022a02da0a8c6950a22) (ReplayFast.packedGroup 6 0x98423285c6806309dc118402d805a00c400383a303fa08d40e08567004500b6018802d03fa00d400080070a92044c3038013055e0014300807d0e9e017410b80af07460f84119403580de1522018c115005b00040168413000e0f1c081824707460eb4288803503fa00c40e0808b004617d429b80850bbd00c60008007005a0f1c209832b07460eb40818511006a07f4123851f00da06a4093840904ba146c276819b02ca00c42fa803f004500c60fe85450bbe044c018403f83fa00041f0803f0a9609c421a856b07ae011c1528540807f00040898019055e1df404d803d0466016c10280bb01320ae419e40358002091c20985bf0422171c25c846500f100b6016802b006a07042b385a4806b1554016800103fa01bc08986070b4a001401a8617055e01f402e809d01e202d41898259036100d630b8031855e01f402e874f07c203c401e402d80820002012c02507fd0006000806680530c4c004c0190012028a00bc4650c010006000802b02e206140cd84050222014c0278253034a0512009c6070b3100260b086530089000600b82bd000e0eac00b80010026002401485430ba2003c08a4029802a09e400380170b7a00040098009003200ac0c284650062077c2e3858f00d6174408a83c703da0cc421482e70a22147428b851b09ae125426884ed00521c4436a833504ba0e1c1c5802d06d20d9414182cd068a0a1c052826d006a1c0401e81af007e023420a8294805b03ec07f80c1013605640ab807102d20492015c3a3000d005e00383ab002e001c00a802d000e0e8c0158031839613ac03181ad0e1100ae0038065002f01440038015005606fc00b402b800e00240098001002a006408a802b078e0e8c0e5812280570064044801504f2079c080832d074611940e581bf024614ac2c881ff0056144c17385110a3a145c28d82cd006208f426b849509da098c132826d050600a4380804300e60e2c23c815508ae052c142404382fe0604133403581ea03b404d4001800e014400a8075000206fc01680178312018c1d181cb09d6005c01a40018002001c028801500ea06fc2d2804305ee0eb42f48019039609d40bc867e8003001c004801300a2005403a811503d20f1c1d6832b0186144428b84d7037e0e8c02584d10656000423281ff07161b52025c59300d2012a000c18509a209540378089047609941c3807b003211940e581ff0a660b9c38880770b1a1934000808c80f7164c09686d1009501d60288015000e01d42a181c10b1e018c1d183ad039604cc2df80170ede00f203ac00900a200540038013022a01bc2e883c706560e8c1d681850b7e006423281cb0b8e163c17380750852144428b84d709a21b541c381f70b5201de17980b304da19cc02e40758032077c0c2806f03b206640d480b30652074c0ea8137043e04a401e83b7052100a606d834d0d71004e009800700a200a2015c33103d610a2014c015075a076c38f819300f1004e0038013000e076c0a140138a860eac00a800d83260392004c00d000e014400a819b001100463298707057600aa004c3a300110036008800d000e0eb40fd80790756005405582dd074604cc0c2876f059100360148011000e0034031810d07560054055804b012a004a025c2730cc2012a006c3ab002a02ac0068065875a1c7a019c50f084d00c628780c2805b0eb40fd402980ea1532008c007005200c403b8011005a001c08a85d10756173c019807b0a020192019c5430b8e06ec20c80330b5100c601880ab00cf014400a403180ee01442e7806700ea00c4031805500f600f417180e080f706b40434067802201442e78077057a0b74033807b0a020b2431c8453031a068c0c280d7027101ee0848223021500ce04f805b006501de008807880cf00b414b8299026a131c0c683fc8023001c008802981560eac00a4011802201dc15e4011800e0af400883ab0b9e003616e80bd04ea003415382c8802301d40a8806700ea00a4008822a80ef0c5436b406780ea00a4115817b0be208bc07a81a680cb02ac1d183ad030a0a3c2df4063825e05ca016c007009201442e780ab00b201e401685bf05ba09f431c801b044606b40dc80eb06fd00b61d2802c80b3014433b800700921d4407240518756001a025c133053d00e60fc806f016d00d60d6803c806708fc0ba814f03ad00c60c68028801b00e40064013862a0312008c17b043e00f2006c22302dd00261108034800f18a430280070a9e004c31383af0bc60e9c00484650026189c018832b00f6172c003854f002207f401780910a3613b416a851709a2144426b849b03de16d42f1859f0c2209ac0d281a100321d440a08653049204ac06c809b00e21c040d98207001900c6003854f00d601ec2e580070a9e0484031801380f6172c018832f002600860cd811a802701ec2e580070a9e00c401080130c0e00cc0328610806701ec2e580070a9e00c40ce85b50c0e167c0d0819b065e0a2413481e30042080c009841307de175429a804d0bc6181403b850b00b2144428b82e90cc2128c28f84d1027605240b5843302be08340a6827f06a100c6009807b0b96001c2a785d50a6a181c2cf80050c2200c403786a3009a178c03e805d0c0a02cc19581bd0b6900c603d85cb000e153c0828331002601ec2e580070a9e181c2cf80050c2200842ea8535009a))) (q (ReplayFast.packedGroup 5 0x7042d284df046d002e0c985e88013134c37480ef01f2092a001c051002a001c00783c7000600040058011065e002400981ed0d760e8c288851f03820eb40cd85930516020c0124009800e000400880030011004e0018011065e0082008c0110016001c0e180e48023045400780010016104c00383c70006070c015801105960a842e3825d0171004601580010022004c275813303961dbc06982810061004e0a1800a8023000c005802b002e004c008401783860a6414b84c70106050a009c00300560f8402a40118006003c000800b038600ac16e837b068a050c27581330406034c37a86a5032d002e00180110016001c00083ad0a8a00261d180088017001c00780010022000c197819b023607b434a85110a3e0674303821b0406057c1eb80a100160004003800f03da1a54288851f0dea057c12d851709a2128c2098003066e0eb429785ad0b2605240d0813b039208340b5814d015209fc1d18350802300041308011021e0002008c02b0002003c2098007078e000c01c8315017a00640f68115048e09c40fa83370b8e09741738032801f00540018001048e174401580d5001306740cd832f05ba090c050815b0bea094400d839906fe03e41194003802a000c08a8007075a00240e083a30bba17d42cc4009822a001c1d68001000e15242ee8013000a0e8c00b4003805a0004003832d001203f403083ad01c6003c1e3841303da1bac150808f0cca1d940e0851d04c60d3c23380cb0192007400182d707720c6a007c00700120eb400781c1005617a42fa85a48013003c016832d0002001c01a83c7082607b437583ad02da0e8c28885170a36147c26884ed01ba095400485290a8a152c25c82710a7e00442a081ef003e07cc20483e104ba15ac068401f84e2017c238825d0ad6085c15780bf00ae03bc24740118a3e128c1968001000e037c104813b054a068400f814707660a8c11c803b04ca11aa004c007005a00d40f680010dd6144428f849b074605b41d6800f00520004209806b0022119400481fe802301ac2ef807d07c21d3c02e8731007a03c415740098336000400c804500120abc3be8203042e10c417083d700221002014c001000e00b40f683a302da0eb4007860700d600fc2cd80290b2500fe016832d000207b40038413075a05b41d1800f00d607bc375851709a2095428d84ed0a22147c06e84a3093614641e380090b5a037c104813b054a051c1d9803b0a5e007c11c8263055100260cd821500320114004812b01360c4c03887550b6100d62aa800f0002001c30385a5075a00142f4804d0c2d003e0008247005a001c1d685bf0ba207b4007816d0746) (q (ReplayFast.packedGroup 3 0x1c00683ad0a8900360008003000e07041d58015004e0eb42c9400b802a00dc056817b01410026007800180120004123800300b10026001800703b601e2002c007075a0004123800b001a004400a80070006001400481db0b25002600180e706560004009802b0bea00bc0c7804902ba008c02f874501fa04c402b80e30012166a009c53f009203a2002c00503821512002c01503820004002800301ce152c017818f009205743a2802b0262015c0044011801a003e0018104801b00540018001048e003413080070382076c2c7400d80060034003400b8002091c00383ad0006005400585d10aaa17a401780490ef2) (ReplayFast.packedGroup 1 0x12000c00081db000d00060ca8001000e0eac0024001801a0004001802f000e0eac005400d8012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2292490 : (runProg 5 (evenMask 217) (s2292490,get4 s2292490 0) p2292490).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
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
  intro h44 h59 h60 h64 h73 h84 h90 h122 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u7 := Z300
  have u71 := Z301
  have u9 := (R u73 Z387 73)
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u114 := (R u122 (R u121 (R u90 Z2981 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
  have u52 := (R (R (R u60 (R (R (R Z3073 u44 44) u58 58) u59 59) 60) u64 64) u188 188)
  have u28 := (R (R (R u60 (R (R (R Z3075 u44 44) u58 58) u59 59) 60) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u92 := (R u28 Z1394 28)
  have u116 := (R u52 Z2647 52)
  have good : Claims4 f s2292490 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),(R Z1550 u126 126),(R Z2908 u116 116),(R Z4132 u106 106)⟩,⟨Z529,Z1853,Z3433,Z529⟩,⟨Z774,Z2201,Z3830,Z774⟩,⟨Z1196,Z2486,Z4010,Z1196⟩⟩,⟨⟨Z267,Z1588,(R (R Z3179 u58 58) u64 64),(R Z4151 u126 126)⟩,⟨(R Z597 u92 92),(R u37 Z1907 37),Z3586,(R Z597 u92 92)⟩,⟨Z803,(R u101 Z2317 101),Z3881,Z803⟩,⟨(R u57 Z1248 57),(R u52 Z2648 52),Z4045,(R u57 Z1248 57)⟩⟩,⟨⟨(R u7 Z338 7),Z1635,(R (R Z3260 u123 123) u125 125),(R u7 Z338 7)⟩,⟨Z663,(R u37 (R u7 Z1973 7) 37),Z3677,Z663⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R Z2380 u106 106) u126 126),Z3944,(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨(R u60 (R u28 Z1404 28) 60),Z2762,Z4068,(R u60 (R u28 Z1404 28) 60)⟩⟩,⟨⟨Z453,Z1726,Z3327,Z453⟩,⟨(R u7 Z716 7),Z2056,Z3752,(R u7 Z716 7)⟩,⟨Z1123,Z2435,Z3968,Z1123⟩,⟨Z1508,Z2837,Z4107,Z1508⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1566,(R u57 Z2924 57),(R Z4136 u106 106)⟩,⟨Z546,(R Z1868 u116 116),Z3446,Z546⟩,⟨Z788,(R (R Z2219 u105 105) u123 123),Z3854,Z788⟩,⟨(R u84 Z1213 84),(R u52 Z2553 52),(R Z4015 u126 126),(R u84 Z1213 84)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1595,(R (R Z3184 u58 58) u64 64),(R (R Z4156 u114 114) u126 126)⟩,⟨Z609,Z1931,Z3620,Z609⟩,⟨(R u90 (R u84 Z901 84) 90),Z2335,Z3895,(R u90 (R u84 Z901 84) 90)⟩,⟨(R (R u90 (R Z1335 u89 89) 90) u92 92),(R u60 (R u52 Z2655 52) 60),Z4050,(R (R u90 (R Z1335 u89 89) 90) u92 92)⟩⟩,⟨⟨(R u71 Z364 71),Z1646,Z3299,(R u71 Z364 71)⟩,⟨Z675,(R u101 (R u71 Z1999 71) 101),Z3696,Z675⟩,⟨Z1028,Z2385,(R Z3951 u106 106),Z1028⟩,⟨Z1470,Z2773,Z4072,Z1470⟩⟩,⟨⟨(R u73 Z467 73),(R (R (R (R Z1762 u66 66) u97 97) u106 106) u114 114),Z3351,(R u73 Z467 73)⟩,⟨(R u71 Z733 71),(R u57 Z2070 57),Z3759,(R u71 Z733 71)⟩,⟨(R u7 Z1132 7),(R (R Z2461 u44 44) u64 64),(R Z3974 u114 114),(R u7 Z1132 7)⟩,⟨Z1515,Z2850,(R Z4112 u126 126),Z1515⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z1572,(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4141 u114 114)⟩,⟨(R Z568 u44 44),(R u37 Z1879 37),Z3470,(R Z568 u44 44)⟩,⟨Z795,Z2256,Z3873,Z795⟩,⟨(R u84 Z1220 84),(R u52 Z2597 52),Z4036,(R u84 Z1220 84)⟩⟩,⟨⟨(R u7 Z316 7),Z1603,(R (R Z3233 u59 59) u64 64),Z4161⟩,⟨Z628,(R u101 Z1936 101),Z3642,Z628⟩,⟨(R u84 Z950 84),Z2345,(R Z3921 u106 106),(R u84 Z950 84)⟩,⟨(R u28 Z1347 28),(R u37 Z2703 37),Z4057,(R u28 Z1347 28)⟩⟩,⟨⟨(R u71 Z368 71),(R Z1657 u92 92),(R (R Z3313 u124 124) u126 126),(R u71 Z368 71)⟩,⟨Z699,Z2025,Z3710,Z699⟩,⟨(R (R Z1075 u69 69) u81 81),Z2404,Z3955,(R (R Z1075 u69 69) u81 81)⟩,⟨(R (R Z1495 u89 89) u125 125),(R (R Z2801 u114 114) u126 126),(R Z4077 u126 126),(R (R Z1495 u89 89) u125 125)⟩⟩,⟨⟨Z493,Z1799,Z3386,Z493⟩,⟨(R u71 Z745 71),(R (R Z2140 u44 44) u58 58),Z3769,(R u71 Z745 71)⟩,⟨(R u71 Z1165 71),Z2472,Z3979,(R u71 Z1165 71)⟩,⟨Z1528,(R u52 Z2860 52),Z4116,Z1528⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z1583,(R u57 Z3112 57),Z4146⟩,⟨Z590,(R u101 Z1892 101),Z3550,Z590⟩,⟨Z799,(R (R Z2273 u106 106) u124 124),Z3877,Z799⟩,⟨(R u84 Z1225 84),(R (R (R Z2642 u113 113) u116 116) u123 123),(R Z4041 u106 106),(R u84 Z1225 84)⟩⟩,⟨⟨(R u71 Z330 71),(R u28 Z1612 28),Z3247,(R u71 Z330 71)⟩,⟨(R u73 Z637 73),(R u101 Z1940 101),Z3663,(R u73 Z637 73)⟩,⟨(R u84 Z1002 84),Z2359,Z3931,(R u84 Z1002 84)⟩,⟨(R (R (R Z1390 u89 89) u92 92) u123 123),(R u101 Z2742 101),Z4061,(R (R (R Z1390 u89 89) u92 92) u123 123)⟩⟩,⟨⟨(R u73 (R u65 Z418 65) 73),(R u37 (R u1 Z1677 1) 37),Z3321,(R u73 (R u65 Z418 65) 73)⟩,⟨Z705,Z2049,Z3718,Z705⟩,⟨Z1102,Z2418,Z3961,Z1102⟩,⟨Z1500,Z2811,Z4095,Z1500⟩⟩,⟨⟨(R u73 Z520 73),Z1818,Z3424,(R u73 Z520 73)⟩,⟨(R u71 Z751 71),(R (R Z2191 u44 44) u59 59),Z3821,(R u71 Z751 71)⟩,⟨(R u71 Z1174 71),Z2482,Z4003,(R u71 Z1174 71)⟩,⟨Z1534,Z2889,Z4123,Z1534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z1553,Z2909,(R Z4133 u106 106)⟩,⟨(R u73 Z531 73),(R Z1865 u116 116),Z3437,(R u73 Z531 73)⟩,⟨Z779,Z2205,Z3833,Z779⟩,⟨(R Z1207 u20 20),Z2487,(R Z4011 u114 114),(R Z1207 u20 20)⟩⟩,⟨⟨Z287,Z1589,(R (R Z3180 u58 58) u64 64),Z4152⟩,⟨(R Z598 u92 92),(R u37 Z1908 37),Z3589,(R Z598 u92 92)⟩,⟨Z804,(R (R Z2325 u105 105) u125 125),Z3882,Z804⟩,⟨(R u57 Z1253 57),(R u60 (R u52 Z2649 52) 60),Z4046,(R u57 Z1253 57)⟩⟩,⟨⟨(R u7 Z343 7),Z1636,(R Z3262 u123 123),(R u7 Z343 7)⟩,⟨Z664,(R u37 (R u7 Z1974 7) 37),Z3689,Z664⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R Z2381 u106 106) u126 126),Z3945,(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨(R u60 (R u28 Z1413 28) 60),Z2764,Z4069,(R u60 (R u28 Z1413 28) 60)⟩⟩,⟨⟨Z455,Z1729,Z3328,Z455⟩,⟨(R u7 Z720 7),Z2057,Z3755,(R u7 Z720 7)⟩,⟨Z1124,(R (R Z2456 u44 44) u64 64),(R Z3971 u106 106),Z1124⟩,⟨Z1509,Z2839,(R Z4108 u114 114),Z1509⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1568,(R u57 Z2925 57),(R (R Z4138 u106 106) u126 126)⟩,⟨(R u28 Z549 28),(R Z1869 u116 116),Z3449,(R u28 Z549 28)⟩,⟨Z790,(R (R Z2220 u105 105) u123 123),Z3861,Z790⟩,⟨(R u84 Z1215 84),(R u52 Z2557 52),Z4016,(R u84 Z1215 84)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1597,Z3211,(R Z4157 u114 114)⟩,⟨(R (R Z621 u5 5) u9 9),(R u101 Z1932 101),Z3632,(R (R Z621 u5 5) u9 9)⟩,⟨Z917,Z2341,Z3905,Z917⟩,⟨Z1341,(R u60 (R u52 Z2658 52) 60),Z4051,Z1341⟩⟩,⟨⟨(R u71 Z365 71),(R Z1653 u92 92),Z3300,(R u71 Z365 71)⟩,⟨Z678,(R u101 (R u71 Z2000 71) 101),Z3699,Z678⟩,⟨Z1030,Z2388,Z3952,Z1030⟩,⟨Z1471,Z2776,(R Z4073 u114 114),Z1471⟩⟩,⟨⟨(R u90 (R u73 Z469 73) 90),(R (R (R (R Z1763 u66 66) u97 97) u106 106) u114 114),Z3382,(R u90 (R u73 Z469 73) 90)⟩,⟨(R u71 Z736 71),(R Z2086 u9 9),Z3760,(R u71 Z736 71)⟩,⟨(R u7 Z1145 7),Z2462,Z3975,(R u7 Z1145 7)⟩,⟨Z1516,Z2855,Z4113,Z1516⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z1580,(R u57 Z3106 57),Z4142⟩,⟨Z579,(R u37 Z1880 37),Z3501,Z579⟩,⟨Z796,Z2258,Z3874,Z796⟩,⟨(R u84 Z1221 84),(R u52 Z2600 52),Z4038,(R u84 Z1221 84)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1605,(R (R Z3234 u59 59) u64 64),(R Z4163 u126 126)⟩,⟨(R u73 Z631 73),(R u101 Z1937 101),Z3645,(R u73 Z631 73)⟩,⟨(R u84 Z952 84),Z2346,Z3923,(R u84 Z952 84)⟩,⟨(R Z1367 u59 59),(R u37 Z2716 37),Z4058,(R Z1367 u59 59)⟩⟩,⟨⟨(R u71 Z369 71),(R Z1658 u92 92),(R (R Z3316 u124 124) u126 126),(R u71 Z369 71)⟩,⟨Z701,Z2026,Z3713,Z701⟩,⟨Z1076,Z2411,Z3956,Z1076⟩,⟨(R (R Z1496 u89 89) u125 125),(R (R Z2804 u114 114) u126 126),Z4078,(R (R Z1496 u89 89) u125 125)⟩⟩,⟨⟨(R Z514 u9 9),(R (R Z1813 u67 67) u97 97),Z3388,(R Z514 u9 9)⟩,⟨(R u71 Z746 71),(R (R Z2141 u44 44) u58 58),Z3778,(R u71 Z746 71)⟩,⟨(R u71 Z1167 71),Z2473,Z4000,(R u71 Z1167 71)⟩,⟨Z1529,(R u52 Z2871 52),(R Z4120 u114 114),Z1529⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z1584,(R u57 Z3117 57),(R Z4147 u114 114)⟩,⟨(R Z593 u92 92),(R u101 Z1901 101),Z3572,(R Z593 u92 92)⟩,⟨Z800,(R u37 Z2294 37),Z3878,Z800⟩,⟨(R u84 Z1226 84),(R (R Z2643 u113 113) u116 116),Z4042,(R u84 Z1226 84)⟩⟩,⟨⟨(R u71 Z331 71),(R u28 Z1618 28),Z3257,(R u71 Z331 71)⟩,⟨(R u73 Z644 73),(R u101 Z1941 101),Z3668,(R u73 Z644 73)⟩,⟨(R u84 Z1008 84),Z2370,Z3939,(R u84 Z1008 84)⟩,⟨(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R Z2748 u113 113) u125 125),(R Z4063 u126 126),(R (R (R Z1391 u89 89) u92 92) u123 123)⟩⟩,⟨⟨(R u73 (R u65 Z424 65) 73),(R u37 (R u1 Z1678 1) 37),Z3322,(R u73 (R u65 Z424 65) 73)⟩,⟨(R u7 Z710 7),Z2051,Z3719,(R u7 Z710 7)⟩,⟨Z1108,Z2420,Z3963,Z1108⟩,⟨Z1502,Z2829,Z4103,Z1502⟩⟩,⟨⟨(R u73 Z522 73),Z1819,Z3425,(R u73 Z522 73)⟩,⟨Z758,(R (R Z2193 u44 44) u59 59),Z3823,Z758⟩,⟨(R u71 Z1175 71),Z2483,Z4005,(R u71 Z1175 71)⟩,⟨(R u90 Z1537 90),Z2901,Z4124,(R u90 Z1537 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z1560,(R Z2910 u116 116),(R (R Z4134 u106 106) u114 114)⟩,⟨(R u73 Z535 73),Z1866,Z3443,(R u73 Z535 73)⟩,⟨Z785,Z2214,Z3835,Z785⟩,⟨(R u84 Z1209 84),Z2511,Z4012,(R u84 Z1209 84)⟩⟩,⟨⟨Z293,Z1590,(R (R Z3181 u58 58) u64 64),(R Z4153 u114 114)⟩,⟨Z599,(R u37 Z1909 37),Z3613,Z599⟩,⟨Z806,Z2329,Z3883,Z806⟩,⟨(R u122 (R u90 Z1332 90) 122),(R u52 Z2650 52),(R Z4048 u126 126),(R u122 (R u90 Z1332 90) 122)⟩⟩,⟨⟨(R u71 Z361 71),Z1641,(R (R Z3263 u123 123) u125 125),(R u71 Z361 71)⟩,⟨Z668,(R u101 (R u71 Z1988 71) 101),Z3691,Z668⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),Z2382,Z3948,(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨(R u28 (R (R Z1415 u20 20) u26 26) 28),Z2768,(R Z4070 u106 106),(R u28 (R (R Z1415 u20 20) u26 26) 28)⟩⟩,⟨⟨Z458,Z1732,Z3337,Z458⟩,⟨(R u7 Z722 7),Z2059,Z3756,(R u7 Z722 7)⟩,⟨Z1126,(R (R Z2458 u44 44) u64 64),Z3972,Z1126⟩,⟨Z1510,Z2841,Z4109,Z1510⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1569,(R u57 Z2926 57),(R Z4139 u106 106)⟩,⟨(R u28 Z552 28),(R Z1870 u116 116),Z3458,(R u28 Z552 28)⟩,⟨Z791,(R (R Z2222 u105 105) u123 123),Z3866,Z791⟩,⟨Z1217,(R Z2566 u58 58),Z4034,Z1217⟩⟩,⟨⟨(R u7 Z306 7),Z1598,Z3226,Z4158⟩,⟨(R (R Z625 u5 5) u9 9),(R u101 Z1934 101),Z3633,(R (R Z625 u5 5) u9 9)⟩,⟨(R Z940 u20 20),Z2342,Z3909,(R Z940 u20 20)⟩,⟨(R u28 Z1342 28),(R u60 (R u52 Z2661 52) 60),Z4053,(R u28 Z1342 28)⟩⟩,⟨⟨(R u71 Z366 71),(R Z1654 u92 92),Z3310,(R u71 Z366 71)⟩,⟨Z689,Z2011,Z3707,Z689⟩,⟨Z1032,Z2389,Z3953,Z1032⟩,⟨Z1473,Z2783,Z4074,Z1473⟩⟩,⟨⟨(R u90 (R u73 Z472 73) 90),Z1765,Z3384,(R u90 (R u73 Z472 73) 90)⟩,⟨(R u71 Z739 71),Z2126,Z3762,(R u71 Z739 71)⟩,⟨(R u7 Z1149 7),Z2463,Z3976,(R u7 Z1149 7)⟩,⟨Z1520,Z2858,(R Z4114 u106 106),Z1520⟩⟩⟩,⟨⟨⟨Z185,Z1581,(R u57 Z3110 57),Z4143⟩,⟨Z583,(R u37 (R Z1888 u5 5) 37),Z3534,Z583⟩,⟨Z797,Z2267,Z3875,Z797⟩,⟨Z1222,Z2639,Z4039,Z1222⟩⟩,⟨⟨(R u71 Z320 71),Z1606,(R (R Z3236 u59 59) u64 64),Z4164⟩,⟨(R u73 Z632 73),(R u101 Z1938 101),Z3649,(R u73 Z632 73)⟩,⟨(R (R Z969 u67 67) u81 81),Z2347,(R Z3927 u114 114),(R (R Z969 u67 67) u81 81)⟩,⟨(R (R Z1388 u89 89) u92 92),(R u101 Z2729 101),(R Z4059 u114 114),(R (R Z1388 u89 89) u92 92)⟩⟩,⟨⟨Z386,(R u37 (R u1 Z1666 1) 37),Z3318,Z386⟩,⟨Z702,Z2031,Z3715,Z702⟩,⟨Z1098,Z2414,(R Z3958 u126 126),Z1098⟩,⟨(R (R Z1498 u89 89) u125 125),(R (R Z2805 u114 114) u126 126),(R Z4091 u114 114),(R (R Z1498 u89 89) u125 125)⟩⟩,⟨⟨(R Z515 u9 9),(R (R Z1814 u67 67) u97 97),Z3390,(R Z515 u9 9)⟩,⟨(R u71 Z748 71),(R (R Z2143 u44 44) u58 58),Z3816,(R u71 Z748 71)⟩,⟨(R u71 Z1169 71),Z2476,Z4001,(R u71 Z1169 71)⟩,⟨(R u90 Z1531 90),Z2887,(R Z4121 u114 114),(R u90 Z1531 90)⟩⟩⟩,⟨⟨⟨Z261,Z1585,(R u57 Z3118 57),Z4148⟩,⟨(R Z595 u92 92),(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3575,(R Z595 u92 92)⟩,⟨Z801,Z2299,Z3879,Z801⟩,⟨(R u84 Z1227 84),(R (R (R Z2644 u113 113) u116 116) u123 123),Z4043,(R u84 Z1227 84)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z1630 u64 64),(R (R Z3258 u123 123) u125 125),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R Z649 u69 69),(R u37 (R u7 Z1962 7) 37),Z3670,(R Z649 u69 69)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R Z2376 u106 106) u126 126),Z3941,(R (R u84 Z1017 84) u92 92)⟩,⟨(R (R Z1392 u92 92) u123 123),Z2753,Z4065,(R (R Z1392 u92 92) u123 123)⟩⟩,⟨⟨(R (R (R u73 Z436 73) u89 89) u105 105),Z1712,Z3323,(R (R (R u73 Z436 73) u89 89) u105 105)⟩,⟨(R u7 Z713 7),Z2054,Z3722,(R u7 Z713 7)⟩,⟨Z1120,Z2432,Z3964,Z1120⟩,⟨Z1503,Z2833,(R Z4105 u106 106),Z1503⟩⟩,⟨⟨(R u73 Z523 73),(R u52 Z1824 52),Z3427,(R u73 Z523 73)⟩,⟨Z771,(R (R Z2194 u44 44) u59 59),Z3824,Z771⟩,⟨Z1182,Z2484,(R Z4008 u106 106),Z1182⟩,⟨(R u90 Z1538 90),(R Z2906 u116 116),(R Z4128 u126 126),(R u90 Z1538 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1564,(R Z2911 u116 116),(R Z4135 u106 106)⟩,⟨Z538,(R Z1867 u116 116),Z3445,Z538⟩,⟨Z787,(R (R Z2217 u105 105) u123 123),Z3837,Z787⟩,⟨Z1210,(R u52 Z2544 52),Z4013,Z1210⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z1592,(R Z3183 u58 58),(R Z4154 u114 114)⟩,⟨Z602,(R u37 Z1911 37),Z3619,Z602⟩,⟨Z864,Z2330,Z3885,Z864⟩,⟨(R u122 (R u90 Z1334 90) 122),(R u60 (R u52 Z2652 52) 60),Z4049,(R u122 (R u90 Z1334 90) 122)⟩⟩,⟨⟨(R u71 Z362 71),Z1642,Z3298,(R u71 Z362 71)⟩,⟨Z671,(R u101 (R u71 Z1997 71) 101),Z3692,Z671⟩,⟨Z1025,Z2383,Z3949,Z1025⟩,⟨Z1469,Z2771,Z4071,Z1469⟩⟩,⟨⟨(R (R Z461 u9 9) u26 26),Z1735,Z3339,(R (R Z461 u9 9) u26 26)⟩,⟨(R u7 Z723 7),(R u57 Z2067 57),Z3758,(R u7 Z723 7)⟩,⟨Z1128,(R (R Z2460 u44 44) u64 64),Z3973,Z1128⟩,⟨Z1514,Z2843,Z4110,Z1514⟩⟩⟩,⟨⟨⟨Z141,Z1571,(R u57 Z2928 57),Z4140⟩,⟨(R u28 Z558 28),(R u37 Z1873 37),Z3469,(R u28 Z558 28)⟩,⟨Z794,Z2254,Z3868,Z794⟩,⟨(R u84 Z1219 84),Z2594,Z4035,(R u84 Z1219 84)⟩⟩,⟨⟨(R u7 Z315 7),Z1600,(R (R Z3232 u59 59) u64 64),(R Z4160 u126 126)⟩,⟨(R u73 Z626 73),(R u101 Z1935 101),Z3635,(R u73 Z626 73)⟩,⟨(R u84 Z948 84),Z2343,Z3915,(R u84 Z948 84)⟩,⟨(R u28 Z1344 28),(R u60 (R u52 Z2664 52) 60),(R Z4056 u106 106),(R u28 Z1344 28)⟩⟩,⟨⟨(R u71 Z367 71),(R Z1655 u92 92),(R (R Z3311 u124 124) u126 126),(R u71 Z367 71)⟩,⟨Z696,Z2022,Z3708,Z696⟩,⟨(R (R Z1072 u69 69) u81 81),Z2392,(R Z3954 u114 114),(R (R Z1072 u69 69) u81 81)⟩,⟨Z1487,Z2795,Z4075,Z1487⟩⟩,⟨⟨(R u90 Z478 90),Z1788,Z3385,(R u90 Z478 90)⟩,⟨(R u71 Z740 71),(R (R Z2138 u44 44) u58 58),Z3763,(R u71 Z740 71)⟩,⟨(R u71 Z1161 71),Z2465,(R Z3978 u126 126),(R u71 Z1161 71)⟩,⟨(R u90 Z1527 90),Z2859,(R Z4115 u106 106),(R u90 Z1527 90)⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z1582,(R u57 Z3111 57),(R Z4145 u126 126)⟩,⟨Z587,(R u101 Z1891 101),Z3545,Z587⟩,⟨Z798,(R (R Z2270 u106 106) u124 124),Z3876,Z798⟩,⟨Z1223,(R (R (R Z2641 u113 113) u116 116) u123 123),Z4040,Z1223⟩⟩,⟨⟨(R u71 Z321 71),(R u28 Z1607 28),Z3246,(R Z4167 u126 126)⟩,⟨Z635,(R u101 Z1939 101),Z3661,Z635⟩,⟨(R u84 Z997 84),Z2348,Z3929,(R u84 Z997 84)⟩,⟨(R (R (R Z1389 u89 89) u92 92) u123 123),(R u101 Z2736 101),Z4060,(R (R (R Z1389 u89 89) u92 92) u123 123)⟩⟩,⟨⟨(R u73 (R u65 Z415 65) 73),(R u37 (R u1 Z1672 1) 37),Z3319,(R u73 (R u65 Z415 65) 73)⟩,⟨Z704,Z2034,Z3716,Z704⟩,⟨Z1101,Z2415,Z3959,Z1101⟩,⟨(R (R Z1499 u89 89) u125 125),Z2806,Z4093,(R (R Z1499 u89 89) u125 125)⟩⟩,⟨⟨(R Z519 u9 9),(R (R Z1817 u67 67) u97 97),Z3417,(R Z519 u9 9)⟩,⟨(R u71 Z749 71),Z2170,Z3820,(R u71 Z749 71)⟩,⟨(R u71 Z1172 71),Z2477,Z4002,(R u71 Z1172 71)⟩,⟨(R u90 Z1532 90),Z2888,Z4122,(R u90 Z1532 90)⟩⟩⟩,⟨⟨⟨Z264,Z1586,(R u57 Z3124 57),Z4149⟩,⟨(R Z596 u92 92),(R u37 Z1906 37),Z3578,(R Z596 u92 92)⟩,⟨Z802,(R u101 Z2304 101),Z3880,Z802⟩,⟨Z1228,(R (R Z2646 u113 113) u123 123),(R Z4044 u114 114),Z1228⟩⟩,⟨⟨Z334,Z1634,(R (R Z3259 u123 123) u125 125),Z334⟩,⟨Z652,(R u37 (R u7 Z1971 7) 37),Z3675,Z652⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R Z2378 u106 106) u126 126),Z3943,(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨(R u60 (R u28 Z1401 28) 60),Z2758,Z4067,(R u60 (R u28 Z1401 28) 60)⟩⟩,⟨⟨Z440,Z1723,Z3326,Z440⟩,⟨(R u7 Z714 7),Z2055,Z3733,(R u7 Z714 7)⟩,⟨Z1121,Z2434,Z3965,Z1121⟩,⟨Z1504,Z2834,Z4106,Z1504⟩⟩,⟨⟨Z525,(R u52 Z1830 52),Z3428,Z525⟩,⟨Z773,(R (R Z2195 u44 44) u59 59),Z3825,Z773⟩,⟨Z1184,Z2485,Z4009,Z1184⟩,⟨(R u90 Z1543 90),(R Z2907 u116 116),Z4130,(R u90 Z1543 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2292490 ok2292490)
