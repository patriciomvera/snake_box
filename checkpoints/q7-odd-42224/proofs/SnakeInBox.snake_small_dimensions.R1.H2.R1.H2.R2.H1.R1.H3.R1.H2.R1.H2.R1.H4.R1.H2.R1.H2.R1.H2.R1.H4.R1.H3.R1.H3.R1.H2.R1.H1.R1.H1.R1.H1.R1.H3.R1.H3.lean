import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2484982 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 16979959965) (lf 1117024664621465828) (lf 3359063)) (node (lf 101715631349911) (lf 581641) (lf 13577312605488242360368) (lf 117658213859356)) (node (lf 30239724216359) (lf 794709) (lf 9445854497302812360888) (lf 139654083887216)) (node (lf 132503030849709) (lf 1153045214564941984) (lf 141303956250817) (lf 132503030849709))) (node (node (lf 1433745) (lf 34638576148511) (lf 62129722662989) (lf 3408231)) (node (lf 6375612447) (lf 14832771277) (lf 811059) (lf 1572928)) (node (lf 1333122667058085896) (lf 1810525) (lf 16980598971) (lf 1333122667058085896)) (node (lf 3959840803) (lf 1603338648727339076) (lf 3293455) (lf 3959840803))) (node (node (lf 1269907) (lf 140200551866543) (lf 139104396091597) (lf 3539315)) (node (lf 35736342700049) (lf 131955422757008) (lf 9224480056518695862450) (lf 131953610063926)) (node (lf 11879686315) (lf 139103322218709) (lf 69826438225983) (lf 11879686315)) (node (lf 7010591510958326464662) (lf 9076870068535266164902) (lf 3522857) (lf 7010591510958326464662))) (node (node (lf 10256777031044749778962) (lf 9445602264933327044768) (lf 140203907735783) (lf 3359103)) (node (lf 2886000675) (lf 103367511432038389123694614) (lf 7986798679) (lf 125358687682646)) (node (lf 1450033) (lf 140202833862875) (lf 141304359002361) (lf 1450033)) (node (lf 864792845495894168) (lf 8121032805) (lf 3408193) (lf 864792845495894168)))) (node (node (node (lf 22541129293829) (lf 138551351410844) (lf 7315742763) (lf 3293535)) (node (lf 50029725442067) (lf 12101532530699875680264) (lf 132507192074449) (lf 94569274638376)) (node (lf 10847144912193109418018) (lf 696345) (lf 1153058410180968632) (lf 10847144912193109418018)) (node (lf 106114751766673) (lf 6913040483) (lf 9482770504547611443392) (lf 106114751766673))) (node (node (lf 5436088337) (lf 69823216672815) (lf 68726792429645) (lf 3309933)) (node (lf 12819112095) (lf 15906611405) (lf 2007267) (lf 1867876)) (node (lf 15637749927) (lf 68725987057749) (lf 16846250171) (lf 15637749927)) (node (lf 12550824099) (lf 9003074085041039229124) (lf 3522835) (lf 12550824099))) (node (node (lf 14295474323) (lf 7084410014100092207262) (lf 139104127393965) (lf 3424633)) (node (lf 123705863954589) (lf 12470404365078758055954) (lf 16980549861) (lf 117660629778496)) (node (lf 7449485359) (lf 139103053717661) (lf 14093884496544365527102) (lf 7449485359)) (node (lf 9076653869361651826838) (lf 66527500755045) (lf 3178801) (lf 9076653869361651826838))) (node (node (lf 118208171548823) (lf 6778560517) (lf 140203773452463) (lf 3473791)) (node (lf 1466531) (lf 1108007568553951382) (lf 16712130791) (lf 139652339056726)) (node (lf 62126769446959) (lf 1008928926708973726) (lf 141304358969585) (lf 62126769446959)) (node (lf 11585104751532957909018) (lf 66528037642281) (lf 3522881) (lf 11585104751532957909018)))) (node (node (node (lf 2751668233) (lf 35738356244511) (lf 16040943787) (lf 3514795)) (node (lf 1286173) (lf 1925339) (lf 9445818464106941382832) (lf 131952670539816)) (node (lf 127005875314855) (lf 6376104027) (lf 8389615707) (lf 127005875314855)) (node (lf 132504104607913) (lf 15504023779) (lf 3285391) (lf 132504104607913))) (node (node (lf 11879587985) (lf 106115691405471) (lf 110016382146554406048989228) (lf 3375473)) (node (lf 14966841503) (lf 62128917192781) (lf 2023651) (lf 2064508)) (node (lf 58827831877675) (lf 68725718556749) (lf 208915598884972) (lf 58827831877675)) (node (lf 11437512784544503578662) (lf 108203214755541699262988326) (lf 3178785) (lf 11437512784544503578662))) (node (node (lf 14228357266) (lf 35738356162593) (lf 69826572574827) (lf 3187075)) (node (lf 123705863938201) (lf 14698602707) (lf 2023543) (lf 138551351017536)) (node (lf 7449600047) (lf 1826911) (lf 141304358756543) (lf 7449600047)) (node (lf 136902151184567) (lf 7584161895) (lf 3473719) (lf 136902151184567))) (node (node (lf 819742003801809042) (lf 15302492357) (lf 1974385) (lf 1245208)) (node (lf 15369314467) (lf 8120885333) (lf 17114783959) (lf 139653010145376)) (node (lf 35737416605713) (lf 6510338141) (lf 141304358904001) (lf 35737416605713)) (node (lf 12953542813) (lf 136904835916005) (lf 3490121) (lf 12953542813)))) (node (node (node (lf 24740957921293) (lf 69823350956087) (lf 68727060930667) (lf 3457381)) (node (lf 1302559) (lf 7315529805) (lf 974899) (lf 123156845821996)) (node (lf 1035923583082487970) (lf 14967087323) (lf 8523833403) (lf 1035923583082487970)) (node (lf 1466419) (lf 15504007331) (lf 3162383) (lf 1466419))) (node (node (lf 1812127763) (lf 140200686117047) (lf 139104127639781) (lf 3482023)) (node (lf 53330676293663) (lf 132506252353741) (lf 2056403) (lf 117659958689846)) (node (lf 1417261) (lf 123709890978005) (lf 16980549853) (lf 1417261)) (node (lf 93696104730988573316399126) (lf 9076870068535266394310) (lf 3375401) (lf 93696104730988573316399126))) (node (node (lf 30238650343447) (lf 175926222913568) (lf 13503521126143666995246) (lf 3416479)) (node (lf 123705863905425) (lf 14832804051) (lf 8121147447) (lf 136353669906516)) (node (lf 12819226795) (lf 69825364451415) (lf 9445881521099733975230) (lf 12819226795)) (node (lf 106115288604825) (lf 7047274537) (lf 3440955) (lf 106115288604825))) (node (node (lf 2214797335) (lf 1753287) (lf 62129722695729) (lf 138548666662936)) (node (lf 15302197410) (lf 6510272537) (lf 16577650871) (lf 131956831289446)) (node (lf 62125695639569) (lf 123710025212113) (lf 141304224751809) (lf 62125695639569)) (node (lf 16980074653) (lf 136905372803301) (lf 3293515) (lf 16980074653))))) (node (node (node (node (lf 1335443) (lf 105565599924380) (lf 1080992019110461608) (lf 3490135)) (node (lf 12416458905) (lf 663621) (lf 13577312604388730732592) (lf 125354795368476)) (node (lf 56628003282983) (lf 8120967253) (lf 1153058410315284664) (lf 138555109113976)) (node (lf 106114751783081) (lf 9445746397716005126304) (lf 141303956119745) (lf 106114751783081))) (node (node (lf 1433759) (lf 69823216705591) (lf 62129722662957) (lf 3424615)) (node (lf 2080595991) (lf 15906513101) (lf 13651140118577370775602) (lf 1736788)) (node (lf 10920940892388331929608) (lf 68725987057755) (lf 17114816747) (lf 10920940892388331929608)) (node (lf 12550856883) (lf 1603340847750594628) (lf 3326223) (lf 12550856883))) (node (node (lf 14161240211) (lf 140200551866527) (lf 132507057627309) (lf 3252619)) (node (lf 53330676293657) (lf 1728595) (lf 16980582645) (lf 138550679928886)) (node (lf 1417387) (lf 123709890928797) (lf 14093884496544902529118) (lf 1417387)) (node (lf 9076653869361651925158) (lf 9076870067985174806694) (lf 3309867) (lf 9076653869361651925158))) (node (node (lf 100615582834835) (lf 1613893) (lf 132507192058031) (lf 3383707)) (node (lf 10699552943005631823907) (lf 122609976631495) (lf 7986798647) (lf 126458199326806)) (node (lf 35737416622125) (lf 140202833862871) (lf 141304359002353) (lf 35737416622125)) (node (lf 1116994424628641944) (lf 66527500738601) (lf 3440961) (lf 1116994424628641944)))) (node (node (node (lf 22541666164741) (lf 1564735) (lf 16040960235) (lf 3318163)) (node (lf 50031738724379) (lf 181426532859980) (lf 9445818464107210014928) (lf 1376296)) (node (lf 100616656707747) (lf 991329) (lf 2056315) (lf 100616656707747)) (node (lf 132504104607917) (lf 6778806307) (lf 3195139) (lf 132504104607917))) (node (node (lf 82209907429036952849055752) (lf 69823216672799) (lf 68726792429613) (lf 3211631)) (node (lf 14966595743) (lf 14832738445) (lf 2007251) (lf 1884262)) (node (lf 8560118009301034123400) (lf 68725987057741) (lf 16846119099) (lf 8560118009301034123400)) (node (lf 12550824083) (lf 1892455) (lf 3227927) (lf 12550824083))) (node (node (lf 14295474329) (lf 9371810785588751483038) (lf 9298226494919463764140) (lf 3449251)) (node (lf 106113677910169) (lf 14430150867) (lf 16980549845) (lf 123158187999296)) (node (lf 3154468903) (lf 9298167940976811344028) (lf 14093884494345342271550) (lf 3154468903)) (node (lf 9076653868811560468630) (lf 7047274597) (lf 3359031) (lf 9076653868811560468630))) (node (node (lf 118209782161559) (lf 55531042021381) (lf 1080995317913796782) (lf 3506559)) (node (lf 15235080355) (lf 1108003719927611542) (lf 16712130775) (lf 125359358771296)) (node (lf 35737416605737) (lf 1144037465621479582) (lf 141304358969569) (lf 35737416605737)) (node (lf 12819325099) (lf 7584161833) (lf 3547567) (lf 12819325099)))) (node (node (node (lf 92919001391241) (lf 69823350956091) (lf 9224444023324234498218) (lf 3309923)) (node (lf 51129505521691) (lf 15705260236) (lf 9445818463007429755056) (lf 138549740404776)) (node (lf 127005875298467) (lf 6241869851) (lf 8389615675) (lf 127005875298467)) (node (lf 132504104607889) (lf 15772459235) (lf 3350935) (lf 132504104607889))) (node (node (lf 14027071633) (lf 140200686117051) (lf 132507057873125) (lf 3408241)) (node (lf 1318945) (lf 7584096337) (lf 2023635) (lf 2080894)) (node (lf 10994736874783114616866) (lf 68725718556701) (lf 208915598884956) (lf 10994736874783114616866)) (node (lf 11437512784544503578646) (lf 108203214782563847118569510) (lf 3359011) (lf 11437512784544503578646))) (node (node (lf 14228357272) (lf 175926223028272) (lf 69826572574823) (lf 3219847)) (node (lf 123705863938193) (lf 14430134419) (lf 8523817079) (lf 139650862661696)) (node (lf 11879702699) (lf 69825498701915) (lf 140203773386943) (lf 11879702699)) (node (lf 101717107875993) (lf 62129454243881) (lf 3522871) (lf 101717107875993))) (node (node (lf 963857191877664914) (lf 1630279) (lf 62129856946281) (lf 116558433779736)) (node (lf 15369347235) (lf 5839167513) (lf 17114783927) (lf 131956697071716)) (node (lf 62126769446957) (lf 6510321697) (lf 141304358772929) (lf 62126769446957)) (node (lf 16980123835) (lf 136905372803303) (lf 3195211) (lf 16980123835)))) (node (node (node (lf 112161730035853) (lf 69823350956079) (lf 68726792478821) (lf 3506533)) (node (lf 2214846491) (lf 5167947789) (lf 1007715) (lf 126455380754476)) (node (lf 1384489) (lf 16846135515) (lf 17114833147) (lf 1384489)) (node (lf 3959873587) (lf 1876069) (lf 3211535) (lf 3959873587))) (node (node (lf 5570256915) (lf 140200686117039) (lf 139104127639725) (lf 3539313)) (node (lf 35736342732825) (lf 123709085556881) (lf 2056371) (lf 123157516910646)) (node (lf 59926672416811) (lf 139103322218715) (lf 9445872513900345131228) (lf 59926672416811)) (node (lf 105015777091751) (lf 9076870068535266394278) (lf 3408169) (lf 105015777091751))) (node (node (lf 47832447000599) (lf 12953575609) (lf 13503584177088541573166) (lf 3441021)) (node (lf 123708011454617) (lf 14832804037) (lf 8523800679) (lf 138552693194836)) (node (lf 12819226791) (lf 69825364418591) (lf 9445881521099197104318) (lf 12819226791)) (node (lf 136902151184553) (lf 66528037642341) (lf 3522875) (lf 136902151184553))) (node (node (lf 10805780631) (lf 1884359) (lf 13577312605488510992464) (lf 139648178307096)) (node (lf 15302230184) (lf 991319) (lf 2039929) (lf 138553901154406)) (node (lf 62126769446929) (lf 123710025113761) (lf 141304224686305) (lf 62126769446929)) (node (lf 12953428125) (lf 132506789388457) (lf 3342667) (lf 12953428125))))) (node (node (node (node (lf 1327250) (lf 138551351525532) (lf 1117020816129425576) (lf 3277149)) (node (lf 828750302635278472) (lf 5436383241) (lf 132507192107241) (lf 126454307012636)) (node (lf 56628540153895) (lf 6510256153) (lf 1121531563521933496) (lf 139654620758136)) (node (lf 132504104607919) (lf 1153045214564843680) (lf 141303419248833) (lf 132504104607919))) (node (node (lf 11678236816) (lf 69823216705583) (lf 68727060930637) (lf 3457383)) (node (lf 6375596059) (lf 14832738501) (lf 2023669) (lf 1753174)) (node (lf 1333122667527872520) (lf 68725718605909) (lf 17114816731) (lf 1333122667527872520)) (node (lf 12282388643) (lf 1603340847951945796) (lf 3457297) (lf 12282388643))) (node (node (lf 10537345171) (lf 140200551833775) (lf 139104127590605) (lf 3375481)) (node (lf 53330676293649) (lf 5839167571) (lf 16712114405) (lf 139650191573046)) (node (lf 3288719403) (lf 139103322218701) (lf 14093884496544902529086) (lf 3288719403)) (node (lf 9076653869361651925142) (lf 1908841) (lf 3326251) (lf 9076653869361651925142))) (node (node (lf 118207768879251) (lf 6778626117) (lf 140203907735727) (lf 3408255)) (node (lf 1368227) (lf 1108007568553951430) (lf 7986667575) (lf 131955757547606)) (node (lf 35737416622121) (lf 140202833862815) (lf 141304359002337) (lf 35737416622121)) (node (lf 1531963) (lf 7047258153) (lf 3473729) (lf 1531963)))) (node (node (node (lf 22541666230281) (lf 35738356244535) (lf 16846266603) (lf 3408225)) (node (lf 10404368998033204142098) (lf 1794253) (lf 9445818464107210014896) (lf 116559507521576)) (node (lf 127004935774371) (lf 794649) (lf 8523849851) (lf 127004935774371)) (node (lf 132503030833297) (lf 7181492323) (lf 3227907) (lf 132503030833297))) (node (node (lf 11879456905) (lf 106115691405495) (lf 59930162339885) (lf 3285391)) (node (lf 12819095703) (lf 1712209) (lf 2007219) (lf 1966192)) (node (lf 32438747504683) (lf 53332555702301) (lf 2072701) (lf 32438747504683)) (node (lf 1499191) (lf 108203214782563847118798918) (lf 3277079) (lf 1499191))) (node (node (lf 10470228114) (lf 9371806279240076607646) (lf 1957999) (lf 3473785)) (node (lf 123705863954585) (lf 14698586323) (lf 16443547861) (lf 131954281152576)) (node (lf 4228243495) (lf 9298154428528259072156) (lf 141304358985951) (lf 4228243495)) (node (lf 106115288719529) (lf 57731273498665) (lf 3408183) (lf 106115288719529))) (node (node (lf 118209782145171) (lf 125908377247941) (lf 1144046262788374702) (lf 3539327)) (node (lf 12013887651) (lf 1108007568553853078) (lf 16712130743) (lf 126458870415456)) (node (lf 26941055115281) (lf 1144036915530088606) (lf 141304358969537) (lf 26941055115281)) (node (lf 9224227823600260169882) (lf 8121032745) (lf 3342663) (lf 9224227823600260169882)))) (node (node (node (lf 11275468937) (lf 35738356211759) (lf 1941613) (lf 3391845)) (node (lf 1319069) (lf 1679437) (lf 1007735) (lf 1409068)) (node (lf 127005875364007) (lf 6376087579) (lf 8523833451) (lf 127005875364007)) (node (lf 7084346957107568115856) (lf 15369789603) (lf 3482023) (lf 7084346957107568115856))) (node (node (lf 14027202705) (lf 106115691372719) (lf 139104396091627) (lf 3441009)) (node (lf 35736342749213) (lf 7583965201) (lf 2023603) (lf 102266795671606)) (node (lf 129205167038635) (lf 68725718491165) (lf 1711436586065690716) (lf 129205167038635)) (node (lf 11437512780695877238806) (lf 131407277777095) (lf 3211559) (lf 11437512780695877238806))) (node (node (lf 1237015) (lf 175926223028256) (lf 69826572574767) (lf 3375485)) (node (lf 123708011454621) (lf 981902380739747986) (lf 8121147495) (lf 117661971955796)) (node (lf 12819243183) (lf 69825498701911) (lf 9445881521099734106334) (lf 12819243183)) (node (lf 136901614297257) (lf 8121032807) (lf 3359035) (lf 136901614297257))) (node (node (lf 963870386419851410) (lf 6912925767) (lf 62129856946225) (lf 117657945423896)) (node (lf 15369347241) (lf 794711) (lf 16577781975) (lf 136354743648356)) (node (lf 35737416572945) (lf 53332555735073) (lf 141304224751857) (lf 35737416572945)) (node (lf 12550774941) (lf 132506789404841) (lf 3244363) (lf 12550774941)))) (node (node (node (lf 148437157003280) (lf 69823350956063) (lf 68726792478765) (lf 3539301)) (node (lf 2214846487) (lf 7315628109) (lf 1007667) (lf 1490998)) (node (lf 57727649128487) (lf 16846151899) (lf 16980599019) (lf 57727649128487)) (node (lf 3691405347) (lf 13134568226422340206660) (lf 3244303) (lf 3691405347))) (node (node (lf 10109185075051814371347) (lf 140200686117023) (lf 139104396091621) (lf 3359091)) (node (lf 35736342732817) (lf 132505178579089) (lf 1859795) (lf 125356540198966)) (node (lf 1351139265060642858) (lf 139103053766869) (lf 2089087) (lf 1351139265060642858)) (node (lf 105015642742935) (lf 8781695141208057757862) (lf 3424553) (lf 105015642742935))) (node (node (lf 47832446984211) (lf 12953575585) (lf 132507192090855) (lf 3473789)) (node (lf 123708011454609) (lf 1098999269653364932) (lf 8523800663) (lf 139652204838996)) (node (lf 16040452263) (lf 12913153249393756520478) (lf 9445881518900173848766) (lf 16040452263)) (node (lf 136902151184537) (lf 7584161893) (lf 3350935) (lf 136902151184537))) (node (node (lf 10268893321) (lf 15436792007) (lf 13577312605488510992432) (lf 92369446043676)) (node (lf 1368103) (lf 712729) (lf 206716307161192) (lf 136355548954736)) (node (lf 91882494582086001678942224) (lf 1153045214564942032) (lf 141304224555201) (lf 91882494582086001678942224)) (node (lf 16980123821) (lf 136904835899561) (lf 3195219) (lf 16980123821))))) (node (node (node (node (lf 4630618117) (lf 138550948757660) (lf 7449976939) (lf 3211615)) (node (lf 32437539397651) (lf 663561) (lf 132507192107217) (lf 131951865233436)) (node (lf 10847144907794660253730) (lf 991317) (lf 1153058410315186360) (lf 139654889193596)) (node (lf 106114751766697) (lf 1153045214430625952) (lf 9482770506746634698944) (lf 106114751766697))) (node (node (lf 3288604689) (lf 69823216705567) (lf 68727060930605) (lf 3539303)) (node (lf 6375596055) (lf 15906480325) (lf 2056437) (lf 1835104)) (node (lf 11342766217) (lf 68725718605853) (lf 17114816699) (lf 11342766217)) (node (lf 12282388627) (lf 130307766132933) (lf 3358995) (lf 12282388627))) (node (node (lf 14295441555) (lf 140200551833759) (lf 139104127590573) (lf 3408249)) (node (lf 87046200935750735069642768) (lf 6107619411) (lf 16712114389) (lf 116561118134336)) (node (lf 3288719399) (lf 139103053717709) (lf 14093884496544902398014) (lf 3288719399)) (node (lf 9076626847213796245654) (lf 62129454243941) (lf 3391789) (lf 9076626847213796245654))) (node (node (lf 100615985504407) (lf 6778691653) (lf 140203773485287) (lf 3441023)) (node (lf 1400995) (lf 999917328870719638) (lf 17114800375) (lf 138552827412566)) (node (lf 62125695688745) (lf 140202699612375) (lf 141304359002305) (lf 62125695688745)) (node (lf 11585104751532957909034) (lf 8121098345) (lf 3506497) (lf 11585104751532957909034)))) (node (node (node (lf 2751602697) (lf 35738356244527) (lf 16846282987) (lf 3490145)) (node (lf 837756402579759250) (lf 1925325) (lf 9445818464107209818288) (lf 123156577386536)) (node (lf 100617059377319) (lf 991257) (lf 8389615723) (lf 100617059377319)) (node (lf 106114751733905) (lf 13060772241828668530722) (lf 3252619) (lf 106114751733905))) (node (node (lf 14026940553) (lf 106115691405487) (lf 68726792233005) (lf 3309935)) (node (lf 14966579351) (lf 7583965261) (lf 2056439) (lf 2031736)) (node (lf 32438613270563) (lf 68725987057693) (lf 1711436586065690716) (lf 32438613270563)) (node (lf 11437260579116744491030) (lf 108203214782563847118798886) (lf 3326235) (lf 11437260579116744491030))) (node (node (lf 14228324498) (lf 1581121) (lf 62129856929895) (lf 3539321)) (node (lf 123708011454623) (lf 14295916691) (lf 1135043461982748884) (lf 136352327729216)) (node (lf 7449468967) (lf 9298167940976408625308) (lf 141304358887615) (lf 7449468967)) (node (lf 106115288719513) (lf 66528037642343) (lf 3424567) (lf 106115288719513))) (node (node (lf 118209782210711) (lf 14228750533) (lf 1144045712696983726) (lf 85772107743256)) (node (lf 11611218083) (lf 712789) (lf 17114783975) (lf 131956428636256)) (node (lf 62125695672361) (lf 1843297) (lf 141304358904033) (lf 62125695672361)) (node (lf 12953542829) (lf 132506789404901) (lf 3408201) (lf 12953542829)))) (node (node (node (lf 15944059559941) (lf 35738356211743) (lf 62129722712165) (lf 3424613)) (node (lf 1810589) (lf 6241787981) (lf 974947) (lf 100067101294636)) (node (lf 819750800968704162) (lf 6107586587) (lf 8523833435) (lf 819750800968704162)) (node (lf 8855234388183685070992) (lf 15772475619) (lf 3547567) (lf 8855234388183685070992))) (node (node (lf 7674638256168252833928) (lf 106115691372703) (lf 132507057873069) (lf 3457393)) (node (lf 35736342749209) (lf 62128917192721) (lf 2056419) (lf 116560447045686)) (node (lf 837765199746654370) (lf 105180088500219139439820828) (lf 208915598770268) (lf 837765199746654370)) (node (lf 11437512784544503480342) (lf 128108608413863) (lf 3227943) (lf 11437512784544503480342))) (node (node (lf 30238247673875) (lf 1441187619047604256) (lf 69826438291503) (lf 3391869)) (node (lf 106113677861009) (lf 1744981) (lf 8121147479) (lf 131955623329876)) (node (lf 16040468655) (lf 69825498701855) (lf 9445881521099734106302) (lf 16040468655)) (node (lf 136901614297241) (lf 66527500754985) (lf 3391803) (lf 136901614297241))) (node (node (lf 1253401) (lf 179227241136199) (lf 62129856716849) (lf 136349643374616)) (node (lf 11544101026) (lf 8120967255) (lf 16577781943) (lf 138553766936676)) (node (lf 62126769446953) (lf 12986944728738600452128) (lf 141304224751841) (lf 62126769446953)) (node (lf 16980074669) (lf 136904835915945) (lf 3260747) (lf 16980074669)))) (node (node (node (lf 1302673) (lf 34638576148527) (lf 68727060930661) (lf 3359079)) (node (lf 4228128799) (lf 14027432133) (lf 811091) (lf 1523770)) (node (lf 1333122667527872550) (lf 9224371956933029675162) (lf 16980599003) (lf 1333122667527872550)) (node (lf 3691405331) (lf 1603340847951945826) (lf 3260687) (lf 3691405331))) (node (node (lf 1237139) (lf 140200551866551) (lf 132507057823949) (lf 3473779)) (node (lf 53330676293661) (lf 132506252353681) (lf 1728691) (lf 126456051843126)) (node (lf 1351139265060642828) (lf 123709890928845) (lf 69827243663455) (lf 1351139265060642828)) (node (lf 135802505322647) (lf 9076843046387410583718) (lf 3457321) (lf 135802505322647))) (node (node (lf 47832447049751) (lf 17248559295) (lf 140203907735787) (lf 3539325)) (node (lf 7084274890716363292816) (lf 52232641372183) (lf 8523800631) (lf 123159664394326)) (node (lf 16040583343) (lf 123710025195735) (lf 9408965512754617893054) (lf 16040583343)) (node (lf 136901614182553) (lf 62129454227497) (lf 3375425) (lf 136901614182553))) (node (node (lf 12416393367) (lf 663623) (lf 13577312605488510795824) (lf 1277980)) (node (lf 30239321546787) (lf 8120885273) (lf 1153058410315284712) (lf 138554572243056)) (node (lf 106114751783085) (lf 1013431976714698912) (lf 141303956250849) (lf 106114751783085)) (node (lf 16980123805) (lf 136905372803241) (lf 3227987) (lf 16980123805))))))
set_option maxRecDepth 524288 in
private def p2484982 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x5a420c875e8c07119c1cb84128bff0bec18786748bbb0b9c17484f504f50e4e266839309810f060d581a900090ef61de84b107810c7e28f831e8b5f17742d7428b8c160a2a00ec60b003917f630586088593190c16445b78c8616da2d5c6430b55169632985a48bd7194c3d440018ca6000201ec5eb007917062f585c08baf19642eb45f98c22180a2f8c6110be100ae31c802a8b6718e431b45a98c721892071c66301c5168633185a0894718fc25145a78c82128a1c7c613071d0b262ff82c88b4b17f4164428b8bf20a2a071c5b301c500f62d4803c8b43169c01e402b8b4a00aa00ec5a1003916762ce801c8f33074c3cc47f5867e1fd218fc2cd063d1ebe0cd87ae8f0307343c0478783ba1e1a3b3c4c50ecd20fe2638764907b08e42b882609077114c41cc389075d167e1b183808b17167c00e40018b16000231ec47b090611440bc875e8bb717ac2ed45d58cc617522f9c6630c7917160c681810049116614584590be6194c315423182660a2c11885c4906f0d44172431b86360c642ac482188ca123a328c06b05cd18b615082a9091d16c61ad83590ebd166600e85990ca216c2176c4670aad0b9e17384b305d9167e316859e8f7311843dc88208d73135c26c86b8906b110c24747d7803e03740f787d6869b02441a648338a1a14ca418c06505d120be41784fc8f3307140e180670f310aae01b82ab00351dfe11b82350049091e0c7877e848b091412380248abb0a841604037802600da2adc55d095e156a417c5c90a6d20b61598482869f0fa427e434b869e0a341a5482b80aa0ba2414c3911041209e0c882608f7701541a882e88c97129425487ba8c9314342a346158c92191c32586590cb618543e848258cba14da411c6590c2a0e92410c4ef08c20ee240fc4ef0732130240ec4af094a110429d4783839a1e0a40dc72b0ca9206639585b8902f144c40ac32f0a6517ee2fd828a8e532014394825490270e241e687cf0fda0e7a408c4b305b90c7e19e831e901f12bc0e1480d80b2015c2c747eb84ce1faa405c0fd0245202629888078eae120a3aec10b0eb9201602d84e50365200e13a83b0900306240bf80248f1714bc30cc78b0c311ffe20f85308b37166c00e47fd84ea1fee1c483ac8ff3077439647f783be1cb23fac4b9094e0e1c14f82dc8b7f178c2e787da8b2b16542df47f38222070a2dec64b0b791fc603681c68beb17d414547ef817609523f6c7790b751fae1c4839c8fd301ac17547e784ce0f741d247e581fa047a3f1c17704b11f8628d86b28fbf01ac0e2460583ae140a2fbc10b03851646302828b0b2217da38ec101043e06c225bc4c9096e0e4c38e853a8fbb01ac0e347db89c604140d847d982e6109c3ea47d78042062412682608fab144c10685310fa71cc412947d1873e126c29847cf879a041408f4743893a12643a14121820a0f6409046018cc618023e6c0d7031e076413047cb815600c401247c989721f22136c26d05b91f2616e851d0a3e1f1e136829285a30d7c16882e48f8b019c01247c38b0a036c1c347c18432094a3dfc2cd05b91ef62e586548f7704441df47b9896e155a0c9c193030a00923dbc4d309f91ed628685308a97137c10c845307a61c222a4c54b092a15223d9c51903cd1ec624c849d0a8d1ebe26f822303651eb624e85328f57114c23d47a98be60a2a3d3c241048600923d2c36309e215622c9c1f50d2908c62c985fa845f08bc11847a386aa151a3d0c51d0a3e0a4a3cfc0f10d511e7611d823d00491e6e1c483a08ec70394095461f8ec6187a3ccc10f00491e5e26184e70ac213fa284c4ed0a09141e28384a50a110a9615382a50a751e5628d853a8f2713142824791898609f4282478f8a1a10ac29845e98bd209623c6c5130a6509f627484eb04f91e2e31c865c8f13042c0d281c68edf130c3b7478781b60212118c23100491e0e0878783046a1e1625a81c88f0708d40e047818306043c095477f830600923bec483074a1dee31987798cb218523bbc0470eeb03c4002473d89e20ba22f4c5e90e7a13f22e3c6590b8d1cce39986148ee703d434a477183be1aba3b7c5770a111db61e784fc8c2f192c30b476b8aca1b2a3b4c6a10d6215e435747438e86094a3b3c4e907e213fa3b2c4eb0a051d8e33186308ec3088c2a3475f803a0a2c2cd86530be51d760e181c7015a01ca3adc3f909fd183e308860e8eb30b2c17547578cae18ca3aac7530c611d0e2a286618e861982311c5b9023d174e32586228b2f165c2e947538cc619823a8c6230c96199a3a7c64b0c911d3605d82588e970d442a1474987220eea3a3c6670b9f192c2e74745820a0eba3a1c6630bbd1d0616582e48e7f0ccc299463d8c7a128a2f6c4e3075e12840da45a38bda00742c985a28e7b165c327473b8186095239cc3390e6f0cfc14947358e620952399c6590bc11cc62f086578cb2195a397c1d70e5b131c281472b8cc6187a394c5df0b97198c2e5472787fe1402392c2550e47192432585e28b1f000400e858b0ca6166a2c6c0010b1e1632390c6390c311c7e2cb85e88e3b0cec1a282928e37007c01082488e330e241cf471780020a2c2c686430be91c561a0853a8e27144c29847118a621c3e27e85c98cae1964323417d803a05f42cc86510b911c3629282928e170fd4088812a8e1304141d784a10361) (q (ReplayFast.packedGroup 6 0x1c843f548ed898a23b244ac41f112a23923aec1a50eb917de0d285f68c3f187c23e41f983f219fa494c4270f6923a626d821b08ae1512427c41f0ead1bfe20f88e911c91b3636685810af21bfa366c6cd0aea1b42369c84f0da615a436649278afe160c36649258d9216043724923847611942ab48e5883e1c623f8c41f0a1a1fc2427c56d0b021c02365c6cb0b021bba40ac6c70b021b5a3f8c52f09b6114c32a872b0fe106e60cd822303711fc61c483c7075d1ef626386a28c97066c3ed87bd0a65092e0d28113038d079600a808481f3000c07c40ad877212b41fb81110c96070c0e38507098602b434f822d041203bc002806d04f102b60f28111077212b40e183f709520eec0e380ad04be092a3c2c50d102910460d387f087730fdc282415d909e071a021c1a309d20e441f884c5077e05741dc81130a52104426081ed008600123aac50d09ba107c1ee875508a2115429888e50caa0abc15a87530b62151a0e0c7850381248616584cb068220d248fc441086a0a4a287c52b05250726287841b0a61060e0ec818f03061dfc01280670391247603584f90eb123e619388f892371274298411589ee04522e4c7b70b921ed248cc1d300ce021248bc0b304b124562db859c8e2b132c38a482987de20a2058c46109de155405885569227143c20e85309223030c12c490f87ee09ea486c4e70ad613fa47fc3ff11fd198632486610e75242e1fb890984f6240a2c7c10101fe163a483c5830ec9241616588d092070b2c27588d08b5f15fc2d747558eaa1512480c6570b750936056824c91ff139c2b4850091fb131c28248fb87fe1604283479387fa1e4a47cc5110a650c8e2998531053a0c8c2fa48078906201c404863b06460cac287871f018918462748610818b094c12c80b9042a03143af48f78b82047a47ac4e907e21e4a465c1751195237e2bf83f90a0d1d0e22988de8b7f08642df845302ee1d0a479c4e70ada1cb2397c4ed0e5d1c9e27681d50e4d23c61a1838091df131427681d511db0ff42804807900e14da3cdc26707961e6a475c4c507f21402474c6170cb61ed238cc3c70e31087610d821d0ebd239e20c88e68c1305a4304875f11cf143c29847ab88aa11443af454f85660f443d5424b8a9e057c12548e5883e0f7440448d3883e234a471c2530bc616f445348e188a6086c08188df908623763a883b29037107c3fe881b0f69236e03587e905ce12fc2a881c491b30ba40e3815b0162092a3fdc3c709b6114c3fd483b878e20ea3fec4dd08a61ff246bc28d063220d246ac7b504321cd244bc389112d234e33286570f69234617582e5015e01c601f8070919f210c24d83ac918f145446348cd82ee047a465c0c504b1232616582dc918f145c3af48c580aa0b9a461c8b30cc923061cb84c0856f21440e342b1856e0ac245fc3d1075911be1fc83a9053e124c245815708dd09be257826f075122f605f8376917713a41fb850091730d442aa48b785660fac24048b5884611f2459c77907410a9e1d382a704e122c6055836c8b7f05dc10c85bf0f8109be152826e915f228423e48ad8aee16ba455c5610aad22a62b08502914f05dc32c48a580aa0d442ee48a38d6a144c36140b9842e02e412a48a18b66179244fc4eb0e8122762bf84ff07e609ea42ac4ed10a9226e1d58402913316a42e8483584e20b723e2c49d0a8904560e7877f0386071408a87c4904b069c00242bd82de108c4094001833a067c000418d831a0af441a47218e4220923abc7b50eae11f244bc5fb08562256390865d0a61224e00881208bf710ac1cf45af89d613fa046c1e703d2102404685af0bf5167e2b5859e8e9b05dc3a64891883e099c298888f8cb6223630b83a48137084404d825490f3144c39f409b813607a20a4c14908b11c760cd871c80b3066c02c88789117117c29185549113059410d8252910f13dc1cc81130775221634a81fb0cfd18a60cd87da886310c41458628910705d406082589103058423e459188a2151219bc591066d21fe1c5839e90fb21f4005858c90fb03fc08f487b8fca0eea43cc221036521de0bb825290eb132421e853a90e71a54224843b052521c626c869c90df082c2ab486d845608a42cd486b817e09523b5c4fd0c9e1c7c12946f18ace15f437841678ed61b4a0a6c167029a047a005c00b0249083e0b2820f04a521a633f886784021a52432c09f0142151a112c519044a11542a24863889a0eea424c213109104262db810890c30d4442fc45309b6150a20bc451082e11f23aac75508f9217610987ee90b70f94092406f80de0baa42cc21b043a167242bc6a705720e1a42ac1d10a05214e2228439052521460d3884f834a0012426c77b08f901be037836b05c9212e184867090931464421415d87720efc0ae846c822f039408b477d82de108c159877c88d7055c23548478a32084c422c2530cc2210a3d1c4dd0f45210e26d84530a891ea62718105079a1ea2420c1050f530e241d84663855a120a32cc0110cb100660b68019027d19661f581248ca707fc33f464388461f9a158c2b10ebd19060b582528c7f0c24351421f820218fa096c21f025918fe07f880c8c73130c35846378ab21aca2d1c16f090509de2d182768c4b05cc241461389d2130c2ba861187e613fa305c4df036104b60cd8101025a06c424a81e68c13) (ReplayFast.packedGroup 6 0x23222d5c3ff0b0d152e48787908a2f0f7421182b30c49005e00b86a6873305dc20f884c865b0864196435591661732030c5ab00c10cb6415854a8563170405340eb911e14ba00bc0170d41017e3d687da80bb06ac260402b914a151a00bc017118a03ac34e82190d621cd433f40178d160e644e989db01d61a9434e83550432012c4f1867f0bbe17942f380bf0b961d4c35a860f0f621e8c2a487c5036206cc28a851708aa05dc07f805d00be0ac41bb832d0f5617d42c6801700550e664ed804b13a613ac16580eb0d3a08644f185df0b961d4c3dd86ab008e00141cc869f0a3225b43d749e390d619fa3ddc5cb0d6a1eec4bc4399873206a44e349538b961d4c0d988a50c911cd605f8734918b012c4ed43af88a60eba415c82b118a12743ed45758aea1d6a462c45307a6210c41587510e111d1e28c860b0e8e151a41cc7670d5520ae2e786670ba216a408283d30a7e210a3e2c6ab0c261ab22a5c21908a6152433686690b2e16a42a5458b820a0f5c1d985ed04e6231225fc105107112d63e281b0805700240154199896a066425f882b03650e860828802805300a406340a78e56172c10c81050fb61ad44bc8709033e029c22b858a84d709ac1d046b58b961d4c4a945ad8432084c35a458b80c216b42c58175023d0ebe3958753075e126c42f49e18d46277e17786a4904b044427b81d3049620940e349d587c21aa24e2c411138903ae35389d509da075c4ed872f11fa03ac2c383f304f6247449e40eb93aa276c075893c93bb012c33f48d98dc6275c37240eb83ae011c07588d893b70c0435149d9898a140a4ebc177108d275635389d386161aba4e8c67f00961a8a4e7c3990d55216644489bd04aa216412c48d989f201ac165885111b207124ccc1f70d2903ae0d184f900d60b2c4cc800501d6271a4e6c389079a17ea39ac7350f09272e18386a29393195c3c242f785ee1a924e3c521099613024e2c789000914061ff85008c5718ac22d44a38b52128a280c4c30a0114fe24d853f075d270e129825502ea031a4e0c16b04b126fe1ed86a890b305d442c49bd816a02f42ce424b89ee092a317c62f08b2150a4ddc13901ed14062ba85009183147446043bf87320efa26ec4dd0d65060e088818285db148c17649b98222060c09549b7808e00124dac0d7019600924d9c21502d2094a4d8c4c507f2227203fc07f0eb126be2b4856b0ddd26b603482489157146c45542b78222074c15b43bf82260efa3ccc2450f3122a626188a893570c0417a86d4916f05dc45b496b8222125c256896a8293101c0a443b792d60edc3f44045808a00124d3c9a7125526a62bf83f30a0d269e48e83b710a225aa379c3e707c21bca4cdc7c711911cf62b2836305960d0439e8381007e266a4d2c03f009924460b98910934706ec1df49a188c20eea1d3c3a70a75207e29381a9103d267e16e82a504e122b626188ac932f130c4cb449787ee142209ac3970a5204d21cfc49708460f7c1cf499d898a0fe42d747ed8fda0e824cdc095009926660d181c692fb0fdc27481df0a0914260ea850884af25f412b47198ef21c624cbc5770a05265610682529327175438f865703d2094c04d8533062605ea4c8c3db1245263e0b984270ead263626a87109317144c44a4989884a14da4c3c425066a14da4c2c58f0369260e21385309077041441d4981864220ca4bfc1f30d3d25f645084808fbf13e43ef497b82d624424bcc105035d182e0cd860a8c2b185427e49778a1a1c424bac7790fd525ce0b8875e92e307743b2484d8f821cc43da4057833e015c0da449988461c641e3884c836f199c42141af836e12640d744dd89ba1a924b7c4ed03a208b241bc4a1092e06c23fdc72b0ea61fec42f8273106d25b63dd854692d713b40eb87dc8213042442c49698d5a05dc34546598ce21ab432c868a92cf14343d143c384f20f0a4b2c6ad10861aaa4b1c3eb07ca1bca4b0c41f0749257e24a85308d8b1b142b586ba8c17088c305495d897623ca317c54702a2150a00ec01d0c5d20c6169883092b710a43af4599839e0712063c599018d256642d84230fda1f9a4abc20b041a1564293869e92ab0e2426f8105079a0ec431385d30b2e199c4a9c7b10fb525460fa869e929f118413d494d80221704090486381fa218a09ac135086e1174209494383be250a44ec94509fd18263f084cb067a14ea237c43f08dd09f613e889c815b13dc056417b82f61822470c4db11c111be262846e829b0f7c0a6477d87d61df2390c3cb0e411c26271870880df13e403747fd878e1ff2491c4d909f91ee627787b88fd70f2c3f541b989be06e2479c571124502b60ea80ac8fd313e43f4441189f21042365c9270d951bc60ee88f282cf1bc40b346038a46180a4a5c4af096205640af8412919b0f4c46645a78b2e169a380c03f01091b4e38086d312930ffc283494780921dd2325c513041a192a4a2c4e70d65250e1ff857f0a0d250600f8013127f01d4042493d85ea1a9249dc29f058124e61c483cb073d11fe014802708fd24de27b8111038617dc412422d845a068c0e1493581de0012499c25f0a7524c60248004925f109c37b492d82e61dca472c1fd0d291dee3bd88e48e33108c38c410d873204341dd492b89d623f23aec0030eb9200e1e5838910050c8e0e483229173113445c47218652))) (q (q (ReplayFast.packedGroup 6 0x1a7410c84df079a029c129888904aa05d405084eb00961a9433f80b50a1a0e8413a862112aa195c1ac85310392256a050c68b04fe1a7410c84df079a029c2df86ad04a605d444484c704fa15fc1b7872d058e0e8413a862112aa195c1ac835b014220cc0e48541866a1d7a163c07f0d4909fe16b853d09da075c13588fd12d21ab41e287a30d56206c26e86a5083e1434427853110121d5422885410caa0abc15a820b0426180410e869f058e068c0e2805504fe0b82182c3050d4520ee16584eb115a243c468482b8afe1d6a405c06d03ea01323f3c9010f69169e1c485a70fb51f7e21185e10bc617943bc85bd0b660a161d28125050a120a046c29d01191f4e1e6889684d71ef42bf826a8e7f0f4c229898e860b1abc18284df09b61254356869d0d561f9c39f46798dce01ac33c44958612125232cc2530bc616f432c449587ca134426f84d30ce21254357869d03ae265c39fc3010d4d12561f284d30d5e19c41f284d309be136c24a853d0d621a7435584dd1016075c0358177049621443ef820b008a19fc3e9873e90171abc34e868b0d5625ac26e40298052120a24ec49d036512d60cd85191016182a080c7530b96115408084b48fdb0c1c35740a184aa094c01380a08c4b058c312458b89c6162a27bc4f70fd91d1e26f8746897f138c25f479989e61e6240dc1d7134d200e1e8881a8e87136c3a147ed839a26e23eec4cb133d0ebe26d83ae8a97136c2a5474784461d1a3ddc3d311c114fe27c88da89cb125429f44bf879a12fa1d0c4e50741060e27b81828f6313344cd473389b620ea270c4e110051ad627388aa8d37139c45442ed89de0bb21dfc4f7077d164e263897c85e30bc4352458d817a096225bc5930cfd11be0b987d31251116627b86aa87cb0c1c182c04f0d5d0bce27c87dc809f0c141f2804f0afe0bcc41c404f85e60f94182804f0aee20e2027c04f07ca0bcc35886ad08b21a7407a869502e6223a22cc4c5092e1aaa179c30507ca0bcc4ce89de85e7013c1f283fd060a116445686a505e60ff41dc876e88b3013c1f286b10d5a114c1e8898f0ee50f96184830507ca15dc261804f07721d944ef43e587ca0c240278305128619c21f2c6ad0d521ac428687b0818319c44be86aa816f02dc06043b983be19c21aac69b064b13a41dc404f809e1a2a137c69d04631ab42df86aa809f013c03b884a809f08c4182804f0aee130c16b8671064a0fe421e84ff096e09ba192c04f0c261aac18283250d520f64082826707120b7c34a81f70d3e0d5430543258aee130c135869c85bf0e240b587ed0f9d08c6182804f0aee0b7c11887670d6908c616f804f12c61ab44b4869d0d521f04399821904621a7c321899885bf0c140278577098609ac338404f809e1ac2158c28f08dd09ae2768604809f013c345414f829e11620cec21312a1026617e86a4809f0c24027809907f20c1426285af13bd034641b83b08133013c19283050afe0ac427483f30fce1a7435484ff095619c4182836f033a19fc41580d10f6a20cc20a8321070e0e0415f83510c9219b438f8253111205844e1848d01321eea0cec3e50a1a1cfc17786550cbe196c35289530e3e185c250819d033e2164135858c8563013c19288410d561a7435483cd014e1434182836f04aa222417782b10e7e0b7c4e18649013a19b42cb897885631954158865e814302840634841860a15fc276867103ae140c255827b08410c96182857f04320c9434e84ed108a23aa192c219060a1a7419287e78ce2075c4d44325860a09ec19284ab0ce210863f489de864b13b433881d70649013e02786b08463066c28c817704a6177c2f085e50b9617543a987790b66105c305871d03ce07a42a380ff062a1f9c21084230461013e02786ac9057195432f87530e3e0b7c324404f809e1a2a405c1e702130384083404f809e218c420804f04261a7c286882b0cfe0424213859282130eac08486a907220fc40bb84e907d61434298865f0b821d5c226801110160eea084c41f02ee1434298865f0e3e220c32d86170b82086c10c83df10fe0044084812290831a2c027884110c705dc28682530bbe17842f187530cae16f42a287b5089a107c23986a9108f13a41f8839110f5210610c869d108221160eb86709083084c34f81a30416013c27481c50386044c338832d80c60012027c6b10d161ab4355804f065a075c0bb88470d3e19c41e9845310c62112027c68b009e1ad6356832d8d560cb434e42df9112095405089c2814f08642ef85e30b961cac35a85bd12f2210416f80a6911f109c4264863931e164a422c50d0cfe20ae3a687310e7d013e34586b10d561ab40bb88470d3e068c28684ed05ae1fcc10581c5009e01ac4ef404f8346071401f804e8fe705dc42241b78ba606da3ddc46300491ec61ee88908f5706e434f440382e622d2192c5050a0615fc20141ed864a14ca020c04103d91e8e22983c7109d1e4630c89388b3713dc3f94305860a1a9a060c0c10b351d262e587530c16218c2a243058a7a093c00b83050ce11cd63a486aa8c4b244c4b94017802e1aca2d5c1df0f25031605c891312e6031200bc0170d4d152e229872b0ea6233a251c3890945005e2a589db002e274c0ef893d125616ac41f454b93b6005c4e981df127a152c26584eb113e1d643c980af06d60a3419e85f584e2) (ReplayFast.packedGroup 6 0xb463988536858f0be435242b787fe13fa158c4f3004a091423485568517172c395870884ff1ca4352427d85460b02054c0a9049109be3ed88990f5108c60b9842704a6177c2f085cb0cae087648d8804841311243ca42058d5611842af41ed88861a520e2c3cd139a23dc30e41a18ad61e920cec3311311065628881ec82a7068409787b28293005c26983db02e61daa0a0c6a301f3005c26983e481831eb40d9404f82e61a42021c24f040900fe32b87fe802f1abc00b8077008600fc027819d04d6130c2bb876503aa20ea02ec4e907ee13fa027c03f0086013c0a484df028100fe34580f9033a010c00b80770a7a093c0a9819500ba00fc34f84eb098615d4060830d0ddd06562618577115a0d0446487c9074d05a647a827a81f3005c135819d0086005c03b85770c7e0b2c49083410fba1fd404a80f90099053e0d5800480bb078447a8908807f0b2c27585210346271c1c8827b007e0d0402e414989d61a7435181d5092a1404356404f8a7a013a086c7b510660a74188814881a314a41c940438d5e010c35840c182ee084c471406f887e0ea2021c04304d6005a01fc4ed0596068c262827b0eb201bc01f852b09820e5400240b78a561302053c35d0b4a181a036c24f0411017616582d107261ec2021c1530a1a01b4262801700860ff4284805d0d3e16b434e80b709d20e4405386ad02d2034205bc4df0a1a09ec05b85cb0b9e177c333885d04aa2594324867f016615fc1a888f0816f066c3d7880500aa1a94275875880bb13141fe85090d3a137c10c80c10a1a053c35584e90722029c35680b70bbe1d4c2a2844d021a0014167805c816f086405b414f898a0ff4284869d0236053c13f8098829f086428688430cda1c7c05bc7c104aa05cc05d84b68087054c036801700ee093c021869f029e1a2c0f088df11ea02dc355416989be1d2205bc9d704f61b0408282fd0e8e02dc46c414f80861a7c109806d098a005c03b84ed105625a432c404380da005c0218077049e1a2c34e81e111be23d4118404382a601b400b84c509da20ac0d1853d0d161ab40a780c102d20fc41c884c1059609e44d18042818314a42958737018105a6286827b0d561cfc34a81f50cfe1d342ef875310be0d4417e889f0d49053e26284ed10561ab40d1850d00ee23d435587f30e7e082c34a81c51016026205bc351113d013e35184dd009d01b603686b080571d4c2e5851900561eba036c6a90a1a054c263801700ee14f4127806d032a067416584eb120609ec1d580b70d16243c27f869d0d4e161c10c84df018611c4330873b11aa0d441a985df0852106c2ee85cb0ea601542a2814f035d02de03b89030596131c13e86ad083e1a743da884d11aa0f7410c84df0caa196c0b489530c2e02dc250800104d20e720cac06d02a60874263826f098e14f41d586ff04f6065413fc6ad0d160ffc2d7421d80da054c10e84c704df1aac24b868a843b005c37f8175098e1ab4345857f0e4d01b603681530d56005c10e86ad014e09ae18686a6843b107c3f388a6814f131c053406d802e054c03b83ab04f601b4481819d8132005a036c01702a60eac13d853d00da05d40cac4c70596227c037828d063217d20bac30d05fa1b7a036c4ed075609ec26d83cd0a1a1f4c1c484c70d2a02643ac889f00da0d440ba867f06860674464864904c6230a0bac077012201320aec4290439054e31f80168283013c351413381e21bd2080c1750b1903d627c806b056e09ea041c453117d01fe1f783bf0009005e357853d049e19c418284c700fe020c0ef859307fa1e4c28484d1002e250c3b781010d7e1be437d821908de03d41aa410187fa131c284892b0d4a1a74356821907a209d42a580d18bbe24b43e0408380fe0c140418670818312e4294852b0f8e0b72041c4c7049e14f4060868b002e020c35584e911ea1d9c41581d70aee25a4356869d0d62143410c87c10bbe178c3a985bd0a8a11344268473108d020e29e824f0182005c34584c70756020c358857706821cbc137882b095e21d2041c3ab0a7a093c06080170d16131c16b850d02021ab413588df0afe0fe44ce882b0d3a1a9425884af04320414158808306720a4c21983d904ea0344226848d0826122c01a815302820652068c8dd0a89020e08280c101060f6413a838106a2192433686690b2e16a406841018a1a0eac060847108a605dc2df83d30d3a13b40eb827b123a1a9413a87bb01420ecc1d680fd093e0e343ab8425020225942a5866b0c6217e424082b50b62011c170805502b9040610582130386068c34f40a188a6143439585d30c62199c23e848110be106421282b50b6101fe1828671049e14f435480c1002e02843588577068201fc3fb84b3095e1f7203fc53d049e030400b80a10d6215dc1a0872f0d3a1a2c03f86ab0f8a184c1ef8177043214f412780170f82177c2f287df0b9617543a981010b66266420b869f0336146430581e903ce151c07f8351062a04cc1c0837d0b8603641458295058101fe127853d0182005c2bb872f0d161a7426381050b7e1ab413e807f0d4a09fc34f860b0ba216a41d0427f8a42266438a816b082a204a03fc57709d601fc41f40c18a7a136c26f84dd0d56206c34e40a1898e02844a180c10dfe1ab2050c4c70d1609fc34e80a10d560e6435680a78afe1842050c68b04fe)) (q (ReplayFast.packedGroup 6 0xcde38586aa86630fbc355431587e61aaa17fc19107f6124a17cc3cf13190b6e30c87fe815f02bc0f242d3859a1f72168c51313050ade261850283bf077c47642a586521e320f5c1cd032215c441e84f30f9a26d44ae87988297077428341478c8e195c327871f03d504be2b18794823b109c2d141098a321d82083c01f005a24fa07fc4f10aad038e1c580ff025e038a070c42b0e21024e289820d03361364322864f0c8e172c2ea871f0212195c0d981e901360954388853300720c4c049808c818f144c26c84fd0212197c2988533053a08340cd81b100f2177c2ea81e903ce0c4c0a580e1081217ac2da83ed020d01e6106819b09b206c40d985130a6214cc14e899504aa051c23c811d004e01e404e837302fa031c47c8624821308340cd84d90e3e165c2ed899504aa06c40f3809b028e009c08e89150211068627e864d0b66191c32b842711ce1c4429b84830a220dd40d041438ef2195c0a141d5883e0f741ce406585a60194175406983aa273200ac0690d5a0054351424d84ea09ba00ac5810e5e005434e41d588561e2a00ac4c70b02184435584c70b02077439684b3107e184425789450a0e0fe4025872f03aa0b741e286f10d520e24352868b074218843bc82a505a21ac406d87390bf61a543eb818b086e0054130878703de252c12642a586820bd435341d584e20b6c152829f0f860adc16886f70dc21a0c0ea86ea85a31ac435386a50d160e843a88966856f1b8c37686fb0d0a07564b389c90cc901a60ee824f056e131c37882d10b021b3449386cb05f224940ea892b059613ac487875905ca01a446b836a85f3093c0ee86f10da6259c332865700961e1434342d183ba0b4428342b783ba093c40a89490dad0a6e0f7869e83d726cc4c3817b042e07aa0bdc8e711f2261c3af817b0b190a5e252881084ff135c352426b81ca0f0a118c42d027e0a6c1d2422782f2048a015c223005501660cd805913090876109810c840314a4260410d8a1a005c26986450c9e191c3a9871f0cae19242a282530f6a11d408640a5844e07a4052854683d723e41298255016a05ea0eac4eb0b5504de0f58159026d06ae27789a082eb0f7c30b874f073e13f20aec3e309a613f432386570c9e1c7c286810111f20574388414388561f4209dc20d0c51013e0b5804e8187144c27e86450c9e264c32340718a26191432786470baa1c7c32b81e70136094c0388530815b144c27e87110c8a193c2ea871f03ce026c1298071828a04ec0be406d861e010200ec01d08b5017617f86a4809b08540b18252809310fc24940418d161abc020806d0c7e15840fb869f009207541ad883f02e90126100867f00ee0adc34e86a50336083440285cb0bbe1fba020c0410d15010e29e856913610106357863f008207541ad826a808318fc03686b10082010c10586af00da14f418480770d3a0124352805b05f21a9c18a856b066207d41fe867f0d5202ec20f82308093090c29e8945059601742a8807105d1010631f806d0082010e021804912690106036807703ea013429381430356010202ec4c700ba2422036c0c30d5e0a5c2b0856b0ad201b433e86890d261a3c13f869080db030c357829700da02b427981d50ad615843c983490cfe087419b43498ad21ab214bc68b0d5e18fc263806d03aa1c9c477835b0d2a0a5c3534337861a1a6210ec6a702e624442f285b304fe1bdc211821c84ff0cbc13f406f8f8e01ba036c06d0d150b1e308890880db01b435782c701310b461ff86ac858f01dc31f82b792161e5a13fc42705a22442036c0c300d908c612a85df0bc2172c32b895f093a14c2061c6950d16030c357863f0462075426388ff04fe0a5e35686a91222228428b427f81861abc31f81d506b61a9a118c1d509e601dc1fe892b0eba24c210ec6fb05660f4424141a1852e0cda061c0c30d5e18fc28d85610692068410e86a7058e0b2c3ee421d80ee1cf404c41a18d160ff43cb40c38d3a1a540d086af0d62030c11882550bbe17842e586570c7e09fc15b86a90d4a10ac10e42b78bc2195c26387790d5210ac29b85310642126c1ac88c884ff251c3454231841a1a7c31f82c7098e01dc11842518a7a25142b482b6846313c4165893111a2207c13d41a18612093c03b827f0d5e0e34059853d0612068434f82310d6e1b0c36288a30d2e1aec1aa83430662109c0b98387078a0ab440442318d2a1ac418487d906290686358869d0d2a149c35380b30612068431f83430b3e1a941188314834315ac29e89450612082c12881a10aae113435184c7066201741ff83fd05fa1b9437084990dc50d6613183a284ff0c24127807706b21a7c357827f071b1a3434781e106b509fe353863f098e14f44a2830900ee15ac198805d07fa243c482831504fe1b0c45186bf112a1af213fc20d033609fa1adc53d128a15ac39643598a7a0c2412780770d5e25141ac838d0d1a1a3c2b5835a871b14f4184838d0d6e1b1434b8173066209641fb83fd0bc21afc38c86bc871b149c31f86a70a7a251403b856b06620f141fe890f120a1a540b982590bca16cc1c6844d0aae082c35882310d490e360b98403125e11f21acc53d0d5e2514184824f00ee26bc1ac868d06b70784396435986120c521aac6b70d820ffc198c4c711390c563de86a70d5a0ffc48643059142094a170c6390d5d) (ReplayFast.packedGroup 6 0x74c0c18067048e018c06b81bf037a00140998762837b06f40df81d30306019c123806301ae01dc2768793082e071c094896f0522012c0ff81c08523060c0338247082e09ae34f84ed03a61e4c0c1806301ae014416b872f0af200142fb86a904160054135898b0e0d09ae17a86ff0dcd071e27681d30ec623f40228050837f074c47d86ae837b074c0c18067048e018c0888239037a06fc09581c709d20afc49a822d870e025c15541c78306018c06b81d300ee04cc26887f70f26140c26181c183821ba417786dc83831aa40e086ff0dca0bbc36b41c18cf20bbc36d4133800a03c41a4411183a6019c123806301ae04442c281bb0962134437e87030e0a001437f81328307074c093c783136a02140e9812700261dfc0e0417b8d5a0fec354411183a6098448c824681af035c009859e81af167c06b801f00420fdc1c683f503060cdc088845903a6214414b82f3038e08e403185a301de273c135846d0522102c207836d05aa1004116817a88030a5c22c84cb08020b6449942d585aa119c2678539135606ec1c045a38222074c4288459065a071a2cfc8510229167616584f10af5166e06c80cd00490b3e1678004815313c41d68555006602a41c040df812a037a2cac4a50aaa1564054c2450f4e057c05441718f4e0eb20b1c17102c616722c9c3510701043610c810c8b1b07c433f45898d3e07cc35045878d161e7c4db458589d2036c130422d839a0444116422787461cd2006c00d044d05e62f5862a824b132c1a0853a801305e4004812487eb0fd403187748b07117c44583650add080e09c82028aff13f4327871f013e094a2bec45310be11ec1a882ad06f9034e069802482a30d840a840e189a603822bbc38105420e12270c11f10321382218c4d902e91026043808b0e2d05d61ed817509f90f262898576850b0f6c3db817582ea193c32386350b821de4211816f050905261098148853b083426c819b0a26177c2f085e30baa195c3a781e711f214cc3b6892308120a741e4843088c3066c10684608af70d8c172457789b21c422bac72509f915ce0bb8877083e0f7c4574419883219222b7c5c5091d15ae06780dd004915960a389908ac708543af454b8a9621d2294c2bf070902b60cd84d909fa0834322864f0126172c38f87db132a095401380ac88df1c3c40b43ad89e20d8c2ac41e586760d1414940e786aa0eb42198529082604d400180e70009068600f81e482f7012c1034151873211ba04fc259013e109c323864d0cae16cc4af847d034205440bd453f86c20a4a22dc53f0d46152c27d87e1002e12bc264852d0ed213ec00b86a1061219c40ee8502846b050435040f7839e071c2cc823508b5000e00180f68a971abc4e5853f89921e841a387c88a570c3c338451785720cfc1be4509857e1e72019c38100660df221ec34106fa10f424387dd09661552280c3630aa910fe20f843e896b088c25a44ff89c6169a070c50d01c1029628c80a480db046c03644f787ba1f7a037c28d00dd0cde0ec8336829715e40a5408389b6020a20bc1d1082d00de06b80368213137c084442d8ae210b21b7c36f0b0d13d61b7858886d70dbc1b5436986de0da21a5c36f06950e161c286a686ff0dfc353438387061a9a1c0c3810d4d0df61be86a6870f0e1c35340d981b21a9a06ec0dd0d4d032606486a6819b033435340cf819e1a9a1afc35f0d4d0cee19d86a686730ce435340db81b61a9a15dc2bb0d4d0afe15f86a686f70dec353437986f21a9a1b2c3650d4d0d861b086a686c70d8c35342b985721a9a19fc33f0d4d0d161a286a689df15bc353434386861a9a069c0d30d4d13a62c286a686830d0435344dd8af61a9a26bc5650d4d13462c186a6896315cc35340d581aa1a9a251c56b0d4d06ee2be86a681630d6c1c983150952129c1b985570162141c0dd8248882f15b411c8260866f105c19b407980f213f2116c4590459128643e8123001a167224ec2e5129e156a21fc3db0c2905a626281d709da05a421f4499898a1d6a24bc3210a6d12564798024891b0e641ad855689170d5426041e580ce079223cc2c509460e82034c33300d111ce08d804088df0d6c2aa446b8e462642234c9b50109119e4e78459034a1302108c211016a095220bc41700261dfa0f5c23903d50e9e03381c0852f074c201414b89861fe40a587c9074e0a5a231c22312fd0f960ed83e488c304143ed85d10b2a23320c7c6a1120e1a9a01bc18f006d117616583970981116e0728118887f075c29f8502885b119411d855a8833134c00b43ab875611aa135c26b0d55105e49b86aa835706ac35542b185621aaa202c6110d5501fe03f86aa8807166c3554325864a1aaa125c24b0d55100646086aa8307060c35542ed85da1aaa1dbc3b70d550fde27b86aa87eb209435543c387861aaa1f9c81b0d550fc640f86aa826b04d435543ef8f721aaa1f2c8bb0d5502c605886aa87b323d435543d390521aaa08ac1150d550f3644386aa877f180c355411382261aaa1dec4630d550eee23486aa876b119c35543ad88ba1aaa088c1110d550ea61da86aa87470fc4355439989de1aaa1cbc4f50d550e4e27486aa87230fd4355438d87ee1aaa1c5c3ab080904661d5811886eb0ef4355437387761aaa1adc4610d550d661cb86aa86ab0e4435543498756100213dc3ab04f5)))) (q (q (q (ReplayFast.packedGroup 6 0x7a41808323062e00ec16440b98a4e155c244846508be149c2ab844d097e041435881c50d2a12dc0fa815905a6188432b86270e3e0cbc43588cb017214dc0e488f9042a256a0acc557089a12fc31086570c4e1c7c358831b05260a540ac86a3067e21ac46580b9039223e42b1415985ae0bbc1a583ad0d4902064a286b304a21a2c44e86a9080a0f2c35a844d090a117c25f87950c4e0c6c2cb829302760d1c34f86a31332099c16f4015880a13ec00b86a104521a2c04086b108c60052040c6a909f6005c35089710d4a0e843108779139a020434a82230535044635484fb0d5a044400b86a103ba25c428186a5096612bc1c9812185aa200c35841118d521ab41ee805f0d3a01dc3598945113a140c0ee83b90d421a2c44d896905da0444358841f0faa1a7c29383330aae1564226847d0c66195c090859b06ca0d8401282930576125c1c341218d62107c1ee82b306b1044635982ed00ee251428183b90d16077435086b50fc211341dd8559022222dc31d871f02420c6c149830102b10486104820d04b21a7c05f81f88223166c1b28361004a0a4c15d8345070d017e03b86a90416017c3588265002a1acc4a2889d0fc21a6c1e281dd07721a8434581110d5a226c4b4812109ee094a090c6ad0d42082c09082b303ee08263ca8415060a20b20fbc32110ce094c33f85e7017e183c1bb88b904ad05661a386a282431a544cc871b024205641a2820882b30b04149836106760df2090c43b076a0efc2aa815906ca0922088c69d04160f1434d81dd0d4201dc1dc868b080a044435282db02421f3c0b5869503ee1a7c0cd828104dd0b6e13d85b90b76172c3bc89790f3601543ac86a282230414126819b0d3e07dc34a816b09c1005627d80170d4207744b881110d4a12cc2578393002a0b5635286a90d5a24f416d87fd037e18844ba86a284cb1ac427d85610ed206de00b86b280bf082c34e86a900be1a840ee80810ada13442c086b30d5a137c286841f06021a8c04183250d1603ae18086a3083e143407586650cae0d0c29740eb8566107c1ee850d0a8a192422a835306ae06dc31e8265065603aa0dbc6490a1a18cc32b83710a5d020e356854f127a18c427582cb0ff502060ee850312e20e4c4a286a50712143413a80150d5a06dc041401588e20bbc00a405f84161a7435484fb002e1acc4a283950d5a15a420282510a06227413d868b020a017c0e2869501020ca415f87a70d3e144c0cd824d09fe0b54352432986fa0ca41b2855306c20a4c221856e81030e9c04041c582d607121d3c48905720de42aa888b0e190206194808106ca0c642a985c50c5a0a4a040c27b04160e1404080d905ce1e9c352869f03360932194c4370b05017e1d3842b0d2a082c194864b0d3e07d433f886b0bbe17842e5865700bd0ca6194832f13a10e9e39086a306861e4429b439589f6005c4a286b30d3a0f7420f83490a061414251855106020acc35183590723243c44f893c86b311c434e8969100d0d2623884fb002e1acc105807707721a2c4b488770faa17842f2869f0cae16cc1208537105a120c190859b055a030a1a1c32f13b90cf64c5869e807f1a8427d80170d66082c11f869f0a2600fc129433789f6005c4a285550ab211341058572807f00fc2f04045817e0112199c3df0482155c22683bb0c3e12fa0aac1550aad0cb629783330cfd0c4e18087bc85b7108c47242d5858615ea069c7a10249032606480d285a7166c1c3429d83fe1a820d9c30d061619da063c72b0b960fa4229810505a5030e1c3855106fd028e05a875e811b1134440403989b208340cd85df0b9606cc2f1874f0bc2195c2ea8513018e07a42988533014600e414e8313011902b6289820d033613640568711084a030a169c3af06a2162a15bc39503521302155c4ef06b60e442ad83ef06c609e214bc6450b9604ec049429189b20f5c3a2426b88b609aa10dc571085a15ac1c1410388ae040c10d88e909ca1522135c4c9091508061ac820083a313ac41f82cb03a22342116c0d5068623242fa829f070d08a60ed894883d70b2c2bd41d3820a107c1ef850d0e661fc439585d3064218c4333857c838f0cf428f82d283830cf43df40a188a6143413a83b30e86082c114826102c202820dfc3410fb906f6274856b04c1060e13080d5040d042e06c822c81cb0394085812b85de1a8a085c10b0256005c35786b309461cba095c2fb01c9042e17a80e481f324c433f40f585f61aba074c6a301f21aca072c1d30d4a13e4035878901ca019400240e581ea1a92022c0450cfd035e1e38389083e144c16d839c80fb13cc251860480c701f40e980e900c601ac27c89c480c7018c072830301d2074c09982470256018c27d80d701b6042c078834903d6060c2c284e906da0c643bf8127857e0e1a085c32d024d03a6074810b065903a608789b503a60212072c0e90d4626dc0e980e50ec6091c099c237074d049e0e9812682530db41bf40e9825204cc0df80630252074c00280e905e606f20dfc06303a610440dec2fb0da904ce06b827b123a04cc352418381b6161427485290efd04ce17d8062824f1e0c23441118af20ada031c1d300c601ac0934063830601f403d806280fb01f40c140638306019c123806301ae074c0de877f004a04440878781037e04cc276841712de17dc022826a837b) (ReplayFast.packedGroup 6 0x128c17a86a502d21a7427385ab0d160c04351803d0d420044356827b08c2227c34f854d008500fe0048671007e20e400a403f801219c401e86a100221ab427383d1002a13140ef86050d1625a434e810500b2118434f852700d20d8c3528275007e16e42ef863102460a1c240844d0aae082c43b40698ab215544ab815f089a166c1c282ad09020a2c3184059807a1a84004867100221ab427383d104f60c043de86a30e5e1fdc00a869d0d1625a423081050d3e149c02186a504ea00fc311404380ca0b2c15b8004807f138c2e5872b07660ec4226886f106d00f6004867109ce15b40ee89d9001200543384009861a18fc17e86a506c600242b6807709ce131c44f82cb04f60ba441c822d1349002e19f82928013002418684a280130c2435187bd09ce14f444e8009074609ec186800a8057214c0924009861a004427d86a108e60c243de853d113a226c354807709ce140c0f0868b0d5a0fac4b486a3000e107c01f82ed0012142c29282930ffe202419f865f055a1c7c48b83868013004427d86a108e60c243de853d113a226c356807709ce140c0f086a912d2001c01f82ed083e1a2c1f586a3066e00242ab8365052611341dd82b1067e0aec23e83870c76032438f874d0cfd004602180150ce20c343388309002100660c58694802315a427387bd0d46101413d800b83d60262004c361067200cc1228558800f09941cd86b109f6001c35080170fc2005433883090d4606fc1658098800f093c132839b0c721ac400a88550ce21a7400581f30d3e07f400380090d15001e008819b06820f7434a829d084605bc33f885b0b7216ec2e585d501c6171c3bc812d0462006409e813f073e0e94098800704c6102440682dd00b20b0c2d0400b8d621a8c1cd80150ce207f434a800b0d1600440b78958801718e4358800983b601a434d86b28003005433880690d1600ec27d80170d422154354869d09be074c1c98001001200ac324835100160262015c41f07ba208c332400b8ce218fc00b86a1059608b44d285dc80131aa420f81d30a1a137c338826304ce1a8c17e86a5059623241908339067e14bc14986550b961d4c01586490d3e0d440cc8200800301f422a86a90d3a074c00b8671044608ac34f800100220f7413489610c3a186c2e085f10016002423b828905fa09da000c6a9083e143433883dd0d42000413182670d460bf435288c9064214bc32e85b30506020c24140018ce21a8404c86a9083e0f7400088230bdd000634e822b08a21154354841f0a1a19c400883dd06121a8c482822d04e619fc14482b5055e11dc436875f00020c9c297865f0cb6170430b812303aa087c2c7849f011200f203ec6a90d3a005c350807d04461a7c35483dd083e1d5c041c16f015d01f626f850d11a61512034c6a908e200ec27d80170d42076c1f28503031e12cc25781210d4900ee27d80cb002a0c3433840158d52005427681d700d21814282805f00760c0435180830ada1a84072889b00f9020e276860504ca017c356803b06021a8c20f86b30a1a020c03ec3f3127900ee27d84d100fa00ea034c4fb0f7a01a405c86b30602005c26886a080d300543de84ab00d209ec210406983ae141c3de84ab095a0edc4ef40158d5213ec34e8015094a129c17087bd04ce02c435081dd0626134406d8507078a01a4356841f01ae0e34046811d0d3e223420f80db0cb605643598535064204441c041598cce196c26f82230c9214bc1a883210701047634586ad083e036c0f786950c86185c32d86350a5e047419082ad070d023620f82670936143428981d50d661a7c30b82330c6a155c046826081af1aa4356841f01b613440ee889b0fd6185c32d80d70a1a144c359869f046615641308365048d035e20f833d03e20cb2034c69d01621a840ee831309a2141c3de84fb05c212ac2528229062a1a2c06b815903de07c435986950cfe143403440d78d3a1344283831504521a2c082827b0d3e144c0cd80d70d4a15ec17586b300aa06e42e687790f35035e271847881631ef413384fb05c212ac252824f002e1acc05c8313036e1a7c289819b041a035c35680b104f615ec35282c509fe1a2c1ff81c48163129c2548315091a02c40ad81aa81af083428984fb01ae1ffc32f871f10ee1a2c1c681c58ee2141a0dbc31309f6005c35980b90f7a0b8425584a7094a056435683dd083e277c27d80170d660d8c2bd83ad0aaa09ec1d483490a0d05663de80eb02230d8c4ef40eb894e12942ac82410f4e166c29440b98f7a0c04251401589f6005405c80cb89a2128c01d40b9802a099402f80b90ada1a8406583510d521ab418086a3056603ac30689dd065e22f2075c3010d46107c32b83430a6d032e00a80b90ada1a8402f86ad05661aa4132841f07ba01dc06583b906b1032e00a80b90ada139c132805f06021a8c28283910d421ab415986a9083e0f741ac40b98d520054132805f0d5a0c04351841f0a5a1acc1b7850d01060774192868b127a143434e84df06021a8c159841f07ba03ac111869f01720c84297865d0b66047405740b99192098c3be80af83de1a52040c01f019602ba02fc4fb0b0215a401dc1b70d41005602f869d0d52044420280150d66251444e82510a061a2c0ee86a101021ac405c869f0a26066c106813b09fe09342e682c30d4a175c32b849d06c6)) (q (ReplayFast.packedGroup 6 0x15e32285cb02761a8202ac645001a01542e5813b0d42026428d8645001a066c2e587db04160044226856701fe0bda02ac4d9011100ee00684fb0365003632285cb020a182c35986450b9604ec082860b033600343ed820b0022113402a855b06c20c1c02a86a300761ac4356851b123e049202ac16709621b4201dc6a109621a8c358851b00561aa40fe84310d29003626c86450b960414305871d0c8e195c32785c100220f5c289803b001a2744050853108ea047a006c03b09b219142e581050c16193c2e0801107ae0034449867a801b1914082819b0b9606d402a87db0442082c305871d0276191c32b864f0b82113400680a10ce2015c02d809d01361a5448984a102da0072050c51311f214c42998407066a05e2006c44d020a113c33882d10d2a015402d800d013a026c47c89870ebd027636386c9059613c41b182e8813712c42ad836303f619bc02d8680807719140cd85cb0fb6082c09d8011089a026435084b10076156a04cc6450b96041430586b28023026c05c86a1014202a400880db007a027410580990d660d8c1d68381070a148c29282a10525026601e84d90132191439587530522162c24d874a8143004401e83d709d212c435686b30142248a05cc011007a136404d809d0276082c10c869f0d66149c1b183ad0b1613bc39586ad0c8a0d3a058c59b10ad0046008872b0522126c26c875301360bdc2c583510a8604141eb85ed0766015413983030d461d64056c4f10d6500461eb8010813b026c1eb809d0e11026e1eb809a81271054223809308f902a61eb84d909fa19c44a6864e8143031c322409d8e56004204dc5cb002102661eb8922812705bc34a407982e60f6c2f4407186be0e0201cc4cb0381009e0cd820d0a2600e412a8995004e01c403c81e7013605140be407989b217642ea85cf0caa01e2046c18d0d2902261eb846f0d61020619c829280fb0d8c054407781ca1a72036c0ad079e024a034c0010d5d018600b86a080b303cc34a404d8cea0c2436a40458e022502014c42708f9005614d86948013000435782fb00021abc18586a100021abc00483d5015a1a7c00a80290d66149c35284f104f6191c32b86450b9613641b1859d0d4601a435684ef05ce1564054805504160c8406040298c8e195c327871f0c8a1d4c26c82190a1a25dc20c87c110660954432842f06221892004c0090d520054327871f0d4a1a8400086af072e024c34f810d0d66149c0148671061201b434583ed0c8205ac4bd820b013e0d8c10286ac8013000435780150c8e195c3bc86a5001210ac1f085310a6e126c190839d04c6099c46486a2805301dc350801500021abc049869f021a1acc29386a5072e193c38f86450b960024030820b042e00a435683d3091a081402c84ef05c61a2c1f88045138100a6327871f009a19342d9842702e60f9c0a38259105a00a202cc3550012000435782ab06060164351406186aa0e6c00086af09b2190412982550d1605cc0bd86ad035603f40d781b1013a067c0308162802b1a9435080010d5e136427e80070ce2005403e83e107da161a03ec0010d5e1a8c074830306c5005600086af0d4a13f400a80010d5e0f541cb401580021abc003867109fa1a9441883e107da1aa43ba868a8013000435786a109b2002402f801480d305cc213864f0c8e193438f86570b6601341298259122606740ca820b042e157c3af844d08fd017e00087ec8013000435784d9001213f44e580010d5e13344ea403f800203d2004c6ad0d42010c25384a50c9e191c38f86570012278426686a908561e3c38985370d661a7c19084ef00be00fc2ac405f84161e9c12a82bf0166030a004c6a1008612ac25384a5035a002435484cd0d4603a4184836309de19c41d6855508ca0ba407589ac8013191c32b8043094e04e421580090f1e1c4c29b86b30d3e0c84277803302e1010e00089d2801314b432786470e3e195c004403f80021abc1b1803d85f61a9201dc36305e100560b980010d5e1a8c2bf84cd137d0046322892280131ac434a878f0856013429b86b30a620d8c288832b0189001e000830f0d5d000600086ad00be004427d80090d66005c35080070ce200543518855058e026200ac84b000f005427d80090d66005c35080010d5a0fe402f84990a0e13ac0ee86a505fa19c2000c4fb00121acc00b86a10076134401e883900220024359803b0d520004003403d807a19c413d84fb00121acc00b86a10076134401f86a305fa0744352403f909600f61e880090d66136c27d80170d4200ec268801103ba005406d89710a0e215435283fd0d3a1a2c08280a10d6204ac1a0814a80770c34338893d09d600542d5830d0ce20024359803b127a005413d84eb00ca00f428684fb002e1a840ee80110d160c04351889f059624743ac835101021a7402a885f06d60014082866d063a165c15b87aa807713ec00486b3002e1a84186867103ba00ec1c984fb00121acc00b86a1061a19c40ee872d13b500f627d80090d66005c350830d0ce200443b48971127900ee1ec803a80231ef442584c50029002601f80b9007e128c0048671007a1a8400886ad09ce0c0417a80150d461a942d581690d1625a434e83eb00860d5402c869f041a21dc2f185e50b7a16cc45b844d0fca089a02cc2cb0a4e0fc40a7845c808700243388015007e) (ReplayFast.packedGroup 6 0x215c1c38381057e05ec0948095004905ae18389d082bf017c4e8414784fe0634438410f826a051a067c15f02d6009204ac13502de0622039c15902f207340318137019e15ac0878783038602540d3819d016e01ca0e2c1cf0b090636035818c81ab04dc0bc80d502b207341308191048e05ec31b817d097604e41d58402819b0e04066808e8383056c0bf41bf8676036c03840f381e60e1a0a5c14b070500de1c18037091d06e62268011029d06de01f86a4836b1dcc34541b380d205f405b803c836301a4269820b0b2619220d7c059136d06860ac813702fd063e48e803c828b04f40b381990289052605b863680170ce4005406d80d2093c004829700da009a060c14502fe09840ae80c0828b053c0a2817e817705640bc8260802f1ac405d818f002d02ee35486ad0176068434f814910d106860fc80bb8d5a04bc35480bb1332060e00b86ad09a613f4327871f0c8a1d4c2ea85cb0d3e084c112884910ba15d412989bd0ce225a40bb85b701ca12d434e40bb802e134c27e864f0e3e05cc14285e90f821a2c05d869d01ca19c2079c0f3070a123c18c8183029504860d0812083570e6c05440f3806200dc358409d845e0afc0794037855201a401b8081082a0c84286852f0cb61d3c3db8293086604ba01bc3390329006e2c280a1003608bc15f80368103027421982a900be0204351409d80d202744e540c5816e02b40c0409d813a00fc062827b03461a92062c03105520314205840d019604f40c080b70d49027619c82a9013a0a4a0d1c0b7015a1d020a3c137028d059e0b481670049067e01886b0812f13a406d80310efe0afc1c28319012e0d3416c80db09d205643bf8237057e0e140c188510fd20bcc023827b022600120cec13702b218da0ccc13b02720a4a032c06500a1065e0218030832b272c034418f861600c20c6c2cb016e17720a3c14702fd062e226818081df0274077418982aa05fa048c0910405014604880508037024400d408f8122023a04bc0970cfd061e29e84f4830b14f423641838a7a0db20c0c5550d6505fe2ab86b282fb156c359417b86ca1aca0bcc4b10d6505c61da86b282df0904359416b84861aca0b4c23d0d65059e11d86b282c70d9c359415d87761aca0adc2330d65056611c86b282ab1194359415188be1aca0a7c35b0d65052e2a986b2828f08fc35941458ae21aca09fc5670d6504f61cc86b28277149435941398a461aca09bc4f30d6504d629386b28267057400b407d80fa0e1a098c3e9079103de03180f68057116c015412f93aa01a2095c1cf026504a625984a506f220d208fc0310d5904361b086b281ff135c35940a181220282037c4cd051e01ba074c9990d61037e26a83d702d617a2069c16b07d215fa065c4ef0d6502de1b186b2812b12ec407407d89ae04a203dc3cd1375014e0d180b68097073c035824b136d0106266833f04d900c6020804b0062014a020c1ff008100c626e80310082012c06d811f13c1012e26e800100620cec2a581c68083137400080310676152c0e3812e8063137403e891f01d20d0406982b9008201ec018804b06fa02ac06f404b80f6010403e891f09ba03a409285210096166c10180ca80f7247c26e80e90682215c069404189ba0104359807d123e03a41a080d3103a0ae404a80010256124c24783a9077a02c403d85fe81d30104359800100fa272c09540958082000403e84dd012a152c1a080e90d410256020807d09ba09ec098829303ca110440e810d0d46132c09284b901fe01ee3ac8857012a01ec4d2410d80fa0432098c4dd051e10d4069812f8d46043602086b300020c1c095407d80fa01a421a851d01f704444e5409985e21a8a03ec293007613741a280db10ad01360768584808304d402684410a7e01f402084dd0436142409b407d826a0792026c0410a3604d426e804d057e1e740f2812f026e12941b28494809b010409a84dd009a15ac0f28386809b061441040418a361374000807d021a04e41a280fb0572207442b8099026204ec3e5836306b6166c24986710716046c350804d05f6010209dc46502aa123a09cc13502720a4a04cc07d0a36137404c413980fa146c26e8361067602661c080330b2a04ba03ec07d0a361374000891f06c20cec21e837d0db2121c177809880fb110409a853f026a146c26e843d05f60c1c0f2807d0da904de28d85590ab612942438794826b01a428d8435021a272a04cc4dd0a360264352413189ba11041a2848f10ae20740aa87ca825b1a7400486b08257005c367412183261612083c1510d65011638081068027004c022411f867601c206ac0d50cfd0476084869e81db076434540e381da038a088c1bb0249043626b8124813f193c38f864102d60fa404f410b88d62652024c2b9009103fe16e8271051a0ae428b88b1070d03ee2648445068a1e5207ac139030503ce09c810a81df15bc34a40038272000a075c1350d29038e09c813681af200434a40cb83021a52064c17f0d29006e09c801a818f10ec34a40c58272112a061c1870d29030609c81968173112434a40a9827203ea050c139040d027621b86948137062434a409989e21402044c3850aba0e0202dc0ef0d29015e229801080ab14542c8400d87ae136400684fc8077001c338400d8c8e195c006805500ae194c01d82a50d6100ee01d805513a1))) (q (q (ReplayFast.packedGroup 6 0x21c434e850d002e1a2c02180db13ba0fb449185c90c8a191c2178427083a1d4c32b86ad106623e427483210b2618ba00bc00b002e01a4286835505ae010c4ee802f0d5a24a432a85d50ea60bec35282cb072e0104012869f0336088c0f48153014a042402d805501160d742fe838e808b06bc00540358ee6002a019c00b06aa0cc4037813d029e05141b98021022d009600584cd0782034428784c0803306d400540178736002e034830b00d2002c00b81410d4200d400c80170d45006609780250032002c269803309fa191c32b80af10f21a7a012c0510033002c11a8017801600640308017003b277401d4017802e009400c800b0d520f8c26986a109fa172400e864f0c8e106c38f86571112040447c86a907c6002c269875f026602d42ba4017802e0066034806300be00cc01d80db035a073c356801909d2011402e40638016014402f80250d520f8c3db86450c8e1a743a986570d5a260427480330076036c0058381015e0d4408e405f80a20094354841f00160f8c2e440178016005c3504025804a1a2a02ec77f012e049a02dc4d30a1a088c0cd805a804b00ec019802480b717543a985f3014a07a42a380870116029a028c0510d6100d6442803380b600cc23880690de600d202dc6b10016005c350805180d214ac021805f0d46132c1a081bb00d2036c1c3803d11920a7c2fa403580160384354403380d2010c35686a9001600c4358878f0cb61d3c09787b6805f13a4018811b0322028404e804c805302b409d81630c6d005609e8015089a020c23e402580b626da00ac1350381004e25e82cb0785002e0218007004a005401887e1001605e4338806301b600a40888341070e0a8c1c080b700260b02014c015001619c432989e1015a02dc4188050804f018c06d8012804b01a4295800b02f200543f08027033a05ec0d0802901b602ec0ab8025006a00cc0058179002a1f84034802f00460262019c341070d009e003800b02f200543f0802f004600a4018867101b609840ca81110682009c13e8386805f0054005802902b205a40b3825d00d20c3c3f081790ce200bc0df80b7018a15dc226869d052605c4008868a805f19c40bc89cb0682011c1c38075005e0212014c00b02f200543f0825b004600a40ec867103b601743574029801600a40e7803a8053005400581790fc2023401180290002078a014c015011a002c01987e102f21aa401480730c6d00a609e80290d3901ce34e86a9002a002c04687e102f205fc086817b01b600cc014807702ba07940128293057601f2019c01511ca002a014c11f057a03b200ac0150d61008e0568148802b005400586a900d200cc01180d5039a01cc05d80c303221ab401480a0804700cc0348015001605e405186ad0322025405481bd04c2008c0aa817d06f603d40bc8191091e05f4086807881530054054800a812b06440bc80a9037a161401080950bfd02a60ec803a814701a43548871087d00a609a817907b60584123817b02fa18dc226813d0ef600a204dc15b014100ce04d800b02ce03740bc85290136002c0b380dd02b201a40bc86a90d5a0f6c20f80a3015a00cc2bb838506420ab429b865d0b6611ec22681990301028e35686a90d7210fa04dc069061e002c0b38015016e056406e80130ce1023612d800a80270764009407981de07b41494015800e1aa40d58015001605e403c86710d86036c09b8159039e098404d80d70192167c033812b023206942cc4079802a19c4034800b0d5201e404680198d3a1ab400c81c4811b107c06d81790d3a073c05780bb0d3e026c06b851305f204540bd84bb033901e60ac869c802b02a400a403782d2064c01b4015802a1ac203bc13d027205c40bf4015802a1a2a022c33f10ad00de06d817902d201140b340158d52002c0348015006e05e435681b9036500de0bc816902ce035c06e8036802b13641a7841f0c8e195c3898014808b0afc05180b701e500de35681b9057e02340778037021a0a4a016c13d02ce0302013c02d0089002e354800b0d42065403480270fc203fc0928415016202e401d80310d5a0d0403b817307b613644c880790c9a02cc2d98663070d02e601d806d8fc203fc09280b9018e266403640b180621ab443481f902e61a7c08580770075009e034830f0ce21a840058077035a04b435886a100d21aa40af80270196159435640278d42057c03486a9032a002c08d85650d5a009c34f80b104f6068c01e406d85260434036831e814703642944095816e02b409a80c5019e18da036c341008e0332005c68b00761aa403486a1001606540a3818d07c605dc1a781750c9e193438f85b300da1ac43f080ff024a1054439869d08fa043409b818a80db05dc4ca80e90d3d007619a8429105d002e3508069032a05bc354814701461ab406586a907c6051c27e864f0e3e191c32b806d003a1a7409b810f012a166c005406d8d3e0844036400b82a2002c094406d839223e4080869f041e15043c6401d87c6051c27e86470cae0724327871f0202050c0dc806d0d3e04d40a681650162004400e80b5042e15d2058c135027a041c075809505260cfc058414d820217a412980b5041608540bf801d002204f2051c3e309fa191c32b81c911f2193c38f81010b8221dc3f18987029a028a0c6c19f0d59062625c80c482df057c01d41298196) (ReplayFast.packedGroup 5 0x46c26a86ad09d21edc00686450c9e191c3a985c10cae172447c8913106610bc2f5832103620e041a88547001e1a740e78120801f0004082886d02da003c091400d801a06dc00084f900d6214407b4015800209ec00a8019807e006a00ac11b0029000e01f800280170c3c18386728007010c3528003003200ec00e81bb037e002c4e5401d80020f5435884270b91000e34586ad002e00c400c801d000600ea00ec9cb006603e200dc6a5123a272a009c01300010056057800680271a2c02b869c801b046c2c6800780021a74345800d0d3d000600080688007076427481910092006a000c9cb000201a4012800700ba00ec00a802108b2014c014804104fe000c1a080470062002c01581bb0d5a1a840278005034a044c2338013089a13f42f4864f0c9a02cc38f85b304a6120410582ad0396019c03e4003804200940018055003e014c015800700ba010413f86a1009e17a405f801c803f001c0148053004a017401d81cf009604fc0ce83690156007c016400380422144010800708b2000c16c805e800700844288007004211640148015004a014c02e804104f2000c02f80450a76097c01d81cf08b2070c08982ce80070174022853b0006061a020c01500b2214422e402988b2017400a82cd08ce01ba010c021005200f201cc033000900a601d8007004a017400a805908ba27744db81a901210086003803b004204fc01480db005f016c005402985ee001c010813f00ba00ec00a805908ba01cc01c802f00820a4c0b18029008e277418f8169011d00e6012800700ba005402c853b0c120d1c149817100ee038c2094021800e065c127805d00760c2c1a081bb0222036c0058381070e01c4020803906a224ec13c82a7004206141ba80fd0b121d1c34e407383e6001a02ac053029e015403d405b821a0ce41c0405380b600ea001c00300a501be00281a700bd005e00b86ac80570f9c356400b8056002a031c2ff00150126024800a80c3024c005405f84d6002a02ec45b0015016e1fa800a80b30d5400540558662002a029c07f0015014602c800a808b214c00540418872002a019c0f1001500be222800a802f0fec0054015899a002a003c00705ae01a435880170d4200ec072868b004a005401786ad01a60c2c0a3402f80160cc40a783cd136d005600586a101ca1a2c034845906aa0b5c26980d30d5a0cc403783ed0f6e087434f801501ce0a4a012c00b035e00ea00bc0070076012c0db4015801613341668052800f1ac40038671002a04b4022401580d221c434e8045002e010c0bc80250d1600cc3568427069e0fa4098864d0d3e16cc00a40258eee002a00bc04500d2)) (q (ReplayFast.packedGroup 4 0x120423e82ad05320dfc4638860800b00ec02380050022001c00182d700160142001c03b0002010c13d818d0006063c34e40038076000c023800500120142008c03b008e00e4345400f81fe00ba006c03b008600c44cc818300d9002e00084d5069e027c35840078d42000e03480430006001c000815902f209ec007803c800f010c0018179000e002c006400f816e02b417284b90045003600086b10d3a1a2c02e8011089a031401e400b8086000c0058007001a1ac4009865302ce009c000827b034602b4032400d800205e413d800d001e005436180310d8100560008011089a0bec00a80b7015a062417240158dce00c4372400f8d5a00c434940078086002c0018006801b036c0bc801703b21ab40068826800f05e40078015000e056c09a802300790056296803502d6026c009c1d908e2036c0bc87cd04c2091c0bd8088801f1a740bc86ad001e1a2c0dc82fb0d4a02dc01b817c801f036c08d801703220034026400b8086000c000827b0bfe068c005400d832205e40b382bf00c61244040814a8007010c001852b001a00040c6845307ae046c13d86b1002607cc02e869f0a32003c318806101f5003e000875305f6003c42f400d8a56000c021800c801f0d4432886a4801b0004006811b04f60064009400d8002005428680db07ae) (ReplayFast.packedGroup 1 0x1a418386a300d2000401d8043000a0d04003800300220f5c4ee84d5069e0034322864d01be1cac3a985b3016602d405e800f000205dc02184530206)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2484982 : (runProg 6 (evenMask 217) (s2484982,get4 s2484982 0) p2484982).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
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
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h36 h44 h58 h64 h74 h82 h94 h100
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have u90 := (R u94 (R u82 (R u74 Z1331 74) 82) 94)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have good : Claims4 f s2484982 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u94 Z1546 94),(R Z2694 u100 100),Z3716⟩,⟨Z578,(R u44 (R u36 Z1827 36) 44),(R Z2884 u64 64),Z3972⟩,⟨Z922,(R u44 (R u36 Z2234 36) 44),Z3100,Z4164⟩,⟨Z1212,(R Z2484 u108 108),Z3308,Z1212⟩⟩,⟨⟨(R u71 Z321 71),Z1565,Z2765,Z3786⟩,⟨(R u7 Z714 7),(R u101 Z1933 101),(R u57 Z2927 57),(R (R Z4019 u26 26) u90 90)⟩,⟨(R (R Z994 u18 18) u28 28),Z2329,(R u121 Z3138 121),(R (R Z994 u18 18) u28 28)⟩,⟨(R u57 Z1253 57),(R (R Z2565 u18 18) u58 58),Z3388,(R u57 Z1253 57)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z1594,Z2793,Z3841⟩,⟨Z775,(R (R Z2060 u100 100) u103 103),(R u121 Z2945 121),Z4046⟩,⟨(R u82 Z1103 82),Z2367,Z3231,(R u82 Z1103 82)⟩,⟨Z1388,Z2645,Z3515,Z1388⟩⟩,⟨⟨(R Z515 u3 3),Z1657,Z2837,Z3880⟩,⟨(R u1 Z823 1),Z2196,(R u57 Z3013 57),Z4141⟩,⟨Z1182,Z2411,Z3291,Z1182⟩,⟨(R Z1441 u90 90),(R u36 Z2661 36),Z3615,(R Z1441 u90 90)⟩⟩⟩,⟨⟨⟨Z153,(R u94 (R Z1552 u90 90) 94),(R u37 Z2710 37),Z3755⟩,⟨Z606,(R u36 Z1841 36),Z2891,Z3980⟩,⟨(R Z943 u3 3),(R u44 (R u36 Z2238 36) 44),(R Z3104 u108 108),(R Z943 u3 3)⟩,⟨Z1222,(R u57 Z2490 57),Z3315,Z1222⟩⟩,⟨⟨(R u7 Z343 7),Z1571,Z2770,Z3816⟩,⟨(R u71 Z739 71),(R u101 Z1939 101),(R u121 Z2932 121),(R (R Z4028 u26 26) u90 90)⟩,⟨(R u82 Z1000 82),Z2341,(R u121 Z3149 121),(R u82 Z1000 82)⟩,⟨(R u121 Z1279 121),Z2588,Z3410,(R u121 Z1279 121)⟩⟩,⟨⟨(R u74 Z473 74),Z1600,Z2799,Z3860⟩,⟨Z788,(R Z2086 u33 33),(R u121 Z2977 121),Z4071⟩,⟨(R u7 Z1139 7),Z2374,(R Z3235 u64 64),(R u7 Z1139 7)⟩,⟨Z1392,Z2649,Z3545,Z1392⟩⟩,⟨⟨Z526,(R u36 Z1728 36),Z2850,Z3884⟩,⟨(R u82 (R u65 Z845 65) 82),(R Z2219 u108 108),(R u121 Z3027 121),Z4146⟩,⟨Z1191,(R Z2430 u103 103),Z3295,Z1191⟩,⟨(R Z1470 u30 30),Z2665,Z3619,(R Z1470 u30 30)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z1556,(R u101 Z2742 101),Z3763⟩,⟨Z652,(R u101 Z1901 101),Z2910,Z3995⟩,⟨Z952,(R u37 Z2278 37),(R u57 Z3111 57),Z952⟩,⟨Z1226,(R u121 Z2516 121),Z3324,Z1226⟩⟩,⟨⟨(R u71 Z368 71),Z1582,Z2776,Z3826⟩,⟨(R u71 Z751 71),Z2025,(R u121 Z2936 121),(R (R Z4032 u26 26) u90 90)⟩,⟨Z1032,Z2346,(R (R (R Z3180 u30 30) u58 58) u64 64),Z1032⟩,⟨(R Z1363 u28 28),Z2618,Z3469,(R Z1363 u28 28)⟩⟩,⟨⟨(R (R u74 (R Z491 u66 66) 74) u90 90),Z1614,Z2808,Z3866⟩,⟨Z797,(R u121 Z2102 121),Z2999,Z4077⟩,⟨(R u7 Z1149 7),Z2382,Z3247,(R u7 Z1149 7)⟩,⟨Z1427,(R u36 Z2653 36),Z3577,Z1427⟩⟩,⟨⟨(R Z540 u67 67),(R (R (R Z1761 u66 66) u97 97) u100 100),Z2859,(R (R Z3942 u26 26) u90 90)⟩,⟨(R u82 Z894 82),(R u44 Z2226 44),(R u121 Z3037 121),Z4152⟩,⟨Z1196,(R u44 Z2436 44),Z3299,Z1196⟩,⟨(R u94 Z1529 94),Z2675,Z3658,(R u94 Z1529 94)⟩⟩⟩,⟨⟨⟨Z261,Z1560,Z2755,Z3780⟩,⟨Z705,(R u37 Z1908 37),(R u57 Z2922 57),Z4010⟩,⟨(R Z966 u67 67),(R u101 Z2304 101),(R u57 Z3118 57),(R Z966 u67 67)⟩,⟨Z1235,(R u121 Z2529 121),Z3382,Z1235⟩⟩,⟨⟨(R u1 Z398 1),Z1586,Z2784,Z3830⟩,⟨Z768,Z2051,(R u121 Z2940 121),Z4042⟩,⟨Z1076,Z2356,(R u94 Z3203 94),Z1076⟩,⟨Z1367,Z2641,Z3508,Z1367⟩⟩,⟨⟨Z499,(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z2829 u39 39),Z3875⟩,⟨Z802,(R u74 Z2150 74),(R u57 Z3003 57),Z4137⟩,⟨(R u71 Z1169 71),Z2394,Z3260,(R u71 Z1169 71)⟩,⟨Z1437,(R u36 Z2657 36),Z3593,Z1437⟩⟩,⟨⟨(R u44 Z553 44),(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),Z2872,Z3958⟩,⟨(R (R u82 (R Z914 u66 66) 82) u90 90),(R u44 Z2230 44),(R u121 Z3041 121),Z4158⟩,⟨Z1201,Z2463,Z3303,Z1201⟩,⟨(R u94 Z1536 94),Z2684,Z3668,(R u94 Z1536 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u94 (R Z1547 u90 90) 94),(R Z2696 u100 100),Z3722⟩,⟨(R u74 Z584 74),(R u44 (R u36 Z1829 36) 44),(R Z2885 u64 64),Z3974⟩,⟨Z924,(R u44 Z2235 44),(R Z3101 u108 108),Z4165⟩,⟨Z1213,Z2485,Z3309,Z1213⟩⟩,⟨⟨(R u71 Z330 71),Z1566,Z2766,Z3787⟩,⟨(R u7 Z716 7),(R u101 Z1934 101),(R (R u57 Z2929 57) u58 58),(R (R Z4025 u26 26) u90 90)⟩,⟨(R Z995 u28 28),Z2332,(R u121 Z3142 121),(R Z995 u28 28)⟩,⟨(R u121 Z1274 121),(R (R Z2566 u18 18) u58 58),Z3390,(R u121 Z1274 121)⟩⟩,⟨⟨(R u65 Z431 65),Z1595,Z2795,Z3854⟩,⟨Z777,Z2064,(R u121 Z2973 121),Z4048⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2368,(R Z3232 u64 64),(R u94 (R u82 Z1107 82) 94)⟩,⟨Z1389,Z2646,Z3524,Z1389⟩⟩,⟨⟨Z522,Z1712,Z2839,Z3881⟩,⟨(R Z833 u18 18),Z2207,(R u57 Z3014 57),Z4142⟩,⟨Z1184,Z2414,Z3292,Z1184⟩,⟨(R Z1444 u90 90),Z2662,Z3616,(R Z1444 u90 90)⟩⟩⟩,⟨⟨⟨Z155,Z1553,(R u101 Z2729 101),Z3756⟩,⟨Z609,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2906,(R (R Z3981 u26 26) u90 90)⟩,⟨Z945,(R u44 (R u36 Z2240 36) 44),Z3105,Z945⟩,⟨Z1223,(R u57 Z2497 57),Z3319,Z1223⟩⟩,⟨⟨Z360,Z1572,Z2771,Z3820⟩,⟨(R u71 Z740 71),(R u101 Z1940 101),(R u121 Z2933 121),(R (R Z4029 u26 26) u90 90)⟩,⟨Z1021,Z2343,(R u121 Z3150 121),Z1021⟩,⟨(R u121 Z1280 121),Z2594,Z3425,(R u121 Z1280 121)⟩⟩,⟨⟨(R u74 Z479 74),Z1603,Z2804,Z3861⟩,⟨Z790,(R u121 Z2093 121),(R u121 Z2978 121),Z4072⟩,⟨(R u7 Z1141 7),Z2378,(R Z3236 u64 64),(R u7 Z1141 7)⟩,⟨Z1393,(R u36 Z2650 36),Z3572,Z1393⟩⟩,⟨⟨Z529,Z1732,(R Z2855 u103 103),Z3885⟩,⟨(R u65 Z853 65),(R Z2220 u108 108),(R u121 Z3028 121),Z4147⟩,⟨Z1193,(R Z2432 u103 103),Z3296,Z1193⟩,⟨(R u94 Z1475 94),(R u36 Z2666 36),Z3620,(R u94 Z1475 94)⟩⟩⟩,⟨⟨⟨Z184,Z1557,Z2748,Z3773⟩,⟨Z656,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2911,Z3997⟩,⟨Z958,(R u37 Z2285 37),(R u57 Z3112 57),Z958⟩,⟨Z1228,(R u121 Z2519 121),Z3328,Z1228⟩⟩,⟨⟨(R u71 Z369 71),Z1583,Z2780,Z3827⟩,⟨Z758,(R u36 Z2028 36),(R u121 Z2937 121),(R (R Z4033 u26 26) u90 90)⟩,⟨(R Z1046 u5 5),Z2348,(R (R (R Z3181 u30 30) u58 58) u64 64),(R Z1046 u5 5)⟩,⟨(R Z1364 u28 28),Z2619,Z3477,(R Z1364 u28 28)⟩⟩,⟨⟨(R (R u74 (R Z492 u66 66) 74) u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2811,Z3868⟩,⟨Z799,(R u121 Z2106 121),(R u57 Z3000 57),Z4078⟩,⟨(R u71 Z1158 71),Z2385,Z3257,(R u71 Z1158 71)⟩,⟨Z1428,Z2654,Z3579,Z1428⟩⟩,⟨⟨(R Z541 u67 67),Z1765,Z2860,Z3951⟩,⟨(R u82 Z897 82),(R u44 Z2227 44),(R u121 Z3038 121),Z4154⟩,⟨Z1197,(R u44 Z2448 44),Z3300,Z1197⟩,⟨(R u94 Z1530 94),Z2678,Z3663,(R u94 Z1530 94)⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z1562,Z2758,Z3782⟩,⟨(R u7 Z707 7),(R u37 Z1912 37),(R u57 Z2923 57),Z4012⟩,⟨Z970,(R u101 Z2310 101),(R u121 Z3132 121),Z970⟩,⟨(R u57 Z1248 57),Z2541,Z3384,(R u57 Z1248 57)⟩⟩,⟨⟨(R u1 Z405 1),Z1588,Z2788,Z3832⟩,⟨Z770,Z2052,(R u121 Z2941 121),Z4043⟩,⟨Z1080,Z2358,Z3205,Z1080⟩,⟨Z1372,Z2642,Z3509,Z1372⟩⟩,⟨⟨Z503,(R u94 Z1633 94),(R Z2830 u39 39),Z3876⟩,⟨Z803,(R u74 Z2161 74),(R u57 Z3010 57),Z4138⟩,⟨(R u71 Z1172 71),Z2401,Z3261,(R u71 Z1172 71)⟩,⟨Z1438,Z2658,Z3596,Z1438⟩⟩,⟨⟨(R u74 Z573 74),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R Z2880 u64 64),Z3959⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),(R u44 (R u36 Z2231 36) 44),Z3052,Z4160⟩,⟨Z1202,Z2470,Z3304,Z1202⟩,⟨(R u94 Z1540 94),Z2686,Z3670,(R u94 Z1540 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R u94 (R Z1549 u90 90) 94),(R Z2697 u100 100),Z3746⟩,⟨(R Z597 u108 108),(R u36 Z1831 36),Z2886,Z3975⟩,⟨Z926,(R u44 Z2236 44),(R Z3102 u108 108),Z4166⟩,⟨Z1217,(R Z2486 u108 108),Z3310,Z1217⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1568,Z2767,Z3789⟩,⟨(R u7 Z720 7),(R u101 Z1936 101),(R u121 Z2930 121),(R (R Z4026 u26 26) u90 90)⟩,⟨(R (R Z996 u18 18) u28 28),Z2335,(R u121 Z3143 121),(R (R Z996 u18 18) u28 28)⟩,⟨(R u121 Z1276 121),(R (R Z2567 u18 18) u58 58),Z3395,(R u121 Z1276 121)⟩⟩,⟨⟨(R u74 Z467 74),Z1597,Z2796,Z3858⟩,⟨Z778,(R u57 Z2067 57),(R u121 Z2974 121),Z4049⟩,⟨(R u7 Z1132 7),Z2369,(R Z3233 u64 64),(R u7 Z1132 7)⟩,⟨Z1390,Z2647,Z3525,Z1390⟩⟩,⟨⟨Z523,(R u36 Z1724 36),Z2841,Z3882⟩,⟨(R u82 (R u65 Z840 65) 82),(R Z2217 u108 108),(R u57 Z3015 57),Z4143⟩,⟨Z1187,Z2418,Z3293,Z1187⟩,⟨Z1447,(R u36 Z2663 36),Z3617,Z1447⟩⟩⟩,⟨⟨⟨Z158,Z1554,(R u101 Z2734 101),Z3759⟩,⟨(R Z621 u5 5),(R u101 Z1891 101),Z2907,Z3990⟩,⟨Z947,(R u44 (R u36 Z2241 36) 44),(R u57 Z3106 57),Z947⟩,⟨Z1224,(R u57 Z2499 57),Z3321,Z1224⟩⟩,⟨⟨(R u71 Z366 71),Z1580,Z2772,Z3823⟩,⟨(R u71 Z748 71),Z2011,(R u121 Z2934 121),(R (R Z4030 u26 26) u90 90)⟩,⟨Z1025,Z2344,Z3158,Z1025⟩,⟨Z1341,Z2615,Z3427,Z1341⟩⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u90 90),Z1605,Z2806,Z3862⟩,⟨Z791,(R u121 Z2096 121),(R u121 Z2980 121),Z4075⟩,⟨(R u7 Z1146 7),Z2380,Z3240,(R u7 Z1146 7)⟩,⟨Z1425,Z2651,Z3574,Z1425⟩⟩,⟨⟨Z535,Z1755,(R Z2856 u103 103),Z3886⟩,⟨(R u65 Z854 65),(R Z2221 u108 108),(R u121 Z3029 121),Z4148⟩,⟨Z1194,(R Z2434 u103 103),Z3297,Z1194⟩,⟨Z1499,(R u36 Z2667 36),Z3651,Z1499⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z1558,Z2753,Z3776⟩,⟨(R u94 (R u74 Z690 74) 94),Z1905,(R u57 Z2919 57),(R (R Z3999 u26 26) u90 90)⟩,⟨Z961,(R u37 Z2291 37),(R u57 Z3116 57),Z961⟩,⟨Z1229,(R u121 Z2523 121),Z3335,Z1229⟩⟩,⟨⟨(R u71 Z370 71),Z1584,Z2781,Z3828⟩,⟨Z761,(R u36 Z2030 36),(R u121 Z2938 121),Z4034⟩,⟨Z1058,Z2349,(R (R Z3183 u30 30) u58 58),Z1058⟩,⟨(R Z1365 u28 28),Z2626,Z3500,(R Z1365 u28 28)⟩⟩,⟨⟨Z493,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2815,Z3873⟩,⟨Z800,(R Z2112 u97 97),(R u57 Z3001 57),Z4132⟩,⟨(R u71 Z1163 71),Z2388,Z3258,(R u71 Z1163 71)⟩,⟨Z1429,(R u36 Z2655 36),Z3589,Z1429⟩⟩,⟨⟨(R Z545 u67 67),(R u36 Z1773 36),Z2863,Z3952⟩,⟨(R u82 Z903 82),(R u44 (R u36 Z2228 36) 44),(R u121 Z3039 121),Z4155⟩,⟨Z1199,Z2450,Z3301,Z1199⟩,⟨(R u94 Z1534 94),Z2680,Z3665,(R u94 Z1534 94)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1563,Z2762,Z3783⟩,⟨(R u7 Z710 7),(R u37 Z1913 37),(R u57 Z2925 57),(R (R Z4017 u26 26) u90 90)⟩,⟨Z977,(R u101 Z2316 101),(R u121 Z3136 121),Z977⟩,⟨(R u57 Z1250 57),(R Z2562 u58 58),Z3385,(R u57 Z1250 57)⟩⟩,⟨⟨(R Z410 u10 10),Z1589,Z2790,Z3833⟩,⟨Z772,Z2053,(R u121 Z2942 121),Z4044⟩,⟨(R (R Z1098 u18 18) u30 30),Z2361,Z3211,(R (R Z1098 u18 18) u30 30)⟩,⟨Z1384,Z2643,Z3510,Z1384⟩⟩,⟨⟨Z509,(R u94 Z1635 94),Z2833,Z3877⟩,⟨Z804,(R Z2164 u108 108),(R u57 Z3011 57),Z4139⟩,⟨(R u71 Z1174 71),(R Z2404 u39 39),Z3262,(R u71 Z1174 71)⟩,⟨Z1439,(R u36 Z2659 36),Z3613,Z1439⟩⟩,⟨⟨(R u74 Z574 74),(R (R (R Z1817 u67 67) u97 97) u103 103),(R Z2881 u64 64),Z3960⟩,⟨Z917,(R u44 (R u36 Z2232 36) 44),(R (R (R Z3074 u28 28) u58 58) u64 64),Z4162⟩,⟨Z1205,(R Z2482 u108 108),Z3306,Z1205⟩,⟨(R u94 Z1541 94),Z2688,Z3699,(R u94 Z1541 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R u94 (R Z1551 u90 90) 94),(R u37 Z2703 37),Z3752⟩,⟨Z605,(R u44 (R u36 Z1836 36) 44),Z2888,Z3976⟩,⟨(R Z940 u3 3),(R u44 (R u36 Z2237 36) 44),(R Z3103 u108 108),Z4167⟩,⟨Z1219,(R Z2487 u108 108),Z3314,Z1219⟩⟩,⟨⟨(R u7 Z342 7),Z1569,Z2768,Z3792⟩,⟨(R u7 Z723 7),(R u101 Z1937 101),(R u121 Z2931 121),(R (R Z4027 u26 26) u90 90)⟩,⟨(R u82 Z999 82),Z2339,(R u121 Z3144 121),(R u82 Z999 82)⟩,⟨(R u121 Z1277 121),Z2579,Z3401,(R u121 Z1277 121)⟩⟩,⟨⟨(R u74 Z470 74),Z1598,Z2797,Z3859⟩,⟨Z780,(R u57 Z2076 57),(R u121 Z2975 121),Z4070⟩,⟨(R u7 Z1135 7),Z2372,(R Z3234 u64 64),(R u7 Z1135 7)⟩,⟨Z1391,Z2648,Z3528,Z1391⟩⟩,⟨⟨Z525,(R u36 Z1726 36),Z2843,Z3883⟩,⟨(R u82 (R u65 Z843 65) 82),(R Z2218 u108 108),(R u121 Z3026 121),Z4145⟩,⟨Z1189,Z2420,Z3294,Z1189⟩,⟨(R Z1469 u30 30),(R u36 Z2664 36),Z3618,(R Z1469 u30 30)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z1555,(R u101 Z2740 101),Z3762⟩,⟨(R Z646 u69 69),(R u101 Z1892 101),Z2909,Z3992⟩,⟨Z948,(R u44 (R u36 Z2243 36) 44),(R u57 Z3110 57),Z948⟩,⟨Z1225,(R Z2511 u33 33),Z3322,Z1225⟩⟩,⟨⟨(R u71 Z367 71),Z1581,Z2773,Z3824⟩,⟨(R u71 Z749 71),(R u36 Z2023 36),(R u121 Z2935 121),(R (R Z4031 u26 26) u90 90)⟩,⟨Z1028,Z2345,(R (R Z3179 u58 58) u64 64),Z1028⟩,⟨(R Z1362 u28 28),Z2616,Z3449,(R Z1362 u28 28)⟩⟩,⟨⟨(R (R u74 (R Z490 u66 66) 74) u90 90),Z1606,Z2807,Z3864⟩,⟨Z794,(R u121 Z2100 121),(R Z2998 u90 90),Z4076⟩,⟨(R u7 Z1148 7),Z2381,Z3246,(R u7 Z1148 7)⟩,⟨Z1426,Z2652,Z3575,Z1426⟩⟩,⟨⟨Z538,(R (R (R Z1760 u66 66) u97 97) u100 100),(R Z2858 u103 103),Z3939⟩,⟨(R u82 Z891 82),(R u44 (R u36 Z2225 36) 44),(R u121 Z3036 121),Z4149⟩,⟨Z1195,Z2435,Z3298,Z1195⟩,⟨(R u94 Z1528 94),Z2674,Z3653,(R u94 Z1528 94)⟩⟩⟩,⟨⟨⟨Z258,Z1559,Z2754,Z3778⟩,⟨(R u94 (R u74 Z697 74) 94),(R u37 Z1907 37),(R u57 Z2920 57),Z4000⟩,⟨(R Z964 u67 67),(R u37 Z2294 37),(R u57 Z3117 57),(R Z964 u67 67)⟩,⟨Z1231,(R u121 Z2525 121),Z3339,Z1231⟩⟩,⟨⟨Z386,Z1585,Z2783,Z3829⟩,⟨Z764,Z2031,(R u121 Z2939 121),Z4041⟩,⟨(R Z1070 u69 69),Z2351,(R (R (R Z3184 u30 30) u58 58) u64 64),(R Z1070 u69 69)⟩,⟨(R Z1366 u28 28),Z2630,Z3501,(R Z1366 u28 28)⟩⟩,⟨⟨Z496,(R (R Z1631 u28 28) u64 64),Z2824,Z3874⟩,⟨Z801,Z2117,(R u57 Z3002 57),Z4136⟩,⟨(R u71 Z1165 71),Z2392,Z3259,(R u71 Z1165 71)⟩,⟨Z1430,Z2656,Z3591,Z1430⟩⟩,⟨⟨Z546,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2869,Z3957⟩,⟨(R (R u82 (R Z911 u66 66) 82) u90 90),(R u44 Z2229 44),(R u121 Z3040 121),Z4156⟩,⟨Z1200,(R Z2459 u64 64),Z3302,Z1200⟩,⟨(R u94 Z1535 94),Z2682,Z3666,(R u94 Z1535 94)⟩⟩⟩,⟨⟨⟨(R u71 Z320 71),Z1564,Z2764,Z3784⟩,⟨(R u7 Z713 7),(R u101 Z1932 101),(R u57 Z2926 57),(R (R Z4018 u26 26) u90 90)⟩,⟨(R (R Z992 u18 18) u28 28),Z2325,(R u121 Z3137 121),(R (R Z992 u18 18) u28 28)⟩,⟨(R u57 Z1251 57),(R (R Z2563 u18 18) u58 58),Z3386,(R u57 Z1251 57)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z1592,Z2791,Z3839⟩,⟨Z774,Z2057,(R u121 Z2944 121),Z4045⟩,⟨(R (R Z1102 u18 18) u30 30),Z2366,Z3225,(R (R Z1102 u18 18) u30 30)⟩,⟨Z1386,Z2644,Z3512,Z1386⟩⟩,⟨⟨Z512,(R u94 Z1636 94),Z2834,Z3879⟩,⟨Z805,Z2188,(R u57 Z3012 57),Z4140⟩,⟨(R u71 Z1175 71),Z2409,Z3263,(R u71 Z1175 71)⟩,⟨Z1440,Z2660,Z3614,Z1440⟩⟩,⟨⟨(R u74 Z575 74),(R u44 (R u36 Z1823 36) 44),(R Z2883 u64 64),(R (R Z3962 u26 26) u90 90)⟩,⟨Z919,(R u44 Z2233 44),(R Z3099 u108 108),Z4163⟩,⟨Z1210,(R Z2483 u108 108),Z3307,Z1210⟩,⟨(R u94 Z1542 94),Z2691,Z3701,(R u94 Z1542 94)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2484982 ok2484982)
