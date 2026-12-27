import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2292858 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131951865233436) (lf 57349) (lf 57349)) (lf 29139809902627) (lf 1630279) (lf 679987)) (node (node (lf 918828892453707908) (lf 13893058618) (lf 918828892453707908) (lf 918828892453707908)) (lf 130304007577771) (lf 8855446076609906966672) (lf 3490053)) (node (node (lf 100615582834835) (lf 17046683748) (lf 100615582834835) (lf 100615582834835)) (lf 3691405331) (lf 140202699579551) (lf 3350935)) (node (lf 8117414155484147122316) (lf 35738356211743) (lf 7315742763) (lf 3408255))) (node (node (node (lf 1089541) (lf 131952670539816) (lf 1089541) (lf 1089541)) (lf 88858040197222780681601030) (lf 647245) (lf 7919698008)) (node (node (lf 3288473613) (lf 131954281152576) (lf 3288473613) (lf 3288473613)) (lf 1433647) (lf 122060220711062) (lf 3277079)) (node (lf 10330573015638421454868) (lf 11437512784544503480342) (lf 123710025113761) (lf 3211601)) (node (lf 14966579355) (lf 106115691372703) (lf 131957302050988) (lf 12483354682))) (node (node (node (lf 13221798021) (lf 17047060606) (lf 13221798021) (lf 13221798021)) (lf 57727649128487) (lf 1053962173398220994) (lf 14093884496544902398014)) (node (node (lf 1204243) (lf 1015875) (lf 1204243) (lf 1204243)) (lf 16040583343) (lf 14832853147) (lf 3227941)) (node (lf 10404369013426501148690) (lf 105565532782744) (lf 13134568226422340206628) (lf 3514795)) (node (lf 53330676293649) (lf 35738221944865) (lf 131407411994799) (lf 1106044))) (node (node (node (lf 92919001325701) (lf 105565330604086) (lf 92919001325701) (lf 92919001325701)) (lf 8560118009301034123400) (lf 909391) (lf 141304291786944)) (node (node (lf 10268876947) (lf 17046683727) (lf 10268876947) (lf 10268876947)) (lf 132504104607919) (lf 14832738461) (lf 3391797)) (node (lf 85835946946058649289785356) (lf 68723570860061) (lf 62129454243941) (lf 3482023)) (node (lf 123705863905425) (lf 9445602264933595545776) (lf 141303419363505) (lf 10201366552)))) (node (node (node (node (lf 286739) (lf 11274715176) (lf 286739) (lf 286739)) (lf 55528894275589) (lf 8486466157489704943750) (lf 974935)) (node (node (lf 647199) (lf 126456320278586) (lf 647199) (lf 647199)) (lf 130303739125901) (lf 14765555860) (lf 3211529)) (node (node (lf 118209782161559) (lf 16107143280) (lf 118209782161559) (lf 118209782161559)) (lf 1387141674136125460) (lf 1843297) (lf 3506497)) (node (lf 2080595991) (lf 34638576148527) (lf 16040943787) (lf 10200743943))) (node (node (node (lf 4630585349) (lf 12215222326) (lf 4630585349) (lf 4630585349)) (lf 127004935774371) (lf 876623) (lf 8389615707)) (node (node (lf 3288604689) (lf 1597519) (lf 3288604689) (lf 3288604689)) (lf 7449485359) (lf 6510288983) (lf 3490073)) (node (lf 88520954929289) (lf 104465954168998) (lf 1153045214564942032) (lf 3211609)) (node (lf 8191210140627843104918) (lf 105015911309487) (lf 69826572574827) (lf 1105999))) (node (node (node (lf 319495) (lf 548916) (lf 319495) (lf 319495)) (lf 10920940892388331913224) (lf 14832771277) (lf 141304358756543)) (node (node (lf 10134659219) (lf 14362001487) (lf 10134659219) (lf 10134659219)) (lf 62126769446959) (lf 68725987057755) (lf 3309863)) (node (lf 102814874558611) (lf 94905178115550791936065562) (lf 61029942616103) (lf 3424613)) (node (lf 106113677910173) (lf 1441187619047604256) (lf 8855513644349823500462) (lf 92369177608216))) (node (node (node (lf 10268844169) (lf 13893025846) (lf 10268844169) (lf 10268844169)) (lf 102816082665643) (lf 1958095) (lf 3195139)) (node (node (lf 10268876933) (lf 126458199326806) (lf 10268876933) (lf 10268876933)) (lf 106114751766673) (lf 69825498701855) (lf 3522869)) (node (lf 88521223397525) (lf 68723570810909) (lf 62129454243881) (lf 3449251)) (node (lf 8264866511433774596240) (lf 9445602263833815416992) (lf 9445818464107210014896) (lf 139648178307096)))) (node (node (node (node (lf 1335429) (lf 11274838056) (lf 1335429) (lf 1335429)) (lf 92370051022980) (lf 14027366537) (lf 8523800631)) (node (node (lf 1302673) (lf 12885450816) (lf 1302673) (lf 1302673)) (lf 130304812884133) (lf 48934106488855) (lf 3260687)) (node (lf 6715326495144419672198) (lf 1499191) (lf 53332555800609) (lf 3227975)) (node (lf 6375596055) (lf 69823216705567) (lf 68726792478821) (lf 11275395112))) (node (node (node (lf 78582687194285503361908741) (lf 1409103) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 127005338427555) (lf 1679555) (lf 1711436586065690716)) (node (node (lf 9731940489) (lf 15033172035) (lf 9731940489) (lf 9731940489)) (lf 7449468967) (lf 1794139) (lf 3326235)) (node (lf 828750302635278484) (lf 104465886920854) (lf 1153045214564843680) (lf 3211615)) (node (lf 35736342749209) (lf 140200551866527) (lf 69826438324327) (lf 15033491552))) (node (node (node (lf 1368199) (lf 14362001460) (lf 1368199) (lf 1368199)) (lf 101716168335497) (lf 13758931085) (lf 140754602934462)) (node (node (lf 1220629) (lf 819279) (lf 1220629) (lf 1220629)) (lf 11215908654132681310224) (lf 68725718491165) (lf 3457321)) (node (lf 120409073901723) (lf 855787295844155546) (lf 131407143297191) (lf 3506535)) (node (lf 123708011454623) (lf 106115691389105) (lf 62129856946257) (lf 102264782405656))) (node (node (node (lf 1155085) (lf 126456051843126) (lf 1155085) (lf 1155085)) (lf 102816082649251) (lf 15101206733) (lf 3260675)) (node (node (lf 30238650343447) (lf 15033204832) (lf 30238650343447) (lf 30238650343447)) (lf 132504104607913) (lf 105785658223678075989245982) (lf 3506487)) (node (lf 121506572230805) (lf 106115557073053) (lf 7047258153) (lf 3391869)) (node (lf 2617548835) (lf 811075) (lf 9445818463007429755056) (lf 100066027552796)))) (node (node (node (node (lf 1335443) (lf 117659019165736) (lf 1335443) (lf 1335443)) (lf 30239724216359) (lf 1044949476048404616) (lf 7986815065)) (node (node (lf 1433735) (lf 117660629778496) (lf 1433735) (lf 1433735)) (lf 8707655931444491223180) (lf 103367511432038939215052822) (lf 3178773)) (node (lf 48929945346069) (lf 11437260579116744491030) (lf 12986944728738332016672) (lf 3260747)) (node (lf 12819112095) (lf 106115691405487) (lf 13429734148749317144652) (lf 1105972))) (node (node (node (lf 11074117765) (lf 1409124) (lf 11074117765) (lf 11074117765)) (lf 8486322024707295297670) (lf 1925327) (lf 1711436585126035516)) (node (node (lf 11879587985) (lf 15435874371) (lf 11879587985) (lf 11879587985)) (lf 12819226795) (lf 6376087635) (lf 3522845)) (node (lf 1269787) (lf 106115288604825) (lf 59930430972003) (lf 3318163)) (node (lf 53328528777233) (lf 9371810785588483047582) (lf 140203907735783) (lf 15436144742))) (node (node (node (lf 22541129293829) (lf 16107044916) (lf 22541129293829) (lf 22541129293829)) (lf 6789194545579406164104) (lf 1695823) (lf 141304358904001)) (node (node (lf 29138736029701) (lf 16107044943) (lf 29138736029701) (lf 29138736029701)) (lf 106114751783085) (lf 14832853149) (lf 3211569)) (node (lf 1286173) (lf 35738222026805) (lf 127558852591782) (lf 3285391)) (node (lf 106113677893777) (lf 106115557171361) (lf 13577312604388730732592) (lf 10201194520))) (node (node (node (lf 95118293049477) (lf 105565599039546) (lf 95118293049477) (lf 95118293049477)) (lf 1053944579064422562) (lf 16175079633) (lf 3350935)) (node (node (lf 84022336846697872777953286) (lf 139653010145376) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3959857203) (lf 140202833862871) (lf 3440955)) (node (lf 6936696433977169445004) (lf 35738356244527) (lf 15638257833) (lf 3506557)) (node (lf 11476967587) (lf 1459208065340948484) (lf 1007715) (lf 117658213859356))))) (node (node (node (node (node (lf 155653) (lf 10469998620) (lf 155653) (lf 155653)) (lf 55528894275619) (lf 12027664488512300269574) (lf 13651140118577370775602)) (node (node (lf 253969) (lf 117660227125306) (lf 253969) (lf 253969)) (lf 103915460059301) (lf 5839151123) (lf 3514795)) (node (node (lf 118207768879251) (lf 131956831289446) (lf 118207768879251) (lf 118207768879251)) (lf 29140480991253) (lf 8265145767599913156766) (lf 3375425)) (node (lf 8117414157133615890572) (lf 69823350956087) (lf 7449960491) (lf 3441023))) (node (node (node (lf 872488965) (lf 11275305000) (lf 872488965) (lf 872488965)) (lf 88859811084653856798556166) (lf 745549) (lf 852056)) (node (node (lf 2214731785) (lf 12885917760) (lf 2214731785) (lf 2214731785)) (lf 3288719403) (lf 14899929238) (lf 3375385)) (node (lf 10330573015638421454856) (lf 105015777091735) (lf 141302345490593) (lf 3342675)) (node (lf 12819095703) (lf 140200686117047) (lf 130307833036972) (lf 12885426183))) (node (node (node (lf 7231862348606289805445) (lf 12214255668) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 57727649128485) (lf 1679437) (lf 14093884496544365527102)) (node (node (lf 1543675923) (lf 1597564) (lf 1543675923) (lf 1543675923)) (lf 8781505959783715651750) (lf 14967070875) (lf 3211559)) (node (lf 87421711769747) (lf 1531963) (lf 13134550210374361710628) (lf 3539297)) (node (lf 87046200935750735069642768) (lf 11806208975238779502624) (lf 140203773485231) (lf 17046683655))) (node (node (node (lf 10268778629) (lf 12214362166) (lf 10268778629) (lf 10268778629)) (lf 8560118009301034107016) (lf 1712335) (lf 141304291655872)) (node (node (lf 10537312403) (lf 17047347326) (lf 10537312403) (lf 10537312403)) (lf 106114751766697) (lf 1008927827197264028) (lf 3424565)) (node (lf 85837127663781805736280084) (lf 35738221977629) (lf 7047274597) (lf 3359091)) (node (lf 123708011454617) (lf 9445602264933595545760) (lf 141303419347177) (lf 126454038577176)))) (node (node (node (node (lf 9518817198302440767492) (lf 100066832859176) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10773348921001831055364) (lf 14027382981) (lf 974903)) (node (node (lf 647215) (lf 131953878499386) (lf 647215) (lf 647215)) (lf 130304007577765) (lf 1761367) (lf 3162383)) (node (node (lf 100615985488019) (lf 139654083887216) (lf 100615985488019) (lf 100615985488019)) (lf 1387137825643986964) (lf 53332690051161) (lf 3522881)) (node (lf 4228112411) (lf 34638576148511) (lf 130857723322538) (lf 10201653272))) (node (node (node (lf 2483200005) (lf 12483657786) (lf 2483200005) (lf 2483200005)) (lf 100617059377319) (lf 876635) (lf 8389615675)) (node (node (lf 5436088337) (lf 1695939) (lf 5436088337) (lf 5436088337)) (lf 3154468903) (lf 5973401625) (lf 3522841)) (node (lf 101715631349911) (lf 104465954168982) (lf 1013431976714698912) (lf 3227993)) (node (lf 1318945) (lf 105015911309471) (lf 69826572574823) (lf 14362001415))) (node (node (node (lf 581639) (lf 1597492) (lf 581639) (lf 581639)) (lf 101716168335525) (lf 15906513101) (lf 140203773386943)) (node (node (lf 10403094675) (lf 14362992726) (lf 10403094675) (lf 10403094675)) (lf 35737416572945) (lf 68725718605853) (lf 3326247)) (node (lf 120409073885339) (lf 105015911211163) (lf 108203214782563847118798918) (lf 3457381)) (node (lf 123705863954589) (lf 1441187618913386528) (lf 9372022478413690945710) (lf 11543969816))) (node (node (node (lf 11342585993) (lf 117659958689846) (lf 11342585993) (lf 11342585993)) (lf 129204361732267) (lf 1712209) (lf 3219847)) (node (node (lf 10537312389) (lf 131955757547606) (lf 10537312389) (lf 10537312389)) (lf 132504104607917) (lf 69825364451415) (lf 3359031)) (node (lf 88521223397517) (lf 106115557187757) (lf 7047274537) (lf 3187075)) (node (lf 8265006124671624773776) (lf 565315) (lf 8892402629997261095088) (lf 92369446043676)))) (node (node (node (node (lf 1597573) (lf 13087604776) (lf 1597573) (lf 1597573)) (lf 94569074278532) (lf 15637979273) (lf 7986798679)) (node (node (lf 1433745) (lf 13087801408) (lf 1433745) (lf 1433745)) (lf 130303739076749) (lf 47834326425623) (lf 3293455)) (node (lf 7895918115861830975622) (lf 30239992635415) (lf 12986944728738600517712) (lf 3260743)) (node (lf 6375858207) (lf 69823216672815) (lf 68727060930661) (lf 1409031))) (node (node (node (lf 10000343173) (lf 1695916) (lf 10000343173) (lf 10000343173)) (lf 127005875298467) (lf 1794253) (lf 1711436586065690684)) (node (node (lf 10805715085) (lf 15033983072) (lf 10805715085) (lf 10805715085)) (lf 7449600047) (lf 6376104027) (lf 3391773)) (node (lf 828746454143238280) (lf 106115288719529) (lf 1153045214430625952) (lf 3244383)) (node (lf 53330676293663) (lf 140200551833775) (lf 110620845065368920025317422) (lf 819207))) (node (node (node (lf 1630343) (lf 15033172020) (lf 1630343) (lf 1630343)) (lf 128104984289445) (lf 15906611405) (lf 1153061708313116862)) (node (node (lf 29138736029715) (lf 1695844) (lf 29138736029715) (lf 29138736029715)) (lf 11216124826914795094032) (lf 12839366271999406604316) (lf 3309867)) (node (lf 120409073868947) (lf 103366643761306) (lf 130857454854342) (lf 3309933)) (node (lf 88521223381137) (lf 106115691389089) (lf 62129856913489) (lf 105563317338136))) (node (node (node (lf 86321394720901) (lf 131953610063926) (lf 86321394720901) (lf 86321394720901)) (lf 129205167055019) (lf 16174948557) (lf 3285391)) (node (node (lf 47832447000599) (lf 126458870415456) (lf 47832447000599) (lf 47832447000599)) (lf 132503030800529) (lf 123710025195735) (lf 3522871)) (node (lf 121506572230797) (lf 103916332482716) (lf 7584161833) (lf 3416479)) (node (lf 2885984291) (lf 1614019) (lf 1007735) (lf 105563585773596)))) (node (node (node (node (lf 1597587) (lf 123156577386536) (lf 1597587) (lf 1597587)) (lf 56628540153895) (lf 127556637982856) (lf 7919698008)) (node (node (lf 1433759) (lf 123158187999296) (lf 1433759) (lf 1433759)) (lf 8707709976289488486540) (lf 103367511432038389123694614) (lf 3227925)) (node (lf 48930482233367) (lf 11437512784544503578662) (lf 12986944727638820388896) (lf 3293515)) (node (lf 14966595743) (lf 106115691405471) (lf 132507057873069) (lf 12214255623))) (node (node (node (lf 13221601413) (lf 15436447846) (lf 13221601413) (lf 13221601413)) (lf 1384489) (lf 1794243) (lf 2089087)) (node (node (lf 14027071633) (lf 15436636262) (lf 14027071633) (lf 14027071633)) (lf 16040452267) (lf 6376087579) (lf 3178785)) (node (lf 32437539397651) (lf 105565532897448) (lf 57731139264549) (lf 3342687)) (node (lf 53330676293661) (lf 1581121) (lf 132507192058031) (lf 16107044871))) (node (node (node (lf 9739988966106397196292) (lf 1015860) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 8560118009301034123428) (lf 663631) (lf 141304358772929)) (node (node (lf 29139004465157) (lf 16107823216) (lf 29139004465157) (lf 29139004465157)) (lf 132503030849709) (lf 15101305037) (lf 3309873)) (node (lf 51129505521691) (lf 68723839311931) (lf 1071984270166769830) (lf 3309935)) (node (lf 123705863938193) (lf 106115288670369) (lf 132507192107241) (lf 13892780056))) (node (node (node (lf 112711552966797) (lf 12482797626) (lf 112711552966797) (lf 112711552966797)) (lf 97318390292645) (lf 15101206673) (lf 3416479)) (node (node (lf 84023517438318590189256710) (lf 15435874404) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3557187619) (lf 123710025162911) (lf 3522875)) (node (lf 8117288054694580748428) (lf 35738356244511) (lf 16175145129) (lf 3539325)) (node (lf 11476983971) (lf 1679557) (lf 1007699) (lf 123155772080156))))) (node (node (node (node (node (lf 286725) (lf 139648446742556) (lf 286725) (lf 286725)) (lf 29139809902597) (lf 12027736546106338197510) (lf 1040503)) (node (node (lf 385041) (lf 123157785346106) (lf 385041) (lf 385041)) (lf 130303739125925) (lf 12470404365078690807826) (lf 3547567)) (node (node (lf 100615985504407) (lf 15436054630) (lf 100615985504407) (lf 100615985504407)) (lf 11363464594523139899412) (lf 9371954918371161129118) (lf 3408193)) (node (lf 2214846491) (lf 69823350956079) (lf 16040960235) (lf 3506559))) (node (node (node (lf 1409359877) (lf 139649252048936) (lf 1409359877) (lf 1409359877)) (lf 96218610196643) (lf 876621) (lf 8523849851)) (node (node (lf 3288473609) (lf 139650862661696) (lf 3288473609) (lf 3288473609)) (lf 3288719399) (lf 14430027926) (lf 3408153)) (node (lf 10330573015638421438472) (lf 105015642742935) (lf 141302345474257) (lf 3359063)) (node (lf 14966579351) (lf 140200686117039) (lf 131957301805228) (lf 12886007872))) (node (node (node (lf 73735) (lf 12482723892) (lf 73735) (lf 73735)) (lf 10920940892388331929636) (lf 7315628109) (lf 14093884494345342271550)) (node (node (lf 1812111379) (lf 17046683715) (lf 1812111379) (lf 1812111379)) (lf 1450033) (lf 122060556427418) (lf 3227943)) (node (lf 102815008792731) (lf 94905178124558541550665770) (lf 13134568224772871192612) (lf 3375461)) (node (lf 87046201075363972919787536) (lf 1441187619047702576) (lf 140203773452463) (lf 17046757502))) (node (node (node (lf 11342520453) (lf 13087719478) (lf 11342520453) (lf 11342520453)) (lf 1400875) (lf 1695943) (lf 141303352131776)) (node (node (lf 86321931657349) (lf 123159664394326) (lf 86321931657349) (lf 86321931657349)) (lf 97318390276241) (lf 1826911) (lf 3473717)) (node (lf 85837127663781805736280076) (lf 68723839311925) (lf 57731273498665) (lf 3539315)) (node (lf 123708011454609) (lf 9445602264933595480224) (lf 141303419347121) (lf 131951596797976)))) (node (node (node (node (lf 1106053) (lf 102265856147496) (lf 1106053) (lf 1106053)) (lf 95119098552483) (lf 13356277897) (lf 8523800679)) (node (node (lf 9961593105864873607174) (lf 12483264570) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 103915728511117) (lf 52232775721043) (lf 3211535)) (node (node (lf 118209782145171) (lf 17046683772) (lf 118209782145171) (lf 118209782145171)) (lf 11363464594523139899412) (lf 53332690051105) (lf 3547567)) (node (lf 6375596059) (lf 69823216705591) (lf 1941613) (lf 10470088732))) (node (node (node (lf 4630683653) (lf 12886310976) (lf 4630683653) (lf 4630683653)) (lf 127005338443943) (lf 12175328519692063703106) (lf 8523833451)) (node (node (lf 5436219409) (lf 14362001475) (lf 5436219409) (lf 5436219409)) (lf 7449468971) (lf 6510288921) (lf 3195163)) (node (lf 6789122479188201341064) (lf 101167352037526) (lf 1153045214564941984) (lf 3342681)) (node (lf 35736342749213) (lf 140200551866551) (lf 62129856897071) (lf 14362402902))) (node (node (node (lf 1122439) (lf 647220) (lf 1122439) (lf 1122439)) (lf 128104447402149) (lf 14832738501) (lf 140754603065566)) (node (node (lf 10403111059) (lf 15033172047) (lf 10403111059) (lf 10403111059)) (lf 62126769446953) (lf 68725987057741) (lf 3375401)) (node (lf 102815008776339) (lf 104466222637226) (lf 108203214782563847118798886) (lf 3359079)) (node (lf 106113677910169) (lf 106115691421873) (lf 1974385) (lf 10200973336))) (node (node (node (lf 11342651529) (lf 123157516910646) (lf 11342651529) (lf 11342651529)) (lf 102815948431523) (lf 12396716473473078771788) (lf 3227907)) (node (node (lf 702645114753925252) (lf 14362312790) (lf 702645114753925252) (lf 702645114753925252)) (lf 132503030833297) (lf 69825364418591) (lf 3408183)) (node (lf 121506840682651) (lf 106115557187741) (lf 7584161893) (lf 3219847)) (node (lf 8265006124671624741008) (lf 581699) (lf 9445818464107209818288) (lf 11544002588)))) (node (node (node (node (lf 1204359) (lf 11274936360) (lf 1204359) (lf 1204359)) (lf 1368103) (lf 127557309087940) (lf 7986798647)) (node (node (lf 1695889) (lf 12885549120) (lf 1695889) (lf 1695889)) (lf 6936768500368374268044) (lf 103367511432038939215151174) (lf 3326223)) (node (lf 7896026205551422750854) (lf 34638307581975) (lf 12986944728738600517664) (lf 3195211)) (node (lf 10805829787) (lf 96114251522628260181950494) (lf 68727060930637) (lf 1409159))) (node (node (node (lf 11074084997) (lf 14362706006) (lf 11074084997) (lf 11074084997)) (lf 127005875364007) (lf 1925325) (lf 1711436586065559612)) (node (node (lf 10805715081) (lf 819267) (lf 10805715081) (lf 10805715081)) (lf 12819243183) (lf 6241869907) (lf 3440925)) (node (lf 828750302635278472) (lf 106115288719513) (lf 6913040483) (lf 3277151)) (node (lf 35736342732825) (lf 140200551833759) (lf 132507192090855) (lf 1106020))) (node (node (node (lf 1122313) (lf 819252) (lf 1122313) (lf 1122313)) (lf 101716168319113) (lf 15906480269) (lf 140203706269886)) (node (node (lf 29139004465171) (lf 15435874383) (lf 29139004465171) (lf 29139004465171)) (lf 11216124835161333678096) (lf 15101305051) (lf 3326251)) (node (lf 981871590655615122) (lf 104466155389082) (lf 130857454854310) (lf 3211631)) (node (lf 106113677893785) (lf 141300197744817) (lf 62129722695729) (lf 10201096216))) (node (node (node (lf 95117487743109) (lf 12214829110) (lf 95117487743109) (lf 95117487743109)) (lf 129205167022243) (lf 132506252353741) (lf 3293443)) (node (node (lf 47832446984211) (lf 131956428636256) (lf 47832446984211) (lf 47832446984211)) (lf 132504104607889) (lf 140202833862875) (lf 3359035)) (node (lf 88521223348365) (lf 1564735) (lf 16175145191) (lf 3441021)) (node (lf 2886000675) (lf 1630403) (lf 974947) (lf 13087506460)))) (node (node (node (node (lf 1597603) (lf 11275108392) (lf 1597603) (lf 1597603)) (lf 56628540137507) (lf 127557309087880) (lf 966760)) (node (node (lf 927837191354318982) (lf 12885721152) (lf 927837191354318982) (lf 927837191354318982)) (lf 8707709974640019669132) (lf 122609976533143) (lf 3211543)) (node (lf 48930482233365) (lf 11437512784544503578646) (lf 123710025212113) (lf 3342667)) (node (lf 10671579287) (lf 140200686117051) (lf 132507057627309) (lf 12214919222))) (node (node (node (lf 11074183301) (lf 16107536496) (lf 11074183301) (lf 11074183301)) (lf 26940786663461) (lf 1925315) (lf 14093884496544902529118)) (node (node (lf 14027202705) (lf 16107044931) (lf 14027202705) (lf 14027202705)) (lf 12819226791) (lf 8255135771) (lf 3277089)) (node (lf 10404224882845128286226) (lf 105565532897432) (lf 59930430971941) (lf 3408225)) (node (lf 35736342700049) (lf 35738356260913) (lf 140203907735727) (lf 16107233392))) (node (node (node (lf 84122371432581) (lf 17046683700) (lf 84122371432581) (lf 84122371432581)) (lf 8560081976655523119240) (lf 647239) (lf 141303419248833)) (node (node (lf 10182728842672787832836) (lf 1015887) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 106114751783081) (lf 15101304989) (lf 3326257)) (node (lf 51129237069837) (lf 33539064504349) (lf 130857387475110) (lf 3342703)) (node (lf 123708011454621) (lf 141300197630113) (lf 141303419363565) (lf 117657945423896))) (node (node (node (lf 918820095555379332) (lf 13087752250) (lf 918820095555379332) (lf 918820095555379332)) (lf 103915728511147) (lf 16174948497) (lf 3449251)) (node (node (lf 84023517546408279781031942) (lf 16107044964) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3557187603) (lf 140202833862815) (lf 3277119)) (node (lf 8117414157133615939732) (lf 69823350956091) (lf 1925227) (lf 3359103)) (node (lf 93469629776035) (lf 1613957) (lf 1007667) (lf 10469802012))))) (node (node (node (node (node (lf 548869) (lf 11544100904) (lf 548869) (lf 548869)) (lf 55528894308389) (lf 15503909063) (lf 974951)) (node (node (lf 647185) (lf 12483067962) (lf 647185) (lf 647185)) (lf 103915460059277) (lf 14832672917) (lf 3383707)) (node (node (lf 118208171548823) (lf 139653412798566) (lf 118208171548823) (lf 118208171548823)) (lf 1387141674136125476) (lf 9371950412022486253726) (lf 3440961)) (node (lf 2214846487) (lf 69823350956063) (lf 15906726059) (lf 3539327))) (node (node (node (lf 2483101701) (lf 1409076) (lf 2483101701) (lf 2483101701)) (lf 100616656707747) (lf 745551) (lf 8389615723)) (node (node (lf 5435957257) (lf 1695811) (lf 5435957257) (lf 5435957257)) (lf 4228259887) (lf 122060220711062) (lf 3424537)) (node (lf 84122774184073) (lf 855785096552431766) (lf 123709890896033) (lf 3490135)) (node (lf 14966841503) (lf 140200686117023) (lf 1957999) (lf 1695751))) (node (node (node (lf 188423) (lf 12885426228) (lf 188423) (lf 188423)) (lf 10920940888539839889416) (lf 14027432133) (lf 115457101795695841518534718)) (node (node (lf 1812127763) (lf 17047249022) (lf 1812127763) (lf 1812127763)) (lf 35737416622121) (lf 1810525) (lf 3260711)) (node (lf 120407194837147) (lf 94905178124558541550665754) (lf 1892455) (lf 3391845)) (node (lf 88521357631641) (lf 1441187619047702560) (lf 9372026984762366017742) (lf 85772107743256))) (node (node (node (lf 92919001391241) (lf 12214460470) (lf 92919001391241) (lf 92919001391241)) (lf 1342130966160039970) (lf 1827023) (lf 3162371)) (node (node (lf 10537345173) (lf 14362116182) (lf 10537345173) (lf 10537345173)) (lf 132503030833321) (lf 69825498701911) (lf 3506485)) (node (lf 85837127663781805736230924) (lf 68723839311901) (lf 7584161895) (lf 3252619)) (node (lf 7084274890716363292816) (lf 9445602264933327044768) (lf 9445818464107210014928) (lf 10201563160)))) (node (node (node (node (lf 1204357) (lf 105564391079976) (lf 1204357) (lf 1204357)) (lf 95119098552453) (lf 15638077637) (lf 8523800663)) (node (node (lf 1187975) (lf 139650460008506) (lf 1187975) (lf 1187975)) (lf 103915460010125) (lf 52232775720983) (lf 3244303)) (node (lf 118209782210711) (lf 1387141674136010772) (lf 53332690018337) (lf 3178821)) (node (lf 4228112407) (lf 69823216705583) (lf 68727060930667) (lf 11274616839))) (node (node (node (lf 4630814725) (lf 1597612) (lf 4630814725) (lf 4630814725)) (lf 127005875314855) (lf 1695949) (lf 8523833403)) (node (node (lf 82209907429036952849055752) (lf 14362894422) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 4228243495) (lf 1549291054346977304) (lf 3244315)) (node (lf 720660063086346376) (lf 855785096552431766) (lf 9445746397716005126304) (lf 3277149)) (node (lf 53328528793629) (lf 140200551866543) (lf 69826572574767) (lf 15033171975))) (node (node (node (lf 1237127) (lf 1695796) (lf 1237127) (lf 1237127)) (lf 101716705222823) (lf 15906480325) (lf 140754603065534)) (node (node (lf 84672462880915) (lf 15034081376) (lf 84672462880915) (lf 84672462880915)) (lf 62126769446929) (lf 68725987057693) (lf 3408169)) (node (lf 120407194820755) (lf 104466222637210) (lf 108203214755541699262988326) (lf 3424615)) (node (lf 123705863954585) (lf 141300197744829) (lf 62129856946281) (lf 100065759117336))) (node (node (node (lf 6198790635083801870468) (lf 12214632502) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 129205167038635) (lf 12396716465226540220432) (lf 3252619)) (node (node (lf 1237015) (lf 139652339056726) (lf 1237015) (lf 1237015)) (lf 106114751733905) (lf 105784551419033653416149022) (lf 3424567)) (node (lf 86322065875085) (lf 103916399599773) (lf 62129454227497) (lf 3375485)) (node (lf 1335331) (lf 680003) (lf 9445818464106941382832) (lf 10469408796)))) (node (node (node (node (lf 1335431) (lf 13892911144) (lf 1335431) (lf 1335431)) (lf 30239321546787) (lf 114362498449544) (lf 7986667575)) (node (node (lf 1302663) (lf 13893107776) (lf 1302663) (lf 1302663)) (lf 8707709976289488486564) (lf 103367511432038939215151126) (lf 3490065)) (node (lf 1253401) (lf 65424633159703) (lf 12986944728738600452128) (lf 3244363)) (node (lf 10805829783) (lf 106115691405495) (lf 68726792429645) (lf 425991))) (node (node (node (lf 13221568645) (lf 15033794656) (lf 13221568645) (lf 13221568645)) (lf 6715398561535624495238) (lf 1794255) (lf 14020088513050138345532)) (node (node (lf 14026940553) (lf 1597540) (lf 14026940553) (lf 14026940553)) (lf 11745452199) (lf 6241869851) (lf 3490077)) (node (lf 828750302635262088) (lf 101717107875993) (lf 7181475939) (lf 3293535)) (node (lf 35736342732817) (lf 9371810785588751483038) (lf 140203907735787) (lf 15435874311))) (node (node (node (lf 13745036271621) (lf 15435874356) (lf 13745036271621) (lf 13745036271621)) (lf 128105521160357) (lf 8707854109071898083468) (lf 141304358904033)) (node (node (lf 29139004497941) (lf 15436734566) (lf 29139004497941) (lf 29139004497941)) (lf 97318524526761) (lf 123709890977949) (lf 3178801)) (node (lf 981886983952621714) (lf 1548349) (lf 1071984270166769830) (lf 3244399)) (node (lf 123705863938201) (lf 141300197744801) (lf 62129454063665) (lf 13087473688))) (node (node (node (lf 95118293082253) (lf 139650191573046) (lf 95118293082253) (lf 95118293082253)) (lf 1053937981860438178) (lf 132505178579089) (lf 3326211)) (node (node (lf 47832447049751) (lf 15033401440) (lf 47832447049751) (lf 47832447049751)) (lf 3691421747) (lf 123710025195679) (lf 3391803)) (node (lf 121506840682637) (lf 35738356244535) (lf 132506789404841) (lf 3473789)) (node (lf 11208532131) (lf 1613893) (lf 974899) (lf 13892812828)))) (node (node (node (node (lf 873787397950718084) (lf 126455112319016) (lf 873787397950718084) (lf 873787397950718084)) (lf 56628540203047) (lf 127557309071496) (lf 966744)) (node (node (lf 1187857) (lf 126456722931776) (lf 1187857) (lf 1187857)) (lf 8707709976289488437388) (lf 14899929286) (lf 3227927)) (node (lf 10330320810210796666888) (lf 11437512780695877238806) (lf 141302345490653) (lf 3178833)) (node (lf 12819095707) (lf 106115691372719) (lf 131957302051020) (lf 12482723847))) (node (node (node (lf 13221666949) (lf 1409148) (lf 13221666949) (lf 13221666949)) (lf 57727112241189) (lf 1925339) (lf 14093884496544902529086)) (node (node (lf 7674638256168252833928) (lf 16107724912) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040452263) (lf 14967087323) (lf 3178789)) (node (lf 10404368998033204142098) (lf 101717040758936) (lf 13134568226422340206660) (lf 3490145)) (node (lf 53330676293657) (lf 35738356162593) (lf 140203773485287) (lf 1015815))) (node (node (node (lf 92918464454789) (lf 102266795671606) (lf 92918464454789) (lf 92918464454789)) (lf 8560118005452542083208) (lf 778319) (lf 141304291786976)) (node (node (lf 86321931657363) (lf 1695868) (lf 86321931657363) (lf 86321931657363)) (lf 132503030849705) (lf 123709890863261) (lf 3375413)) (node (lf 51129505521685) (lf 68723570860085) (lf 1908841) (lf 3408241)) (node (lf 106113677861009) (lf 7121298999747529801888) (lf 132507192107185) (lf 123155503644696))) (node (node (node (lf 918828891648401540) (lf 12482895930) (lf 918828891648401540) (lf 918828891648401540)) (lf 97318390292621) (lf 132506252353681) (lf 3482023)) (node (node (lf 87421443301523) (lf 1015908) (lf 87421443301523) (lf 87421443301523)) (lf 3959873587) (lf 140202699612375) (lf 3326271)) (node (lf 8117414157133615939724) (lf 35738356211759) (lf 7449976939) (lf 3383707)) (node (lf 1351717) (lf 13758931077) (lf 811059) (lf 126454307012636))))))
set_option maxRecDepth 524288 in
private def p2292858 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb8c02a802300520094013809f014603bc00287cd0fb61e2c13087e1132e02744f887cf07420caa4f8c60b05ee279436f86e30d0e19f437586b506360dd44f889d9137127c61f389b783a226da4ecc65d136f1f7c4de87e6932f271411687cf13b21f8a4c2c05706261f2a3b0c7610eed0c4e0778027004a00a402a8021062626144f68337132a21844f286e50cfe1d2c4cb8579136d265e01080550052009401380ef02720c4c4c289ed066e2184305899513ca1b9433f874b0f4a224c4da801f041a265c11489b7913e278c44e4997936e265a112c20d05ae089412e49ed8f4a224c42389ed0af2227c44e89e30e9619fc37289e510c2266c00f89ef844e0cb24f6c7a513be083412f8263044e08a44d18861113e27ae305899093d3089412c49e78c1618724f2c2f70615278e29a85630a852616189815901de027c02a802113c615ec2bc842f0f7a1d7c3dc44398746193a217c57b0af227a419c898505c6279c126842f044e2792217c95b026a073404e842f087201f42cf829893cf0ce44f349e98672261404c89e9044a27924f4c3390132279e4c282e304b208344f2c99b1156007a4f1c33905c6098c130820d00a2277a4f0c5630c35277e4cd89dd803e276e1f983f50835276617b85350ac60c2c499854293af182c4eac2f70635267619c884b109e1e644ce899b026a007c0e682250139274e4d380fa93a30e6c04e49cf826a073404e89c78456271a4e6c227064d272e15a89c983320272455c3f307ea10c44558481082d271e1cf8326938b0b7411582609383118c232841c8d731a1435c497d845a0272189c0ef013e015401083130af615e441e883b0ebf181c4c843138f2a20cc416833906260b744d643c385ba027218bc75f062b1dcc3a3431384c609840fb8212810b0e741a74005814a028c02c8057010a020c013802512fa0c541898005062e0f0c404431780b2015c3e48083010a25f4189831701de028c013802500460154404830b0dc619f435a89af1012207440789bf1036260409789c1138711e432e841f090e14ca4e0c9b3104126fe41189bd86d2133c0b3464788f219742f840058106021402b805912fa0c4c18a8139014a028c0138025000a0f0c32387cc934b0d9c31c4647804a009c05180a50106021402b805912fa0c5418983c3062e085407780550042191c4cfc99f0af615e44d989251205267e4258799104e26cc42c82e704ba08344da801e8d8f101c20e4647804a009c05180a50106021402b805912fa0c5418983c310a90016010805500520094013805700b203bc10a8083010a25f418b8313134a267c3e587d305c61f8418586df0dca1a1c33f877d0e9626ac4dc80570fb61f5c041808500b225f418b8315004e00a402a80050fbe11e432e85ef083e17c42d383fb0b1a16142208545129e17e429484e509ea191c3f440058106021402b805912fa0c5c0028003000218742b182230d8e19cc35080fb137712a430f49b993661f924d5c55f0af2150c29a87e2933f01540148025004e027c02b805901de04e410a8083010a25f418b8021062626944d5830b0dca19fc3a5899f067226e42af85790a8614d444f49b9933e0ce441687a5112626d400f820d136f09744d989a2936b038406749b38ada18724d8c4070ab1267e4cf89af8abe18724cfc25f04c226bc44987a5133e20b24d7c2e305ba1e5441989ad813a073409a49ab842a008402a80ef132d26a60a089a78d3a1db435649a5933a1f324a5c94b0e8d268e4d182e305ce22824d1c82d05e220f24cec995104e211c1718259041a212c3cc899c87870d8c1e183051343248c3824997932e227441c87b5116e0ce44cfc20d133b007c4cdc0e102650f0e1b183c2933313dc2624997913a20e419c82e304b11ace4a586b2932b0ce4423499388f210724c8c5670c39263e23c8532931b1da43a4487d90fa1e8400f498b867226124c4c9810269261e44e81e311e126160f181349307123c3204981901e078c40d497f85e217ba4bec0050006000407c82210d421d64363497b8efa18fa4bcc1a102a925de1c686408d470484375877f0d4525d6046842d0d1a1db438a411386520cb40d1811292e724f418e4971928e0f2a39fc7410e7d1dc628a87710ee61cf24b7c9450ebd25964b2877c8e9f1da43a746f38d0a1bca4b6c77f0ef925ae0ce80cd022125a6272863c92cf1e0c377c7690ddd25963bf87028dd31a1437446a58dc21dcc35249638efe1dba4b0c1ff04c5257e0f0809c8ec71d8c301469585e207341f34679811a19e434a495d80ee02fa4adc1fb047125660e881e50139255e179806704c12556103830692a724ac3ba495185f20c224a7c4d509b611024a6c947078d252e3b98704929318d44a3c705128b1dcc3b8494388fe14ba4a0c6070c3924fe3bf874c927b1c0c49dc77f0dd524e6005808d0cd21db43464937801619b6337866c926b1504499c6e512631d843a5492f85ee0c22385c6850e1524b6005842d0cda1d9c38b492b8cfa1b8a494c62b0c65249e23f82f30bdd24962b1861c92471dcc3704921811a0b4c48fc68b0ed61b5a48ec55f0c41246e1b7834b053524660ed81cb013916b62bb822f04c110f621e801e843f087c2d6854c922f12a425687dc922b21ac254886c9227244447d856711f924462b685631205243e437856d10e5) (q (ReplayFast.packedGroup 6 0x15ec4554005800203bc05280a3013e009c0128029004601540108005085e1fbc3f983390fee1e3409a8747039a279404e89c70fe110be0118025004e028c0528001000a10bc19b8339132a218417b813d06d2228a217c02100aa008c0128027013e028c05280ef00020014217899d108d10be0118025004e028c05280ef0002001421787a50e7a0da43e0473d8d5a1e8402881610d6a19f437189e50f3a0e5c19346ad85f20d7409e442f804201540118025004e027c05180a501de0004002873d06ae0d741b4842f13d21ab24d6c39913a11ab641f86ad13da224a217c88110f220ac4d68879085e08944ef473d804201540118029004a009c04f80a3014a03bc000800502c21ad433e86e313ca0c3417c873d026a27a44e68893105e27b621789da93d320cc44b842f1381273e2738640939b27344148305013a073441649cd8d5a0dac4f6473d9102217c4e78878800b00143f7849106ca200a356c135026606a40ca80cb0cdf027400f82d7041a27a20d4c34f06a606640d440058cd627d4002466b86c6001e0b08007061d12f61d6832a860b08ac1d48326827b0584182800792561ad2002c00702c1000602c80011012016402b80010f9200143f5813d101e075407780550807039c097413d8002016402b89cd0f91000e23885328003100c02b87cd0cde1b8433d873d000a029c0518083000204f43ef40018006000425e813f0d5a19ac34e80f901f6270e30589ba897b12ec25b8516827b100c02b87cd0cde1b8c33e877514061f4c00287c70106015400180010fce270c07c869d0cd61ab409f813d097a12dc1af8634938704e44f389c3140b0dc43e549c38abe13740ee817d13861f942b687e09407015c05280a3004e00944e9c9b50921100e00280ef00aa100c4e988470fde2654500c1d50269274e00280ef013e009c0148055004219bc3a3c6e50cfe1d2c3a3833706721fcc430860b01ce187c09781d7113a226c4f184a9113e27cc44c474792961fd43c687f70fe6273c4cd81350fe2007c0e689e7013a157c16e89bc8cdf001402b8083004e0094001800113ca0c2c07c82f90d3e04f433786ae8807028c0528403066e273442180050fde03bc02a80e7025e075c429860b00ae020c013802913a619ec3a3861f0952214442a89f313c6215a4e9c60b0006000438283c90c3e0ddc25489d3027927fe305861e939b001407780a50146015c0418027004a0154001800109220d941ac813d0d5a19ac34e80f901f6182c30f84a91006039c09781d711ed100e0778055026627342af85790806250442b4403800a009c01484030dca19fc3a580e70ffe278c3fe49cd81de015409a8133000a027c01089db138227343cc87ef01be071c00f809d044a209a4e6c05513b603bc0998005014a028c01084030dc219ec38289cd01ce266c3c6801f137a27f617387ec939b276c09980e713361e34400801f0ffa0f242b6837513ce27343f849fb86b220aa4fbc96d0edd26fe1d283a7013926f613081f704c526de115809c936b0d943f3494b81ce04ca201c00500ae020c013802500060004187830b06b20bdc201813c8e930b7c13046a186ca20fa0d4c2b9013900160d4805900ae00143e480ef0146009c01280290046015440486a1101e252c2ba881d103e278c3a4874b0cfa19fc35a86e513ca202c19a89bf131126064f3880a835301540118025004e016405180ef000a015c3e481a9101e20244a5882306d20c3c371867d0d6a26f440d8981138604ba4a5c00500b22024002805900aa03bc02b87c90352203c0118025004e028c410882306d20c3c371867d0d6a26f44c483351016182c30e856d103906a60028059004a009c05180a503511ace3038609103e101c40c41a98d662022002c057000a06a43e6474d8b1a17aa3a2c5290a66066c0f34713845e097a0d4c6a103511ace1b18490800b06a400286a186c602940518027004a124618789b50dc1100e4d380f8800f1acc1e54005800a015c0438083004e00a400380030002252c2af857910ae215430385350a861d14343874d0a9e186c24880fb08061a843ac8712936b19ec38283ca92971e644a5499f8ada186a4a5c1a9027203bc05280a3004e00a402a8021104e212c4db83371086182c42a89fb136a007c4a5824f133d252e12e822910ae27dc4a589e293f7092c4cf49f986aa0a0c1a749f7879627d61b3885a93e7101c25249b790aa277c10689b704bd27c62b689d98c12186a4dcc6090c3926de4ef82270452210c42b860b12490c4e3158634835300140778057004e009401483130fa61f340d4855f0af615e43f287e30fc2181c29a89e30e8a1d2c343867f0e9a1b942a689e50b561f3c3f48333130b0e8c19541a980ae0c4c3e9898505c6008c0148025004e027c05180ef027200143e687db0f1627c419987cf0c160bdc4f286df0dc61b94343867d0cfe1bac35a874b06360dd44dc824b0fc2278c3f189b30fca276404e81a9136d27664ec85bb0bd20a1416149b980ae0c4c3e989f106661f3c305800500aa008c0148025004e027c05180ef02721f3417b89e50dbe1a1c375831b06ea1b9433f874b0dc619f435a898505c61f6c3c5825d0fc2278c3f1822d013a06a44db89b883530dd41b583d90fce1f440d489bd071a1f7c27e87e8936f27644db83e493e3015c18987d3130a) (ReplayFast.packedGroup 6 0x292e1798a4980d60982523c6250c81291603b81d30305290e3b58667001529060368260947f16e42a949c78666271a51ec2f701ae28ba51dc62b1473133c31a4a3786ca229238ec71d085928d6256861e946723bc518c4ab0c3d28be18486a5023d28b62c285ee9457081c2b78248824b0494352830894530be41ac8308944f0bdc18f4a2581ae0d741844a2389ba12224e4c32d06560af44e4431386be0c4a510c35b12511d2e3a5854093b701b420d496f86b6276a4a8c35f12a117664b785d8923f03cc30b831c8ed30ba416c809c85a30b4448f808c8ec318c43a5c7610e951aae2c986328d4f1da435346858d0a1aaa50fc705078d1a36346808c943b1a940924a1b86ea0f9a50cc56d0c45285e0d081568da31c1c37789ec8cff19fc3684a158ae21882509c103019d28461178328941f04341964a0d8c1621da38bc7170859282e08484a4940303345004a098c0e241a503c109140b0cdc195412982520962397c57b0be11c6611383288ce71cbc21686730e31280e03d829e871308641c4831a940306740ab46a98e821aa24afc1cf12bd27b630a821b0635276e31583770c66251c1e249d1808e012418f49cd8c8227dc31a49ab8a8217e43194983837e25c431947258efe1c924b1c0cb129f13040aa47fd83be0bbc19c83e68dfb02341ca86910eb21bf2356c19b0d3302e404e454380160374333876b0d31093e35689cd049e150c4d5861e8a87150c35647f78c0a187a127c7fb0abe1fdc3fa89d1049e1fe420389db100211e420a86eb07f611043f5c5b50aa51bae279849e849f093c2a1c9db1001093e4e886190abe1ff42b887eb0f1a1fd43fb87fb08f212ac3e3806d083e0fec1fe841d13da110412786eb100a150c3f883370aaa098419685bb05e61df6082809c8dd716e432b84f50c99150e3fd84ab0f8e11e43fb87f500da107420f83fd13da253c4b187f3049e1df41c185430efe1baa4b1c65d03c614ca3bec6251005150e36f870310061fbc2a183650a6606ac1e346eb8efa18fc2d385548a8715543f785e105ee0d9412e81ff060d093e3fb87f50f1a08541178229045a15443f8801f01c2093c2f785eb10061fbc32b865d0a86163440287f307060d943758963085d1bae375877d13060c82127c2f3049e02740e7813693fb0e0c1e249ed8b6a27b44fe85ea93eb258c37a49ed8b361fb24f4c953085d27963be877f0dbd278e49d876e93bf0b7c04e49cd93be273440049df8d5a276e2b687fc93a708bc2ac49cd8d5a26ac30f84ad09521f1c3fc89cd13a31ffc2b187fc939b157c3fa878d080e27cc0818063003e156411487eb0ae21ff2031c06307fa106a4d5c55f0c0a181c30488050ffe1fe44cbc5b91297101c2a946ad92961ab43fd494b929618724c5c2f505c202724c4c47f0a61252e35a88050c0e18243ff87f9126713e435bc407093d1ad6302861c8d5b1ab431184ad0f8d1ab630e86070c12182c3ff87f90fe21a1e08489f28d070be41ac83068cfb14d42a0466b8eda19a2322c5790811190e1a784c30ca9150e32b88030c4a2012217c6250c650c5e3b48774861b06842618504827b19142f98642814718bc1a240598bee17f4320405780ee029a012c54312660c1a011c5bd05be17ba010c1d503ae226a002c611071a0c72000c05900ae00143e4800101de02940518027004a008c02a880910460c3409e87eb062e0082201c6330b1a0a6a18bc365092104f63358369101e04f419a82f710150c36186894b0fd50c3633583691312058426786b50d6e19f434186e30ef20c34112c5fd0c69029e003809d028a0eac1a740218806203a003c269085d00160038057000a262c3e987cd004228143e34021800e015c0028023004a009c051898b0fa6000435687d106d61f2a003c029004e015c05280a7000a1f9c18b8057000a1f340108055004600a40128027013e028c077800113161f4c3f380070f8e1f6c3c587d7132e0ccc3e782f713ca1b7c37286870cfe1bd43a589ab06be08943e549ab80ae00140108055004600a40128027013e028c4c580010fa61f9c00387c70f961f6c3c587d7135608963e889ad044a0d3a4d5c60b0c560d1c1ba838d0fd21f844f189b30fc61f942dc86590c9d265e3e68997000f1f341b48006932f1f1c3e587db0f161f5c17189bd04c2007c3f080e3132e033c0a1809c894f101c253498b80ae001405280a3004e00944e987cc862f157c2bd87e50fc2164c4d583170bb11d1e38a842c885f0ea41a64225828a052404e8225003d09c634186b6800b03bc02a800504e210bc423840383aa100a217c0ef00aa10bc3d28339140119be1d783b1013910be0ac80ef013e009c012802900aa00842178337067221843a389e4885f10bc09a81d5112e19bc416442f9126262c217499d84ce0d22455c4f90ca11b8644e856d114119be09a8133038e037c3374271800a008402a8025004e027c05180a501de09c4370885301ce04cc19b88430c16187c254885113e6215449288568dc3015407788ab000909c624883650f820d941ab894b066e267413889c110d20f262af89e684e309c40a283c910e919ee136835287932794370867b0e0a0f241ba834e84e3027443a89e513ce1b842af867b13b61c141e48375069a0d3c1388149003d26761ac8365111922ae0eb84028e7b17dc30f442f93b6))) (q (q (ReplayFast.packedGroup 6 0xf1257fc9a1078d2bd657a84a495fb0e141c3867495f714d42b2854095e7213c5794af9837e06d43fd4af790d20074009801b0eb12bd60878505093d273e30789ce8d2f18342d5863e87db19d434b83ec90fb004c43e4ae780262b9a579c01d0036004c3a04af1803a006c009874695df259c31f475b8eb616ca576c4e50a592bae2c18ae980161b4c1334ae780360074380487d803a006c43e4ae58c220c6a571c5bf0aa52b86478857110352b7e0ce80cd02292b762518a8c95b70dbc03b829495b323c410188b1119a1ebc49c4ad78592163c4ba4ad5842a0c7c0778251825e09440984ad38b7e162a568c26d041a089c0fe430581c2040407f812d060a019c04e4a6f872e0dac19a83df0ed204141954a6385c60ce41ef4a138082167c14f499985d619741f2495b8dc6006a463c8cf095a1f6a432c865119d230e24480cb069d22fe3b284ab0e7122ee43684ad0f9d22de3f484ad11f122ce3b584ad0ec922be48b88e509561f7a454c2f70f2a0c2449186ec912723e425488ee90cb12a4465484b80d211f405f482f81c2284a144c289050a010a409c14b14c51fd617d82fd126d1f5e1d6834c82a3054426a8998829b0dac16c82e90fad03fe07f814d019d1f5e4d6809d028a0d423d4c6390c66132c26886270e2d1e5617b831c8f1b054c21d4773807601f235fca43126e1afc38b859704151db614d82950b3600740098210814f0dbc053401f8f7a007a3b5c7b10ed91d9e3e0876a8ecb1e2c3b347598f3a1d923a3c7a50eb11d063cc87468e731eb43a047378f721ce2395c78d0e6d1c9e3da872a8e471f14393471b8f221c8a380c7950e351916232864488831ea438043f580a60fd2204c05112b51016232840887db11741f68404803b007422040138026110200dc01b0881007e45f801e8edb22cc00f476b9186007a3b3c7d7003d1d96432801e8eb3224c00f47479096007a3a0c8af003d1ce645d801e8e6f1fd400f472b916e007a393c8c7003d1c8e409801e8e3720bc00f47019152007a21dc43b003d0fd61fa801e886310c400f43f387e6007a33bc7010ced1bfe38086fe8dbb1c0436e46d58e021b52365c7010d951ac638086b0885b1ce4216408d8e720232005c73900151c4639c87368ce31d6433846f78ece1caa362c7670d891b063b386c08d3f1d9c34f469b8ece1a6a34bc7670e211a4e3b687468cd31db433446818ed61a02347c7730ded02be3a080ae80631d04018468b8e821c9a301c7650c0512163918484885b1c6c21640af8d2e02ba046c69301191a06345808c8ceb1a3c04640318d0200c2005c675001519c6338800a8cef19dc0054a6d88ce29ba4dbc337136d29965328a6c8e2b118438a405786de015a4ecc4a913b118563038924843f185410f469586721a52531c39714c5292e2bd8a4a8cfb158c33e464587ea1912002c2ff0009271619989c48443012411040f9808e03e2111c049044512161f7848488df116c23745b388c216ca278c45f09e113be22f84ee87f30fac1fc405b808a016a202c04b080911b622d846c81fb011c07e4a4d8aee29324b1c3ad0ca91ab623386ac80df0134037448188c6120208ac04f02290446027811092b70adc4ad45c988d2172211bc051046d08e602882388a0b119c28245c788d2171a283c4670a0d140e233850288130fd420445cb88d2172a2c4c2bb0b1105c60b88962861b119c186496b809e25aa567c65b15092b3623d809c95970e8c32c83e6959316ac29a854c958f0e8c32d83e6958b13e429649db880e276a348c691011903ee07d866b801619ac34e4ac3880e220a4bdc22d05851dfe20685588cd319a400545cf8efe173c4bd405f80be0962560c265157f163414b4abd8ae215cc47e4abb8ae2279a386c31302721dec1a386fb8e1a1bea55cc5710c392ade2b689e6956b1b7c37ac77f0de9272e05c89ca9567043419546678016082c333876b0d7d2ac627c84790a511d8e3bf8762955f0bb416d809c92bb09b41a6475581fe033a357c06912b919b609f800b0cda1aba38ac42d0b661c543b68754955b11e42954aab89ca127a554c10f06552a9e02780510661128608484a094b3220452c4aa58ae61ad2551c6b511492a860368136953f0dbc371c26f06990c5e18b86e2953b161432744ed940204ba275c63d09da13ac4ba4a9b8cb216e42f446bb811a1a2c3b586ba9533119c2318530952f189431a4a958c162982348c7590d212a4e2b98622941b18145064a91840e20e24f6c2f713d90c5e18b8312951f13041a74a8d8c12182c435495d88fa2572545c967148d2a2603b8178950f189452fc2f714bd29de2ce85ec94db29b453b4a8586d60e741f24a838aea16e42f74a818b6e166c2f64a7f86720fa253ec103094526de1958329020a26da53dc109026129e6115832894ab189452a4a778bde17c42298585088129d625f849e941318145044a73889a112420a49698b4e25a2538c3a1073e0272537c65b0a3a13f44c585ec94db0fcc1fa841487870bbc1e14a6b87660ed404e4a69821204d2363c06d0d8d299e03380be94cb11a423185ee94c70db41a74a618ae6187252fca550611297607784a294b70bc41f34a598f42027252bc73d0c3e0c242f98a558dc60c5c31a4a5381de139425145898b1209da528c20d04da0a52527c26d03f9293611685bb0aa9) (ReplayFast.packedGroup 6 0x1adc5e146d1866e1c4a092c4eb040e203430a88890af207fc1b180d7036a1b4444284ad0dfa0f2c162861f0bee182c092885f00aa08bc12e46fd8e0a248c39e83088da3185444486d10c1218144418933111d1b462758207101a185444485790c3a1b445cd44eb97222ed449587070dce1aa45d5836302b21e7c43f855f0ac615b4444888b176213ac3e881b50da2221425683c707961fdc30f8121143a0a9c305818f014a1bf2368c6d111062b0e3048a308da311e444084071742105437586d089d715b44458563111215c4406855f12561c1c37289310dbe25b444087a10f3e21ec43f806d15862b745e189df178a221423c8b59083a0fdc2038545110616342f885eb0cae169c2dd888d111e027431285970b2218fc1c2809f09d52f1656e89bb0c3e220c363840708fa2964116855897872b7403686df12da24ec5dd885f05ee2f045e188851376220c08389f297872d642438aad09ca13f4447888d0706291a5ddc337020a04d256ec6090c16220c343885e958715c4406806d0ada222c2b1888915862eec0cb819b0d6e0b1456e8bbd866e16b2561c571101a01b42b6888b0ac622242af83bb11021e844ef8bc503d62f0c23e8609158610725d8c56d1116158c4448571101a157c5da86e512621b7c49d8bab06c6056444087a101a2035c3e8806d17622edc42f860b177a2f0435b8bc3178b11e45ac895f07ee16ec3a6854497870eec44281eb08fa1b1c30f46b7839e066c442861f09521adc4414bc18f4222040368bb710be182c0978ad501de0c741c1888f177f16e42aa4bbd8f4222045db885f0c1624ac38386df12760b144ef8bbb025e03bc0d281a3063a0e0c44785b90ca92eee0d583ca977304dc0cb8132976f0cdc1178261026e04cc0cb89de976322043d082f71762217c19b822f04c2272c09b4bb586c622043d08307061e0bdc06b885f0fa22ed42af85710ac615b4406888911160cdc117806d065a098408289de976b17dc30e4b918c3a181c5c84bb3854e146c28a80ad032619d2362c6c50ce92ec617b885f045e0cdc1944bab975622325d7cab910191b1e25484ad11061b1c3e84bab8bf20d8c5d786330a722eaa5d7c5f50bfe1dec3748bad860e14ec30e4bab8a6a2e425d4c20304121fd43348ba781aa0c225d2c203126d2e8e10382d284f30a7c14a859b04f12e660ec8b98974316d44a54b9f8b6a15525cec2e714052e6e2b6888a9733072404e4b978cb226fc3274b958cba11e42f74a7f83aa29fa5c9cb8d1723222430e8605111e182c42f86091106188c5c8893311092e4625686870fa12e3e27c86570c992e36303856b0c392e2e255891c90fb220426d84d510f92b5e17b83068daf0b9c2f4462986fe0e0434086d70c5213242668b7705a518a634086d70c6a18e43148ad705a52e260df83ca970f0b3c56bc59515ad255625984d28433086410b89388223069408846d187f621f22d8c21b0706184431282f706ca2754368823d0dda1dec3c389230c6618d431f8a4712aa11142d884b3085908f617b870b0dd21bcc11e83c495df18442ac8553042a169c57789d4970b039c2444b8389922e06314863496ff18d4319844509921c5a11ec31b047a0c1a286c6250dda1bbc4a287830c6a14345234b7d878a0f2c5b4837f038225d250ec0d7036a28741874b7b861e0c1c06c87f496f3065c19545d98bb218e258cc5910e2d16be2d38b188b1f163c2d74b7785922b5c4ba85af8c4e18ca2d4c5af0b5225d23b8c7710c69120e1078079053e0a542c3827881f3120c34f80f8959315845644b75885e0e0c4a64b73882e0fdc29f46a38d461e525b8c4a5093e0694064811095f716341038afa96df06ec28b495585ee25525a6c5fb16992db60ec82ef07d11b4616683830da227f25b5c85f0c5621d25b4c38116cf06cc1e34b6586ca0d6c4224b6388e6115a13bc2b704ed2d86104830a96bf2d744ae876696bb05241a7427783f609da4efc2f313bd2d6e17b838306392d6623c841e959b14b429984fd15992d5e2fe863e8efb0cd45388329065608d43be4b558956188253bc2ed08ee29da5a9c4f9093d25c64b8863896a30dc41f445c38b86193a5a7c2eb06e20f923bbc9310eee18ca5a6c60f09ce18f25a5c593040e18cc4a9830696930d1c0638b47868a0d1c2c08b45827e1ac438e4b438cba263a5a0c10d13e52cfe4ff8872967b169c31e4b3b880e239259cc57110712cde2728a46966b0dec1e38185068d14de1548714871714dc29f438985fe0e22078c2ff01e20e2a599c5b70c992cc6163838507892cbe2ba8b2d846615523a9c35b06be211a2ccc38d0c7d10b62cc842d0ea52cae3e188c512e919ce47e88f10cae2402269c67309a52ca60c48346964f234445a87b312e92c96302861a85ab1b5c16a4b23837a19d21c5c38b06392c8646f801d0026006c3b34b1f89ca190258ec4ad15252c6e46d801d0026006c00f4b19842a153258bc60b1085048e0dd83c6808b011c0228122962b15c43114b1389e2146222dc45b08be1462588c1b106f60f1a587c2c706f20f12586c73109dd19ae33580fc9617118422f863c960b0fbc1f8876289d318bc2748b04960f205c5834aff86b22bfa584c37d0c812c1e009801d00361c6a4b2c965078d2c161c88640960704e427284c495e3225c5784aff94520df457f4b019342)) (q (ReplayFast.packedGroup 6 0x1c123b6c26d06de0d341a9819f0f42005c33d8aaf0eda15925f2c625139d2f8e136836f06a51e8613680170cf60dbc03d8077003a26b43378353033e029c1dc87a105820a4c2c5476d84da005c1b7820d15b60d4c3d08569833e02722b2c29b0b3a1db22b0c5610aca23ec2b488fc8acb15942b789028ac320744108561103d2dae2f98632969f0e345724aed9246251411283088feb036c3fa467b86de052c33d4abf8ae626342a085f514c126661ce834c88070e641a8416d82da077443681d50f9e21a43ce8b9916f62c6443b416f8bde112c2f4416d82da20a4175840313320f7c55f807b00f205bc5f1817c82df01e4071816f0eb209b41a84abf8306039c07580e3067e29443ac4999880620a4175816d0f3a21a44d6807702fe246c0a5859d0b362bda201c16d080605f4414818300ee217c43a884316d60bac3ce8869157e26645a78be907bd2afe09c835f05f20dd40cf8347013a1be437a82b912561dbc183863303fe2afa201c85f02da20a443a884306be0be45b582eb0f3a21a406889510dbe25b4201807717d60f941ba89bf10ee28345f28aed0c812fae32c8bea880724ac3ba86df0dea0bac0bf8139069209942014beb8cba2f925f4c65910ee21b431d8a0d0c3a2dec3e7833910162f9e2b8886e97c7052c5f18af697cb283407388bb0c3d0b8632c85b70ca509ce03c829e82ef1904159863c82db210c0b6817717ca0b841f283a504e52f965ef879d10d22f9c04e8be50b3620a25f3cbe705d620a25f3c17702da0f941d3827297cb05dc5ef82f504e616dc23e85ec84e705dc26e8bdf10ee28343fb88bb122a29fc30e880b15ce15ac438417797be196450688770cba1fdc30e891515ce21c42b1886e82db21d43ce8869173207244c5816d02ee07642638bdf04e6217c17c831306be1dec374830717ca09ac4144be583fe0a544144273935a09cc1a84be396ba0d3413a875897c32b9c4384bdf89c2136457b4bdd84d20a525edc14b069d2f662c3834c97af0764039818296f712b43fb46bb92020e0c437420586ca2dea100c205040224da195c3350655070e35d81c2949f08345274b5b8c222d6a5dbc59d0b362c825d9c14b03012dde137859b0b6a162a5b6c33900ce04b25a6c333169900ee1ff803a860b005418245a588ca11a42ab45a18b4210d42d24629859e2dda1dec3bd0c5116ae30985aa88b7116c5d94a138aee2eda01dc03b142516a623085a88433012410c4acd95322b32182c33706090fe61998b6c87d70fac1fc44838022120a5afc36f16bd2cae4708b2a93932b244e44a3b86c228ea5cec59d17392e8630489ba944b0be4512405f85ca017a58cc65916312b9e2ba8ba08ee720cc57340ff81c203fa228c4510ee519160298644880b014c2024bd586de060c0be807902921c8a1bcc3c507960de40e086748507238c009828297a709a41a64bd184de0d4a5e7c0bb08392f3626a84db00390a0e471801d00361c8a13dc075001e010401a828304f60a141a780bf08ae05b40aa4bcb85de2a6a5e4c3970651017e107805e978f08bc2bc89b096db2f0c5b68a7082272b240894aa994e22aa404e4bc584560ea41944bc387c20f8c16e8b98978308a42aa4bb5928a18e25d8c36f029206025bfc73d16fd2eae19681a306512e6e3f387cd06ca1f4a5cbc3e907c20e945cc4ac9809e014419647778b261ddc5644b9584b600d41304b93841e098a5c8c35f104d25a6203894b12d2127a2c4c5890ca92e0633c85910b2e1c725a6c3a306520f9c1158b9896330e942de864e9593164c29a85610a8118363068ac88ea311a4233864c8b0b16142e545ab89ce16ac58c87510e9e1a2c3c18b4d092d2c6629a85610a992b760368262953701ac1314a5789ea1942521c2330659287609880330269273627289cc8423003c00c82108ee3133c3b8497d86d20d8c45149278c4a28e231bc923128a0c1c2fe863690fb0d9416683c48d33065434c455b8af2101c2ad47a185720af40fe479f8af617a239ec6270b2218ca092c12511191c4e19c82ef05ba29c404e832f820a0cba387c101133504960928b908d6f133c1b480d7095a295a092c70f110a133c1b486b7024a21e444087a10abe158c2b6888911160bc4389877b0dd21cf444786050f3e28d43e8479f85e20ce403682630b5a07fc56b885e8e7b196454185b908fa2e5a389c6390c6a16343128a9b111d1c3e35b812510f222043d08b910abe158c2b68889111611e432e82f10c8e2e5438785b50b76168c4ac84530a651c3e43c88810f42157c2b1856d1112222c23c865d0c8e2e542cd85bb12b221f429946fd89962e02363c369061e0c1c06a80db0bfa0bec11289370c66132c2688b188d6f1adc40643f994861c3c1fc46b78ae22e4a275c5c5074a193a092c8810f4213ac0ff8207101a20ac30a88890af204943e8806d15ba1adc442861d0c3e26ec2b686c71106222c23e840705ce127c252825d034a25f235bc4eb040608243cf887b06c607fc103880d0c2a22242bc81250fa201b4368885f05ee20ac35b830901aa24dc0688add0c3a01b42bc81ff11021e8443d887f0ada14f444582e704ba08b4446895f0f52278c5e046b78af201b4368885f15ba22043d086df127618742b6888b05ce097410a822d13aa0e0c44785b90d6e2f1404e88850cae249a35bcadd0af2) (ReplayFast.packedGroup 6 0x14419349ad8be617dc5a549a79522201a4c5c40715550446088849e864317cc51c406f80de0c821e1c06f07851596037856492fb01bc5cb495f80de2f3205ec06f01791a6603786988e2701bc389495b80de2f0a4acc06f15510fe603783f8927301bc5a6493580de284a48cc06f17311df6037877c91c701bc4ef401380de004a00dc06f0035237e037895a860b01bc182476980de1da200ec06f0039236e0378a6e91af01bc53848d380de272a467c06f14d519be037866e919701bc4df48c780de26da453c06f155d225e03789c8910301bc4c5405780de015a434c06f12bd21960378958835301bc0d440a780de029a427c06f13590276037809c906701bc48c4817926a0c1a401c90506ca227a3faca4f10e9150610385930a811f6e350882c87ff0ffc24447a792fa200c1b287f28edb28dc48647518a8a0fdc24446cf88fe14ca01bc20f04ba00dc366c033091119ee52a8306861717d42fb82070ade164c49a830a827f031c09f89a701f918de2ba8479082916962f985f706ca2d2a234c80309c21364590446586fa1192233c0ef065911961ac83c680df01bc46f446386ee0f1222cc1c1059e0f2a21bc1d514c501be22c806f11c610dc44b846708d2182c33d886888b3187c03788e3086e225c23288650cb61164366406f80de05344694459891610dc31b8896886f1164469806f06b622042b684370c391166367881708ca11a42d288d708b221a4117855c88b3213c0378463110218ac46985930c661dec374870b0ede1bd417c88a70f4e11641bb896f125e2b5c59a8347059e0b240158203018a24e22d2c75f00dd118e3b688e308c60e0c43488e30b4a235c03786978ace1ad2231c76d11c61894037846312ca1a5c46b85a510d21f6c5ba45a58d9e169440b4463909e1db4231886911c601bc3ed862500de1b3c40b85610ede25b434b88d70b4b08bc2d2850d8abe1ad2231c1ab07761434467806f0b9a118c23386610a61143647186110a1a1d423edc59311a51db63b6806f0c3a15b4469476d88d2119c4b1860b10d11d464ea821500de18742af8567118d1b3e0378a610c121f6c465467b87461952250c59509a218e221bc46708d21814305867b11c508de254861a83f71fd4187409583f608da037c833094210dc46d846308d21db42f58465012a0b9c4e08415006e01ba250c76d094211a4231843711b617ac3a888db0d9e2ae4469486588ca119c43244a18eda1284434846508ce27fc432c49f10c926ae2b589e69293040419644a19292128430f494988ca11a4303855311ad231e2d288d682470d8c09147db88ca119c24f46cf8c0a1b3c32b88e28edb157c46d861d0c0e15d446b4751902e0b9c4194273841e09ca2f1c2ff169d091e15282468943119423384a0886f236c21b85e3135e1b3e302875111c51b365a988ca886f234c46d8465086e238c30a8a3f11ad10de21b8bed11a518de25588650c6e1f6a250c4a110c918de0f18a988ac30d94217443791b6205c21b88d30c6e158221bc8db1066205c17386cf086e11a423189af0bdd10de42788db0bc6205c367883311a610dc5db858d0d9a21a4117892511ad1b3636782150c3e1db432e8657112e238c1b286cd13c610ba367c6070c161b3a3d0c0c3063d1db6463806d13811b3e46b822f10d11b3617b838315c91a9631d83b88cf7258c43446378aee16922b4c9fd128e10ba2b0c61511ad0c865d58bc501390c6655e8820862b21542b88808856b1ad4483428b934224ba122c8fb040e215a0fec3210bee0c620fbc6e5125624c43ba89aa82431a94090417194a619020a6c56d0d6902f61b7826d0f4215844c0876d017a23fc2b883150ae21f5c12240bd86de19ec13687a10ac226043b680bd0aca2af40a686b5157a242c3eb89e710e505361b7867b04da1e842b089810eda02f42b28abd029a1ad442e87d713ce210a0a6c36f0cf609b43d0856113021db405e8565157a1ad42b089810f421db41b7826d0cf62fcc0fb81fd03fe02f42b2829b0b1a2af41ba814d02e21f5c145829d93ce21ba145cbef13ce21820b8c90117de22920a6c999072e044e506861c817b09b42b081f703fa2fcc4c087a10eda0dbc00b867b058a053414589cb056a2f8c0cf809d155e02f414e8abd03fa07fc1ba81130306131c270817115a600720b8caa30ad205c435a89008ad3216448583650c4a25241e241718b261ad431b885c8227067c00c80e702e2044c569801d07f6115a089c341077219840898533080e2bd214ec7a104da15844c0876d06de23fc2b8829d0fae0c5635a890c853b1e842b0898117e21db2122c9e710e907de5f983750ac226043d0876d06de005c136821503ee08cc14a829d058a16345f1819f155e2fd412288fd152a21ba122c571040e091436686cf12760c542a085ff0bea0c6c2b44bf590aa2aec4214bf386de25725f8c8ff157621d25f6c5710d69293e1b288608f430dbc3d0895c930308a4527476d802e09b43b68981028a2f8a3b6c36f0cf609b440e85650ed9260640e836f155e1db6410856d0d6a20943eb89808ac30dbc2b0895c8ad3298443945618ad21db42b045698f420dbc00b8a5105ca0ad42b48be28ac32fb41d68561130215845c689e710e12fb62b08bec97df21f455f870697db282430e4beb895a18825f4c4dd0a5518de1b283c50c6e)))) (q (q (ReplayFast.packedGroup 6 0x41c04e46d78aee1b5a4cbc01b0ec9260e1bf82c90789257e0e9809c9267004c00d801d0e4d22ee1378ad29167238c2d645f5866e17d2357c10909f2128a176c2ed03a61aba005c36f00151d4e11985588beb2b2446788c6804b17d42fb80248dab01a436a46db80d2027236ac1d3026d19c600187c90fce04fc3f289ad0fc118de0308a1d0266234c01e82588a6f15fc29b439581be1d1a09fc9b50fa5002e52280a68007002c1ca86070c1618dc32d800302862b94438400380060e5431b800b126604fa31bc60900061814506863714110e5633886070c1621c40058a09028613e400189cb0946043c1ca86570af611e447185290a7f135453243958ce2002c303890511f60e542fa85f71206244c4e085930ef61dd4374898d061214fc06880d707ee288c3ff46718ce228340058933151919c63388003045e0e545e386090016000c2fa85f711da239c32285b911d615b44e085930ef61dd4374898d061214fc06880d707ee288c12746458aba19142aa46cf89aa1b3a354c5b90aad19c630286090d5223ba1cac3950c0e200a1cac3950c161fd21cac003178e0e5221cc4390ea60d9443c44398872228a1cac60911320d941ca445b91da0d7c441443986b22232005c4390006002c45d86070c1621c447983a3066612b447d88b31432240c32c82f107c20dc441d41438c0e1824474413f951a08bc1d183330651002e00186070c12182c005889f11322f1c430400b8daa181c45d88f3116612b40df895f0c12181c47488d511721edc305887106ca000c30285f30bee272c47d813f01a20364069814312560c1c31182030a7a002c338893716d6260c36d87350ef61de4385873f078e0a9c22d8ba30992020c0568b1292bf181c50c88fa917710e4001895f117615dc4cb48bb8c16045c4ce88bb10e62864437499d8d52257e30484390006045c54688af045e239c50c86dd11d51bfe2dc822f0ab51b762bb8bbe8dab181c1ca89050c1621d4354cbc700051a7e1d68330872b18244764143837e08ec2f987070eea2e241e386330c6a2dfc39e8375054e111426384c9126e1c7424481ef0dba0ff41f982d3021a033c04f8331028608ac04e413f86ca06fc001823b0c0a17cc2fb83090dbe1b9c49586f50d521c1c3ba8b89078e18cc31a832116fe1cf4153844509921a7c38e86d50dba1bfc1698083014a0e5408f80fd027e00244ce48b782fa06040cb80b303d918de5e388ee8873181408b88b7120218244778003141228341178a19121615dc4d840038c0a284c00188250c12182c40c880b074610e432d88aa887318140018a9110490c2e07584e117ad000e509843914d618dc32d830b0c0e182c00183a3151a21c427c84d50d9e16fc32646cf89b6257c009801b07ea127a185ca13087218dc32d830b07460e943058a8d0f3a13e4432852c8617284c21c863714d6000e32d88ab0c12181c32d8a57151a23a44738aa314aa0c2c06b87f903ba000a185c6090c0e23a41858acc8c6f29ac21c8a130c0a2824480860911de1b3c26e84d5100a035c31b46cf8c0a15c41038a0d0f8a17dc57a839711ae223c0f2835f060e1b944988541121619743674af58c0a18244778a0915ea2c5420386ea962b18141418b15163a034406b8489100a111c0ee8532963b181430488ef141218de185863712152c56302865d12160c2c06883fb09112bd6302860911de15c41038a0915ea0c2c573890a95eb18142fa85f701a2035c244880507ee2bd4012400389b6000a57ac35f10822a7c4474a6b8872284c535865b0c12182c43a88ed15cb0e8c4554a6b8c0a243252ac0130036007439c4a398036004c00e876a916728e448244398c0e29544598439147323cc4efc6b70ffd10e652a88b31472277c3058a1314d621b421c88f494d729ac5094a398be617dc58e87fb11e20da45a548b394aa277c30586071426045c2f985f7147223cc43688f115c20e8c21c88f50a82164c5a5830b131a0d5c1af80d10eea221441b86310c462d7405e84c714a622ca51cc607095a28e44ef8a13163a29ae56684ad14d52b363048a8d087223aa557c01b003a0fca52aca5511ed10e632c85b908712aa600d801d00261cda551c5bf087115062fa8540946f16e45c74a13954628dc5098609103213e4359849e954718243038a3714262a8c44f893311312a8e5098a3715460d9430486070be617dc55784f9159a2aa432b84790a52131c31a877b0dd20c2406b84dd049d2b362d2893311f52abe1b28aab8c122aac2d288e69557181c3048aa908f2195c2fb88e91532239c2c682070ae207de0fb8306955323ac4998902954718243038905126623b254cc5b90aea179a549ca93121128de5098a371523206c3038609095a207c40c881d143229bc4104a37946e227444d8a71895a2c5251bc6090c0e284c2f985f7146e23dc47888f311ca0d945a588f514df16e42ba894a946f181c5378a37142529be2568a38946f12b43048a3714d7101c3118a3f8abe28fc55e4a37895a28da52ac4ad162a23fa529c3fd0911293e1fe80eb091128e658a88fa946f2c544734a138c0a20944ef86050c1223bc50484070dd617cc2fb890d0eda18dc4858b4b120118de2038ae70c6e0fec14149df8c0a045c45b89d5962a24024e5c04f00a612924e4c5bd013927062f986aa937f20cc56649b7809e) (q (ReplayFast.packedGroup 6 0x1872566c0b9163a2b345ab8b4d16bf2e844764b57974221aa58ec0b9163a202c41183830c4a207430a861d103e157c5a7c40715dd2c7658e8b4b169b0e0c1b28aa7047a1dec54b850b0c3d2d2e55c88fe9693039c1274b1d957221ba568c6ed14ba1e520aac19f02a9259e31785e312ce1902553c383047a1e1c5234a8982922f4400d4a37854a0aa4507cb5706351ec614583c68ee3037c18546e186ce253454b4645808e01240fe423d86ca08f21cac0e507290c2e081830a8a3302a428c446787060df442f40b98172119c47c87f90ee1119e23380b90d0e224c30f4467817220945c6890681732a9c19b80b90f62119c1178a0f0c8a18741968105116623d42b688f08c8b08bc3d8833700c2019c1968101020a1dac04e86450e31119e05c846711e5150607080e90ed5119e49288f081732a9c19b80b90f4a211c4518541141e226425484670ede276403686e115a21fca2a0caa7113e150444c89d90ac622722a0c109151102e65538337163a2b2450780b9066e039c51b81050fee12a4428806d0af21b543688137013a07fc0d58bc50a82220a58ecb1d0c3e12a4474892511cd28de0738337026228dc44b4b1d954e1fe619b810915a6282c4f7806d133603a41fa46e18f4a0cdc3fc810511661b82544c06d066e27bc099899b142703a43a347f9866e2c744f7813301ca1d1a05ccaab045e0cdc54487f910a206ec30e855f00da1b4413081ff058a1504248888301a201bc05c8136941f08bc19b81091416283c50989ef0c6e0fd2589c57b16252ca65d088e6963b040406f8132902f17f42fc8816816302c403f4059878e1c0c382896d124601641834b1388fa1072553caa715c2187245dc70b0dd222ea553cb1315ca2c4c5538687103d2c4e5898ba10c3a2c562b888e696272a9c34389cf8c3a15c447d4997828a273a45dc3631176080610082fd174d22ee59888bb078e265c1e54af5895220d2572cba110312b4e0848133026202d444b4ad18f4e249a566c819155712a43fb4aa7971a185440e4519815a1462551c3fd0085143e28783c68a8315042324a91841a096416b82e501392a2642883630ff129be115825894d7039453542218cd21b0c1104a6b81be1daa52bc385124128de03381d30259257e0e3895e9447278442a4a0d95a220d24fdc62f16110d663b7877b0dea1c2c1ac49cf838e05e21acc62f05f20d642328b0f166a070c1be80a907891b6e02686da935b00540a48a890139191616086448ee32e84477449783760d9c3b844679132139c117872512da26b42fd8467092d26de0928886935b08bc4e783750651265e1658afc917706b40db8674840308040fd43ed88ba0fb20fdc1fb060d1a8635088268d5f20241b288228d0727ec413467196ca10e442d45f782ee1c5431e454193421a0a0a1c0df01ca1d9a012c23507520cc2005cb291691000e0058607004a23cc50480030fc6050c30586af10e1009600581430c0e182c43880030fc60424504802507460caa012c00b0286181c305887100061f8c012845b866e0424036899b026603a44f78736804b002c303881f11f615c4122889f0c16000c3f18a09028617cc2fb890514d60c1c012892b07ee1dd4190863515221ffa005c60b0016116a185c149019d002e0058bc70615002e185800b00061a1c3e4430b8016283430480030fba206419b822f06160e8c19445018a02194222dca0d151a002c40580030f9e101c036857913b62b8c20e844715ee13fc24f430b8616002c50686091132206422d8375075a220c1ac822f066e01b42bc86d104c207fc1628b010d05116e304800b103208bc19b8a0d14261c6408087390bea017c41a430b8006002c3e48609178e1f72005ca0d0c160c2c22d8a8d10ea002c43789ad14de21ca005c00b141a182c2f9835706be0da442f87f110520e7405e81d502da2d7443987590ae6039403c8183098e2f7c45d886f0b1a150222dc30b001628341d186710c1223b42f9845b0bee002c5068acd1696239a22dc30b0c12002c50683a3066a26dc22d867182120caa22dc8ed08b60da43fc883503aa236a185c00b141a182c30480030fba1f3c3f3830b0fc226b4511430b87460d5c1af83690fa21f1c3e58813017a2a7c5ae8aa70b4a1d9418580a68b4b004c00e89968017283430586090ce2002c2d288990d5e21822d2c00b0ce228343058a57154621d443785a5146e21ca551ca0d0d5e295a535c7f5021229aa52bc60911da0d945558a0c801719c4506860b0c1217cc2fb800b1132218444d889d021215c410388a314ae0c1c012892b07ee1dd431a84c7099e2e143f94a5790c20d5c3d384390fb60eb405e8aa716ba295c3a34a6b86ca29aa005caa30ce2283430585f30bee002c343886f10da21d42b88207060e009449583f70eea0c8431a8a91049d002e1ab836506c61fd43d384390fb61f0407383ad0dc611a40054aa38ce2182447382070ae2182447285f30bee23b41b28307004a24ac1fb8775064218d43fc8a91898e2e12535c4390f4e1f6c3e083ad16be295e053805d81ca01740e9812e8ce3000c30487dd141a19c4511ca6f0fc919c611d85cd0ce12836302860911de000c3f486871419284e19b822f064d270623e8a828a03140404e4713845e1c4c130474b8e9618ca4dac4ff0ca91d860ef81cd013915063b08540933b) (ReplayFast.packedGroup 6 0x128c07787b1127a1fb40d584dd15891b3e27c8b330d9e280a2cac36f0b292ece26c8bb2954701e45514bf986de01e4021803b04de0a52241c4f10a2d07b60f6809305ca120a038c4c700e2059a551c065154526fe2bd847909ba26fa5fbc0d7125d251e1bb8a3b128e2d5a4a9c31312a625425fac4d916352fce27084d91471250e325894297e307c43334121824224ba4dfc023137d24f61e3893d0f292e961048ba497df000c4d945898b120d325f1c181016605f25f0c8e305ce005400680170e011a8e07986a297bf13fc2514a1580062852511c60714451cbe23e872e9393233c4e44ab185ee0be442f441980d61062501c6571561029e44487b9014e20ea4a6c3ad065111de4a6863284f70d3c0a2834d04d202745ed8bb7114e11dc13d8a0297bb22141bb886c97ab2f6c0094bcd91922f32090c0f30241272632b86510c9e13f44e44979898625e24b1c367049d190e4b1864312f12f3645687ab12e911be278842308dd2c2e585862511b92f0e5d8807b150d2ea627285f6974f02f439b430d8c4a1dec3c3842f061a18fa5d1c53d085d2e6642b840710a1206e49786df125624ec4b687071036191430283c5078e06dc0d68a3712412e5e55c8822961b2c2c3498b0d0bed058e09c8162971f20ec05e8a870e6d2dfe31286aa8e8b0344497453f8a7e1d1252bc38714ad2dd62c383528a6f10bc54b8445096614da591cb6b05f2000c3128703160a2c8a5b6c781148d2dae0da80d715fd2c8e17c837d06ca000c31287030e0a1bd44b68923128a0d1c52389510ac20c4c0c684bb01a62c8a5b2c0d711511ec60da80d706c61ec235fc0eb03050bf6101820906ca248c4a283090ac21cf437e82fd0d7d2cde07180eb0ed51b861c186e0954f000c36f892312da2cdc5534a5381d2294a165c2cb1315281e02083f28fdf0cdc0368a0714221fba5a7c0e9003d2d3607180eb0ec916562ca8b3189c213645434b23888a2d1a365c60512490ac617f893b0dea25b42f180a30c7e0ac42c188930b661b2c3ae4b1380da16c2568c22f06612b260a4873691270bfc31788930bc52afe09c8164954f1844568427b886609ea54dc593157d259e308896693b715e44ed4171800605c213dc09104f508f6001823c8e270ccc38948b786de22da4b3c38d12cd26b61b789ac8c6f003431b406f959201ba548c0bd17a91a8e00186a29153000c4544a898006187a402c36f10090fb600b8a908097012c1f64a8786de2a22190c367064129f60ef8b6c8f2b000c3ca49f78006298204ac2b70129267617e8308931706dc1e54671877619c24b2ca61121122de05e88b6922b076c0d4490f8b1a10ba0d8c1b1164522de0be8183029201e400f4893868a21f60fa8222900b05240be84d709be2a223fac57b11c61fcc115825a8fe715ec4718a9b01391fbe20285b08edb019c09b474d8b1a19f22d8c57b132516a6019803f16b116560a488b7019d0c362d3874c84eb27dc31840b98b2a16a202cc05910ba016445280b910ee23e4486876d04ea0c3426788050c3e224c28889010fe60ddc447836f10810c3630f889312022aec2d8882510821fbc1bb888f0c3a18542af89071302276c4f9810307fa1c8a13ac8f912020c3426384cf100a187c07388930a2212241fd83fd0fe60dd41bb888f069e0d343b8814b0e4609d414147f3878e1c0c49d87ee861b240455d88250c3e224c42085b1061a1fbe3ca80ef13e61854483430d80da1f141ba8377111e0d3c1a6895d061a09a453e84a30e46041c074820f07fa027403a80428b631bb4491894515ae18e4287c53d0c39016602c885300b223dc44d80b910da0d9428788f30b621b7c3b78ad713ce158429e88f08b630e0c49d896d0f2a291c07789f311ca123c30f450f93ce119e2b188f086170834114825c80b302e402c88610b62211c4dd8a871146189444c830b071a21e444e882d08ce1fcc3d389270ede25b430e855f0ac621f2233c06d0a1e2daa185c8991146189444e861d0abe158c5a7889e80b302e41858b4d08ce0e0c3f7861f095223b402c88e68fdf0d9430f84a911d9119e48a87f6861702e42d8846710b6210c3128383154e216c1c186e10fde039c5b286a1061602f43fa874088cf02e42d88467121e0e0c30f898b0c4a25924c5c06d0f8223fc55b86151212241420389f3149a2c4c4ce490f86ca1e9c3ed843901ce02f418587670feb0184287c20f00f22a8a233c8750fea187c23387f1099e06ec49386e10ef61de41c383850e161ba439f83cb10de06ec43388630f362b3430a80ad10e2262c28b446781ce21bc4878b8507fa0164233830b0eb202f441440598a1e18742178a970a7a14442858058921f21bc5ef861d0c2a2f844874acd8d1a19d45d481fa954f1fdc4b2c50f0c6a142c2888965148d143e3b7877b12da1c2c2878a4690fb25a444f481b88c2117c09e471585ae2f722d8cacd10a62b3444d881b017221b41c187af1162233447b86250b620d94553823d0ef61e1c2b08a970c7e15fc22284b30e2e134c100892b0e0e21f45988714950f228c0738a87099e1fca543c0d101ce1e9c5434a1381c2284a0b8c93b12da05c43ca4acd959a203c30e857111392dae3b880bd0e8d05561a6815506a52d5e0dd8367078d2d365558850963b139c2548514959b2b3458e46e18376133c3704b1d862a))) (q (q (ReplayFast.packedGroup 6 0x16742cd8aa88ee315c4589881e8ebb18bc4bb473b8c1628d2390c61714611c26315862511120e7448346c387d20f8c1d083c28cf312ac25188e88c3312ac3fb45dd93d6187a022c4ad008a2b145ab453783760d8c1e5446d8ee22e9a155c90512060dd44da85bd0962235445c87b90f6e2f7c084810710e202741c0837f013e0bb43ff84cf03760d9c47d8b5912422e044b842238b36167455484ff136a177432841b78c7618641dd80590a120efc0d681b70356189447986190abe23543dc87b71206088c3b7896d148e18fc27282a90cf21cec3ae85b30afa10ac277848b080a11e4556841509aa205a111c3670c4a22e437e86350c66111411187870dd223ec39e836711aa22e43db842d03f6215a111c625148e14dc31f415d91aa22e43db80af8c560d6c1bb82ff0c16187430f86c50ef618d4319844500021bb449d868f0e060d1c1a283c7096e1604288815b09a50006315835b0c161874362877b0c6618d4222837705fe0c7418d887d0e061c2437a8347068a062406384b7055607d42c08b47125a1a4c4ba894702b6057436187210002088c530824108da02ba43ec37705fe182c18d831d0c560d6c3198463078e0a942ea82410152061c49046c586ee0bfc305870b0de61bec23183c706360d1459a82a501520904362887c92230d1c4fa86328d7f24141ab836906be200c41d87ff1112077426e80bd0bee1cdc07188048bef01e435f45398a12215c47d8905091614e4483819306d2200c3ff81dd09ba2d0c15ac9130569064e31282f70c16235445c8911125e12d42e686df125624ec4b687750e7a10bc37e85970bee2c340c98191063914e6305861d1226195c36744b58c4a0bdc305892f0dbe24ac3ba873d0c662a5c30e85970a7212d42694a5f898e13743ff890501ae18941b48a5e96cb164c0fb4a09895623a24f5ca0911e601644f5491192221ad24d7c003135d273e4e7881e96b323ec2b88b538b46215a102cba504092bbe574884695d713841fd8b8495d3175c44e4a8d82922a324cec0d313390e5621c87db017a0e541b780bd030605f403c81490e8d097e036857904bd12d625a876295a318e4557c0030a1d2456402836f02922452375c003093e1bac27f8058942f130c50b4a1b820612924f6c3e907c2077c42749b193da278c189498b83be0fa22c1cbe506d21e044a28926804b00943f141f3855a00ac05183470c7e160c0f980c515d120ce156802b071a00142f180a30c7e030c0f88aea903714c427284fb0c820f0c50d46298b1e1bf425089750c52262a40bc3fd07f62aba3c5c0f316c91dfe10a89d68e9720e4492883a8bc318742d4c0030c1221422ccc609136515565f7885c83ef07dc40b85ff0e95102e3178598872307fc4d1826284fb0d3c13e8354859f268c139415188fa17ba076c0bd0f9500964d8881b0c0a0eec3ec87d50f121f9c31287cd1736009426384dd0c6a1f1c3bd88bb0f9218741178390804b26c440d878b0d6a157c167822f004a1f1c07684890ab215543bf83fb08161f842b687e50b6a16ec2d2883317d2263c3e584c30bc205f40bd828f04b903b640d86b5059e157c01287c7169a2f042d380d107761f9c5cd87cd0c4a18143c587e10ada1f942dd847910662fa4272863d0f0e1e04374894517460c3a012c9b110361ad4167822f0abe0eec3f38b9b0f9a1e2c3ec87d50f1205643f0856d0b521f945cf85a515a212c43bd87750dd226340fd875103fe1f2c173803704ba01ac3bf80d101da254406487d1004a054404e477f8efe12223a8c30f060e03442ff875083f714f42c8859703f61c5a568c81b0fce1f3435a82cf136208bc2af87e10b520eec2b687e5173e169423c8b9b0c4a18143c587d90faa1e24217858d0a7a1f2c36382e70dbe1ba42f5803712da0c342d3863d06fa13943e884c513021e324d8c7cd0c0a18743e789b10fba0bdc1dd87e7027e2b4454587e095a30e0c302893b12da0c742478a4695171b7c3b78ba3060d26c620387cf07061814252849f01de13945ad8a8b0fcd206e30287cd15a2206c3e783830c3a157c3f3862515dd206e3ef8b530af208bc4d8881a96a718143e48ab90fc11266273849895a31f7c203881b97421f722d4c56d0fca11e41c8855f02b208ec3c583fb09122d6406885a901da01ac0648a4d013a206c3e78ad10332069c295481b86c60e0c40d43918abe135426d85a50fc215b45cf87e4859f1f242b887e0831b0e441a3818d0c81070e16782c903852b2e37e83c5078e06b43144735909e2f62201c36f123209a420146ff866e1f7c19b861517421f8c37f87dc855b0e3c1a282ad0c7d1c7e42385d780062ae22d1c0030c391656219843f0b45146e0718594892f0d54143834e88df000c51a4321844e0fb2022c367095a2b145c482a7099e1fdc0df861f0c462e842f98321092e1dec3bc845f03261a1439f80450a3602b42eb86910d021cd438f846e958b1c144a283210c3d2736302847f0a6614c426389cc93d712b43f149c985e22b2c0f289c8915707843b080588493081c124428b90520a2c3058ac48517182c14588ab146a20da455c65716a620f420389eb10750a2e455882882370a2c08d811d11510a2e49e83c702320a2a455c8ab13fe12b441b4a8d97c606a2455c8ab151a2b16518883491571a844148827158a0dd44554ac589f2) (ReplayFast.packedGroup 6 0x4360f3809d04560ea4134833106aa04344a789790a5506f63f18193014e2b0c474803911e60b4c4818083067a0d043dc86cf120e1fdc08788e308f215ec109853e814f20ec0de888908a2029a0dec2d31206215c0c9889f06ca020c1a0823b007223cc3dc81bd120e195c4df40a7868600e447984dd0106064c19e828f03b6029a169c5cd056b215c00187188327215c0018719007223cc169890705c20ad40ee87ff07a221c448288570fc6035c01c8369151212ac0c988fa87a300e447982e1056a07743ff808307b61ee443283d905a6241c42b89050d7e18941e8892b0eea18cc5a9858d0abe191a1e8c8570fc62894444800710750b86169890701061f8c01c88f310ae297c438833301f50b4e01c88f30cba020c42b87e300061ee4169837507a20f4c1ce88cb07462224558847f10e21b3c47484ab123e1bb44918a250c421ffc2af84dd128617ba169c03911e6197404188570fc6000c3dc82d3056a21941ed85bd0ca613e429088e9171617ba169c03911e61ee426d84d5155216dc1708a6d0b3620ea15ac039168623ca041c0fb10ae13ec47d8903120a215c01c88f30fc6000c04186250a71020e481867911120ad444f890510ae00e447986bf04761f8c00188d511721a742c685970b2220ec17387510ffe06d440d86df125625b43838775078e0f2c31a86fd0c3e0a9c263869309561b6447482d31406020c58689069037035c001850f061d1d4601c88f30f72137422880bd06de0a3c1398a8d0e6d1a7633c8889056a227c4828857007223cc35f87e3000622e43dc87b70c6618743bd87750abe1c2c3748685131a267430f84ab0ea207fc10482030cd220ec34e82e704c60154032881b0ffe114405e89150e6d206e4ce80d7036a24bc1e3811f031e03f23a8c8570fc600e4479830f0ea2035c26e87fe8a7314e4483467990ae000c33c87199226187233cc23b056a227c4828857007223cc35f81bd120e1f8c00185398cae1b3c4bb41bd8c56215c17c87e3000623543db8b2306fa187447d8b1108ca0f140a68a8b037a248437a896d055913ee5f788fa856b0ad401c88f30f7220ec17184fb11120dac1f483e103ca213a27dc8570fc600e447982b510760b8c33c87ff01ae000c5128a890dbe12ac4b688e90c3a13ec29c88708cf307745a844fb8abe1f8c25588e9056a00e447987b9132e222408783c3103621941cf822b15661c645ca8736821f1f8c25588e9007223cc08784fb0cf1206e01c88f310ae000c3dc83e7158e235c483847b0c5e206a4cbc2b5007223cc3dc8397178a244c4328a5a856b00e4479865d0cb60ad24bbca090c3d25d6036810914d2271c3b049398ec2236a01cc03910ad20be24381368073000c01c846d88da240a2eec397069916161078714851f0dbc14742cd859a14da280c06d0672098a271c3e907c60ba4427447381be03945d3446d936623ea228c0eb01c62e9a147c0bd02fa17dc564412385f20d7c1834039807203ee5ac881e80731ee407d889f051e00e41ab82f108a22224155812288a300e442b835f12090aae19c89ec848b232c2804039920a215c4ba8039048a1ffa01cc03910e2215c14782f701f6227c17887b90d6e1f8c19c883b055628ec444836b13d90aae42b80030ef61ba4183861d03fe157c56e428f90ae00e443882f7047623ec07d889f0b9a000c32c8905120e1894147883b08120ac4444845106d60aac3ff4451851e00e4438885701f6227c32c8907120a0bdc2e686b7099e1f8c33d806d0af60ce41c842b1871a0ac2204c00315161872155c89f05e21ee41558299080616742cd814b15510aae05e82ab0e6e05240718349966205f2155c5cd059e17dc2ce859b09b22aa2147c0fb113e241442b85cd0f720d5c1af836911121ffc41d80bd051e1cdc167820f00f216742cd87151552246426c85f6851f215c41d83690ffe0d7c4448357113e1ee40a48b5d08060e641cd80e3135900e607d889f05e21ee414789070cb224e401c89050fc6277c42b428f80722dec3f1421388fa024c2bd85ef0b0a1cba01cc0fb113e0ccc42b80030f7200e41d188d7073e22ac0338a4b064a04d201cc7b901f6227c19982f100da15ec13189bd138a1d841ef803910962eec04e4039851e00e410942999232100c134816b0535091607380fb113e075419c8aa08247048c3f1422385f20d220b1c31f01de266a091c46f10ad03ee07d83bb1006215a07dc0fb10e2215c001861f174212b447487e308b6273a07dc857000622e43db82f702c6048c38187051276248c4978ad70c3e2e844f3802b03fe12b42af87e311f60914101881f10760b9c036825d042a0c6c18f8381018603ea0b1c85707761424001863b0bb9048e483885716d2241423687ff0a6e048c3db88d510ae24140ae87ff03762a2425488e906fe0dd402287e3099e222417b83110b9a20ec11182ab02c60a645ac81ff103e2484183820f041a0284373873704e22afc417416390ae034407480e106121cdc373826d04e2058c1aa4299907624143ff80450fc60b142e6850911aa1edc5ac881f124215ec036809f04ba102414c8451083e122423984e288db215c236897588de1f8a236c15d1112215c001883b12ee25d44e78ba1041e11b4474497790760dbc3dc807900ee01ec5c7866f17b525d61b780e70f722ecc4cb88a7053e)) (q (ReplayFast.packedGroup 6 0x3413d4751801a1fca3a5c00d0fe91cde00687608b7700342dd45ad801a16b21e1c00d07851cb6006897c8d33003434c472b801a256a394c00d12b10fe600683f88aa700342a9471b801a246227dc00d09f51c66006878c8e2700343b443f3801a0fca21dc00d08751c2600689dc887b003421e4431801a10c237bc00d11b51b7600688d68db3003446946d7801a233a337c00d0cdd1b4600688ca8d9f003446346bf801a229a356c00d1101015e00680568b13003435641a9801a06a20b4c00d109d0276006809c8023161c47a839d00222d745ed81451636114c0b4801f056f02f441e4169801a03ac5eb809d04d21682008c587073a05a415b800f00210ade006801f0f1a006c229844f118505a6136883c80232004484801101d205a2008c01112f2161c1ce85890b3e0a0401d8453091105a635f8858800f22841ce8651001a22841ce8007010a2a7426181a11636114c22788c3091225e40b480e707c60adc1f246bf8d6e1f92354c453151e2c6a15bc3c3067d09de45082771115001e450800704ef0dac41e4007921222843eb883d0502001c15b88f504ee216215bc00d10ca2b3a13bc00d114220f44ae800704ee1f945ec86b71002204c5ae89191636007c22985f684ef003419a894d17b21f5c13b82b7127119ae023866a82db21843f8816d10e504463a080030e4e187408885710e35044600181170c3e187445f85630af2044220cc57b08fa106234fc0d70a8f0da4497411187ea0444252425f8b7a0e9432942138a8e084a01cc25f00711a7636e80388d0f151c3a54679977e00e2323cbbd0071172e3f580388b932f0401c45c7942200e2185c30b0071171652180388b83270401c45bf8dae00e22ddc8b3007116e654c80388b6b1d4c01c45b193b600e22d6c7130071160e51f80388af32f1c01c457796ee00e2253c4a7007115d64c080388abb25a401c455b8d0e00e22acc55b007113ae27580388aaf252c01c4553926a00e22a8cae7007114fe5cf80388a731b4401c44fb8efa00e2257cb41007111ce59d803888db2cbc01c445b965a00e2228cae30071101e5268038880b25ec01c43ff950600e21edc9d300710f464f98038846308c401c4235846a00e2116c22d00710d062a88038845308a401c4233846600e219ec40700710bf62dd803885c3171401c42d38b7e00e215ac5b500710a3e2e08038845f08bc01c42398aee00e20fdc579007107ce2ba8038837b151c2e441938a8e08e2086c55d007103ee2ab8038814f156401c40998aa600e204bc5470b8d023e2a38912810716e401c40538a8e1012028c5470b95013e2d68038809b0dd41f0401787ca0f8c171833e801b00344ff8050802b03645b0400d80a6005c006804f002a01343b584a9094a1eb2026c0510c160134041861c809b1e64029804d0f22168c2af8573014d020e029804d0b621ed42b687bc80a31f0404187a50f32272c3ce8051009e025c193837507461f143d6804d009e023c09a8017001a00540f181d50ed6160c395408f8006005c0068015011d025e001879d002e003400a8335011d020e4e587ad002e003400a80830c12023e45f861e810701443ce804f01060eec1a18099012e023c1db8330811f023c3ce879901f617d43c840fb8006014c028861d171a29842af87b90d521ef2041c79d0132025c0478a591396013c028869f0f8a0cc41cb8605065a020c02c83370f221814029804d0c3a2a942af80a793261ef2041c04f00a21a7c3e28017001a005445f87f6807300e4479808301f6227c0f182d3120619744c780fb113e00e447982d31206197442b8905021a020c0f184c709aa064c5ac881f06720bc405383e7026221c41ba870901de18d44f187948327215c00180d1139e00e447984d5098e03ec44f82d31206197442b8905021a020c0f1833905e20f9c38486350ef61ba4053892f10e1029e07d889f007223cc04181e30cba0bc419c83e70f7227241d0845b11ae141c053415d8dea25b4374895103e60c1a086c03911e61afc42b40fb810600e44798905021a222442b800301f601b40ae88710ff210142d88718821b20ec086803911e6020c0eb836f08e602f4402873700f213740c1410d90ae24141dd8803010600e447987b90ffe064c1ba81bd10e20eb41d483ab120e21a404e8625021a273415a41bd8ffe0b4c0de890283271ffc15a819310e206f647d88570776200c0418117007223cc00188b90f6e06f43bd86e9125e2b5c30e861f01b6035410187710cee1014396848b095d06f648288570776200c0418117007223cc00188d511721bf439e861d0c3e1dc4202848b095e1ca437b86930b2e1ea20dbc73d0dfa24bc56b80db01aa2b4410184d11259064e15a8083007223cc5ac87ef103d043e07483fe821b0dd442b803911e6000c086865708d9043648288570776200c00188d511721edc48386610c4a173430e810d0e061c144b68923128a18fc37e8a97085e15fc26881fb0859043642b89050776200c3fb80030c3a020c1e381b70789029e0f08988810724140418193068208ec19e889f10ae1f8c01c88f30006235445c87b90f6e0d941698903014e1ffc06b81b511f62b0c47481bd0cae241c57f87f71112043c41d88e308f215ec086809f051e24ac3748707061a295c1e5428f836a035c1b2899d061e2e9417e8afd143d) (ReplayFast.packedGroup 6 0xa7c14d820d04ca1dac4788345044603042c8818b096e2d120dbc0d111ee000c41b805911360dc40ac82e3119a22c41ef833310da187459b88f117de12d42b188f50d8623e20d4c44505f223dc1af862b02b223344588375068a0d1c2c084b709a5008641b805911360dc40ac82e311ee008421b8a7f10a60dd41a588850c560d7c17c816301a229ac4a8820d0dbe24ac37a8775068a2b042d0416385f223dc1af862b06ea20dc1b888b10f5e058c03b86d10dba23e4436818f098e05f409c819f12220d1c04e858d0df20ae4495829703fe048a0c7c2f906be18ac001831312a619ec3b7893b0dea25b4419416385f20d7c315818302f2131c386414797c606a40be405990a6016447a8bef11e1016642980030776051c3ef805911e2058c19b886d031e092c4f385630d39063e0a387df11e2058c19b886d11ee000c1dd805906ca20dc173851b119a22c43d7818f06ea19bc2d1844b042a0bb44eb87fb0dda248c4a281b6831f051c3ef8003106e0b9c0c784778c3a112e2af806d04b9063e0a387df11e2058c19b886d05ee23dc00183bb00b20d942e6844f0d86020c1168655031e0c2436f893b0a82112a0c7c8f10f5e22c447b85cd028e1f7c0b1833710da113c1168365106e2334068818f0dda248c4a281b70ff61da41768251034a02720c7c0d111ee000c0a387df11e20854227822d05ee0d944eb831f031e0dfc061844b15ae00ac56c809f013a066c56a444b842a275c1bf800305ee0c7c0c788f706ca051c3ef83bb047623343d7892b0e0e2b540d5876903360f2c0f5809f1241058e41b82e70006112c47b80030776051c3ef805906ca146c41b81ff041a083c3b5847710da0bdc56b89e70dbe157c49d806d04c208540b14477820212f20c2c62b12de244423b81850385146e0a387df0dfe23dc28d8885119a22c43d7844b0c3a0cdc4368467015d1bfe00188528897051c3ef883711e2112c355c2e70b0d19c615f81928b0f15ec56e451b91ee221431581470fbe19c41dd8837119a1ebc0ff820d041e1dac42988f10006016409186df125624ec38387750a3618741ed856310da08bc37f89488a3723dc35588f487b721f430e4147877620dc08b83db11e2051c106820f0ed6214c28d80030b0e187c30e88af0ac612ba0a3c3db022e0eec41b872d11ea0b9c3a2836f0a362e740a34745822e214c00188f10b0e187c30e88af0e6b158c2bc451b906e02f428d876a8b0f21b447b836500062f740f6c11b0c3d051e41b807901d609cc14a858717e628e42fb81811766051c0f6472d91e22fbc42943db90a60f6c239c44f11e10f6e3fd885301ae23dc1b38af9022e08ec46688b10f5e0f6c4368a890f6224bc457838106fe24ac383877507a20f2c31480ef1242029451e43db83f60f6c56184728d8708a434e46a983be1db234ac55f0ac615b447a806d0cb20bc413085c1045a1b4434a809c8bbb07ec2ae45c383be13ea2d6c1fb00da16b2260c22f0666292c36e85c6889b1134224841e82df170c2de816f14710e6e19c8a408733020c327434b873a1fec0b481d907360e641b680bd00ee17743548179135a0d2c260876b15b6083c2b2865e8d531fec05e8b368bbb1fec0b48077017a07641b68b37030516861af892887a70f4c0e6c1cd0d59167e19e8a1a89c7020c32640fb847203ea22ac2f906ba0c1a227c5630b45112e4d988f488670ce41ba88a901de0e94368873707ab019c09a43d385de0f841cf873685eb1b741f342ef866a0f8c1f482f50db90ade19c83d5065e0f0a14cc00313210a2604f809c850b0cdc2e34039866e08bc01c4281820a027213bc22d013905561dd883d13460dc439640cb86d2249a039c0bd0532007c07188b68067138c3a981cd0e2500461778a66800f001c450888b002200cc06580730b42167c219801880e700cc039801e821f2a2442c407390b216842cf800308a61154225844f00e60d4c1a7828102d20f4c05f861d00d60c62065c8a1002200cc42c85a10b3e000c2198453089e006400f807306a60d3c14281690c3a157c5e5831880e7032c2444019803209b405e815480bb023c30e4033921601743f28b750e6a161c2ee88730c2210fc01980cb019a29f401d405d92122dd42c385dd10e610fc2c680330292200442c80d706d227a4497403b86321872019c01f056e0552008c8a1002200cc2c685dd10e6242442c803b121618940078073021e131c26e88f50c621dbc49d885917b21cd41ba8b7b0f2a1f94077805c821f2f5c39a4073887e055201dc90b01d620041b489e90e8900ce00888a1069a21640b4839700662004075807317ae2ecc2298b1a806721cc01d890a8023161c45080330022043c2298bf4821f03ac2c38bd702d22f6c58d845503061c6c134883c8067161c08783970d5200ca087c44f0b3d00ce244858700662164001861d0abe107c225859e802320044398011121500ee484858d05ee0da4217877b0dd20c2406b87e50b3e114c0874011921218442c3858d10b2168417b8369050200ec217861d0ef60c6437480650612034414440079142222c1ce8277000e196c4cc8011069d003600686c28f1b00344ba44e3801a138a155c00d0555091600682448533003414c477d801a22aa39ac00d0e69100e00684028ee3003440b4769801a257a3b0c00d140d1d4e00689ec84f7))))) (q (q (q (ReplayFast.packedGroup 6 0x1262078c57b01e1077e19c86a88023077c008440b8c22102a240c6110eb911fe19a878c801b0ccc006447b81261df223cc5090cbd11de284866283d714240f544758a121992239c509090111c62848504804314c401044678a560082230c52f0041112e2968020886f14a401044038a6600820f0c1e1004107960f280208397072c01041cf839e00820e8c1d100410fe62798020871f135c010434b89aa00820f1c1e300410d2629280208573149c01042b188fe008214fc52100410a5e23d8020852711e401042738a3a0082135c5230041099627e802084bf13dc010425789ea0082125c4f90041091628f8020844711d4010422189b6008210ec4df004107a6238802083bb195c01041db89ba00820ebc1d7004106f60ed8020836f197401041a98cb600820cbc1dd0041062e55c88d082eb007400d8013088105be19e80a682bb000c49288d082530b9c41840f185e20e6a069c45d08c2152a02ac6b7124e1fa2010c02115c20152019c36b006502e62c9856f040e07da048c35b08c5021617282d70139016639b822b0252271a010c0210e5a23d202ac6ff0c3900860428059113623c4429800300420ce434a861c804323dc02a8885004207fc41b885302461b9449888f1010a016444d865905c602e4397874d0b810086478808500b2226c32c8055110a00843fd883705c6034c048833910a61f7c0018a250dbe24fc2bd806b08fa17042f7825d0ac614d42d7409181a60244049875081a7021441b88f100b2226c17180b90672161a05cc6590da20e642b186070c4222bc58c8244810b23c442980850b9a23e401087fb11ee0154442823b017221b430882ff06c218ac35a818b081102e604288f900b2226c35a85630981021647c80210ff623dc02a888506c220dc02c889b05c608ec45887af11ea214c00180b90ede1dec042893f0dd20e341c78951024621b406b80db01aa07fc3ef88f104060884306822f08ed02e647b80210ff60154442836116fe23c2042c2f9000618ac3b7815d0ef5015641b805911360dac02a857504da266406988f880ab214c02c889b004202e402a8397066602145bc86cf03d1021602c889b106e0dac19982e3072e0f842e386e30042024c06988f90cb2261404281bd019a190a069c6cb11e1015605c8059113620dc1b582e300aa0aac39b83d704d211cc20282e105fa197a02ac0b910da23dc01087fb06d21f7c06b82f703562a242d188af0abe119c1e8833d01de065c51781e900aa2f3a05cc059113620dc1b580210ff60b8c47b88b10f5e034c1558a8507ca1f7c47c8375072e05a406b886d013e03c405c88f481a7016444d883706d60b8c0698a6307be0ccc54488af0b46119c0b1c3d112d60d3a079c33d16e1034e01087fb106e016444d82e306ea0e741cb816911f2197c43680f10a82034a078c86d11ee0da400187df01ae24bc2d186e90abe11f418640d385ee23dc01087fb06d2000c02c889b14fa03bc478831d1276102205cc62506d2000c49788a90dbe24ac4b687750c8218fc37e8633032202e2010c0591136008444280d3106e02f41b8871b080605240b585850ed5034e41b80bd11360dc41718b3701a61dac10780790bee0a541378bf281a705241a44021906e016444d837105c605d40b183e50e36214c0d488f901a623d40108299045a0b842ac402180b2226c0ba883706e20fe443680210fbe1c8447240d3835223e402c889b106e0dc40ba816310a623dc17183e50e3616f4069876f0af617a42c685a081a705d40d488f900b2226c41b837105c6058c1f2871b04be23dc395885306be0fe4436860b039206ac17f862b00421f7c0ac88b10f5e24ec37a80f1036e0994135822302de2394457850301e60484258831f01b2034c275821d0cd905be41b84ff147205bc12b8b9c836f24fc49d883700b2226c171837102ea058c1f2871b11e206a447c85bd04be0fe4436872b0c1623dc17f862b080a0b0c2b18535042a092c3b1854f063e2e7414b84930b36239427f8a38835323dc02c889b02ea20dc1b8885307f221b411d81a911e1058e41b81b700421f7c02c889b06e205d41fc886d05fe0dd447b816310a607fc09186df1276247c4728003063a03bc372893112da23c4171823b17de23d42bd8273053616342ce859b0cfa06a451c84a709fe23e2139c83700ee0a4c36885e911f2169c20541b791ee058c429800306ea016444d883706e205d41fc886d05fe00843ef82e3052e16342d0876f0ef624ec374861f063a04644a841a986be000c17f862b0c3a10242b6818b8ac60ac20b1c37500b2226c41b837102ea0fe443682ff11ee18ac171826505721c6c429835f068a1be4495895101a2058a0bac853106e016444d82e311ee05d437c86f512561dbc4a885a101a206dc0c54175906e016444d82e302ea06a40dbc3d702c506a617c88f706be000c31580210fbe20dc02c889b06e222c43d7818b0b421dbc3bd86e9133a254409180d903fe23c410186770c3a187c5f785630a7622bc25588f50aa21d8c5ce8a39096212120c5c8f105f223dc1af800302b2016444d88cd11621ebc2c985970b2223d432c88f9081225b40c5886d066624942e3418b8006063c4aa875c82eb0be447b835f0c5620dc02c889b06e2056417188cd116203444a8895312561dd42d0858d088a09cc0d481b702ea) (q (ReplayFast.packedGroup 6 0x168c2af856d0ac614043f486b707ee2a2202ac0030a1e164c485884100060152032c003121a2104141859312162abc02ac51d0c3a187c412855f0ac6015403281f70e450a0e486800301ca26cc4858207104a07fc1dd890d000623143e185a30af60abc2b187e900da14e443b8087111e01b429c82e70aee15d42c3825d045a0d042ce828307720ff431885b1137623ba1dcc7230e32038407f80cf013a0ee4095849710950d06036851b08ee0a4c20e83410bd5146e116806d0bd21cbc1a0809d0836018c07f83f2855f24042b1890d0006011413a8a3283ef0b9c0fb4065800601941fe8631083626ec19e88ee83ef08a4185806d02de1fa425588ee80ab039442085970b2216341b486571216000c0fb86df125624ec38387750c3a187c2b182af0fd201541fbc4ab0a350abe1b486fd05ce23143e1806d0c8e21dc157888f1476021c26f81b711490abe173864710ee0bdc07080030c3a157c07f83f7067222942fc812f01de0c7c3ca82af07022cac04f8407013917e617381ab08f60f1c04e837504d20bf420243f78c1a18420fbc3690cae242c0018123060e0c3c44782f701ae21dc3f4861d066e03fc2b1806d0b7503961b48657121607dc30a8571104a0394183830f05ee034406b88770fd201b42a940e586d207dc2b888250abe185432b890b00061b9449589310eea18cc31c861f0bf2133c13a8545052623bc1fb80e5083d195e2b68b648c871b7453c87288ba311ac2e88b728c6315ec149841e8c5329a4084847b112d184609b860f88f60272306c22d0e9100be11c822f0a7d00b6017802d061d039603684ab0fd1037e07280df0e45119620e8447083507b600181ec81471c2c37d83c508ca028c59a80a90c030a8c26e45f3837a02722e0c25709c5084e17982128b0315ec1788a6489771b740f2800c89330bfc3178499068e1b2425d871109dd0dee1bd8b66884f0ddc30582ff0c561c0c38286f5128a0d1421386351322279c2c084450ac610a2213c3610df9056e30582ff0c560d6c1bb861d0002187c28186ed12761dec34787030c6a0d141a383c7088a12dc2c0851102b6109a2dcc24b093d16be3af822e8b0b250411c457f867a29d22b7c605148d156635f85ec83a307440f2809c8a97164c54d87750c6217cc4d945418706046a299c293083914c615880208a5f0db40cb83e489bf15ec26f452d84961942295cbe10bdd14a61b484cf0cf502d605a809c8a4f1b645e986988a47111429145258296051a291c57f0851148631d85088a3f0bf42f5451d8a3a18742b889008a3b000c42e45098a121fdc4ea44d5836e07940e884d48a132e342848a61095612b428d86b50ae22af413a88e68a3723bc4858275867a09d424f45098006181442e427583e609d2282c22106962bda057c9370315021e04380ae830b021c0c243db810e0f6a25ac0870969140e04386c48003021c00044fd810e21f20e1c087038513e60438628897b021c25e41b1810e06c227ac08715991376043892089a7021c45d4359810e0d62168c08705a10de6043837888bf021c3634219810e086222ec08716f90ef604383bc8017021c0054441810e2d1a216c08715f910a6043842c884f021c2694421810e1a4a20ac0870e390f4e043869085df021c346408d810e0232160c0870d010aae04387168317021c33a4175810e2e1a0aec0870f51054e1e982ee8253097c23340d387c60fa41d0871281170a5c0f2802081130a4c20a4087810e000c426408791a2021c0ba88d8810f04a40698429084e10840458089010e054c25484ad179a1f641fe818b102a15ec426815d02de167c114844082a72a24426412982a604a446c41758ada168c426412982ea1f640698429084e10840458089010e187c2548bcd025205744264175946a034a094c1f302de155c19e83d1057e106c08386da81a7034c09481a9036e238446c84f90d6904a6069812911c2077446c815389ea2132094c89501a618ec33086b50abe181458587850d161e044a287870dd225b446e845f08ba21340ae83650ac22a5c26388d10ae22a2c29e8831102a180417b82f9061e0b9c433887f01a208bc2ba8577091200dc220877102de054c46480cf01de126a069c8dd11a2034c0ba884d02ba13d446c829303e609d446482c1102a04a41ff85f111c216343128b0b0f0225142d086330ac2187c43f8357112a12ac15587d885830a4c0ae88dd0ae2081c35a88e104ca0ffc2dc86ad0d7e16343ed81f684eb0a4c1fc833d0aa21dc420a41758852109c210808b0112021c302860909ba2382069c2750c0e23442b1853501a61d3c3c18b0b11c20b041118293086e00841a581750b6e194c36c8a81106109d646e82c1044607cc14984370042131c1a5817514ca154415a86d91192179c32986090b1a238431282751615088e1118221086d0b0646c84f9058226e446444f98ada234227ac429084e10840458089010e168c2b68b268583236416088e10d6a13d424f44f7867a127a27ac56706790b0625186510c9a068c160809d017608841a581750ebe0b4a05dc44b017610da279c24b1665137e14985f089bb092c5e644db883a106c223801289af10dc201819b03ca135604e86ad05fa17ba260c1e3080512f61b38aca89330e3444942ad8c5e0ab20c6c62f0319016619c805887a70cd41e944938c1e) (ReplayFast.packedGroup 6 0x53441e427d889e209a129c80704a61f2c41f8839105618ac416805909160cdc41382f90d06000c036827d0e1e21041be8409029a25b441e8be50c7e025c31885a700a60ff4236870084fb209c001806d0c3a15b42b1883d0bea0bcc3234253900e20e441380030c3a187c2b184ab0af220d2126c23303e605ba109c1fb07ed07e60ee839883bf0cf41e8849f034a11c20cec1a90339067e0db819d83a20f9a0ccc6dd079e084a099c19d098904b619983a10dba0f0c52440cf85ce06dc15782910be1025e2bd819880bf157c2b586791579004619b801101d203843a0806d00be041404b401180da0cdc0998bb9020204b40088337019e2ee409b81e1013a0104413419980da14ca067c0590952017c082833710aa067c04e8067033216ec067419f80b212a4304805f020a2474036822b066e098404288268333215402c84a90c122782096c741012f0c84413406b924a215202fca05066e017c11380970dae019c035874101d204ca035c337012e01ac36b409780b2017c11786130456003404b805900be08bc309822704560cdc3a0819900c203a41d5860f0259033e4f8885880bf017c19b81df12921d0204bc0e1019e067c04e8097076d077e19b89ee8333003419b83b703320bd204bc47b0609017e19b863680b31fe402c822703be20d202cc059066e017c2fa806b80ce1c3a02fc835012e016419b806b0ec20fcc0fc825900be021436b832e83f320d40fc85af11d507e619b86aa812f025c2af81f90b0a23aa0fcc8350ebe08bc0efc059066e252403585f51756017c1908738812f01642fa806d066e077c117809704c1077e03680530835025e172883480b32144473800d11320164040cbef001d0166006889911de0cdc040806d01a201644418aff0b4606ac2b18bbb0b750206036844f0aa50166506805880d7019c2fa404185ae29ba01ec06117250036036800c8023083c413400d801a16b43fc805300d6271439b833700c62eec38483c3137900362d68607001a0cdc2af824d08fe15ec01e870f0022020402082370e71010600685ad041a0102040c5ad08fe014c20b8337052e1b741944011866e1c3c2bd847f001a0934129855f0ec2103c1fd81f9041a004423f85ad0083181c57a861a802316b419b81e304c62eec41780e70806119c04081a90a0e004421f86dd013a025c161403d80a6010401e8a5304c6077c20b844908e5098e0f1813680d70404070806a8347039c550406b866e271c39b812c80b3038415b400d801a01641aa400d801a08ac0d18262801b068c02c800d066e01ac1e183cd065d098e08283250ffa027202cc2d500b1068e2d681a304561cdc1ea805304fa089c15c8263083223ba1eac33702120f543214419866e26145058101056d098e0d1822b04fa1cdc15c8355024e0cdc08283c304c6157c08085ad0c0e089c20c82370351106607487228573068c115844d020a027413e8127020203bc15c8227042a16b4074848b00a60fcc21e843b0862106420b8b1b052e1c9c25485aa889b068c115873706ab0cdc17ac06d02690ae60d1822b04fa1cdc1138337057204d450e80670c86038439c42b9834608ac13e82270202042415bc0e90e7109f639b833703be0a0409841a3866e0adc0aec06d04b101ae19b825900b2019c17a400f8006187400787e50006187c255806a822b000c30e861f174201ae03588ea80eb11bc3f2403b83c2073c04e400f801e21cc41e803b00ea168a01dc003007501d62af808f00da0cdc29c870f041e083400f4043852e0272007c60b0c3a023c007888b117a1eec0438908801f129c4758319011e157c47e827d107a0bdc1dd88bd0f760c442ba87210fca01b42fc880106c624bc18380d101aa07fc29e8ba5001e007c07f808504ba0854116809d013e010c07289d701ee0dfc0c54043917a1bb44a2815d1211003e2af800f14a60ff42268043083e01d4239834b05722c6c28a826f15be04540d183548bf317e41b289088bf30dbc17b892f060e03440ff8aa3003e2cc42928bc28a370d8c5fb44fd854a1372253c9ff00d7157c047831907ee0cf41e8849f034a05bc2ab82bf013a01ac20d841d07fa0a5c00f84ad02061f921fbc22902dd09f641e860b04fa23ac30f861d0abe0fdc25687e5011e0c6419e83d10b3e01b40318107003e021418543f78c16187413e88eb0dbe24ec2538b5b01de0fda253c60b0c3a09f447586df1276242c125855f011e05bc2538405842a03bc07243f7811e0f4213ec60b0c3a0c644848311077620f42458ba10c16187430f84ab0fca0fdc48587bb12561dd438386df127613f444585f906ca09f428d855f05ee08ec047850f0aea0dd428989f9080a2b5412e45f98a362b7c28a81e10cde0c64047840484fb0eec16283c507960dd40d5827d15be145428dc06d0631145609a812f0676144c0478574880b07840e7809d010a0b8413484048a2703845a7450f92561c1c36f893b0f2a275c07b83c5078e0a9405484dc87ef1b7c4b6893b0c160e0c5ad87f7091e291c48443b98526100a076c7d10f8e03b45a642d585ba1cda055c0ab0a290b0616082d4868326f433840ab8156144a157c33305e20abc0db83e0855f06dc25d4283866608bc5e441f78a3a2092072c003144d019614981d70805015602a806511490156420805501ca07fc103882505c6))) (q (q (ReplayFast.packedGroup 6 0xf6c1a28b350c010f6e30586f90dea1bbc3b783da88331674011441780061f32207ca77004510160ee824b09c50ffe0f98556804b00943fb42f385e60ac42f540258fc21b2c01243f78eea13e2176c2ed00450cae149832a87a7188c2af87f710ba187c30386090c1616a442184f7173213fc22885b5095e2bcc3b8874114e61b3423243cf8ab2008a120c011108507161e986bd038908fe07580e30e4d086e10d855f0ae20f3c55e89c3052608fc44e81b709aa09041eac34b05d62992120c9c3036e0ee211fc57107aa2404120823f10aa23fc17b8365060e26844fe43d5957a085410d855f0cf10f3e10d8215079b15c42af816f11cd0e562b8833d11cd0e3e0eb8439072a02f41c7821d150e1d1a005c4c900150e6614984c086270bdc294400b92561dd436f86f512760bdc312838d06be0c4c2d08005099a002a18bc01d0026006c1fa4123862e048a1b5c405014d0d564de819285af0ce41aa419d8352067416b865086ab078c0d483e6865f0a4c0ee8436865700ec010406982120cd419589850c5201a436e4329953e008a035c06b06522172035c4ab10a212b4125849f1732181c03541bd837a0a5c233432990aa18142558851095a26cc42c83058c2a09d2180c6e300450bae175802285bf0dac01142d784ca0f0a16ac4cf16dd0b4635f85648597133c0dd8970839712a4544415f8672057c39b83a505ba0f820afc3e307d20e9c1e140b185c6008a03fca25136d01be02c8a0b103101960d981c105dd010e0e585f2804702c401180651071008e1658305107e0b44415815f06ae008c416806f03520e74021809b104e0da43f6807f032e14bc1f183c3067d0b2e41f815f03b60b2a168cb9102bd0b2e16587ec8163008c416883f05a21fb403f80b085a3057c165c369104d025604a834c858f08b41cd42b3849614b404586d0851f0bfc1c6862f068e2c0c240415f82be209a145c57f03bd010e0e8844b0806099402141b98b9a268c3cf415f82be210403788290c160acc41c861d0ada019441e84a9095a20d414787ca82bf057c41f41af837206bc168415f90721894037882905ee182c204896d02be20d435a85630ae21774403415f80de20a44e186b500cb008c416855f0ada158c2b8883d100e06dc178829309be13542ca85810771008e03788290c1620fc41c82b30d42008c42083830c4a209c17b8409127625b40b88795148e123c41a402385160acc011883900de20a430581db02be20d425587cb136620f40ee806482bf20e403788290c16057c4d9883c85170acc41c806f1052182c51a84a90f9620d441385a30ada0a3c41e415f8526057a011c02300de20a441c883f0fda2adc41e860b051601143e586e110821874147c55f0ac615c419e859f0106201c03185c90e010a2e011806f105220e455b883d0c1606b6492827482bf0774125822b04460b2c21b4023906a01bc4148839107e1fb455b883d06ce182c0af87030e0a1c2c4b689450c3e18744dd84ab0abe158c2b882930f96201c0368631035a008c263834b152e18e43b888410b1a16dc0ee85e6804701bc4148839107e2adc41e829306ce182c0118841148e0c3427282df0076119a011c29303ba008c01d83b8835b01bc4148375070607e4420415f8fda01bc4148839107e2adc41e860b035a133c0af8375070621040ee89250731057e0378829107220fc55b883d099e0a4c26383670c160f1c0d5815f0772119c0ee84e51082291c3c386e9125e209a0d6c835107e0d9c3c9806f105220e455b860b13860a2c1e283c7015206b414782a5058e209c28789d715ae1bb45578bb4851f2ae426e428b80de20a441c8ab7107a182c1ba838310822ae40ee880707320a2c02980970f9508ae0ee84f2818f0e0418e40b180de02c441440018c160ddc17f870312760c7438289450dea18ac1ad8001068e18cc31a8189018e109c25b8445088102c639d87ca80ff01fc19c880700de20a4305822a80ff0a3c16b81d501ce04c40818137091202c41fe83fb081a1b5424f807f05aa285a147c2d703aa039c0988107026e1364270877300de20a4305861d0abe01b436d8807171a0a3c2ab42d783aa039c098813700de20d456f80b105ae076a058c0e7091205ec1fe83fb01610b5e03789c310510b561b6818285970d2c3b942af85fa0b0a0cfc3010f410666272846680df209c165819f05aa21040378003025a264441e8199055d04b611781fb0259067e41f82d7059621040cf82d500de0eec4d1883d001a1f2c2c68b7b064b06dc26f42d58006201c115cb390c39067e165884105ae0c942af82d5105616843bd86e9024607fc4d3883d00de0eec00689a306661f2c12d8b7b0456067a16ac2d510710abe037800d055e2dec3e542d580de15c42b182d4864b0b2c182c6b510810b5e001861d0ada20e2165c2cb00de00343e583a3151212ac2568835035214b2165c2cb05ad0806250820085af201c4fb883c84030da437e82010b1e0aaa16ac283100d0b2e03786590746000c3438398857308841dc406f80de20e215bc2f90ede1dec37a870b0dd22cd458782cb0402062a037c06f0bae209a037c06f05672a2441342a983ba0ffa13ec2b305520f12037c06f0f9620e4413827d17de20f213ec4ab106a12b4129c44f04e901be41c8807066e094c13e822f03f601bc4a689571082) (ReplayFast.packedGroup 6 0x12ac2b688e68943158c2b5881c892f0074009801b06de2c1c1fa8096890f2e344114085810a083c14a447f80ba0434168447d80062c5a23dcaef101d11ce44e836511fd0b8e10782e286871fdc02a42db85b60d0a236c16906a1104e304805510321acc2dc43f786962c1a154c29305510dfe2e0805485df01b42bd8551067a116437584da85d3075c12742e595be0d4a030c06107e90ace26384cf169212220fbc7070eea260c25084f9070212f2089c51b0f6224ac1c0837f0e0e0fda06fc0eb05c9021e177824e80ab01543f4841305d2242a02ac1f71202044c06f885d121a11b402a824f03ae08ec00188c50f8615541b881b7114a18742b18087111e039c0ed82b288db217411d800308da0dc44d9890088db2174486811308da075c1278055120111b6089806d0af60a4c3188021080612fc5328be1034a121c09741139202037c42e83110006044c4dd856308a223ba06fc46d0fd2037c237885c88db1474412887700b22e8406fc51d01be1fa4209837105d3155448040df90ba243428e882510ee0cdc036890100aa093c0eb8aa117760ba406f428183b6093a098c03b026e04c4033828080b719a402d420186d2248c100446588360ee20cbc197049d118e092820708a9082e19c880881bb10bc312863f0ade12cc29140098416002406e445983f601b4109859f0e1110ce03a84de83d307a42014399836e0e62141c5c30505104e209885c832306442784413951212b425588ef04ea113c480439187020dfc26e40c781ee031a1c7c419160d0d5602c886a84c30d5413043738f121e6c3d1800d0f1d0dc6003882086df007400d801302221d921a1c5250685008e1c7802285a30b44011403d807a008a067c0cf00450106020802286db1aac011436b8a4e008a1a1cbc3004500ce0198022803300640114085810a008a069c0d300450c2e1858022864315dc01142ff8b7e008a00bc01700450bd62fb802285d30c8401142e7892e008a13dc27b00450b965fc802285c71c5401142db9662008a16ccbd100450b5e5438022817b02f40114037806e008a167cbb700450b0e2b2802285672a44011429b92ba008a148cbb1004509e613c8022851b237c011428b94c6008a143c71300450a0e37b802284ff2944011426d948a008a02bc057004509a6143802284c70a34011420d84fe008a0e5c2db004506f616c802280f301e4011419d84da008a0aac29b004501ee03d8022825b246c01141198b36008a08ac2910045043e106802280ef0b94011407585ce008a039c2e9004501761b78022800f01cc3f2807500ba09a4450828310e62424003880110b2035c1b48a8913ce24bc255855f0dbe23ac49d833d06d60f42039c85900ba01d400788a10672242403b839d022a043c02e84a900e504560d484eb0339043e00788a1001a2cfa03bc90b001e2284006887305ee168c003880106d201dc217877b0dd20c1c2af800f11420ce4036839080ef168c00788a1001a21cc17b833900ba01d4003880111fa14f4011806d0a5215d4289826280eb01d404785a310b101d642c807700ea216403b8451039623aa03bc231021e21cc42c80770b45043e42c8231000e200408780d101ae1f9419c81e31541043e445800710020d7417f823106121b7c49d810f0fca0ce40f181151216001407782f4822b045421982d6822b06a40af82e306e5043e087890b151208c40d484ab056623aa087c88b05fe001c400835d06121b7c4b6893b071a178c002878b01de23ac1e885a30a92102a03bc333011e04b42e3407388a223aa02ec60700b9001e1188859121204543f2846f0516001c1dd81970046268c5a8400780e611e40ed8197000e034403b888b116e008a03bc00701a201cc23c819703b6242c31281150fca0eec14582f906be008c4d1807706e20f7c439817d06ea04e43fb834702321be4377800480ef0eec01189a306e20f7c0c180770db9001e0398479032e076c485862507761814145802313460dc41ef85f706ea001c445835f12a2043c36f86dd12da2c7c0de410f80e6242c0ac88bd10e612d447e407384620a2c08a87e502aa06a4256810e803f01dc011400787760db41a18007003e2cc4039401f817a0b3c00f428b8516038c075801f10b204543f28a890b4612ac475808f04250a2e011823110b2000c1998873022a1f941b8828b03b6065c0be896b0e4223ac47e892507a10a2e42c8003022a28d43f24269801e216208ac115067208c642c800f11410456073811503ae2a8208ac11510b1049e161810d84d2008a053c0a70006249443740a7895221ac25687cf067a0f442cf810708a2202c22c8759014e049c36d823102de043420982e10516122222cca5300c6131c43781f310ea081c2a58872814f000c05381f310e626cc43740a7895a1f3c254886b07a2041c19e8003083a026405382bf10de027423e89b310e50a5614a802288a3167c19e806d03f6084c031870887db0fb4011444d80b201a440c420f841e008a220c86100b2203a09ac06b0f99032609a80c9026d10ee35f802286f708845904201928a0802177c371004509be1378022848f0cf40538557042a169c507405b8d12016c177824714550de620b861c859311641bd83790592062a218c6dd07c1109e01287d288370a4c0f984d486b70bfc1bb835b0c5600041e384630152)) (q (ReplayFast.packedGroup 6 0x124001829304ea037c02a86250fee148426a881d00ea15ec052849107961c0c382870712da248c4a28aed0d4e2674184842f0dfa0bec29186670c7a009c2728a5d023d029602a81b502260e1c024852116d618940ac811700060eec15384dd013e028405280fd0ef61e1c21786fd152e07f42c684450a4610a42f5863d0afa0144272809b03ce119a07ec0d70dd21a1435c899d023e059c0b080fd099626a2089c04900060f1c385830c81cb23fc35b88b50f660124089886f1512045c262807b0af20154290881c80f712ac03d88e7048e037c3af800e81bf092c11581dd065e088c05ac34b06dd01ee00a88ed0c2a091a03bc4ad068501261b1824f06ca0d5c1dd8439017a01240a180b500f601dc06f8469028d037e05e8149028a1d9c04e8079021a021203bc0bd0286007c033826d03a601dc0bc80bf02961124590407b8d5e0d9403d89f7121101ee05a8049077610e41b1824f06ca0d5c23480bd0286149413681471642051403d847f013902d61dd843906c6093c1b280bd06ae000c21a843f04de0b6416b81450ece01e404286af05a22592024c363049e0eec21c8365027e02f4072835705b61d9c03c818105ea2ecc1b580b5059e04b402440b5817a03941ab82db0ece01e40c082f5032a06c414a80df021a02d20d8c761091104fe1ab8363049e0eec21c8365017a039416d876700f22ecc09f81db08d209bc16c8145095a02141688a930d5d039607580e30ecd012613d832917a9011e023804901ca1e6a0d6c60513f501964e8831b054a01920c3c05d049d037616682010e09030e3128605070602bc3bd878701ba18d2057c3830e161ba437989fd078e24bc56b879513ae02a4061802b030e0a940f880ae82370e0c312860513fa15a42e78702804b2dec01240e783ba0152016c0030c560be45824015800628d400a8a89095606b200ac36500060eec2378a89095600542c685970b26164411882930c3a157c2b88563005a1dec3c38081055e01d402a8625061a2a5c018838709662c32040c275103100c614982a90bd62cf402a402d800618742b1855f08de2a2425583bb002a164c118802d155e0a4c2c885970b1a0d9408b870b0dd22674102830f10360aac08e824f09620f2c16285eb056a039c1b7402d924a06c200ac46f010218541b28a8909560054312862b00aa10140fc888306ea0eb408d886a802b185454484ab036217341b280030c6618743bd85710e161ba4134899d040a00b4157875700aa00c413e85b308560052018c3650c661dec374802d133a08143ba898d0d0a1c2c3b7896d0ef21854001863f0c7a0e1400a84b900620a42157c075055106c613a87aa805b000c2ff8bac802b0d9438581b1078e0dd4374899d0c2a000c1dd802d060e00541018677090a0a4402a8bef0c3e08c425681f88523000c3128763081100b61b2870b03620f2c16283c70dd2267434287570e66185400183bb0bfa26cc31982310ede1dd43bc896d131a187c25682a900aa0e1c21684ef014a028431e85b3084a00b2018c757133a000c211842b052218fc1c28387085a06c41e580a5014200b6157820901b200b401842af85ee0bec1f5866b0a8a0c0c08f429184fa16ca134ca890956094c40c41ad800622b44d981ad117907b61258054822307b41b2811083db000c1be80550c3e0a6425384ad048d04461dd811103da21ba088c0030b9a264430e8a35094e12d40ed84af149e0442123c24b09ed07b60f6889c845b18ac381876f078e0f1431a85a1038613240ba41a391fe057e0d1824f02be084e036800d10de215419c83bb048e084c4c3873706260b744b0421380da0ce455080c901d21c9c05889bc83470ce40ea81a282bf01540af81a9001a21bc42a865911fa09a411680e901c2279c5448727011e12a410988e6845b0ce455083dd0e6e0e6c14c822c84d326bc42a4247801a0f24437423d87a2239a0c1c183049d075e3ba890e831b06dc23240e787f6102a02bc5730ae215ac02b855f113a039c47e8293083606dc1ea83b8812b091c0b783750129039e11d831500aa15c430280e71376239a073c0550ae223fc31286050ad6157c245833d0a121f841e680e70ab60854252878710de03bc3798a2681cf157402a40578abe15ac2b88573031a08f447f80551556215424580e7110e23f4149805506ca189445a87b30c0a015c12784d30ef61e1c28481fd0c662a5c37e802501ba148c1ba863d09ca119c01d823503960434157405783b602f45278057047e0a4439340e791fa0a4c02a88b50f661424012821b049e0d640ed82ed03ae039c5758a2108ce163413481290876147c04e426992660ad428381a10b1605f4134817a84370df41b286250c0a134c15b821a8817138403d8b62849b01ec127423d80aa15cc2b8823b10de1aec18a88ff116a18141dd8473047a1dec10dc78701ba2a5a0fec4c703b6258c54b418d80aa15c42b5818d17ce086c1c18b1507a213dc07784e503fa1bbc3c1856f11fd06362b8818d11cd077e26c824e831b15ac2b9857111fa23fc2ad824d04ea1f8425781df008a1c9c2bf8a4f049d00161c680050bc60634156840b0902123c2a4849889ab0d942a044cd8c4a181458482f912da1022262c117053204d225ec135143112de09a83d2896b0eec11885730ada159c42a881d0426000c253c61f0c3a) (ReplayFast.packedGroup 6 0xace073823b0abe128410dc293010617ba0dfc1f90359031e10080c68367298440e41758c1605d4288861e82eb0f045c181b3058a22d43d986350c7218ac3138175110e23f42c681bb116a061c0df84290536110c1a781c1830e052c0a489330e4e09bc03c8154837f06ec0df87e1035607040fc8201013a007c42541c1952e14443fb41ad830e05141a74195815a0704272851905aa145c2548187098e0acc473829b07f601b4529857b032a0a343844199803e0272085c10b113a000c15a861d0abe15c44078551005e226443089c30359042e0018089001e1874213810b1572086c0078427056a15443d58819033209d408c82fe8437000c0858ab9011218742af82b5174206b43c781998abe0ad42e68293033206b4408880b06b60c8440641ad8526046403a85ea8333157c001802f0a7e08d4190803b06022ebc3bd8787035a07f40cc410b8006022430e855f00920ad42e687b3116a030c437802f08b6172c29f881d046a02e42a88ba100760a4c085821b0642221a085c43f05022d2415b8a5308ce103421e8257021604ba180c0490b9a028c43d880d015e00bc42f42fb847e08ac3568015052617b408c841915e50bce0a38246827b0b3409e42c786960dea142c00f00d60f4a09ec083023a091a088c14703520f9a063c10d069902f616387368113181447f861d10b6003c3f380490f7e0eec2b885630ada208c118806d05de23b405e80890f0e1c2c37983c7078a0b14054864710ea0bdc06384fd13ad02f61ba8383050a21d2044c85b0ae2208c2b183bb0ada08c400787e705de23b4036855f05f6223402487bf0c0a187c5d08293012e100417983c7078a06ac16280a90c8e21d4044863f0c82169c05e85ea81130bdc1dd8231009218142fd862d02221bb437889230d1624bc0688089025e119c07784e50935044630280c7063a0444247808d0eb604f2179c00f0fce012438187051276248c17985fd060e01d40ff864704ba1dfc43a42f3801e1f9c302863f0c82169c24780bd0bd62d6c1798be110ea0eac36742fb90b6003c3f380490f7e18141dd837d0c5e0be43fb861d1572157c2b1856d104608c403682ef11da12a414980a30f0e06b431f848d017a169c30185eb0a760b14580830681470be4317837d0092028a05ec013001e1f9c272848f086e119c2f281ab0c8e02f443a42f58c2a2ae45d0855b10310bb65d0805885c3210c16ec0a70fed0226110834b16420b7441186b50abe158c15a807501110b763028b4a85b7004c05242d9802600842f684bf04ae04b2044c0130bd20d242f5401380260d2c22986b505b615c416c401b8036022416dc119092d02262b887b3116a134a00ec78f102213d440e401b95d2203a009c34b0026177c2ed829301ce2992009c0e705ae0d2c229801302322952009c11908a6004c2af89b88027007400d801307e60c5c04442d9823224ca16bc1ed04a50b4e0f6849e85a32e3404142cd83ba076c04e42cb8af60a4c0db897e84e708e4129824704e6069c295425b847208bc12d424b828e092a0d2c29303e6107a099c1a50265053e00d814f0ea909961e8826509ed096619c81d507d105460f98150844f0ccc2e34105844e01b41f68259020a2eec36c832681f7020c07d42c983da128a0bfc01f02fd047e08f8300856f2d241408488833b061c0ce801902960d4a132c1a504c90abe0a5817c848b043c107874681e70cf4079849f048a09ac0be42ab84e60aa608c83ce854b04fc123424f827e02720f5c293077215ec21b819b002a2f84516877082b305640f541e782b2079a03ec15900f905e60bc824e82ff05fc127417b82f6093a0bec17d049d087610e824e838f071c12741c98392093a00fc01f049d01e603c824e81d703ac12741d983b2093a0e9c1d3049d07560ea824e81c7038c127427d89c2093a0a5c14b049d05ce0b9824e828b0514127416b82d6093a0a4c149049d09ee31d847884eb18ec23b426d8c760eda134c63b0cc1099631d847080a318ec02842578c76141a02ac65500a9094e32680548497194402a42478c9e015211fc65300a908ae1328054835306a402a420585a60152100c3af00a907e61d8805483bb0e9c02a41db874a01520dac3b300a906c61da8054832b13fc02a418185c201520b0c39d00a9051e1d180548287192402a413f8b7a0152098c5b700a9020e0418054825b192c02a411f875a015208ec65900a900c60f980308227174c2e8402380461e9a088c393146d03f61b382ca818f185c06340e5866e04c206fc6250c7d015e2c18056817b012449e40b98ad60e52052c2f10649017e02f805680f7012405c407780922b5a015c0070631002617c800f00921c2c37482c906120c1c34d86c10056002202ec26f06a1010e021824e804f08841b7401584ae0152007c003146a045c007807b1511003e02a802700ee005400187f717de1874255800f0ac6037a013c05516f60154013824f03b623fc29080a5103a23f403a805d00aa0124001834306fa18742af8293061a044c374811d14510296013824f03b6148440e811100bb221c02e80bd047e0b6c393807905ea0b8c0214027814a039402a87f70956009a072c0a5022e000c47f86b700f6187a06fc27511d9029654484ab095a00545f7800f04a623b2013c8e701ca23f447f86b7116a1ecc0da80d7022e)))) (q (q (ReplayFast.packedGroup 6 0x21bc02e82ed103901764fb88548013173442a800f0fc2279c34b89c3157a050a000c8550032003c3f08b4900ba221c0008079001202dc042400990aa006400787e100ce074c0e3809d00ba221c0008079036a04ac19b881d06622e3411a400190aa006400787e100ae2d2400080091742021656988e680cf017444388550032003c3f08b4900ce024403c8085016f2e8402b409180ce215400c800f0fc2015c5a480011742021653d88e680cf017444388550032003c3f080571692002403c80671742239c0848a0b09121034097406784fa019a004c8550032003c3f0800300020cdc0d9400180ba221c00c805710aa012447f88b50f6621bc16283770002024400483c70ef605d203cc855009223fc45a87b310de0b141ad406791fa23fc02e88870032015c42a800f0fc2000c45a87b303be187c49984a911ce18742a88b8d09420d6c02c886e80bb006442a800f0fc2061c02e81d3038e036202ec19d030e215400c800f0fc22d2403c824d03be24cc137805d11fa04c408c858a80bb01740c3801900ae067403c81df10aa003c3f08b49049a24cc1dd85cd08ea019c0428247103a2e34102406790aa003c3f081f9040227dc09b809d00ce207202ec1870032067403c81df10aa003c3f08b49049a24cc08f826f07760cec02e8075010a04640fc82010332055202ec019033a01e40ef818710aa003c3f08b49049a24cc13783bb06760174042c93304de061c14683510e4e05140b9808480bb215400787e103f208042d1809d011e019c22882e5025d006602e889d00ae05ec42a805700322d24079401991fe015c44e805d0032221c05b84c7020209ec1758855010e060c0be801f0272038c43786dd07be0cd40b440e386be0be43128003071a1fdc1a3850b0d1e2db205bc8ff10aa22d43d9818f0fee21bc25684a90fc2239c19a80b68033040402e889d010e015c00c83d707ba07640e4809d021a0d440a5814902d6054c161827a8033040402e805704f6006407180eb033a1c9a00cc89d010e093400c81df055d00661758087126609bc08c801902aa070400f846c82f707540b4415385c609fc393410180ba015c0b4889d010e015c47f885502be2074001810102a621bc4e189ab05a618720b4cb7b0fc1050e47384511039017644e805d023a021c02b885501e6040647f885511fa057c184405d913a01740ea87e110aa11bc02b405d90aa015c02e80f388de1f8202ec8ff10aa017444e808702be207407983e505d60c6a079c05711fe227442a8887010e057c40e8b4906ea051c16681ad10de007c26381df136227fc0bc84a9140208f202ec89d010e058414d805d03b2072406cc0c70139017644e808707ca01e40ef827d050e24cc0a2805c816f23fc42a88b50f66254c0c780d114f621ba054c3e300bf0774143405790aa23fc00188b50f6602a406c83bb001e01243f082e905022d2415b80b704d218742e680c310de03cc40e84a100be015c5298233081a0fd4080812e81e70cdc55040b790aa036400787e116920a04079888705d202a433980e7016e050c18483370eda1b3a0a1c86f06ee05a205bc0e70ce6215400787e105d20dd40a1846702d206c40da809d016e04bc191813682d3215417c8049001e23fc45a87b310de0a740c2808f02b503ce42a80d9001e1f84174828101e50366054889d010e06a40db81690fc203640bd886e834702c419983de82f7215447e86970b462a2455e84ab03e505a6054889d036e23f4043885503460c2203cc07901c603ac39340f3969205a206cc7e111fa215418882990e42239c1e8896b01e502a642a88ff000622d43d980d9001e01243f082e905022d2415b844b080613942238169110e0be4315817b03860df44fd861d0f0e25b438586e90df60f1c1e28307166a0d1405482a3048608b20e1c855002a24cc1238131040a0a6447e417b91fe215406c800f0fc20ba41408b4902d2221c31582f90896139420180490776000c45a87b306ea069c0e1886f02f627ec136861d0f0e25b415082bd0e161bec02f83c7078a2cd4054822d845a13720bdc1a705d200540da809d003e02dc276817a838723fc42a80d9001e1f841748281169205a4443862b05f2012445a87b3062200041628091078e0f6c1ad8b35038505a60ce8079830e05f40c1814900f1036642a889d010e065c06c83e505d602c419240d9913a0a0442a808701b221bc25d881d0b460c0455e40d9913a065c14080d9077223f206cc85511fe22740cb8169110e0a040d6837506be18ac17c8087116a1ecc2e6869704ae1f8439088e702e2112c35a86df09ca2af44a88307133a259c06c8bf084af0a045a4844b02fa069c50b84c30b3e095a192c8fd061327dc40e41ad86ea23fc42a835f0c560be404382cd003e05fc0c1813901a20d1c55a830882d322740cb808705020c940b483e5035a0a1a192c01f02fe060c0a5814901d60064393431d801e1f844fb881d063a0bb4437431d90aa27dc40e800f0fc2279c2b3845116510c6e4fb88fc8633005449942598162096218ac6ad13150b6616c84028607118400985ec849b09f4126818280f301e439341f3903a15e4473409583e60252180c56b08c90b4e05c805681a7034c0e481d9050e10c20dec3e107c606f40e842c590de22d43d9862b053a2e34281815b0ef6288215ac33d05a5) (q (ReplayFast.packedGroup 6 0xee2021c1e30352077402f82cc805300040138019152a00a42eb81a910b20b4417d402d847e112c110834b171a081458d40298ae2182c0d483bb06ea05840ee82cd050e027c0f2804306d20bdc23181250dbe1b94315802d12761bd433f8931068e0d1432289d70f2a0e2409d818903ea023410c82c10da609241338029011d017e15880c303da0b62021c85905a20ac420782a90606005457940278622001200bc111050e08ac12540058032065c04381a9000a0cfc00b805f07d100161408019032e06a45a482b7080605f4208800480430cd4069401981260a1400c800100f201fc3e787cd00422fbc2d180070ac6039c0178026804308ec0598007004215ec149807501ce010c09f85ee80ff01e43e6809300f21f9c3c487d5003208ec0008ab7000e0d6c07387d10b46158c03f407980f2006400089b3000e039c042407f8526020c064807f04e6094c2c483b88193020c11c85ee8187078429840918526024426f40bb88fa26ca04cc187037e0362049c001108e2fbc45080191346168c073855f0ac6086a047c591071501ee304860b0881015e5f78846803301ec000801901ce015c1b8401980f6024c00c87c90002015c1b880bb1586206202bc4131365006603d8823000201ec407805701ce0dc455b85991016006440c4057811e202c00c88190c1216641b8861d0abe158c041829300ae10ec2f7408f8f1e204455b837106b620344f3856306fe0c8403f877100ae1b6c0d2407b81260264000808f00f502d62b883788167105c4d940278526009c11180b5086d009e00a8027016501ee03d82850fcd01ee2b8807b0462039c05d85e080f701ec25e408f800215c404740b387720a4c0cd81e7002a02cc061813106de1dc420c8456817707b4164822301920dbc1a58133089602ec0f340c982620b5a061c2a9081e0dba04dc13104560aaa04cc0990c0e182415a889881332ae400040578136015a049c099101e024c3e480b9801e202204cc093000215c42eb87cd00d701ac3114093800201e404989b30461024e14082e901ce0ee2047c61d00f316a400c847c8043039c1498021080608ac00a821d0026125c09883ce80c72fbc404405d9576000201ec1bf018e06640c14005889604bc0f68ade8003000442a800500c600f444e805d001e2e8443780590fc1018e031800191fe2154000803d000a1adc3f0815f099e000c05882df110e1874091855f03fe1402031c03d000a2154001889d001e1f8403189bb00b1018e437889d0002215447f80790a8e018c03b4079800a215444e88ff00f223f45d088e70002251c44387b3116a003c3f0803d04761b9c495873f0e0e1dd45ab8537077a0dd404f819509460154083824e80c7215400080db01aa034444e800f0fc2001401e87b3116a23fc437807911fa2e84473845100ea15ec4a3888700da08ec0ff8667011e09740f780930136080409f815900aa094424e810300c61c9a047c23b03fe199c12e81ef032501fe10082a480f3001418e8854807b001440e803d0d6a2e845c682d2807b00f442a881d13ee23f416882eb171a010608e8151027900f640e80050002215447f88b50f66227401e80cb09a61dea01ec005113a1ecc45a885511fe207400080dd11fa168c168855f09422e8405c8098800b001403c80410186001403c8041001a1f8447f803d10aa00041b4807f011e24ac0eb80a481870ccc1cb82df03462f140e8408f91fa21540028079008200343f080030b46023c2bc84a68083001403c88550082227203cc855007a20744fb88fd00f206dc175806706021ad203cc8ff007a189442a800106d2000c45a87b3113a003c5c684d30b461f844fb877b0f0e157c55e8561152e07f437e82930b1a148c31e84e508ce073c01d843b0a3d001601e886f00ba215417b88ff0c4a00041b4800300f208ec06187e10d3e279c4ff86df125612ac49d86f512da1dd44738005085e221c2c682df014a023c0b8837502c5030e01e88ff0426000203cc03d10de017442a881d13ee23f40db82eb00ce0c044f3406785260d2c2868a6480bb23fc42a800106d2000c45a87b3113a1874057805d02361dec2ea8560807b019c01e8079113a02de19980b70162044205bc147066629e40e84079807a019c42a8041801e1f8419b806d0e1e01e408280410e4e03a40724079821e083c393403d90de01e444e81a900ce00f405282cb002604fc0e883b8807b215403c8067000623f42d1855f011e00f43f082b5094d00f644e80b10672261c1cd806d007a0324114872680f3215417b8067047623fc0008369000622d43d9800f0fc201e433981f70ebe24ac377854700ee034406a80db00da199c0f8831f13ae03bc1ba812f04d600ec0c080548123004c21b407990aa003c3f0806700f20216219806d002607ac318407990aa003c3f088ff05ee019c11d800106d2000c45a87b311fa07dc3af892b0dde151c03b80d101aa036c036866703e20c7c4eb80ef06ea04bc12381810075019e033881d10aa27dc47e82d1052606a417585ed0026046420c8319086d019e40e889d10aa27dc33988fd001e1f84001861d0566072c21d805784560caa00cc109059100263b682cc8003215400c800f0fc2015c47f8003116a1ecc000800900ba21bc5d088e700b2282c40e80b90c39017602480c28013215400787e10012) (ReplayFast.packedGroup 6 0x7540158808806700cc01e837880b703444a880ec807b001c2d1820a8067001c000856300820052016c087005a00f405887c8805b00f40ea80a88013000401680090002216c0018007000a2fac2b1805b0029002600380010fce00cc004406183f61402019c85b10461f9c19c81ff00060db4030400990b6001c0048001000600cc08e80608067208c00683390162000c1dd8033111a1154372893113660dc402d867d0b1a01b407881b90af60d02004c85b00121f9c23780048013001c42d800300022d240048b9680c326cc484400983aa021c19c80090515013609086a306ae0132020c08305d60102010c0870041017e043825880ab01b40fd8055026d016e041882305e2010202acbb9078602f201ec3e107d20764166403980720f840e683e28073077418a82cc80572d245504027866e08bc4a482450071001e02d8005000e003c25683d2800f00ac0028001000e18543f3845116bd001e02d802b000a000403d8079004e158c0038ba1007a1f72013c5630abe001c03a802700be09041b381bb000e020c03a823b0c161e5c030858d0b22165c2f5846b0c3e12a404280650ef61de4385873f16ae2da402a83ca80cb133c305861f09520d9c5c18225082a1084358873100ca1d0c16a84f103222da41c0897280cb0d9c5c189470376133c38586b916ae2da41e583bd0142059c0b280c5028101861b380fd00fe1dec3bc870b0e7e2d5c5b4805586ea0a9c02a84dc80bf02340018367099e001c2b180830abe0c4417b805f0b1a16442cb853d0bd601dc23586df0dce24ac30f893b0e7e1c1c3ba84a9008e2da45c1808500c9017e1888007010608ec07e807f0ede1dec3bc893b0e161cfc0238b5706ea0e4402ac055015a01ca013c563000e08ec02f8797048221241ad8027108a09f40ef832115e5017e2b1855f011614f404680750106022c2c685eb08d6165c2c8804900060c4417b806100ee2e0c36f86e7125624ec39f8707008e2da45d0808502b6017c032c42108ba1cc403284828117022c046c0031742187c02c80a68117012403a8061144218e402fc4c71742017c01e888280c30c4402480030ede1dec49d86e9008e24bc03b8ba103fe082410180610a86021622888ac80c3020c2e480c1033e085407d806104b901e62d187cd00f2187203fc4cf1349009e5a48845030e009a032c3bf00c901ee0158001016626cc03cc6070c12182c228835480e7139416a405f830e2d24013405b80560014000805f095a016a02fc05f000e211c03587d280e326f43b0406b847601ec30e8ba10ac6018e177889880bf1f4c11d807b1365016e544884680870054311403d81060ffa013c027007900ae01580430172203a021c001005629c4002402b800a00ac0008809000618742af8563002a020c2ab8ae4805b175c42d402b800200a601480b5000215c45c6861d0ab616a2014c57108fa1872013c1d30131006604e86db017d0056000856d005500160028019016e00140138007003200a400a81d0805300640d482db0771009e05d8000802f04944224015827e0b2a002c0190352009c125801510b6000c0028823000215c400b4027800a005441180010ae200640d48027005208fc24380710302074403f40298352022c166402790ea182c00bc1ed16aa23b200ac005022e00640d48017004e0dc41758015005208fc09f81d10496010a014c01903520b340f28530802b0064013837100f2005411581a903a20a7c09f83cf05520e3a013c0630001005e0028017005200640d4824b004d00a600c8005002e009c000802d03a200a442c813f00b500a60008019000a005c013802d053e07440d4814704560a1c01481ed040e0da406b830f0dca24c450a84ab11d604fc20d8afb079d00b60d481ed0b5215c4016862080b706a40a382fa805b00540f684ab11d60ee415c809b14a9009e0008117003206a4013805b047e017c0e8804305d600b202fcb8d0301016e08b81a904560054143804303a20a7c55d8873027e0f3c154841915ed010e19f83e6804f000400c81a903ba0b34013887301160ac400a812d081e0aa457b4027859a07940ee82870352022c305857103da188425588eb05260b6200bc005000215c44fb806a800b009c00c81a9008600143f3801710e9010e0d4880b0f92005e19a81e3002d001601380190352000400287cf0f9a2fbc3f2804303a204fc1794043800200640d487cd17de1f9412580190352005414984030572026c2d24029832e021c1f240058032000400280290086078c0d4805b047e112c12588730262141202dc1e3035208ac00a828707ce0cd443982b900be2bda021c1e30086210c19a811100e61d7c27d4043840e0da432b4029828e11f44d9802910e5001600c80010352021c02181bd066a0012021c3bb028e11f44d9816c805307743568042804f0064000802910461f9c0f1802700b606a403f8b8d00e101fe03f82c7089501fe00a8b21044207a2038c205048d016e3f3885b040e078c2b888c10f7e182c0d483bb06ea05840ee82cd03b622342318287013e0d7436f86e70dca24ec138867f0712275c3ca8043042e03bc48482c911da03dc07a805b038a0a5c36d80db098201c405f4029803206a4000802910121f245f781e306e20bac02182b900f208fc225813107ed01e600c81a905720054583805f8136))) (q (q (ReplayFast.packedGroup 6 0x2c00085d7000e002c009800305ba000c3028001124a0bdc001801313860014000800906ae0b7c092862f071a003c22881710812208a007c0050026000c47687ab099e063a004c2f70006004c4e180050002003c411878f1032133c1b48bef031e10241b8880d127625b4004400f8006004c4e1800508a223b418981ff0031002e42380070026000c3028001006612a455c80010c2a006a004c0030c0a0022003c4b7000e004c0018001006612b448b8bed0b461cd43e44007896e004c0018605000a000400a87cf0fce270c17b862506d2168c3ee84090abe158c4b6855c800b004c0018001000a002c1f783f11122022400388490092175c148881105ee0232005c00b000a000c0088017001e0094213401780021854002847b0016009c003c005000e004a008c0030046002c00880171011008e0118005108d0096188801300061814000808d05e9008e0018025002500860098b1d0005002e0008615000618140008ab9000a002c00186050002008400a8427004600b4014802b13662282016c80f10161e3c0248561015e1dea015c0210006001400a84270046002c009800100d600a60098003009215843b7877b1276011c057808c8047004c4048843138600b2010c0050006181400a84270042187400580010b260dc42c68013000614f4011880f10160e0c03b89c3154e2062011c00b0006004c13a82ff0b4e2aac031802305de21aa011c605070601dc4f280de804320240018013155600b2005c0030112228a002c0010c2a001401080130006002c5bd87d480430004002800300422044365801e80430174431401f90c6000c00989c316f602143ea4015802a000a00ec0130006139427384f7103100160018005002b2dec0094005807e001404380130006002c00a87c901620ccc11780d304f6013c12d802f044e00d4087801d0dba0f5c3b2832d019a05fa005c0870026000c01081d5066a00345a4828304f60bac1ef839f0dba0e8400f818302f2077c50081570b8a084413c40058026000c00a80230fce1f3c3e487cd000a0344076805b0016254a002c01313861f740438013000600140fd81c903b209dc0b740238006005404383bb002600a40b68023101500a600989c3005600a440c402b83aa021c5a48013000a000a011c05f0b9a09ea00ec27d03be169200dc8090056214200cc0b100c1005e5f680008027004c00ac0010ae200f2009c013000205340014013802600641dd802306e20a4c01b800300022024357803d0ac6042c00b80150876073c09483b908ce1dc424b85e509ca069c0d08b63099a098c1068351101900561b8801900060eec0098809000200f42b1810b002e157c35780230526181401b878f0072203400a8b49056e0ba40c382af0ee1005e1a58221092d00563c780030c0a0dc4149855f007220340008563102200543b7877b12da006c05780171015006e37480010ac60eec14980030c0a189401d846709ca19040bb8031070e106400d801d02520a2200bc2fd046a005a00ac0010ac6157c00186050c4a2a5c217873d0dfa13442c6853d0bd6117c17e86df007625b400a403986e2000c051837d061900660098019101d008e009800106e21f2401e85631586020200cc371002620240db82eb0526000c00085a30abe158c03384d6802700dc1b88003000201d4009803900820a4c2bd806d012e18c41fd83fd0046185418583f301c2010c024810b062e0d2c203814f00761a9404e84670032007c27284c3099a0b9c092404380720dc4036863107fa01d42bd8001006e000c00980410046185418583f307f60a4c12088490f2e0d6c422832101fe2bcc38c840700761a941738018804701b431883fd07f615ec149800300ea0004430884705ee008c01f84090616042c37a896d14260fcc578834b080e053c147803b0d4a006443c871905cd010601c837100ea0cdc2bd806d06da1c3c0388630807f185400040398006004c2138039001e04d43fb403986e2004c0018039084e186444c4039860a000200bc3a9024d004e1b8803906e206dc03a8003006e18940008605002e029416580910b1a004c2d384e5031a18f42b18781164a251409a8369085d00f635a8002806f0dc400180891146208c01b803985b60e6201bc7e7007221d442d81b705d6000c14980170af6029416580d700260b3c20c8119031a100c21b8051035607941fc82bf057623b402980370956013420e807d07b2095414a4039836e0ccc149857b014a033c00982cf0e96097c21b40338fee000a003c007000500b6228885080530ce4014402b932a16c422c803f00a900a60ea802a802f06dc0cb8281077100565d4846680130c4404a400796f6109a002c26509ee077c261817c8007000c0048117026a010c00380090006045c09a8a230081000e0018009146a0012004c0010052001c000802d0066002401e87cc8013001c000803d1012002400b816105be0a2c0638736801300240008005000e00f4404803906e2164c00a800d08fa210c0588797099e0eec1b0862b1476267c3b787750ef212a449f898d0e7e214403684510a6a1ddc10f81ff02ba08542a7854d0802044c24f85d909ca06bc28b4039801a02c41dd811d007201b42bd80f10b0e010413082bf022a06e201ecbef06e2113c020402d800e0004019802d023a0dc4059837117de) (ReplayFast.packedGroup 3 0x16417a40098012000c17080128013000c04480050dc2004a003c0010016211c227800b000e002442380010bae009c407400b8012001c005800f0022014c00085630026000c3028237000600045f6806e8023000c30280010916175c226400b800e0024007800d0622045c00085d706e6208c00080050506049417c835d0006004c2eb800d0622045c30284cf01961dbc3bc86f50e4a25b439f801d055a13a422684a90156002a007c001001a20242b88013001e2764428400f80061814034400b8006004c273804b0316124c07c84948013004c005800910c2270c44c800700021c7c02b85a3101e22842b182ee8013)) (q (ReplayFast.packedGroup 1 0x2042001c005000e000c302800110c62aec4088925000a007c00340058026000c3028001000a0eec044804506ce06ec2678427124e1de439f80210012) (ReplayFast.packedGroup 0 0x1000a001c4488003109200543ea800d0bae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2292858 : (runProg 6 (evenMask 217) (s2292858,get4 s2292858 0) p2292858).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  intro h22 h28 h58 h60 h64 h100 h106 h108 h122 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2292858 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3976,(R u1 Z3 1),(R u1 Z3 1)⟩,Z866,Z1765,(R u57 Z2928 57)⟩,⟨⟨(R Z298 u69 69),Z4055,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1106,Z2061,Z3336⟩,⟨⟨Z522,(R Z4157 u114 114),Z522,Z522⟩,(R u57 Z1251 57),Z2427,Z3613⟩,⟨Z703,Z1559,(R u37 Z2710 37),Z3882⟩⟩,⟨⟨⟨Z35,Z3995,Z35,Z35⟩,Z938,(R u37 Z1873 37),(R (R u60 (R (R Z3076 u28 28) u58 58) 60) u188 188)⟩,⟨⟨(R u7 Z337 7),Z4075,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1129,(R (R Z2218 u105 105) u108 108),Z3427⟩,⟨(R Z569 u28 28),(R Z1366 u28 28),Z2470,Z3690⟩,⟨(R u71 Z746 71),Z1585,(R (R Z2801 u114 114) u126 126),Z3908⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4016 u22 22),(R u65 Z71 65),(R u65 Z71 65)⟩,Z977,(R u101 (R Z1904 u69 69) 101),(R Z3234 u64 64)⟩,⟨⟨Z387,(R Z4099 u126 126),Z387,Z387⟩,(R u71 Z1175 71),(R u101 Z2311 101),Z3491⟩,⟨(R Z625 u5 5),(R (R Z1446 u90 90) u124 124),(R Z2563 u58 58),Z3763⟩,⟨Z778,Z1620,Z2845,(R Z3936 u126 126)⟩⟩,⟨⟨⟨Z181,Z4035,Z181,Z181⟩,Z1021,(R u37 (R u7 Z1974 7) 37),(R (R Z3312 u124 124) u126 126)⟩,⟨⟨(R u106 Z470 106),Z4130,(R u106 Z470 106),(R u106 Z470 106)⟩,Z1217,(R u106 Z2373 106),Z3564⟩,⟨Z673,Z1510,Z2648,Z3830⟩,⟨Z802,Z1654,Z2894,(R Z3954 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3981 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,Z884,Z1817,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R u7 Z315 7),Z4060,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1112,(R (R u106 (R Z2165 u105 105) 106) u108 108),Z3352⟩,⟨⟨Z529,(R Z4163 u126 126),Z529,Z529⟩,(R (R Z1311 u28 28) u58 58),Z2435,Z3618⟩,⟨(R u7 Z716 7),Z1564,(R u101 Z2742 101),Z3895⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4000 u22 22),(R u1 Z39 1),(R u1 Z39 1)⟩,Z947,(R u37 Z1880 37),(R u57 Z3111 57)⟩,⟨⟨(R u7 Z342 7),Z4083,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1139 7),(R u60 Z2229 60),Z3437⟩,⟨Z577,(R (R Z1389 u89 89) u123 123),(R Z2482 u108 108),Z3726⟩,⟨Z754,Z1590,Z2808,Z3919⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4020 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z996 u28 28),(R u101 Z1933 101),Z3247⟩,⟨⟨(R u65 Z415 65),Z4116,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1191,Z2332,Z3505⟩,⟨Z631,Z1472,Z2601,Z3778⟩,⟨Z787,(R (R Z1631 u28 28) u64 64),Z2855,Z3940⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4040,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1051,(R u101 (R u71 Z2000 71) 101),Z3319⟩,⟨⟨(R u106 Z481 106),Z4142,(R u106 Z481 106),(R u106 Z481 106)⟩,Z1222,Z2392,Z3570⟩,⟨Z679,Z1519,Z2654,Z3861⟩,⟨Z806,Z1658,Z2907,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3985,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z914 u90 90) u114 114),(R u100 Z1857 100),(R u57 Z3012 57)⟩,⟨⟨(R u71 Z320 71),Z4065,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1120,Z2179,Z3386⟩,⟨Z540,Z1341,Z2448,Z3645⟩,⟨(R u7 Z723 7),Z1569,Z2758,Z3900⟩⟩,⟨⟨⟨Z61,(R Z4006 u22 22),Z61,Z61⟩,Z956,(R u101 Z1890 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u71 Z361 71),Z4089,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u7 Z1148 7),Z2276,Z3449⟩,⟨(R Z595 u108 108),(R (R Z1393 u89 89) u123 123),(R Z2486 u108 108),Z3752⟩,⟨Z764,Z1595,Z2817,Z3926⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4026 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1004,(R u101 Z1938 101),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z440,(R Z4120 u114 114),Z440,Z440⟩,(R Z1203 u22 22),Z2349,Z3512⟩,⟨Z641,(R Z1497 u125 125),Z2639,Z3791⟩,⟨Z794,Z1637,Z2862,Z3944⟩⟩,⟨⟨⟨Z247,Z4045,Z247,Z247⟩,Z1060,(R u100 Z2048 100),Z3323⟩,⟨⟨Z499,(R Z4147 u114 114),Z499,Z499⟩,Z1226,Z2408,Z3578⟩,⟨Z685,Z1540,(R u60 Z2662 60),Z3874⟩,⟨(R u1 Z814 1),(R u37 (R u1 Z1678 1) 37),Z2911,Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3991,(R u65 Z31 65),(R u65 Z31 65)⟩,Z922,(R u100 Z1867 100),(R u60 Z3060 60)⟩,⟨⟨(R u71 Z328 71),Z4071,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1125,Z2195,Z3412⟩,⟨Z550,(R Z1362 u28 28),(R Z2460 u64 64),Z3666⟩,⟨(R u71 Z739 71),Z1581,(R Z2776 u22 22),(R Z3904 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4011 u22 22) u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,Z969,(R u101 Z1896 101),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u71 Z368 71),Z4093,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1169 71),(R u37 Z2287 37),Z3458⟩,⟨Z599,Z1437,Z2542,Z3756⟩,⟨Z773,Z1604,Z2837,Z3930⟩⟩,⟨⟨⟨Z153,(R Z4030 u90 90),Z153,Z153⟩,Z1017,Z1958,Z3299⟩,⟨⟨Z454,Z4124,Z454,Z454⟩,Z1210,(R u106 Z2362 106),Z3546⟩,⟨Z652,Z1501,(R (R Z2644 u113 113) u123 123),Z3823⟩,⟨Z798,Z1644,(R Z2885 u64 64),Z3949⟩⟩,⟨⟨⟨Z290,Z4050,Z290,Z290⟩,(R Z1075 u69 69),(R u100 Z2054 100),Z3328⟩,⟨⟨Z514,Z4152,Z514,Z514⟩,(R u57 Z1242 57),Z2414,Z3593⟩,⟨Z699,Z1555,(R u100 Z2683 100),Z3878⟩,⟨(R u65 Z843 65),(R (R Z1734 u36 36) u42 42),(R u57 Z2923 57),Z3972⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3978 u126 126),(R u1 Z5 1),(R u1 Z5 1)⟩,Z873,(R Z1787 u36 36),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u7 Z304 7),Z4057,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1107,(R u57 Z2080 57),Z3337⟩,⟨⟨Z523,Z4158,Z523,Z523⟩,Z1296,Z2430,Z3614⟩,⟨Z704,Z1560,(R u37 Z2716 37),Z3883⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3997 u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,Z940,(R u37 Z1875 37),(R (R (R u60 (R (R Z3078 u28 28) u58 58) 60) u64 64) u188 188)⟩,⟨⟨(R u7 Z339 7),(R Z4077 u126 126),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1132 7),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3432⟩,⟨(R Z571 u28 28),Z1373,Z2471,Z3706⟩,⟨(R u71 Z748 71),Z1586,(R (R Z2804 u114 114) u126 126),Z3909⟩⟩,⟨⟨⟨Z87,(R Z4017 u90 90),Z87,Z87⟩,Z983,Z1905,(R Z3235 u64 64)⟩,⟨⟨(R u1 Z389 1),(R Z4100 u126 126),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1177,(R u101 Z2317 101),Z3500⟩,⟨Z626,Z1447,(R Z2565 u58 58),Z3764⟩,⟨Z780,(R Z1627 u28 28),Z2847,Z3937⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4036,(R u100 Z182 100),(R u100 Z182 100)⟩,Z1022,(R u101 (R u71 Z1988 71) 101),(R (R Z3313 u124 124) u126 126)⟩,⟨⟨(R u106 Z473 106),Z4131,(R u106 Z473 106),(R u106 Z473 106)⟩,Z1219,(R Z2379 u126 126),Z3566⟩,⟨Z675,Z1512,(R u60 Z2649 60),Z3833⟩,⟨Z803,Z1655,Z2896,Z3955⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3982,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z887 u22 22),(R u100 Z1845 100),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R u7 Z316 7),Z4061,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1115,Z2170,Z3382⟩,⟨⟨Z531,Z4164,Z531,Z531⟩,(R (R Z1312 u28 28) u58 58),Z2436,Z3619⟩,⟨(R u7 Z719 7),Z1565,(R (R Z2748 u113 113) u125 125),Z3896⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4001 u22 22),(R u1 Z43 1),(R u1 Z43 1)⟩,Z948,(R u37 Z1885 37),(R u57 Z3112 57)⟩,⟨⟨(R u7 Z343 7),Z4084,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1141 7),(R u60 Z2233 60),Z3439⟩,⟨Z578,(R (R Z1390 u89 89) u123 123),(R Z2483 u108 108),Z3727⟩,⟨Z758,Z1591,Z2811,Z3923⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4021 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z998,(R u101 Z1934 101),Z3257⟩,⟨⟨(R u65 Z418 65),Z4117,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1199,Z2339,Z3506⟩,⟨Z635,Z1487,Z2615,Z3780⟩,⟨Z788,(R (R Z1632 u28 28) u64 64),Z2858,(R Z3941 u22 22)⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4042,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1053,Z2011,Z3320⟩,⟨⟨(R u106 Z484 106),Z4143,(R u106 Z484 106),(R u106 Z484 106)⟩,Z1223,Z2394,Z3572⟩,⟨Z680,Z1528,(R u60 Z2656 60),Z3866⟩,⟨Z808,(R u37 (R u1 Z1666 1) 37),Z2908,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3986,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z915 u90 90) u114 114),(R u100 Z1860 100),(R u57 Z3013 57)⟩,⟨⟨(R u71 Z321 71),Z4066,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1121,Z2185,Z3388⟩,⟨Z541,Z1355,(R Z2456 u64 64),Z3647⟩,⟨(R u7 Z725 7),Z1571,Z2764,(R Z3901 u22 22)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4007 u22 22),(R u65 Z63 65),(R u65 Z63 65)⟩,Z958,(R u101 Z1891 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u71 Z362 71),Z4090,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1149 7),(R u37 Z2278 37),Z3452⟩,⟨(R Z596 u108 108),Z1425,(R Z2487 u108 108),Z3753⟩,⟨Z768,Z1597,Z2829,(R Z3927 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4027 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1009,(R u101 Z1939 101),(R Z3262 u123 123)⟩,⟨⟨Z443,(R Z4121 u114 114),Z443,Z443⟩,(R Z1205 u22 22),(R Z2351 u42 42),Z3524⟩,⟨Z644,(R (R Z1498 u89 89) u125 125),(R (R Z2641 u113 113) u123 123),Z3816⟩,⟨Z795,Z1638,Z2865,Z3945⟩⟩,⟨⟨⟨Z284,Z4046,Z284,Z284⟩,Z1064,(R u100 Z2049 100),Z3324⟩,⟨⟨Z503,Z4148,Z503,Z503⟩,Z1227,Z2409,Z3579⟩,⟨Z687,(R (R Z1551 u90 90) u126 126),(R u60 Z2665 60),Z3875⟩,⟨(R u1 Z817 1),(R u101 (R u65 Z1692 65) 101),(R u57 Z2919 57),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3992,(R u65 Z32 65),(R u65 Z32 65)⟩,Z926,(R (R u100 Z1868 100) u108 108),(R (R (R u60 (R Z3073 u58 58) 60) u64 64) u188 188)⟩,⟨⟨(R u71 Z330 71),Z4072,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1126,Z2196,Z3415⟩,⟨Z553,(R Z1363 u28 28),(R Z2461 u64 64),Z3668⟩,⟨(R u71 Z740 71),Z1582,Z2783,Z3905⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4012 u22 22),(R u65 Z68 65),(R u65 Z68 65)⟩,Z970,(R u101 Z1898 101),Z3211⟩,⟨⟨(R u71 Z369 71),Z4094,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1171 71),(R u37 Z2291 37),Z3469⟩,⟨Z605,(R (R Z1442 u90 90) u124 124),Z2545,Z3757⟩,⟨Z774,Z1606,Z2839,Z3931⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4032 u90 90) u126 126),(R Z163 u36 36),(R Z163 u36 36)⟩,Z1018,(R u37 (R u7 Z1962 7) 37),Z3300⟩,⟨⟨Z457,Z4125,Z457,Z457⟩,Z1212,(R u106 Z2366 106),Z3550⟩,⟨Z656,Z1504,(R Z2645 u123 123),Z3824⟩,⟨Z799,Z1649,Z2886,Z3950⟩⟩,⟨⟨⟨Z293,Z4051,Z293,Z293⟩,Z1103,(R u100 Z2055 100),Z3331⟩,⟨⟨Z515,(R Z4153 u114 114),Z515,Z515⟩,(R u57 Z1244 57),Z2415,Z3596⟩,⟨Z700,Z1556,(R u100 Z2692 100),Z3879⟩,⟨(R u65 Z849 65),(R u106 (R u100 Z1749 100) 106),(R u57 Z2924 57),Z3973⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3979,(R u1 Z6 1),(R u1 Z6 1)⟩,Z878,(R Z1788 u36 36),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R u7 Z305 7),Z4058,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1109,(R Z2086 u42 42),Z3339⟩,⟨⟨Z525,(R Z4160 u126 126),Z525,Z525⟩,(R Z1309 u28 28),Z2432,Z3615⟩,⟨(R u7 Z707 7),Z1562,(R u101 Z2729 101),Z3885⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3998,(R u1 Z37 1),(R u1 Z37 1)⟩,Z944,(R u37 Z1876 37),(R u57 Z3106 57)⟩,⟨⟨(R u7 Z340 7),Z4078,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1135 7),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3433⟩,⟨(R Z572 u28 28),Z1384,Z2475,Z3716⟩,⟨(R u71 Z749 71),Z1588,(R (R Z2805 u114 114) u126 126),Z3910⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4018 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z992 u28 28),(R u37 Z1913 37),(R Z3236 u64 64)⟩,⟨⟨(R u1 Z392 1),Z4101,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1182,(R (R Z2325 u105 105) u125 125),Z3501⟩,⟨Z628,Z1469,(R Z2566 u58 58),Z3775⟩,⟨Z783,(R (R Z1628 u28 28) u64 64),Z2850,Z3938⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4037,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1023,(R u101 (R u71 Z1997 71) 101),(R (R Z3316 u124 124) u126 126)⟩,⟨⟨Z477,Z4140,Z477,Z477⟩,Z1220,Z2382,Z3568⟩,⟨Z676,Z1513,Z2651,Z3841⟩,⟨Z804,Z1656,Z2900,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3983,(R u65 Z19 65),(R u65 Z19 65)⟩,Z891,(R u100 Z1848 100),(R u57 Z3010 57)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4063 u126 126),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1116,Z2171,Z3384⟩,⟨⟨Z535,(R Z4167 u126 126),Z535,Z535⟩,(R Z1313 u58 58),Z2439,Z3620⟩,⟨(R u7 Z720 7),Z1566,Z2753,Z3898⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4002 u22 22),(R u1 Z44 1),(R u1 Z44 1)⟩,Z950,(R u37 (R Z1888 u5 5) 37),(R u57 Z3116 57)⟩,⟨⟨(R u7 Z344 7),Z4087,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1145 7),(R u60 Z2242 60),Z3443⟩,⟨Z593,(R (R Z1391 u89 89) u123 123),(R Z2484 u108 108),Z3732⟩,⟨Z761,Z1592,Z2813,Z3924⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4023 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1000,(R u101 Z1936 101),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u65 Z424 65),Z4118,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1200,Z2343,Z3508⟩,⟨Z637,(R (R Z1495 u89 89) u125 125),Z2616,Z3784⟩,⟨Z790,Z1634,Z2859,(R Z3942 u90 90)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4043,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1054,(R Z2032 u36 36),Z3321⟩,⟨⟨(R Z487 u90 90),(R Z4145 u126 126),(R Z487 u90 90),(R Z487 u90 90)⟩,Z1224,Z2401,Z3574⟩,⟨Z682,Z1529,(R u60 Z2658 60),Z3868⟩,⟨Z809,(R u37 (R u1 Z1672 1) 37),Z2909,(R Z3961 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3988,(R u65 Z25 65),(R u65 Z25 65)⟩,Z917,(R (R u100 Z1865 100) u108 108),(R u57 Z3014 57)⟩,⟨⟨(R u71 Z322 71),Z4068,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1123,Z2191,Z3390⟩,⟨Z545,Z1358,(R Z2458 u64 64),Z3663⟩,⟨(R u71 Z733 71),Z1579,Z2767,(R Z3902 u22 22)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4009 u22 22),(R u65 Z64 65),(R u65 Z64 65)⟩,Z961,(R u101 Z1892 101),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u71 Z365 71),(R Z4091 u114 114),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1163 71),(R u37 Z2281 37),Z3454⟩,⟨(R Z597 u108 108),Z1426,(R u57 Z2490 57),Z3754⟩,⟨Z770,Z1598,Z2833,(R Z3928 u114 114)⟩⟩,⟨⟨⟨Z141,(R (R Z4028 u90 90) u114 114),Z141,Z141⟩,Z1010,(R u101 Z1941 101),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z446,Z4122,Z446,Z446⟩,(R Z1206 u22 22),(R u106 Z2356 106),Z3525⟩,⟨(R Z647 u69 69),(R (R Z1499 u89 89) u125 125),(R (R Z2642 u113 113) u123 123),Z3820⟩,⟨Z796,Z1641,Z2872,Z3946⟩⟩,⟨⟨⟨Z285,(R Z4048 u126 126),Z285,Z285⟩,Z1067,Z2051,Z3325⟩,⟨⟨Z509,Z4149,Z509,Z509⟩,Z1228,Z2411,Z3589⟩,⟨Z689,Z1553,(R u100 Z2679 100),Z3876⟩,⟨(R u1 Z823 1),(R u101 (R u65 Z1698 65) 101),(R u57 Z2920 57),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3993 u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,Z932,(R (R u100 Z1869 100) u108 108),(R (R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64) u188 188)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4073 u114 114),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1127,Z2214,Z3424⟩,⟨Z559,(R Z1364 u28 28),Z2463,Z3670⟩,⟨(R u71 Z742 71),Z1583,Z2795,Z3906⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4013 u22 22),(R u65 Z69 65),(R u65 Z69 65)⟩,Z971,(R u101 Z1899 101),(R Z3232 u64 64)⟩,⟨⟨(R u71 Z370 71),Z4095,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1172 71),(R u37 Z2296 37),Z3472⟩,⟨(R Z620 u5 5),(R (R Z1443 u90 90) u124 124),Z2554,Z3759⟩,⟨Z775,Z1608,Z2841,Z3932⟩⟩,⟨⟨⟨Z178,(R Z4033 u90 90),Z178,Z178⟩,Z1019,(R u37 (R u7 Z1971 7) 37),Z3310⟩,⟨⟨(R Z462 u42 42),(R Z4128 u126 126),(R Z462 u42 42),(R Z462 u42 42)⟩,Z1213,(R u106 Z2368 106),Z3551⟩,⟨Z661,Z1506,(R (R Z2646 u113 113) u123 123),Z3825⟩,⟨Z800,Z1652,Z2887,Z3952⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4052,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1104,(R u100 Z2056 100),Z3333⟩,⟨⟨Z519,(R Z4154 u114 114),Z519,Z519⟩,(R u57 Z1245 57),Z2418,Z3610⟩,⟨Z701,Z1557,Z2700,Z3880⟩,⟨(R (R Z859 u89 89) u113 113),(R u106 (R u100 Z1753 100) 106),(R u57 Z2925 57),(R Z3974 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3980 u22 22),(R u1 Z7 1),(R u1 Z7 1)⟩,Z879,(R u100 Z1799 100),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u7 Z306 7),(R Z4059 u114 114),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1110,(R u106 Z2161 106),Z3341⟩,⟨⟨Z526,Z4161,Z526,Z526⟩,(R (R Z1310 u28 28) u58 58),Z2434,Z3616⟩,⟨(R u7 Z710 7),Z1563,(R u101 Z2736 101),Z3886⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3999 u22 22) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,Z945,(R u37 Z1879 37),(R u57 Z3110 57)⟩,⟨⟨(R u7 Z341 7),Z4082,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1137 7),(R (R Z2222 u105 105) u123 123),Z3434⟩,⟨Z574,(R Z1388 u89 89),Z2476,Z3722⟩,⟨(R u71 Z751 71),Z1589,Z2806,Z3918⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4019 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z994 u28 28),(R u101 Z1932 101),Z3237⟩,⟨⟨(R u1 Z398 1),Z4102,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1187,Z2329,Z3503⟩,⟨Z629,Z1470,Z2594,Z3776⟩,⟨Z785,(R (R Z1629 u28 28) u64 64),Z2853,Z3939⟩⟩,⟨⟨⟨Z184,Z4039,Z184,Z184⟩,(R (R Z1046 u5 5) u22 22),(R u101 (R u71 Z1999 71) 101),Z3317⟩,⟨⟨(R u106 Z479 106),(R Z4141 u114 114),(R u106 Z479 106),(R u106 Z479 106)⟩,Z1221,Z2388,Z3569⟩,⟨Z678,Z1516,(R u60 Z2652 60),Z3854⟩,⟨Z805,Z1657,Z2906,(R Z3958 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3984,(R u65 Z21 65),(R u65 Z21 65)⟩,Z902,(R u100 Z1856 100),(R u57 Z3011 57)⟩,⟨⟨(R u71 Z319 71),Z4064,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1119,Z2177,Z3385⟩,⟨Z538,(R (R Z1314 u28 28) u58 58),Z2442,Z3632⟩,⟨(R u7 Z722 7),Z1568,Z2755,Z3899⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4004 u22 22),(R u1 Z45 1),(R u1 Z45 1)⟩,Z952,(R u101 Z1889 101),(R u57 Z3118 57)⟩,⟨⟨Z360,Z4088,Z360,Z360⟩,(R u7 Z1146 7),(R (R Z2245 u36 36) u42 42),Z3445⟩,⟨(R Z594 u108 108),(R Z1392 u123 123),Z2485,Z3746⟩,⟨Z762,Z1594,Z2815,Z3925⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4024 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1001,(R u101 Z1937 101),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4119,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1202,Z2345,Z3509⟩,⟨Z638,(R (R Z1496 u89 89) u125 125),Z2618,Z3787⟩,⟨Z791,Z1636,Z2860,Z3943⟩⟩,⟨⟨⟨Z188,(R Z4044 u114 114),Z188,Z188⟩,Z1058,(R Z2034 u36 36),Z3322⟩,⟨⟨Z493,Z4146,Z493,Z493⟩,Z1225,Z2404,Z3575⟩,⟨Z683,Z1534,Z2660,Z3873⟩,⟨Z811,(R u37 (R u1 Z1677 1) 37),Z2910,(R Z3962 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3989,(R u65 Z26 65),(R u65 Z26 65)⟩,Z919,(R (R u100 Z1866 100) u108 108),(R u57 Z3015 57)⟩,⟨⟨(R u71 Z327 71),Z4069,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1124,Z2193,Z3397⟩,⟨Z546,Z1361,(R Z2459 u64 64),Z3665⟩,⟨(R u71 Z736 71),Z1580,Z2770,(R Z3903 u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4010 u22 22),(R u65 Z65 65),(R u65 Z65 65)⟩,Z964,(R u101 Z1895 101),(R Z3183 u58 58)⟩,⟨⟨(R u71 Z367 71),(R Z4092 u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1167 71),(R u37 Z2285 37),Z3456⟩,⟨(R Z598 u108 108),Z1428,(R u57 Z2493 57),Z3755⟩,⟨Z772,Z1603,Z2834,Z3929⟩⟩,⟨⟨⟨Z152,(R Z4029 u90 90),Z152,Z152⟩,Z1011,Z1957,Z3298⟩,⟨⟨Z452,Z4123,Z452,Z452⟩,Z1209,Z2359,Z3545⟩,⟨(R Z651 u69 69),Z1500,(R Z2643 u113 113),Z3821⟩,⟨Z797,Z1642,Z2878,Z3947⟩⟩,⟨⟨⟨Z287,Z4049,Z287,Z287⟩,(R Z1072 u69 69),Z2053,Z3327⟩,⟨⟨Z512,(R Z4151 u126 126),Z512,Z512⟩,(R u57 Z1239 57),Z2412,Z3591⟩,⟨Z693,Z1554,Z2680,Z3877⟩,⟨(R u65 Z840 65),Z1712,(R u57 Z2922 57),Z3970⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3994,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z935,(R (R u100 Z1870 100) u108 108),(R (R (R u60 (R (R Z3075 u28 28) u58 58) 60) u64 64) u188 188)⟩,⟨⟨Z334,Z4074,Z334,Z334⟩,Z1128,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3425⟩,⟨(R Z567 u28 28),(R Z1365 u28 28),Z2464,Z3689⟩,⟨(R u71 Z745 71),Z1584,(R (R Z2800 u114 114) u126 126),Z3907⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4015 u22 22) u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,Z974,(R u101 Z1901 101),(R Z3233 u64 64)⟩,⟨⟨Z386,Z4096,Z386,Z386⟩,(R u71 Z1174 71),(R u101 Z2304 101),Z3488⟩,⟨(R Z621 u5 5),(R (R Z1444 u90 90) u124 124),(R Z2562 u58 58),Z3762⟩,⟨Z777,Z1614,Z2843,(R Z3935 u126 126)⟩⟩,⟨⟨⟨Z179,Z4034,Z179,Z179⟩,Z1020,(R u37 (R u7 Z1973 7) 37),(R (R Z3311 u124 124) u126 126)⟩,⟨⟨Z467,(R Z4129 u126 126),Z467,Z467⟩,Z1215,Z2370,Z3563⟩,⟨Z665,Z1507,Z2647,Z3827⟩,⟨Z801,Z1653,Z2889,Z3953⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4054,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1105,Z2057,Z3335⟩,⟨⟨Z520,(R (R Z4156 u114 114) u126 126),Z520,Z520⟩,(R u57 Z1248 57),Z2420,Z3612⟩,⟨Z702,Z1558,(R u37 Z2703 37),Z3881⟩,⟨Z864,(R u106 Z1756 106),(R u57 Z2927 57),Z3975⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2292858 ok2292858)
