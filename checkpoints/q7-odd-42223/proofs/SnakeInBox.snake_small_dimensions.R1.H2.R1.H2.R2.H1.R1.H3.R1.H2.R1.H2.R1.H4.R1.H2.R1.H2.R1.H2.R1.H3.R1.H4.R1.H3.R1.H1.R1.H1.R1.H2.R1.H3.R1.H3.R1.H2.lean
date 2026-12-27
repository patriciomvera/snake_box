import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2400305 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 138550679928886) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 58827831877675) (lf 1777753) (lf 8523833403)) (node (node (lf 927837191354318982) (lf 16108011622) (lf 927837191354318982) (lf 927837191354318982)) (lf 105015642742935) (lf 9298154428528259072156) (lf 3326235)) (node (lf 118208171548823) (lf 1515681) (lf 1892455) (lf 3539301)) (node (lf 10805829785) (lf 15906611405) (lf 140203773485231) (lf 10201194520))) (node (node (node (lf 4630814725) (lf 14362894422) (lf 4630814725) (lf 4630814725)) (lf 11745452199) (lf 14564384921) (lf 1139548161054703836)) (node (lf 10134659219) (lf 12416622745) (lf 9371954918371161129118) (lf 3424567)) (node (lf 88520954929289) (lf 14295867589) (lf 1108016365720617126) (lf 3408249)) (node (lf 12013838499) (lf 16175079633) (lf 811059) (lf 10469629980))) (node (node (node (lf 1237127) (lf 15034081376) (lf 1237127) (lf 1237127)) (lf 3959840787) (lf 16846151899) (lf 211114689265760)) (node (lf 46731190509573) (lf 1417373) (lf 1013431976714698912) (lf 3195211)) (node (lf 120409073868947) (lf 14564253833) (lf 68726792429613) (lf 10201653272)) (node (lf 125906229436579) (lf 14698569875) (lf 1859763) (lf 116559775957036))) (node (node (node (lf 24740957888517) (lf 139652204838996) (lf 24740957888517) (lf 24740957888517)) (lf 101716973740181) (lf 123709890977949) (lf 3162383)) (node (lf 117110136283269) (lf 12819325087) (lf 1876069) (lf 3359067)) (node (lf 4228112407) (lf 1925325) (lf 139104127590573) (lf 15033491552)) (node (lf 15503515811) (lf 9002984002601856041108) (lf 7986667575) (lf 123157382692916)))) (node (node (node (node (lf 1597573) (lf 13893058618) (lf 1597573) (lf 1597573)) (lf 1053937981860438178) (lf 6510288983) (lf 16980599019)) (node (node (lf 5435957257) (lf 17047617662) (lf 5435957257) (lf 5435957257)) (lf 9076653869361651925158) (lf 105785658228184424664121374) (lf 3211559)) (node (lf 118209782145171) (lf 680003) (lf 57731273252903) (lf 3539303)) (node (lf 123705863938201) (lf 663631) (lf 9372022478413690945710) (lf 123155503644696))) (node (node (node (lf 10000375941) (lf 15302418532) (lf 10000375941) (lf 10000375941)) (lf 16040452263) (lf 15101272217) (lf 140204578824415)) (node (lf 10403111059) (lf 11585104751532957909018) (lf 6510338081) (lf 3391803)) (node (lf 7969714099905612644488) (lf 14295801989) (lf 109412288176133265261609002) (lf 3539321)) (node (lf 8338730055520019054755) (lf 1728595) (lf 2056437) (lf 123155772080156))) (node (node (node (lf 13745036271621) (lf 1966159) (lf 13745036271621) (lf 13745036271621)) (lf 12550856883) (lf 68725718605909) (lf 3252619)) (node (lf 99516071190675) (lf 16980025517) (lf 7181475939) (lf 3195219)) (node (lf 51129237069845) (lf 972891882010476680) (lf 139104396091627) (lf 12080021511)) (node (lf 12148056197) (lf 12544200349672429731908) (lf 16980549845) (lf 126455380754476))) (node (node (node (lf 918828891648401540) (lf 16107880534) (lf 918828891648401540) (lf 918828891648401540)) (lf 12416622741) (lf 139103322218709) (lf 3326223)) (node (lf 7822230220957683957892) (lf 17114325175) (lf 13134568226422340206628) (lf 3277151)) (node (lf 10671579287) (lf 1925315) (lf 9298226494919463764140) (lf 1966087)) (node (lf 127005875298467) (lf 52232641470487) (lf 16577781975) (lf 138550545711156)))) (node (node (node (node (lf 1597587) (lf 125356808634426) (lf 1597587) (lf 1597587)) (lf 11068532857727317475340) (lf 53332287332377) (lf 17114816731)) (node (lf 14026940553) (lf 9076653868811560468630) (lf 123710025195679) (lf 3375413)) (node (lf 7896026202252887867526) (lf 1728707) (lf 108203214755541699262988326) (lf 3285391)) (node (lf 123705863905425) (lf 1712335) (lf 132507124990160) (lf 138548666662936))) (node (node (node (lf 13221666949) (lf 16912449603) (lf 13221666949) (lf 13221666949)) (lf 3691421747) (lf 6376087579) (lf 1148555360443678910)) (node (lf 46730922074131) (lf 1532085) (lf 123710025179297) (lf 3547567)) (node (lf 7969822190145161560200) (lf 8412670172895966150788) (lf 15906726059) (lf 3391869)) (node (lf 55528894275619) (lf 6107619411) (lf 2056439) (lf 138548935098396))) (node (node (node (lf 10268778629) (lf 17046683727) (lf 10268778629) (lf 10268778629)) (lf 12550824083) (lf 53332555767837) (lf 3350935)) (node (lf 117110136283283) (lf 1564735) (lf 106993846205060452603936802) (lf 3424597)) (node (lf 10537312397) (lf 118761216049288) (lf 139104127639725) (lf 1597575)) (node (lf 8412526040113556504708) (lf 121510599237843) (lf 16443416757) (lf 100067638165556))) (node (node (node (lf 647215) (lf 126458870415456) (lf 647215) (lf 647215)) (lf 9002839869819446395028) (lf 139103322218653) (lf 3326231)) (node (lf 30238650343447) (lf 140200551866551) (lf 130307497681061) (lf 3490145)) (node (lf 14966841503) (lf 6241755205) (lf 13503516619794991923246) (lf 17046683655)) (node (lf 12349391012) (lf 103367511432038939215052822) (lf 860249) (lf 12214460470)))) (node (node (node (node (lf 2483101701) (lf 139650460008506) (lf 2483101701) (lf 2483101701)) (lf 1062944631225090188) (lf 14564384981) (lf 8389615709)) (node (lf 1543675923) (lf 12416639129) (lf 140202699612375) (lf 3506485)) (node (lf 10330573015638421454868) (lf 46734412128261) (lf 1108016365720846534) (lf 3424627)) (node (lf 1335331) (lf 1712209) (lf 974899) (lf 100066027552796))) (node (node (node (lf 188423) (lf 14227767375) (lf 188423) (lf 188423)) (lf 3959873587) (lf 14832853203) (lf 1040509)) (node (lf 46731190542357) (lf 16980074669) (lf 123709890896033) (lf 3211591)) (node (lf 50031738724379) (lf 15503909063) (lf 9224444023324234498218) (lf 3359103)) (node (lf 55528894275589) (lf 14698586323) (lf 2056419) (lf 102266124582956))) (node (node (node (lf 1187977) (lf 125358553464916) (lf 1187977) (lf 1187977)) (lf 169328347856916) (lf 68725718491165) (lf 3547567)) (node (lf 117108257235077) (lf 69823216672815) (lf 15772475619) (lf 3408215)) (node (lf 8117288054694580748428) (lf 12175328519692063703106) (lf 139104396091597) (lf 14228185172)) (node (lf 56628540203047) (lf 121510330671253) (lf 974935) (lf 12080242740))) (node (node (node (lf 1433745) (lf 126459138850916) (lf 1433745) (lf 1433745)) (lf 11437512784544503578646) (lf 9298167940976811344076) (lf 3490073)) (node (lf 84023517546408279781031942) (lf 9371806279240076607646) (lf 1062975421309026468) (lf 3391845)) (node (lf 18143888220177) (lf 15906513101) (lf 140203907735783) (lf 98966247473176)) (node (lf 12349374600) (lf 9076798002144061571222) (lf 8389615707) (lf 123157516910646))))) (node (node (node (node (node (lf 1106053) (lf 139650191573046) (lf 1106053) (lf 1106053)) (lf 129204361732267) (lf 53332287348821) (lf 8255266875)) (node (node (lf 1187857) (lf 138553901154406) (lf 1187857) (lf 1187857)) (lf 135802505322663) (lf 9298167940976408625308) (lf 3490077)) (node (lf 118209782161559) (lf 12752191648) (lf 57731273482311) (lf 3359079)) (node (lf 123705863954585) (lf 14832738445) (lf 140203773452463) (lf 13892780056))) (node (node (node (lf 10000343173) (lf 15033172035) (lf 10000343173) (lf 10000343173)) (lf 12819226795) (lf 15101272277) (lf 2089087)) (node (lf 10403094675) (lf 1515673) (lf 9371950412022486253726) (lf 3506487)) (node (lf 119307280490633) (lf 15369609413) (lf 7047274597) (lf 3424633)) (node (lf 15235063971) (lf 15101206673) (lf 679987) (lf 13892812828))) (node (node (node (lf 1368199) (lf 15301640271) (lf 1368199) (lf 1368199)) (lf 12282405043) (lf 9224371956933029675162) (lf 3162371)) (node (lf 46732801187861) (lf 2072749) (lf 1013431976446263456) (lf 3244363)) (node (lf 837756402579759250) (lf 14027366537) (lf 59930162339885) (lf 10469212167)) (node (lf 12148121765) (lf 1744981) (lf 1728691) (lf 117659287601196))) (node (node (node (lf 42334217805837) (lf 123159664394326) (lf 42334217805837) (lf 42334217805837)) (lf 12148170917) (lf 139103053766869) (lf 3211535)) (node (lf 6641530511650192507012) (lf 17114325179) (lf 57731139264581) (lf 3277149)) (node (lf 6375858207) (lf 1794255) (lf 139104127393965) (lf 15301640199)) (node (lf 12282355879) (lf 9003002017000365523092) (lf 17114783975) (lf 125356405981236)))) (node (node (node (node (lf 1204359) (lf 116560715481146) (lf 1204359) (lf 1204359)) (lf 1053944579064422562) (lf 53332287348761) (lf 16980599003)) (node (node (lf 9731940489) (lf 139654889193596) (lf 9731940489) (lf 9731940489)) (lf 9076653869361651925142) (lf 105785658223678075989245982) (lf 3227943)) (node (lf 118209782210711) (lf 811075) (lf 56631493189671) (lf 3441003)) (node (lf 10805813393) (lf 647239) (lf 132507192107217) (lf 125354526933016))) (node (node (node (lf 11074117765) (lf 15436636262) (lf 11074117765) (lf 11074117765)) (lf 16040583343) (lf 1008925627905638552) (lf 140204310388927)) (node (lf 12013723795) (lf 11585104749883086422042) (lf 106389051217826615441096736) (lf 3440955)) (node (lf 7969822190145161576596) (lf 15369543813) (lf 16040960235) (lf 3187075)) (node (lf 1351717) (lf 5839167571) (lf 2007267) (lf 125354795368476))) (node (node (node (lf 1188959098322862084) (lf 1966287) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 12282388643) (lf 51133398294557) (lf 3285391)) (node (lf 117108257235091) (lf 16980025501) (lf 6778806307) (lf 3342675)) (node (lf 10478164982626875818004) (lf 114362498449544) (lf 132507057873069) (lf 12080701492)) (node (lf 15369412773) (lf 12544200349672429731860) (lf 16980549813) (lf 16107536428))) (node (node (node (lf 918828892453707908) (lf 138552827412566) (lf 918828892453707908) (lf 918828892453707908)) (lf 12148056213) (lf 123709890928797) (lf 3358995)) (node (lf 1237015) (lf 17114325167) (lf 13134550210374361710628) (lf 3293535)) (node (lf 12819095707) (lf 1925339) (lf 9298240007367613317292) (lf 1966215)) (node (lf 8486322024707295297670) (lf 103367511432038939215151174) (lf 16577781943) (lf 139650057355316)))) (node (node (node (node (lf 1597603) (lf 126456320278586) (lf 1597603) (lf 1597603)) (lf 11611185293) (lf 5973385241) (lf 17114816699)) (node (lf 14027071633) (lf 12416639157) (lf 140202833862871) (lf 3391797)) (node (lf 7896026205551422750854) (lf 1859779) (lf 131407143526599) (lf 3342703)) (node (lf 15100813465) (lf 1695943) (lf 16175186128) (lf 139648178307096))) (node (node (node (lf 13221798021) (lf 16913031292) (lf 13221798021) (lf 13221798021)) (lf 3959857203) (lf 6107586587) (lf 1148555360443547838)) (node (lf 46731190509587) (lf 1532077) (lf 123710025113761) (lf 3178821)) (node (lf 1269787) (lf 1630279) (lf 16040943843) (lf 3416479)) (node (lf 29140078338053) (lf 5839151123) (lf 2023651) (lf 139648446742556))) (node (node (node (lf 1122437) (lf 17047347326) (lf 1122437) (lf 1122437)) (lf 6863008549520194945170) (lf 68725718556749) (lf 3416479)) (node (lf 86321931657349) (lf 34638576148527) (lf 15504023779) (lf 3490133)) (node (lf 121506572181645) (lf 647245) (lf 139104396091621) (lf 1105999)) (node (lf 1368103) (lf 119311307530437) (lf 2023543) (lf 102266661453876))) (node (node (node (lf 9961593105864873607174) (lf 16107962464) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1499191) (lf 139103053717709) (lf 3375385)) (node (lf 47832447000599) (lf 140200551866543) (lf 130307497435301) (lf 3514795)) (node (lf 8191210140627843104918) (lf 7315497029) (lf 132507192090855) (lf 17046757502)) (node (lf 11141415048) (lf 122610110881991) (lf 206716105719896) (lf 13893025846)))) (node (node (node (node (lf 4630585349) (lf 1597519) (lf 4630585349) (lf 4630585349)) (lf 1433647) (lf 119311441764505) (lf 1711436586065690716)) (node (lf 1812111379) (lf 12416639129) (lf 140202699612319) (lf 3522869)) (node (lf 10330573011789929414664) (lf 55531042021381) (lf 1108016365720846502) (lf 3539315)) (node (lf 2886000675) (lf 15101206733) (lf 1007699) (lf 102265050841116))) (node (node (node (lf 319495) (lf 14228774996) (lf 319495) (lf 319495)) (lf 3691405347) (lf 16846135515) (lf 8523849825)) (node (lf 29138736029701) (lf 1482925) (lf 123709622460577) (lf 3227975)) (node (lf 10404368998033204142098) (lf 8486466157489704943750) (lf 1941613) (lf 3383707)) (node (lf 11611185315) (lf 14295916691) (lf 2056403) (lf 13087637548))) (node (node (node (lf 1253513) (lf 126458065109076) (lf 1253513) (lf 1253513)) (lf 1387137825643986964) (lf 105181121531399715726917660) (lf 3383707)) (node (lf 117110136316053) (lf 11732696719070832476190) (lf 15504007331) (lf 3473751)) (node (lf 4228128799) (lf 1695949) (lf 139104396091565) (lf 14362001415)) (node (lf 10847144907794593103878) (lf 9003002018649834406084) (lf 974903) (lf 13893009460))) (node (node (node (lf 1302663) (lf 16107995236) (lf 1302663) (lf 1302663)) (lf 11437512780695877238806) (lf 8265136760400524181660) (lf 3522841)) (node (lf 100615582834835) (lf 1564857) (lf 1099004218327990436) (lf 3424613)) (node (lf 53328528777241) (lf 14832738501) (lf 132507192058031) (lf 100065759117336)) (node (lf 32438747504683) (lf 9076770979996205891734) (lf 8389615675) (lf 125356540198966))))) (node (node (node (node (node (lf 1204357) (lf 13087752250) (lf 1204357) (lf 1204357)) (lf 129204361715875) (lf 5973401685) (lf 8255135803)) (node (node (lf 1140957193) (lf 139653412798566) (lf 1140957193) (lf 1140957193)) (lf 135802505322647) (lf 1826911) (lf 3522845)) (node (lf 100615985488019) (lf 565315) (lf 57731273482279) (lf 3408231)) (node (lf 15100813471) (lf 15906480269) (lf 8855513644349823500462) (lf 116558433779736))) (node (node (node (lf 11074084997) (lf 15033983072) (lf 11074084997) (lf 11074084997)) (lf 16040452267) (lf 123709622493337) (lf 8523604031)) (node (lf 12013707411) (lf 1531963) (lf 1843297) (lf 3522871)) (node (lf 119309428007049) (lf 13758931077) (lf 7315742763) (lf 3449251)) (node (lf 11476983971) (lf 16174948497) (lf 13651140118577370775602) (lf 116558702215196))) (node (node (node (lf 1630343) (lf 15302516836) (lf 1630343) (lf 1630343)) (lf 12148170915) (lf 1810525) (lf 3195139)) (node (lf 46732801122309) (lf 2072733) (lf 1013430876934635680) (lf 3260747)) (node (lf 981886983952621714) (lf 14564335753) (lf 68726792233005) (lf 10470088732)) (node (lf 11611185285) (lf 51132995625029) (lf 9224480056518695862450) (lf 123156845821996))) (node (node (node (lf 112711552868493) (lf 125358687682646) (lf 112711552868493) (lf 112711552868493)) (lf 12148170901) (lf 121510733455517) (lf 3244303)) (node (lf 7822122132367603810436) (lf 12819292335) (lf 59930430971973) (lf 3211615)) (node (lf 10805829783) (lf 1925327) (lf 9298240007368016167084) (lf 15301927012)) (node (lf 15503581351) (lf 9003002018649834291348) (lf 17114783959) (lf 126455917625396)))) (node (node (node (node (lf 1335431) (lf 117660227125306) (lf 1335431) (lf 1335431)) (lf 1417261) (lf 5973401625) (lf 16980598971)) (node (lf 14026940557) (lf 9076626847213796245654) (lf 123710025195735) (lf 3309863)) (node (lf 6715326495144419672198) (lf 1614019) (lf 108203214782563847118798918) (lf 3211631)) (node (lf 15100813469) (lf 778319) (lf 132507124990160) (lf 126454038577176))) (node (node (node (lf 13221601413) (lf 1966147) (lf 13221601413) (lf 13221601413)) (lf 1071961176664260774) (lf 6376104027) (lf 140203773386943)) (node (lf 1220629) (lf 12819325099) (lf 123710025212113) (lf 3277119)) (node (lf 7969822186296669536392) (lf 125908377247941) (lf 15906726115) (lf 3219847)) (node (lf 29140078338083) (lf 6107603027) (lf 2007251) (lf 126454307012636))) (node (node (node (lf 9731907717) (lf 16912449615) (lf 9731907717) (lf 9731907717)) (lf 12282388627) (lf 68725718605853) (lf 3318163)) (node (lf 99516339626131) (lf 16979959965) (lf 7181492323) (lf 3375445)) (node (lf 10478164982626875768844) (lf 118760544960648) (lf 139104127639781) (lf 12214919222)) (node (lf 15369281669) (lf 12544182333624451366932) (lf 16443547861) (lf 138550008840236))) (node (node (node (lf 647185) (lf 139652339056726) (lf 647185) (lf 647185)) (lf 16443154597) (lf 139103322218701) (lf 3162391)) (node (lf 30238247673875) (lf 17114325151) (lf 13134568224772871192612) (lf 3318163)) (node (lf 12819095703) (lf 1053962173398220994) (lf 1957999) (lf 16912449543)) (node (lf 11208532105) (lf 103367511432038939215151126) (lf 16577650871) (lf 102266795671606)))) (node (node (node (node (lf 873787397950718084) (lf 16107651130) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906218149) (lf 6510288921) (lf 16846250171)) (node (lf 936836693155217544) (lf 12416639157) (lf 123710025162911) (lf 3424565)) (node (lf 1253401) (lf 1613893) (lf 135805726941383) (lf 3482023)) (node (lf 15100813457) (lf 1827023) (lf 16175169744) (lf 94568469331996))) (node (node (node (lf 1105927) (lf 17046683715) (lf 1105927) (lf 1105927)) (lf 3557187619) (lf 104576584825608357357961242) (lf 1148555359906676926)) (node (lf 46732801122323) (lf 1532061) (lf 123709890961617) (lf 3195205)) (node (lf 32437673631771) (lf 12027664488512300269574) (lf 16846282987) (lf 3441021)) (node (lf 55528894341157) (lf 102157552558725185994768402) (lf 2023635) (lf 98967589650476))) (node (node (node (lf 10268844169) (lf 117661971955796) (lf 10268844169) (lf 10268844169)) (lf 1482805) (lf 51132995575837) (lf 3449251)) (node (lf 99516339658901) (lf 34638576148511) (lf 15772459235) (lf 3539285)) (node (lf 14832345237) (lf 745551) (lf 132507057823949) (lf 1695879)) (node (lf 30239724199971) (lf 121510330785941) (lf 1040503) (lf 12080144436))) (node (node (node (lf 1187975) (lf 138553498501216) (lf 1187975) (lf 1187975)) (lf 34638307581975) (lf 121510330736797) (lf 3408153)) (node (lf 47832447049751) (lf 140200551833775) (lf 1099008066820260036) (lf 3228003)) (node (lf 1318945) (lf 14027432133) (lf 140203907735787) (lf 85772107743256)) (node (lf 101166211170440) (lf 9076798002144061571270) (lf 2056315) (lf 116560447045686)))) (node (node (node (node (lf 2483200005) (lf 14228676692) (lf 2483200005) (lf 2483200005)) (lf 3154468903) (lf 15101272279) (lf 16980549869)) (node (lf 1812127763) (lf 1515701) (lf 140202699579551) (lf 3359031)) (node (lf 10330573015638421438472) (lf 11953868503918561476612) (lf 1071983720075411622) (lf 3252619)) (node (lf 6644129827) (lf 16174948557) (lf 1007667) (lf 10469531676))) (node (node (node (lf 581639) (lf 14362001487) (lf 581639) (lf 581639)) (lf 3691405331) (lf 14832853147) (lf 1040481)) (node (lf 46730922074117) (lf 1482909) (lf 1013431976714764496) (lf 3260743)) (node (lf 10404369013426501148690) (lf 13356277897) (lf 59930565189677) (lf 3277185)) (node (lf 12148056227) (lf 14698602707) (lf 2056371) (lf 11543371820))) (node (node (node (lf 1155085) (lf 16107864148) (lf 1155085) (lf 1155085)) (lf 1387137825643986964) (lf 123709890978005) (lf 3178761)) (node (lf 99516339626117) (lf 12819325111) (lf 15772442787) (lf 3490135)) (node (lf 2080595991) (lf 1679555) (lf 132507057627309) (lf 14362402902)) (node (lf 11745419427) (lf 8117540287063797563540) (lf 8523800631) (lf 116560312827956))) (node (node (node (lf 1433735) (lf 138553766936676) (lf 1433735) (lf 1433735)) (lf 101717107859607) (lf 9298167940976811344028) (lf 3195163)) (node (lf 118207768879251) (lf 1564833) (lf 9003074083391570215076) (lf 3457381)) (node (lf 10625756950164884652048) (lf 15906480325) (lf 140203907735727) (lf 102264782405656)) (node (lf 58827026571307) (lf 9076798002144061472918) (lf 8523833451) (lf 126456051843126))))) (node (node (node (node (node (lf 1335429) (lf 12482895930) (lf 1335429) (lf 1335429)) (lf 837765199746654370) (lf 48934106603545) (lf 17114833147)) (node (node (lf 2214731785) (lf 16913399932) (lf 2214731785) (lf 2214731785)) (lf 7010591510958326464662) (lf 105784551419033653416149022) (lf 3178785)) (node (lf 118208171532435) (lf 581699) (lf 61029942616103) (lf 3457383)) (node (lf 10805813401) (lf 8707854109071898083468) (lf 9372026984762365821102) (lf 117657945423896))) (node (node (node (lf 13221568645) (lf 15301640259) (lf 13221568645) (lf 13221568645)) (lf 12819226791) (lf 14564368537) (lf 115457101795695841518534718)) (node (lf 14161191059) (lf 11585104751532957909034) (lf 53332690051105) (lf 3359035)) (node (lf 6789122479188201341064) (lf 15369674949) (lf 7181459499) (lf 3506553)) (node (lf 12013854883) (lf 132506252353681) (lf 2023669) (lf 117658213859356))) (node (node (node (lf 1122313) (lf 15435874383) (lf 1122313) (lf 1122313)) (lf 12148170899) (lf 53332555817045) (lf 3227907)) (node (lf 86321931657363) (lf 12148121757) (lf 6913040483) (lf 3342667)) (node (lf 1286173) (lf 118761216065732) (lf 132507057873125) (lf 11543830572)) (node (lf 15369347237) (lf 46734814781461) (lf 16980549861) (lf 125355869110316))) (node (node (node (lf 112711552966797) (lf 126458199326806) (lf 112711552966797) (lf 112711552966797)) (lf 99517816152213) (lf 123709890928845) (lf 3260687)) (node (lf 7822230218758660702340) (lf 12819292319) (lf 13134568226422340206660) (lf 3244383)) (node (lf 14966595743) (lf 1794243) (lf 8855504637150434525356) (lf 15436144742)) (node (lf 15503646887) (lf 1761367) (lf 17114783927) (lf 16107601972)))) (node (node (node (node (lf 1335443) (lf 123157785346106) (lf 1335443) (lf 1335443)) (lf 59926403964965) (lf 6510288981) (lf 17114816747)) (node (lf 10805715081) (lf 9076653869361651826838) (lf 140202833862875) (lf 3457325)) (node (lf 7895918115861830975622) (lf 1630403) (lf 108203214782563847118798886) (lf 3244399)) (node (lf 10805780625) (lf 909391) (lf 16175186156) (lf 16107372568))) (node (node (node (lf 11074183301) (lf 1966275) (lf 11074183301) (lf 11074183301)) (lf 1466419) (lf 6241869851) (lf 1148555360443678942)) (node (lf 29138736029715) (lf 9224227823600260169882) (lf 123710025212065) (lf 3350935)) (node (lf 7969822190145161576584) (lf 125908377182341) (lf 16846266603) (lf 3375485)) (node (lf 55528357404707) (lf 5704933395) (lf 2007219) (lf 16107405340))) (node (node (node (lf 10268778629) (lf 16913129596) (lf 10268778629) (lf 10268778629)) (lf 12550824099) (lf 68725987057749) (lf 3326211)) (node (lf 117108525670547) (lf 1135009372759752860) (lf 6913024035) (lf 3391829)) (node (lf 10805813397) (lf 118761216065672) (lf 130307900350637) (lf 12483354682)) (node (lf 125906229436549) (lf 12544200349672429617172) (lf 16443547829) (lf 139649520484396))) (node (node (node (lf 647199) (lf 125359358771296) (lf 647199) (lf 647199)) (lf 16443154581) (lf 123709890863261) (lf 3293463)) (node (lf 47830433718291) (lf 105015911309487) (lf 13134568226422339960868) (lf 3408225)) (node (lf 14966579351) (lf 1679437) (lf 61030076833839) (lf 16912539772)) (node (lf 101166211170440) (lf 103367511405016791359471638) (lf 1144050110474928310) (lf 13087719478)))) (node (node (node (node (lf 1089541) (lf 138550948364346) (lf 1089541) (lf 1089541)) (lf 15906218125) (lf 123709622509781) (lf 2072701)) (node (lf 1204243) (lf 1515703) (lf 140202833862815) (lf 3473717)) (node (lf 84628054144109948558278664) (lf 55531042086981) (lf 131407143297191) (lf 3359091)) (node (lf 8264866511433774596240) (lf 1958095) (lf 974931) (lf 98966515908636))) (node (node (node (lf 73735) (lf 17047249022) (lf 73735) (lf 73735)) (lf 3557187603) (lf 14967087323) (lf 1148553160883421374)) (node (lf 29139004497941) (lf 2072763) (lf 123709890961569) (lf 3227973)) (node (lf 32437539397651) (lf 12027736546106338197510) (lf 16040943787) (lf 3539325)) (node (lf 55528357404677) (lf 14430150867) (lf 2023603) (lf 100067101294636))) (node (node (node (lf 10268844169) (lf 123159530176596) (lf 10268844169) (lf 10268844169)) (lf 169328347856932) (lf 68725718556701) (lf 3514795)) (node (lf 99516071190661) (lf 69823216705591) (lf 15369789603) (lf 3359063)) (node (lf 14832345229) (lf 876623) (lf 132507057823917) (lf 14227767303)) (node (lf 56628540137507) (lf 121510599237829) (lf 974951) (lf 13087703092))) (node (node (node (lf 1302673) (lf 139653010145376) (lf 1302673) (lf 1302673)) (lf 11437512784544503578662) (lf 139103053717661) (lf 3473689)) (node (lf 84023517438318590189256710) (lf 140200551833759) (lf 1099008066820260004) (lf 3375461)) (node (lf 18144022470681) (lf 14832771277) (lf 132507192090799) (lf 94568200896536)) (node (lf 12349390984) (lf 8191327264458147414166) (lf 8523849851) (lf 117659958689846)))) (node (node (node (node (lf 4630683653) (lf 14362001475) (lf 4630683653) (lf 4630683653)) (lf 4228243495) (lf 123709622509721) (lf 16980484317)) (node (lf 82814444134824463330082835) (lf 12416622745) (lf 8265145767599913156766) (lf 3408183)) (node (lf 88520954929301) (lf 11953940561512599404548) (lf 1108012517094375590) (lf 3375481)) (node (lf 11208532131) (lf 132506252353741) (lf 811091) (lf 13087506460))) (node (node (node (lf 1122439) (lf 15033172047) (lf 1122439) (lf 1122439)) (lf 3959840803) (lf 14967070931) (lf 1024097)) (node (lf 46732801155093) (lf 2072757) (lf 1013431976714764448) (lf 3342663)) (node (lf 120407060603027) (lf 14564335815) (lf 68726792478765) (lf 3342721)) (node (lf 15369281699) (lf 14430134419) (lf 1859795) (lf 13892943916))) (node (node (node (lf 24740957921293) (lf 138552693194836) (lf 24740957921293) (lf 24740957921293)) (lf 169328347742228) (lf 139103322218715) (lf 3211529)) (node (lf 117108525670533) (lf 12819325103) (lf 8634112179769926238370) (lf 3539287)) (node (lf 6375596059) (lf 1794253) (lf 139104127590605) (lf 15033171975)) (node (lf 12282290339) (lf 9003002018649834406036) (lf 7986798647) (lf 117659824472116))) (node (node (node (lf 1433759) (lf 139653278580836) (lf 1433759) (lf 1433759)) (lf 105015642841255) (lf 9298167940976811278492) (lf 3277083)) (node (lf 100615985504407) (lf 12819308705) (lf 1099008066820014244) (lf 3506533)) (node (lf 10805829789) (lf 13758931085) (lf 140203773485287) (lf 13087473688)) (node (lf 32438613270563) (lf 9076798001593970114710) (lf 8523833435) (lf 16107618358))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21ec446c5231101 0x224619383da911f 0x224e42a840910ad 0x225620484150f0d) (w 0x7da1b4c3690029 0x18441b6489783ce 0x1ccc34948998c1e 0x20244ec7211137)) (q (w 0x1ccc390489f85da 0x4328864e9143 0x228e1d385928c9f 0x7aa32ac6550d29) (w 0x22960fb81f9033e 0x229e1d381950985 0x1882454c36b0901 0x1c7436148ab88d2))) (q (q (w 0x22b600083590c8e 0xdb2457c5530b1d 0x1b3a458c45f08da 0xddc2ca48b38e66) (w 0x118c239836c916b 0x22e61188258916f 0x1c84329869304b1 0x1c5437e48bb8be6)) (q (w 0x191a45ec6970dfb 0x198a323c0010c92 0x403986450e5a 0x7e404885948c93) (w 0x230639d869c917f 0x1bdc381c73b0e05 0x2316460871e9187 0x1cc2463c3a70981)))) (q (q (q (w 0x119c1b647318e66 0x8cc12c48c988ba 0x233632b86d29197 0x964467c6550e69) (w 0x18ca468c2330c36 0x1540fb48d385d2 0x20402a88a491ab 0x1ca2452c2a305da)) (q (w 0x235e34d85f30cb2 0x20246cc53b0c35 0x23760c288db832a 0x95a46fc1a503d5) (w 0x63c04048e1836a 0x194433448e38302 0x1cac32e465180e6 0x19a6039804b0cc2))) (q (q (w 0xc0a472c1810605 0x1c5c2d248e391c6 0x23a617488a491cf 0xf7a471c2a311c6) (w 0x1a62475c0cb0776 0x1ccc33a48ed919a 0x46c478c69311df 0x9ec28483ee91e7)) (q (w 0x23de1db83f491eb 0xdb247cc6590d35 0xfe247dc46f08c2 0x134c28d48fd876e) (w 0x1c8e392872291ff 0x1a9239cc73b0e71 0xedc1fd46a58cb2 0x1bc637986f09203))))) (q (q (q (q (w 0xf7a481c46907bd 0xf4c27d490588d6 0x5b408743d38b7e 0x11fa483c289051a) (w 0x1cb4360490986d6 0x242e03983590cc6 0x243634e873b0ce5 0x217a336c72b0cd9)) (q (w 0xf3a487c5cb0ba2 0x64c0974911881e 0x1d3c00a49138852 0x1c9437d4915900a) (w 0x245e06580148df7 0x20248cc3a10989 0xf6a48dc7591076 0x148c275491d8b7e))) (q (q (w 0xe841a7491f898e 0x207640e80149243 0x7ba491c8b30e41 0x114448849258546) (w 0x109c065812c9223 0x19f6396867c924f 0x186a494c3390a3d 0x17941fc492b88ae)) (q (w 0x24be1d08594925b 0xeac1e649318aae 0x245c1f04933880a 0x245e2e685bf09ae) (w 0x19ba094c1930251 0xee41ef464d8c9a 0x7dc0cf81d08cdf 0x1ccc37c493583f2)))) (q (q (q (w 0x1be645086f8926f 0x1a12347c7150d1d 0x78c0fb46858cb2 0x24e617282869143) (w 0x24ee0ef824b050d 0xb9449ec5b7051d 0x20249cc1e31272 0x8c413b493f85c2)) (q (w 0x22f427549418bb6 0xc34187834c917b 0x179c3184943802a 0x8c412d494585d2) (w 0x252647c825a928f 0x252e0ef824b0519 0x17344a6c32709f5 0x25460e181f8929f))) (q (q (w 0x254e19c85e907f5 0x1af24aac613055d 0x171c31046bd8e22 0x15e431849578c0e) (w 0x256e303862092b3 0x7d24aec57d0101 0xdec310495f83ce 0x156c2ca496186fa)) (q (w 0x25962a984f692c7 0xf324b3c8ed04b9 0x78c040496991da 0x25b616e828a92d7) (w 0x25be0fb819f03f1 0x131244fc2eb113d 0xdb24b8c3a10852 0x13124b9c6090c16)))))) (q (q (q (q (q (w 0x16fc1ef49758736 0x24fe16f893e92ef 0x18ca4bcc5bb07f1 0xa2a4bdc4930bca) (w 0x195c341497d8bce 0x25fe36083588d07 0xffa4c0c4d709ed 0xc9c27a49838672)) (q (w 0x261e11381f6930b 0x9e24c4c18d0605 0x1b424c5c5dd05ae 0x263639a86d18e4a) (w 0x164a4c7c22903ed 0x180415349918afa 0x26561d583ec9327 0xce44a985bf0a3d))) (q (q (w 0x5ae0b58142932f 0x1e924ccc4c709d1 0x64c23387750826 0x10041cf84c3097a) (w 0x26761d384c29337 0x15f417688a70101 0x266c44c862f0c66 0x10043d1879f0e8a)) (q (w 0x229e2f284930f5e 0x18844cdc55906d9 0xb8c0b588b70886 0x18bc31980fd0aea) (w 0x17943d1879f07f2 0x5ae30383b70b92 0x22dc1b6896107b5 0xe94040499f8b92)))) (q (q (q (w 0x18c417585911343 0x12644cf85490aea 0xedc303816b093a 0x1e943d787b10eea) (w 0x1ea4207863f082a 0x1e7c3a285e5114e 0x266a0b5c4010f46 0x172423486210a92)) (q (w 0x266e1518302914f 0x23244cfc5750b25 0x1e7c1d08193098a 0x1dd420087af0f46) (w 0x1ea420287a5081a 0x17cc0b587a70812 0x23261d087ae82d7 0x268e1d081930985))) (q (q (w 0x269620084130eea 0x1e9423483a10979 0xdb24d2c401134a 0x15242ca49a78c12) (w 0x64c26288b11353 0xe8420087a30f3e 0x229c19089a69357 0x11a41db848d07b6)) (q (w 0x10343d287a70b92 0x26944d587750826 0x18e43d487af0f62 0x10040b587b30c7a) (w 0x5ae3d1879f0be6 0x1ebc2bc82e90c6d 0x17543d985d30926 0x17643d385d70f5a))))) (q (q (q (q (w 0x229e0b585db0f32 0xba44acc60712b1 0x1ea431f87b10f5e 0x1ecc3d68799114e) (w 0x174c2ea85d70bb6 0xba4318416b82d6 0x26961d28592914f 0x1d1417582ed0102)) (q (w 0x22bc3d549a78f46 0x18c42f187ad0a46 0xc5449948af934e 0x195c27a87a70da6) (w 0x18cc34c85b30bca 0x8cc21b82ed04b2 0x1e5c1b68081017e 0xddc1d287a50f36))) (q (q (w 0x165445b82b7057e 0x154c2e387750c42 0x1eb429187ab11c6 0x22bc2bc857d0aea) (w 0x22be3d1879f0e8a 0x22bc45bc63d0f65 0x181c45b48af82d6 0x16e431848af915e)) (q (w 0x238e31f87b0916f 0xca41a648af915e 0x3641f0405180a2 0x26ae0f3851e934f) (w 0x13d2457c8af0f5d 0x26be2a389ad89aa 0x1eba4d8c3b907b5 0x15242c649b38ae6)))) (q (q (q (w 0x18e43d787b1136b 0x26cc28c85e30f66 0x151c2ca49b789b2 0x1eb429187af0f56) (w 0x1ea4464816b136e 0x59c46d48c9915e 0x1ec445884bd098a 0x15ec2bc87b30c72)) (q (w 0x236e3d1879f0e8a 0x1ea43d783a10b26 0x130a4dbc8c9115e 0x15f42478081030a) (w 0x154c3d886390f66 0x1641b685930b2a 0xe841a3834f0646 0x1eb429187af0f56))) (q (q (w 0x1e7c3a288c9136e 0x5ac45787a90f46 0x6140ca895c936f 0x18e426187b312bb) (w 0x154c1b687b1091a 0xcec29187ab0aaa 0x165429588db0f5a 0x1e8c3cf87450b26)) (q (w 0x26e62ba89b491b7 0x22bc3d483a111b5 0x81a46dc9b702d6 0x7840f282e3038e) (w 0x146c318853909ee 0x181c269857f0a9a 0x236c3d749b78b8e 0xd2c28b81f291b7))))))) (q (q (q (q (q (q (w 0x254035802d0056 0x1244258808100b2 0x13024ddc7a30e8a 0x15641b689bb11ba) (w 0x258c2c985950af6 0x22c43a285230f5a 0x26ee1d0879f0f46 0x182c27a832306d9)) (q (w 0x171c2a986210b72 0x22c43d789bb0f56 0x1ea446d87a30f3e 0x1eba4ddc16b115e) (w 0xcfc19d89b3136a 0x1e7c3a289bb1192 0x1ea446d841d0f46 0xbb431848c9915e))) (q (q (w 0x18e44cf87b29367 0x23243d887af0742 0x164a4cfc8af0f52 0x3c10449b58af2) (w 0xb3c0b982af0222 0x10f42db85e7053a 0xbb426086330606 0x1aa088c48f030a)) (q (w 0x16404a834b0656 0x22640888081032a 0x24c42ca855506da 0xcec29187ab1322) (w 0xe844cf89b50f5a 0x1ec431c87af0f66 0x236c20e84291192 0x5ac3d1879f0e8a)))) (q (q (q (w 0x1ec20b5c8af0f52 0x4041fc48af8c72 0x236e249862e9193 0x17340e6832f09f5) (w 0x2536269894c933f 0xf6a4ddc3b907c5 0x1c4435649bd865a 0x63c4cd46ad8cce)) (q (w 0x270639d86d6937f 0x26ea4e1c0bf04bd 0x227412b49bb88c6 0xa324e3c16b138b) (w 0xcac27d49c98206 0x135445886209397 0x19e2458c5c70b72 0x69410546798de6))) (q (q (w 0x10641ed41a58442 0x82e2dd85a90642 0x8861ac864b0d89 0x21fa325c1df0511) (w 0x24cc271831509ea 0x1c8436985a50be6 0x196c32986570e2e 0x96434886930d32)) (q (w 0x17642fa85b90b52 0x7ba32dc3ab080a 0xe742ca46c58242 0x2064119865a8e2f) (w 0x222232dc6070c1a 0x214c4b9865b0ab2 0x1eca32dc607106e 0x196c06189cd858a))))) (q (q (q (q (w 0xc8c27a465b8c0e 0x27462ac8594939f 0xd424e9c39b1112 0x24444448315073a) (w 0x108402d89d310ee 0x1b4c41b885312e6 0x8cc12c86990cae 0x183440c87b30186)) (q (w 0x181c3f5865b10da 0x21fc2ac89ce8caf 0x104c2f985231112 0x16a42eb86570f26) (w 0x20dc42989730b72 0x96434986530e42 0x20643d980c30466 0x183630387eb0c1a))) (q (q (w 0x161c329c5590e2d 0x16c428f85190452 0x214c4b986090b72 0x21b419c8607106e) (w 0x183444286070cb6 0xf322c3c6070fd6 0x175c442460d817e 0x161e16285868caf)) (q (w 0xa2a32dc315079d 0x129c08c49d38206 0x275608183fa894f 0x1b3a4ebc3ab0791) (w 0x1b0c1ac48ef91de 0x276e2ed880293b3 0xf2a2c3c2bf0b0d 0x17641d585f31246)))) (q (q (q (w 0x27760f382889247 0x4b24efc71f0be5 0x27142f949e18206 0x278e2ca8888938b) (w 0x27124f2c2d10605 0x131c28649e7836a 0x27ae14b889693d3 0x20dc4b986531111)) (q (w 0x4724b9c60710a6 0x198c03949ed91e2 0x196632c867a8cc7 0x19ee07985e104f1) (w 0xf2a483c1df120d 0xf2a4c6c61b131a 0x3b432449ef8b46 0x8c412b49f181e2))) (q (q (w 0x27d62cd83ca93e7 0x133e26684cf1159 0xa224fbc05b0699 0x16b41f249f98b62) (w 0x2fc08e43dd87ba 0x9c42e183e087cb 0xd041ff49fb8ba2 0x118c221434187f2)) (q (w 0x27fe05b825893fb 0x9ea500c5b507b5 0x23c412c4a038462 0x104405f8a05823a) (w 0x1b1e3638358940f 0xf2a504c0b71409 0x278a505c25911da 0x278e2fd861b0a76)))))) (q (q (q (q (q (w 0x188249cc2971271 0x136c2e24a0d8ab2 0x15e428c4a0f8bc6 0x16c0fb4a118bc6) (w 0x285638e86b69427 0x190e39586430001 0x26ae2d385ab1355 0x7da50bc23304b9)) (q (w 0x15ec28d4a1980b2 0x286e2d385ab03ca 0x28762e381cd09ed 0x162229bc5370411) (w 0xd4250fc4d309aa 0xf941e78047062a 0x1ccc37986750da6 0x5d405f86930d32))) (q (q (w 0x201444c4a218986 0x13dc3fd4a238c26 0x28962d985a70bce 0xbb4513c74f0101) (w 0x18bc319857d05c6 0xc0a512ca23144a 0x200c49f8a29852e 0x12b451287731032)) (q (w 0xe441d384b9073e 0x26544344a258b2a 0xa2c242849301d6 0x184c2f382970c66) (w 0x20543ff888905ba 0x1cec36b8639144a 0x26341e5853b0d9a 0x168c11881ab036a)))) (q (q (q (w 0x232c11785990b3a 0x1b5e222825904be 0x12b4249859510d1 0x104c20e8a20944b) (w 0x46c07583f89443 0x1adc18f801b083a 0xd642f286c30e3a 0x2894497884910d2)) (q (w 0x1ade05f8413060a 0xeac43683a11441 0x1a6437986d30796 0x1b0e2098445017e) (w 0x222436184ad0b29 0x15042a2853f0d6e 0xeb430d86390a76 0xf2c1d4859b0756))) (q (q (w 0x19d439a86d3079e 0x1a6439987250de6 0x111436b86930d2a 0x282a2a2c0bf0826) (w 0x11e235bc5990b2e 0x268223cc499116a 0x226431982eb05da 0x179423c859506ee)) (q (w 0xeac30d88630a76 0x1cd436983cb0b36 0x1a5434c87250de6 0x1d8441283c30c2e) (w 0x111431c88771082 0xad40b7819688f3 0x18cc45f828b0606 0x184c29d85e7052e))))) (q (q (q (q (w 0x203c4c687f905ba 0x16742d182310356 0x96412f88cb045e 0x21cc31c887708f2) (w 0x2fc2a284450c7e 0x127a23cc1150826 0x40c07f8633086e 0x179c144828f0b7a)) (q (w 0x78c47280808a8b 0xa8c17489bf0a8a 0x120c1af847c8a8b 0x120e0c3830288fb) (w 0xa8c30b83c308fa 0x186c10789f28d87 0x1aac39a8691054e 0x1a8434e87250e76))) (q (q (w 0x55409380eb04f2 0x203c04085fb00aa 0xb4417182eb05da 0x1fe42ed82310d86) (w 0x1d8422282a30a8a 0xf0c23e81871082 0x151623c87890c2e 0x1a760f285830a35)) (q (w 0xfba355c54110f5 0x16ac27c46c38756 0xb8c18144f989fe 0xe5c1c8859289ff) (w 0x4c419f80949083 0x229402a84d31422 0xbb417482eb0102 0xcfe42082a30606)))) (q (q (q (w 0x2296020803f024d 0xa8c0aa8157067e 0x151631f8544867f 0x2292454c3611151) (w 0xbb4167808102aa 0xa8c18182e305d6 0xdb42308110914b 0x18cc2f285950702)) (q (w 0x226423782ce8223 0x20408888b58c26 0x18d2088c57d0aea 0x44431ac6370b62) (w 0x125c4c880808223 0x15d41b641118222 0x10dc2ca85930702 0x7ca31bc7830efe))) (q (q (w 0x16410488df037e 0x10f42db82cf055e 0xdb42b4863308c2 0x15d42ca83811132) (w 0x44403c86350af2 0x1d043bf820d04aa 0x30c36b41118f06 0x118435887750d36)) (q (w 0x15d430d836d0e6e 0x16542c9853b0702 0x23742fd84c30802 0x44417182eb0efa) (w 0x1dfc3a087830c6e 0x4461d084450c2e 0x15a2104c0550129 0xe5c1b28591067e)))))))) (q (q (q (q (q (q (q (w 0x11bc0ab8209114a 0xa8c18182e3059e 0x9541d081110326 0x151423c820d0c2e) (w 0x82442588a48223 0xc0c17182cf02ae 0x185c12a81930546 0x125c3ae8080867f)) (q (w 0x101426183950926 0x20bc1b643658802 0x1514106833e88df 0x44423c878f0222) (w 0x18de44f8632867f 0x1b5e25c83911149 0x4c41718155059d 0xa8c36b8055137e))) (q (q (w 0x185c12a84b50972 0x11e419f878f041a 0x202088c1110a8a 0x161219fc2f505ee) (w 0x16f429a828903ce 0x179c31a8633072e 0x1b5e17483028a6b 0xc0a452c29b0326)) (q (w 0x22d431948df895e 0x1e0c174829711be 0x4442f388a50efe 0x11e4106861704aa) (w 0xc3c1a341118a8a 0x12b42c84545861a 0x229615a87988f07 0xddc1d188990c6d)))) (q (q (q (w 0x18de2f284930986 0x289617382e50101 0x28ae1bd8377068d 0xfd232bc5d50cad) (w 0x2222516c439086e 0x28c60888a2f8c72 0x11f2519c02f01d1 0xb3a51ac1870326)) (q (w 0x14ac1b64a3785ba 0x28e62c985950702 0x28e251dc1e30511 0x82251ec4c3086e) (w 0xb3c0408157074e 0x64c16e82e505ce 0x163c39a88d882af 0xbe4350822b0e4a))) (q (q (w 0x4ac075816d04f2 0x28e440c84b50bf6 0x111423082b502aa 0xc0c168883710a6) (w 0x1aa0aac8030326 0x8240fc83830056 0xb3c49f8055074e 0xa8c181815702aa)) (q (w 0x185c42987730326 0x55c40185db0462 0x1e4c0c982a30606 0x18e443b88530ee6) (w 0x83430b82550c7e 0xa2407f896a82ab 0x118451c41578516 0x23661d583ca8d43))))) (q (q (q (q (w 0x11e408881551461 0x55607e83f88223 0xf1e2cf83c709d5 0x24c423cc2c108f9) (w 0x169c0e384f69263 0x226444f86330b66 0x212c25683770746 0x18ca4b5c76b105e)) (q (w 0x1794249841d12f2 0x1e3c51a863692f3 0x1004202841310d2 0x1dac417884b0786) (w 0x2fc51082589463 0x107431b81930f1e 0x222411884450926 0x212c31f88730c72))) (q (q (w 0x962510c76b105e 0x28fe36986f30d32 0x29061d582311415 0x290e06182c10f5d) (w 0x21cc51884451482 0x24c451088691112 0x185c1e1863f0c72 0x26342fd8814948b)) (q (w 0x1ebc11280c3055e 0x178c21e84610b0a 0x18d41b683ab0b6e 0x14ec2a788690c66) (w 0x25ac31b8899113e 0x12d425683770746 0x1dac5188a450972 0x2224439884b105e)))) (q (q (q (w 0x11141e186171262 0x28822a7c6390c7e 0x21a420e86370972 0x1dac5188a431482) (w 0x2224439884b105e 0x18e431f84450c2e 0x227c2be86348973 0x2266257819511ba)) (q (w 0xf3c2cd84e50c35 0x1cd436985f30796 0x1ccc39286f30e42 0x96434986950d32) (w 0x18da369c2310bb6 0x30c3694637883a 0xe8435087a68da7 0x15d42a585908d43))) (q (q (w 0x28861d08a3892d7 0x118426184290ee9 0x290405f8a21086e 0x1b4c1d086370d42) (w 0x252350c899088a 0xb043cf4a3180b2 0x1a8622286d30d42 0x1a843a888fb0e89)) (q (w 0x25ac22286d31082 0x30c50546a18742 0xeac47d87ab1483 0x211444c863710ca) (w 0x111435088290eca 0xe844b5854f0462 0xe8444c8a3c8d43 0x1d0451a8364947b)))))) (q (q (q (q (q (w 0x104c1e1807500fa 0x130c249882086cb 0x28f61d08899147a 0x28f2521c1470901) (w 0x1a84200840506ca 0xd9630b88410742 0x1e4a350c8371441 0x1ecc0c986d30826)) (q (w 0x111421b84610986 0x10043694a218c72 0x1a842308a210f66 0xe84420836510fe) (w 0x11e42a78639088a 0xd961e186170972 0x11843df87bb1471 0x29043ca44798742))) (q (q (w 0x1f0c1d5840508f2 0x1f143e588990c6e 0x1f3c3dd87470f7e 0x444222823106ca) (w 0x17ca1b2c6390c7e 0x1c844da87fd0a46 0x30c1e586cf0e66 0x1e642ec83ab080a)) (q (w 0x1fec31b88fb0fee 0x24c444c83a112d6 0x1fbc3a687f30ff2 0xd943db87ff1006) (w 0xf0c30b863f0c72 0x1e6a1b2c111088a 0xcc223cc80511f6 0x151451c4331861a)))) (q (q (q (w 0x17642ed87f68973 0x153e199834a8a8b 0x1a86207840510c5 0x1b4e20784130f11) (w 0x2842498c5d513b5 0x199a45bc579116e 0x1ab403946678e22 0xd8c24042db85b6)) (q (w 0x16d41fe435b86b6 0x18dc406436387ee 0x244a1fbc74f100a 0x130a1fec041007e) (w 0x18c21c8c3950722 0x71c27c46378afe 0x17a447f46ad8aae 0x198439586868e23))) (q (q (w 0x15e42c7466180e6 0x1cae0e981f68d0f 0x1652402c055024d 0x18e43e749db874e) (w 0x28861d385909423 0x18c251ec55709f1 0x16c0984a458aea 0x289e4048a26948f)) (q (w 0x1642524c57d0b21 0x225c1048589042e 0xb941748299074e 0x22a423e8a2f00aa) (w 0x185c1e18a3506b6 0x3a409348a985d2 0x2c0208003007e 0xd6c4548a2481d3))))) (q (q (q (q (w 0x185c51a829901d2 0xa6418182550786 0x3a630b83c3146a 0x1a54392873513c5) (w 0x289405f83a71196 0x28bc3b987931032 0x111416e82e90c72 0x185c1e1835b08fa)) (q (w 0x22a62de82888d2b 0x14d629a863303c6 0x10c3b985e70521 0x27bc12c49e38082) (w 0x1a6c367c6cf13df 0x1ca439086b10e66 0x1a4e34986ce8d37 0x1ac621d84370c65))) (q (q (w 0x1b3e07486951451 0x3ac39986750231 0x104c05f89390d26 0x5d43b9879311ba) (w 0xa240f188dc8d27 0x179c31985bd13c6 0x1b3c25782970d26 0x111407486950c72)) (q (w 0x185c1e1835b08fa 0xd6e2de863281d3 0x1a4e2f6810b0515 0x3a61b282c101d1) (w 0x23ea367c2e91421 0x179c45a87cb148a 0x18e431f87cf0f8a 0x1efc3dd861704aa)))) (q (q (q (w 0x28dc18146cf8d9e 0x28e245aca350532 0x1f2c358848106ee 0x1a5431c87cf0bce) (w 0xf0c30b8255116a 0x120636787bf0f76 0x4c41c1802900d5 0x120234ac0550412)) (q (w 0x3a6088836501d2 0x15c4360872d0e19 0x1cec473411186b2 0xe8420e84bc86b3) (w 0x42414543658926 0x1b062d084e88903 0x1a9a367c5b90a35 0xaa434886a78e76))) (q (q (w 0x22d602681ee8e1b 0x1c4a000c6450001 0x1ca322c6710d5e 0xce44fb46678cce) (w 0xeac07983ec8ce3 0x17a419c85188e27 0x23ee24984be91cf 0x2024f1c4c70a1d)) (q (w 0x89429b49f78746 0x16261cb85888a6f 0x127a19dc30f0675 0xe54251449f872a) (w 0x137e18984de8947 0x224a250c3950941 0x10c0f546a18d42 0x16161cb858483d7))))))) (q (q (q (q (q (q (w 0x44a086c0410219 0x10408741138082 0x224e2e489ba821f 0x287a4a6c5cd1299) (w 0xe407b49bb872e 0x3e601c80f881ef 0xcda19ac03d0669 0xdc0254337807a)) (q (w 0xc76182831c8097 0x121a244c38d0911 0xe342454487871a 0x15c61c785708917) (w 0x134218fc305063d 0xc241da44d18616 0xee01d81da876b 0x262a0edc2971141))) (q (q (w 0x148c4cc48a18472 0x14621380509317 0x11e24ccc3b913f9 0x64c4b844799012) (w 0x1a762f1869c93fb 0x265a472c2a311c9 0xc4c45849978bd2 0xf9620983e49163)) (q (w 0x19a2389c4070e25 0xc4c48b4669806e 0x248e2028922922f 0x442267c30b099d) (w 0x178c4db4111871e 0x27c601c89f0936f 0x55a25cc8410971 0x199403941578536)))) (q (q (q (w 0x27e335809e80e7 0xed2332c6c90769 0x1b8421a43b58d96 0x134637a84d0886b) (w 0x1692294c70b0a51 0x1c6c2d2466b8e32 0x27e39d809e8b4b 0x1c1a21ac73b0869)) (q (w 0x1bcc36e46c98e2a 0x1aa639986a88d97 0x1ad2335c7250cd5 0x1cb400046b58e5a) (w 0x1b76396897e8003 0x1aea332c72d0cc9 0x1c7434546bb8e3a 0x134638e84d08d17))) (q (q (w 0x1a02370c6ed0dd5 0xc4c00a46818d5e 0xc3618680148627 0x521aec35d0029) (w 0xc3c00a43118622 0xd9e1b38014861f 0x52357c81b0029 0x20dc00a46eb8f76)) (q (w 0x1bce41480148ddb 0x5237ac79f0029 0x208400a47079056 0x1c563eb80148e17) (w 0x5238cc7ef0029 0x20cc00a471b8efe 0x1c9641280148e3b 0xdb200ac82f0029))))) (q (q (q (q (w 0x241b640118022 0x4e009836c8013 0xcd21b6c75106d9 0xc1c19b4335860e) (w 0xcd61c58334860f 0xcea183c38b060d 0x11418743378726 0xcee3a986ae861f)) (q (w 0x26621b6c75506d9 0x1d1c37543938c16 0x1bae3b986ec8d5f 0x1bd2376c7650de5) (w 0x1d9c38346f38e8a 0x1c1e3ae870a8deb 0x1c52385c7591039 0x1d3438c47158e96))) (q (q (w 0x1c6e3a0871a8e33 0x1c9238ec76f0e39 0x1dac00a47258ec2 0x1c4e2f08712802b) (w 0x23a21fbc80907ed 0x44385472d85d6 0x5060a083668e67 0x147628e85b30a41)) (q (w 0xf8a39dc23104f1 0xf8a3a2c5af0b86 0x191a3a8c38106fa 0x22423aac235046e) (w 0x93c1b347598b9a 0xbc44aa477f84a2 0x13542e2479f8492 0x226c34f47bb8b9a)))) (q (q (q (w 0x8c439d82590faf 0x218c20687888fdf 0x105438d481b912a 0x105443b481d8e4a) (w 0x103438348218f26 0x16ac4bb48258e36 0x20ae1d384c49053 0x20be2d485bb07bd)) (q (w 0x20ce2f1857f0a31 0xfba2eec5dd04ed 0x192241bc6a30d96 0x1214319464983f6) (w 0x224633d871305a2 0x1bca399c0130e65 0x2452474c0130022 0x1aba4aac0130022))) (q (q (w 0x22824bbc0110026 0x91438e497f81d6 0x287e05f82589333 0x4c00880090e29) (w 0x28de00886ec946b 0x15644bbc00912ed 0x27a51cc7bf0f96 0x255204fc3af01da)) (q (w 0x68c2e249558012 0x1c4c25383ca948b 0x1a644e08679119a 0x3cc1d584110d22) (w 0x1cc35d8306894f 0x292e0e789ca8d77 0x104405c84510795 0x42c25083f48823)))))) (q (q (q (q (q (w 0x293e4e08672949b 0x4c00480110e31 0x14ac2c247198fe6 0x2946075811a8fe7) (w 0xfea3edc7db1469 0xdc08d4a35949a 0x2447440378072 0x153e2a783ea91d3)) (q (w 0x1cca155c1370555 0x111c1e547338012 0x19840be4447875a 0xeb421683ca82fb) (w 0xc2418283cc885b 0x293621684868cc3 0x4e4225842d0869 0x4344442d875a))) (q (q (w 0x884371845a886b 0xf2c1b883cc88b7 0x1712344c6dd06e3 0xc7a371c3110626) (w 0x158443d4a53942a 0x116e1b8845a8ac3 0x1eaa52ac233143d 0x1f1a52bc7af0aa6)) (q (w 0x130252cc7cb0aa6 0x17644ca4a5b8742 0x29760e9850e932b 0x28da2b0c55b0ac1) (w 0x21142ac80130012 0x212c237484590f6 0x28de2a9855f08df 0x297e2ad856308dd)))) (q (q (q (w 0x1882422ca371089 0x1cca530c5c70aa6 0x4438e47339076 0x20ee42780130012) (w 0x90c14982e90515 0xb5413c484f8bce 0x18141b886c694c7 0x260a532c59b0c06)) (q (w 0xef42e249838bd2 0x29a6174897a94cf 0x210c41387631215 0xdc330890a94d7) (w 0x33406e872494db 0x57415440cd8f52 0xaf415d879481bb 0x25f6174897c94df))) (q (q (w 0x29c63af88231215 0x29ce2ba860f0c5d 0x298e11c80f114c5 0x218a264c4c909cd) (w 0x10742624a758672 0x21dc4368a778742 0x29c641f8a7094f3 0x29ee39a86d1079d)) (q (w 0x171253ec5ad09e9 0x1ca53fc3c1048e 0x236216ac2d505a6 0xefc4a94a81880e) (w 0xb043da4a838212 0x1b2c3514a858f2e 0x4ec34086c6950f 0x27415382a90a4a))))) (q (q (q (q (w 0x160431845258552 0x16ac2df83e08b03 0x173419384fb0d03 0x124c46e84c29513) (w 0x8f40004a8b8afa 0x2894181423b8476 0x2a3614c819300ae 0x2a3e125824d0619)) (q (w 0x2a4622e848f097d 0x12fc262849713ed 0x40c546891293ef 0xe841a84a8d8532) (w 0x25a64b4825a9527 0x1c4a4b6c24912d9 0x25a2543c67b150e 0xcd24b4c0190036))) (q (q (w 0xebc28880010d72 0x18c254ac5970756 0x1cd254bc2270452 0xcbc186466b8cd6) (w 0x2a6e23989549533 0x2a6254ec97314c1 0x9c44fd8247048a 0x2a660bd811893f7)) (q (w 0x2a6e40484631535 0x241e1228295120d 0x2a7e1f68a4f0231 0x2a86197802f09f1) (w 0x128a551c3590d21 0x2fc3f74aa582ce 0x2aa646686a2954f 0x46a3ebc7d704f5)))) (q (q (q (w 0x287a486c27b121a 0x2aae11880bf094e 0x2a6e2ba8a9b0c41 0x269a556c59f09d9) (w 0x118c1ef49a78652 0x2ac626c85c4955f 0x1114559c3b707b5 0xfae1d583ea956b)) (q (w 0x2ade09880a10225 0x43255cc37b0661 0xfec1fa816f0142 0x2af605683e09577) (w 0x139a1adc35b0515 0x11c0fb4abf862a 0x8c01781f49583 0x29762b68a5c9587))) (q (q (w 0xd6e0b2816706b5 0x97a360c6c104ad 0x6d43dc49ed93da 0x2c405e8000958b) (w 0x4340b68632958f 0xfd41b185bb077e 0x1bf433b416d8926 0x2fc4798a1e86c7)) (q (w 0x19de20380f30462 0x23ce16881750605 0x2576181895d0c69 0xba431588910fd9) (w 0x2b2414e895c9593 0x1b342ce88c11382 0x1df405c8a81131a 0x10a43e983ab1446))))))))) (q (q (q (q (q (q (q (q (w 0xfdc1c084790802 0x296c261844501d2 0x16542ba857d11ba 0x20243a783a10b26) (w 0x206440a863f101e 0x1641a543f78c72 0x2554040837d08f3 0x165419b85750afa)) (q (w 0x124c1d089b50b26 0x1d3c1fb8497091e 0x205431f880f1012 0x12e21fbc6391032) (w 0xfdc405842308ba 0x205431f880f0742 0x2b2e37c85f29593 0x264446e4acd9316))) (q (q (w 0x108c1d08ac9098a 0x18e440c83f71016 0x202431f880f102a 0x12cc52443f78e9e) (w 0x2576181895d11ba 0x15f42c884b30c69 0x15f42c74a4991ba 0xfdc29d892e9593)) (q (w 0xfde31f880f102a 0x26ce2bc85e31365 0x26824c2c5cd1309 0x164a4d0c9b51366) (w 0x227c31849b38742 0x202511c5e31446 0x136428d4acf82fe 0xa740f84ad18ae6)))) (q (q (q (w 0x15cc26c88e695a7 0x2b3e0c58ace91cf 0x134c56ac5c709e9 0x95c2d084ea95af) (w 0x2b662f1895889d7 0x2b6e14685c31259 0x2b7624985e507e9 0x205a455c5c91155)) (q (w 0x22f412f4adf87ee 0xf7c1ed80ad062a 0x2b862e48469117b 0x2b8e09881650259) (w 0x2b9614d80ff025d 0x18c24afc29b12bd 0x13a22c1c58305d6 0x1acc18e46f98df2))) (q (q (w 0xbac4d0431d8c86 0x1ace30385e312b2 0x29a24acc5751289 0x20343f6881912e6) (w 0x29a62ec85db0baa 0x2b9e39488f904bd 0x2ba60da82c30f71 0x1882573c0b715ce)) (q (w 0x10942e48469105e 0x30c274880b0a76 0x95c12f85a1015a 0x23e416187b9036a) (w 0x2bae39089370e52 0x2b9e5758ae70ef9 0x131406184231015 0x255446e825f08be))))) (q (q (q (q (w 0x15cc2bd8559036a 0x258c4d9892f0f72 0x148c40988150742 0x23e4404874f15ce) (w 0x153a573cadf0e52 0x2544e0806b005a 0x97c1d580590d22 0x124405b880b0102)) (q (w 0x1df44068423090a 0x27f453b84c514b6 0x255446e81b508be 0x15642a4857b0f72) (w 0xe8449789b312c6 0x148c2f88813102a 0x29a40a388090e9e 0x100448c454f95be))) (q (q (w 0x23742bd89b293fb 0x15244aa845f13fa 0x2bae404874f0ab2 0x27da2c1c5e30b05) (w 0x1d3c40488dd0802 0x17cc575881495db 0x117c4fe4aeb94d2 0x16542b9839f12aa)) (q (w 0x255640488150b1e 0xce42f485b90a3d 0x1034405880d1156 0x64c0f2877d0826) (w 0x1d3c575895511ba 0x255653485f31012 0xedc1618ac515c1 0x104c206880b101a)))) (q (q (q (w 0x2b9c2a785f30802 0x2bb24fecadf14d2 0xee40b884a305d6 0x11a457084bf076e) (w 0x3ac3f74ac58802 0x16c546812f0fda 0x202c0618405101a 0x1ee416881b5158a)) (q (w 0xa8c0c982c30606 0x204c26389fd0efa 0x1004404874f12aa 0x29a4573854f0be6) (w 0xe94511454f95be 0x1a1c4da857906f2 0x153c31f880e92ab 0xa3c0b2819693fb))) (q (q (w 0x286402d8a250606 0xa5c0f385eb112e 0x17b420d8900851f 0x8c44f34a238206) (w 0x1d3c4aa49e78bb6 0x205431e88191012 0x95a534c54f101e 0x8c44fe881715d2)) (q (w 0x179c54d88a6951b 0x2a344c587ed0a76 0x20644b9889b126e 0xb0c3dc81b50c7a) (w 0x153c40788150b92 0x1a6a453c9fd102e 0x229c40580c308a2 0x175c29185f30e42)))))) (q (q (q (q (q (w 0x153c4078a691026 0x18c42be8a269017 0x1cb44df88e50bca 0x10243be880d12aa) (w 0x205440c880b082a 0x27f440b863d12e6 0x20243a7854f101e 0x168437c85f28a9f)) (q (w 0x167c27345a18b32 0x108c48c46f9879a 0xdb412986e28e9f 0x2712404c0110012) (w 0x38a405c2310bb6 0x110a406c0110012 0x2022051c3c10146 0x179453348098026))) (q (q (w 0xce429048a78c22 0x1c3412b45218bd2 0xa1a48cc2330bf6 0x1e8c4744287927a) (w 0x6fc187851e8f47 0x1e12474c4d3039a 0xc3a49ec0c3016e 0x115c54049558496)) (q (w 0x289e013833093fb 0x299e0958023025d 0x43a481c4171205 0x180c154416982d2) (w 0x199c33f890b0276 0x2a3602c81f894d3 0xa2a54dc05b03f1 0x14ac2c44105820a)))) (q (q (q (w 0xc0c0b38632958b 0x18ba56fc081113e 0x2021cac397072a 0x4161268a25020a) (w 0x2b86175857d0c61 0xa2418181e3159d 0x10c0fb4ae785d2 0x3441864ae9807e)) (q (w 0xd32575c3df07b6 0xdf41984aed8672 0x2bc61b5847a95df 0x7e2579c37d0b29) (w 0x289257ac053039a 0x2ba414481f700b2 0x2a6054816895ef 0x5a6029832b0695))) (q (q (w 0x1712325c24b0c95 0x940fb45338a66 0xbd41444af983e2 0x10c1464afb83c6) (w 0x7241884afd8082 0x170c1384aff837a 0x127a57fc3bb15fe 0x2c06318862f02e2)) (q (w 0x2bc2581c24d021d 0x2e44c64af186c2 0x18c2582c3ab08ae 0xc0a178c61305e2) (w 0x78428d4b078c5a 0x8c0fc4b0989b6 0x13602681f89617 0x9240f182ef0511))))) (q (q (q (q (w 0x2894349808085df 0x2c3619389ac8d27 0x17042d981e715ed 0x24a62f581e71252) (w 0xa2257bc53b157d 0x13da124c2dd0492 0x1baa587c5b30b4e 0x2c4642980130022)) (q (w 0x2c4e22e84670025 0x102e079840b1531 0x169258ac32707c1 0x13d22d2c67b0d4a) (w 0x29842a984450cb6 0x196e2d885a70b66 0x214e42980091621 0x25da19bc045066d))) (q (q (w 0x136441947bf8f7e 0x15862b08a589067 0x297a4bbc54d146d 0x29bc5424a598aa2) (w 0x2a162a98ad694bf 0x265251cca591471 0x15544e74995880a 0x2c5e26989ce9623)) (q (w 0x13da4b2c5c712c9 0x17b44ea4b1989a6 0x236e2f288da93ab 0x240a57dc5e715f5) (w 0x173458649038b92 0x27e11e809e961b 0x22da11ec23313fd 0xbdc1ad48b78bc6)))) (q (q (q (w 0xd6e2f68a3485ef 0x241a4fdc5cd13f5 0xc1418e4907801e 0x4160058104860b) (w 0x24a218ec5d115d5 0x18142164929852e 0xe461c889f6885b 0x2b7a302c0c512d1)) (q (w 0x167c54a4395872a 0x27de2f38ae692d3 0x15962b283610ad5 0x147602180450a39) (w 0x27a2b5c3b71205 0x179c17b409f8162 0xbde00689068163 0x25a21cbc3971515))) (q (q (w 0xa5c4fb43098612 0x201615188049207 0x1724483c4630c41 0x16fc53e496992e6) (w 0xeac2018a0a93ef 0x20ea4ffc4510186 0x12fa51ac55d0a96 0xa2a53ec493083e)) (q (w 0x151c41d4a8b8532 0xefc0aa4a958aaa 0x2b7e2a4871882ab 0x2002573c5e5093d) (w 0x233c30d4aeb8c7e 0x13da467c5fb142e 0x15d431a4b1b8a8e 0x25264a48728963b))))))) (q (q (q (q (q (q (w 0x2c7e2a385750b21 0xf8a590c6fd1315 0x163a4fbc5cd13ee 0x2b82591c59306f2) (w 0x16f45704b258c26 0x2ca605f83ca964f 0x2422595c8f104bd 0xb5c2ee490986c2)) (q (w 0xc8423a83da8bbb 0x2cbe118867a965b 0x462321c6430cb9 0x58408c4b3191e2) (w 0x2c86590869682c3 0x212a599c1cb15a5 0x235c11e48419082 0x5b62f2816c9097))) (q (q (w 0x274a2eec2390bb9 0x5ec50448d78bda 0x28260798aa693a7 0x1e8a553c3150695) (w 0x11de23b846308e6 0x1ec423a84651075 0xc9c1ee4b3590be 0x25b6075896c966f)) (q (w 0x171259cc4190eb1 0xc0714b3b8882 0x2440fb4b3d8016 0xf6c01883de967f) (w 0x26ae19c89aa9683 0xc96029832515d9 0x1cb2040c8410101 0x210449f472d9082)))) (q (q (q (w 0x237642088dc927f 0x55a458c8411161 0x210444c41579082 0x227e420889e9133) (w 0x289219fc841067d 0x21040094a259082 0x4642080108027 0x1aca004c8410011)) (q (w 0x210456746b39082 0x268642089a0959f 0x2572524c8411491 0x2104147495d9082) (w 0x240e4208902851f 0x412349c8410d25 0x210440441059082 0x2036420880c9013))) (q (q (w 0x24a2576c8411625 0xedc59c48419082 0x146a589c46b1253 0x10c1434b398af2) (w 0x274e2cc89d29687 0x2025a1c0411685 0x18c424e8b458afa 0xfea5a3c33f0c66)) (q (w 0xf725a4c041008a 0x2840714b4b8652 0x2840a780e2969b 0x15ac4968b41097e) (w 0x124c1db841708d2 0x15e446d4b4f8b92 0x2d4e1d284b896a3 0x1734239855f12b5))))) (q (q (q (q (w 0x4c00486f496ab 0x15e44a24b578022 0x44009830c96b3 0xcb45aec36d16b7) (w 0x2d64434432d865e 0x21c2197c5d90a8a 0x1c925afc8830c7e 0x2d8600880090026)) (q (w 0x2400880130e0d 0x2d8e19c816c8e0f 0x25d25b2c41d0985 0x5125b3c4670846) (w 0x525b4c159056a 0x20341f04b6b8022 0x4418788f696db 0x119c20b8aed0012))) (q (q (w 0x2556126895496df 0x214a5b8c3bf0b89 0x2cb25b9c47308c6 0x2732596c3b70832) (w 0x21dc0fb804713a6 0xa5c0f381151042 0x20862ea86571262 0x20844e6c63f1115)) (q (w 0x13ea410c5d510ee 0x78c04049d3865a 0xf0c23b8b3496eb 0x2cd62398b6088ef) (w 0x136c37183250011 0x20cc24c86290b82 0x14845a483f50a3e 0x10644d58a830672)))) (q (q (q (w 0x1eea192c1e7076e 0x16f419749ab8c1e 0x79c17482970512 0x2a0e41085d30a8a) (w 0x79c28f8af912a9 0xc945414b498b82 0x2022192c5d31042 0x152431782e30932)) (q (w 0x15e456c86871646 0x200430385c90ffe 0x208412a85d3064a 0xc9631f85db1506) (w 0xa242de8b5910e5 0x1fe40f382e9052e 0x20842e985db064a 0x175c2ec8866864b))) (q (q (w 0x106419483509507 0x1bd41818093008e 0xa2c021824d072a 0x4640758939050e) (w 0x96450286990cf2 0xb143d680b702f6 0x105454185990c0e 0xa5c2e982e90c96)) (q (w 0x2d7c2ed85d70ffa 0x208419285d710e2 0x2dc33c8118864b 0x6ac12b89c70d32) (w 0xc0c0ba808f03de 0x18cc0b782c50102 0x3ac20a85990b06 0xa242de82870082)))))) (q (q (q (q (q (w 0x79c41082e9052e 0x113c44345998ba6 0x166442e80bf0d6e 0xa5c14485bd16b2) (w 0x20842e981e705d2 0x1e622ccc415064a 0x1144410c801058a 0x1fd405f86b7089e)) (q (w 0x176c19284150b32 0x218c42087f88b33 0x16662ed85d90b32 0x271e00580030de9) (w 0x220c5afc2c50f59 0x104c35b844f08a2 0x166442d8871017e 0x236a192c3250bae))) (q (q (w 0x11745b745998d9e 0x16662bc85988d6f 0xba414b88a90c65 0x11ac47d46cf83ce) (w 0x18d2454c417031a 0x125c5814b6f913e 0xa5c36782870512 0x2d8a5bbc1e705d2)) (q (w 0x237436b4b63883a 0x21044364b7995f6 0x17642ea89310cae 0x174c5bb854496f7) (w 0x124c3678b6296ef 0x2dec08a85d316ee 0x271c5bc46cf864a 0xa5c319864b0b7a)))) (q (q (q (w 0x2a0c3fe849305d2 0x175c2ed8b7b0d9e 0x18ca192c5d3064a 0x2d2414646cf8932) (w 0x55a4e3c29b03ce 0x147a57ecafd067e 0x4c37641e983d2 0x2025b1c0090022)) (q (w 0x4ac098810100aa 0x4ae008871a8203 0x2dde30884990c5d 0x2de60c781810101) (w 0x18da5bdc49d0101 0x184436746378c1e 0x2df61d289b48d9f 0x2dfe14d81e7050d))) (q (q (w 0x24c42e98103138d 0x176443683250f26 0x18440094b818baa 0x4c0954b838c1e) (w 0x2d643c7412b8012 0x18fc3c84b598ef6 0x21aa5c3c789170b 0x4aa5c4c8630c7e)) (q (w 0x40c5bf4b8b88e6 0x2d641978b7f85d2 0x2e0430385db064a 0x2ddc56f858e865f) (w 0x18ca5acc5791646 0x2e364df8b7b96f6 0xcbc2a28b590ffd 0xcbe5c085db0ba6))))) (q (q (q (q (w 0x2e1a5acc5d91712 0x2e041928b5916fe 0xcbc5754b59865e 0xcbe2ed8b590ff2) (w 0x146c45185c115f9 0x21a414d81e70af2 0x176419285d30f0e 0x1e3a575c32f1702)) (q (w 0x2bac0f38599064a 0x2d662e98b81065e 0x40c14d841f15b5 0x79c575849316b2) (w 0x2b6e1978b810ba6 0x16ec11388c90101 0x2d442cc88a30c6a 0x1ffc20f84930af2))) (q (q (w 0x2b6c2a2877b0e9a 0xc942e98b81065e 0x24e45c642278bb6 0xa645458b430b7a) (w 0x40c32b85d305d2 0x176c3fe83250f1a 0x89e1138a830bae 0xc9606880e10dc5)) (q (w 0xcbe01280330695 0x14920f4c4db03d1 0x23b412f40dd81ba 0x31c069871c8a4b) (w 0xf4361875a8a8b 0xe2c35d40398072 0x153e2a788108b33 0x195e22880c311b1)))) (q (q (q (w 0x27ba35dc5590fb5 0xa1a451c89b1166 0x220a464cb4316ea 0x2b413848d98c7e) (w 0x6f40e4872491db 0x2a2e0f181ee93df 0x275256dc4510f65 0x2c524aac5c312aa)) (q (w 0xdcc18249d58b9a 0xdce1938346860b 0xd3a22cc45914e1 0x2b44914a71874a) (w 0x16c193834c95d7 0x17ac474895e962b 0x36418748e983ce 0x6d412f495f924e))) (q (q (w 0x2d4606188b89687 0x1bd259ac4631669 0x1cca5acc1c1039e 0x148c4f44b758a92) (w 0x1b4455683c893d3 0x59c2504aad8df6 0x2bfe2e88afe96ff 0x2aba1dac64f0769)) (q (w 0x2872557c5c90772 0xc3a50ec4d50a9a 0x36448b4b8183c2 0x32406b86ea922f) (w 0x105436987849713 0xeb41d7813a971f 0x2e4e02381f29723 0x2e560e481bd0029)))))))) (q (q (q (q (q (q (q (w 0xfe222dc45b13e9 0x1652084c3bf0212 0x7044c04b978aae 0x6f40e486ae9303) (w 0xebc09e4b998386 0x17ac4ee413d8866 0xeac20283ca93bb 0x154c45889649737)) (q (w 0x2e762d9853892cb 0x262a5cfc1bd0e39 0x24844404ba18a76 0x13d25d1c42900b6) (w 0x22c62e385531162 0x18825d2c0550261 0x2a340404ba788da 0x2ea40f181f09753))) (q (q (w 0xd2c20e83369757 0x16542a48588975b 0x66c01d4baf8b26 0x287a5d8c2a70077) (w 0x14b426f4bb38462 0x27262f689c8976b 0x17f42ff859b08b5 0x17f607586c288b7)) (q (w 0x96211dc23b04f1 0x2d605a85ff846e 0x28d254ac5531529 0x17ac0f44a358ab6) (w 0x18de2f1863683d3 0x2cd25bbc5e516ed 0x173c4c04b3588d2 0x2e3e2528b8e9303)))) (q (q (q (w 0x1cea084c5ed0211 0x63c402473b844e 0xf4e2e683d2900b 0x269a538c05914e1) (w 0xf42cc49a7884e 0x16662f08a08807b 0x2d22338c4210ce1 0xa6c57e4a098b6e)) (q (w 0x271611389c495fb 0x2c2a3f7c2270fdd 0x17441924b0b839a 0x2d1e2f38b469693) (w 0x16925c6c5e51719 0x17dc22d45a58bc2 0x17de2f38afc88b7 0x271a32bc4030cad))) (q (q (w 0xc641e749c78bd6 0x18045d885dc8633 0x193407b4afd8472 0x4c371464d8d1a) (w 0x10a449046e38012 0x7245cf492180b6 0x2ec606c8014973f 0xf6a56fc55915bd)) (q (w 0xcc1864bb7865a 0x2d2e06c8b4a9773 0xc9c4a789171511 0x2c6e26a8b1a922f) (w 0x2eee07080d10029 0x1fba5decb410639 0x3443924bbf816e 0x155427a4bc181c2))))) (q (q (q (q (w 0x185630a87ba9787 0x2eda5e2c55509f1 0x2ede2dd86090c16 0x2f1e057809d0231) (w 0x2d041ed832116b9 0x16e426b832496bb 0x72c27d8a890b66 0x27c2192c3270b9a)) (q (w 0x9dc13c81d903ae 0x254602d895093e3 0x2f2600580030e35 0x25425e5c45f0971) (w 0xc8c5e249518542 0x1d540d68256978b 0x6cc12f47558c8e 0x2a8c46540c5818a))) (q (q (w 0xa545d54aa38466 0x8fc0ff8992979b 0x8fe309897a83ff 0xc625e7c4850e25) (w 0x14dc31840bd817a 0x207c3ad890a8633 0x18c424b8b448a6f 0xfac41e475b8c66)) (q (w 0x23bc540481f8716 0x245c18b6a91df 0x2a7a5a2c60f0c22 0x27043894a9f81e6) (w 0x3cc5984b6b8d22 0x2fc5d9840717a3 0x14de41e853697a7 0xda0adc15b02c1)))) (q (q (q (w 0x101c1f38039149e 0x207e1c6881e82c3 0x1b8a527c4510295 0xeb41e546e38022) (w 0x1b8e1b686e297ab 0x2b5a2d0c5a11389 0x256a4e2c9610abe 0x282a2b1c46d0ac6)) (q (w 0x2b1c3444ad78466 0x149c0ce84890dca 0xaa401c843102be 0x1aa445986cb054e) (w 0x1a7c351838d0616 0x8e413c8a870b4a 0x101c1d583e701e6 0x1ff201cc5e10bf6))) (q (q (w 0x2d920afc7e50b32 0x1b9a0cec3a10926 0x126c319430b94a6 0x1a262fd8aa28bc3) (w 0x25dc422854910f5 0x2d842a488728d47 0x8c411987ec8d97 0x294e2ac8ba68fdb)) (q (w 0x1d6a551c5090be5 0x165219fc5e7067e 0x2e44fe475b874a 0x23be477840a93fb) (w 0x2a9a0afc15f10cd 0x173c3f24aa78666 0x10fc2514ac790f2 0xef424c83f896cb)))))) (q (q (q (q (q (w 0x28e42a487ca974f 0x7840d44a3994b2 0x17cc462867a8353 0x78c17a8290918b) (w 0x2f4445c42918bce 0x2f463038a6094b3 0x7c25ebc62d118d 0xddc25c4bd9837e)) (q (w 0x2f0e1968bc297b7 0x22e25eec0b71171 0x9342404b319662 0x184c18c879e8903) (w 0x1adc1b243198bce 0x1e7e24985e514e6 0x185449484650dc5 0xa22596cb2d076e))) (q (q (w 0xa225efc2430526 0x2bea0cfc19f0342 0x65446e833f0b7a 0x72c0fc433f8dae) (w 0x2f8e308844297c3 0x43a558c60f1561 0x2e0c522410f82ca 0x1bd429186ec948b)) (q (w 0x2f9601381f88ddb 0x1401481131009 0x2f9e23483da8053 0x15a25f4c5b50b4e) (w 0x2ce25f5c35f06d6 0x10542f94b398bc6 0xab4111820697db 0xab605c840a8447)))) (q (q (q (w 0x15342af83b91019 0x108c455875907ba 0x2382406c32708d2 0x118c5c54bef8466) (w 0xeec19488249717 0x10041ef83dd076e 0x19ae335861a97e3 0x1fba5f9c2d11281)) (q (w 0x8a40f54bf585ae 0x2bbc003803303e6 0x5f25fbc5930b2a 0x124c5394bf9810e) (w 0x2ff605b840a97f7 0x170c5ffc5b50dc5 0x17240a78905155e 0x2abc5ff83de829f))) (q (q (w 0x3c07149058b92 0x24d45d5805b03a2 0x12f40b382971803 0x108c23483a1098a) (w 0x13145298549029e 0x123c53087731682 0x22ac2ad83a1097a 0x108c23483b912e6)) (q (w 0x9ac5d5414f8b92 0x13140b3814f04d2 0xe8425e848f0ee6 0x23720a7c42308d2) (w 0x131c44285930af6 0x97434b86fd09da 0xafc3f581b50462 0x1f3c18a814f1006))))) (q (q (q (q (w 0x123c1ed877310fe 0x14ec25e8a610772 0xe8426288ab0ab6 0x108c4b984690b92) (w 0xc441ed414f815a 0x4c0048011061a 0x53c557426986da 0x22ac529854904d2)) (q (w 0x11a421189730b92 0x38c0c18142829f 0x123c54883930146 0xb2415c82cd1112) (w 0x53c4b988ab0ace 0x17245a0836b06be 0x11a421183b90eb2 0xb260a788888287))) (q (q (w 0xb362df84dd16b9 0x17242b1855104d1 0x223c425455188d2 0x21943d58811081a) (w 0x1bf444684ee8ac7 0x158c0da88e10d2e 0x1e3c3f385638fda 0x8f407987d68acf)) (q (w 0x1e543dc87b70fda 0x159c3bb87c30f6a 0x2c1c8822d03a6 0x2fa45a0831501c6) (w 0x25143188a830b6a 0x9a4298852b0c6e 0x14ec18082fb16ce 0xadc5a784230aa2)))) (q (q (q (w 0x11a445582c5101a 0x158c51c45678b92 0x1e3c3f38a830a76 0x25143188be9062a) (w 0x2d3c455852b0c6e 0xcda2b1c2b7058a 0x8c1ca83490b06 0x6541dd80e30006)) (q (w 0x25d41cd8be907b6 0x11a42e4842312c2 0xe421a4c2c5169e 0x158c17582fd167a) (w 0x20342b3834904d2 0x11a42e48423058a 0xd0c5f486308693 0xe8c1fe812f113e))) (q (q (w 0x23ac4a28113098a 0x23ec25f84970b92 0xa8c211819308d2 0x64c5b382690a56) (w 0x11a421185c91156 0x50c15f88890692 0x1f220a1c14f12e6 0x6d426386af0352)) (q (w 0x6a627784e70356 0x223c4198b810a35 0x205417887fe84d3 0x23e412b8bef0462) (w 0x28e40d481b50e02 0x170c41486a30fce 0x17241ef83bb0b6a 0x154429d8329062a))))))) (q (q (q (q (q (q (w 0x108c23483dd155e 0x22ac29582690a62 0xca419085c3120a 0x16d41dd83dd064e) (w 0x11a441485c907be 0x50c16482bf0846 0x2efa0a1c973029e 0x183c2c041a981e6)) (q (w 0xca41908b5a84d3 0xbc63f682568593 0x18c21a4c5a71401 0x17ca1c8c60f0a66) (w 0x2f5c51043fd881a 0x4dc324451b913e 0x18041548993026a 0x14ce50489dc8a63))) (q (q (w 0x89c119860106b1 0x6404386688aa3 0x46c08c815b043e 0x1964597827b04b6) (w 0x1b3436a88c111f2 0x3cc05f8231044e 0xb41bf83308033 0x252c4af812c805b)) (q (w 0xa6c2f681031446 0x7d20adc05b0836 0x2bc2ff433180b6 0xdfe2f18ab0815f) (w 0x1ada2b1c45d16d9 0xfc22b3c49317f6 0x15f446e403d807a 0x18443078b568b03)))) (q (q (q (w 0x192631c88848bff 0x2acc233863d10e1 0xc841ce8347066e 0x1f5e31c88828d6f) (w 0x2984440480d88d2 0x11741964829976e 0x26ac419c3df07c2 0x1f5e15f87d69157)) (q (w 0x2214438833f1101 0xa4c3b386390c7e 0x24163a8856891d7 0x23ae47582bf1105) (w 0x22124a5c5e50c61 0x18245ab495f8c7a 0x2b845b249758c16 0x12f446e81850b6a))) (q (q (w 0x108c3a7882f07be 0xb4446f49ab8742 0x230444c867b0986 0x186c31c872f110a) (w 0x108c1d089ab088a 0x216c11c8767015a 0x219c2a0840d160a 0x11c1a7472f8bf6)) (q (w 0x1cde39b86590236 0x221446e857d1365 0x186c22286390e9e 0x1d9c21183a10e6e) (w 0x237e47981188e6f 0x216c2e8872f0e6d 0x219c079840d160a 0x17ec15e87ad066e))))) (q (q (q (q (w 0x23ac3fe82b11026 0x1f2415f88830a82 0x22641b2472f8576 0x18e44428737833a) (w 0xafc44187670e5e 0x26ae20b816c8e5f 0x14e43c182230c69 0x16cc2d885470aea)) (q (w 0xeec18e88ab1066 0x98c5ac81c1039e 0x88e15d876713f6 0x117425a8b1f16ad) (w 0x123c5ab426388ce 0x146c46385550a8e 0xc763b382fd113e 0xc0a258c4b10605))) (q (q (w 0x18d42be84b591ba 0x98c258c31d0962 0x162c52442638ece 0x16c625f84bd0c6a) (w 0x25742aa854716ad 0x1d9c18e85b1091e 0x2bb42a384fc8b63 0x1bd426b85b107b2)) (q (w 0x88c13580e101a2 0xe841cb422384c6 0x2c142ff886711b6 0x98e3b3853b0aaa) (w 0x130c1d3889f0605 0xe5c5838782872f 0x1d9c2d8889904c6 0x98c25b830284c7)))) (q (q (q (w 0x2b1c111885b0826 0x17ec397887904aa 0xafc44182b11026 0x219a1cbc2bd0f5a) (w 0xe5c16880390e6e 0x188c47587fd0ece 0x954563822310b6 0x204c438872f10f2)) (q (w 0x12c415f88830562 0x88c42d841304c6 0x17ec15e87ad0ece 0xac440982bf1106) (w 0x21c43978ac710f2 0xafc441864904aa 0xe615f88830c7e 0x1cb2111c2bf11b1))) (q (q (w 0x22140c983030ece 0x21c401c878d0fae 0x8fa01cc8810446 0x5dc08c422385c6) (w 0x108c1b9423f81e2 0x4dc04f42638742 0xe614e8038813f 0x2d5a1cbc4691051)) (q (w 0xbec2ba83770d62 0x2a742f285950b1e 0x18f44338553110a 0x18fc0bd8a591106) (w 0x1ff43c68415016e 0xe43f282970546 0xe542f381ea8963 0x263c4b781f7110a)))))) (q (q (q (q (q (w 0x25d450280470c7a 0x1d6c409839d0466 0x154c15b85950b1e 0x2dc31f817b1106) (w 0xe43f28767082a 0x27fc43344b78962 0x249c097885b0842 0x1d9c0ed80fb16f2)) (q (w 0x16c602d80390fca 0x263c2c7855311b1 0x25bc37a85b103d6 0x1e3402d81f715ea) (w 0xc0a2d8c4b1096e 0x204c0ed82dd16f2 0x16c411882330ffa 0x12c425b878d00b6))) (q (q (w 0x21e401c87e50ece 0x1eb416288d88963 0x1d6c51244b18962 0x3ec49c8b790606) (w 0x77c5ec44b78aa6 0x2de459385f68b63 0xa5c36b85e7137e 0x1cbe3b3895f0bef)) (q (w 0x1cbe39782e912bd 0x1e42c98ac50eb5 0xfcc19b47d7874a 0xe94019832f06a2) (w 0x65c0e8863300b2 0x236416282c312e6 0x2c432587671756 0x221436b85e705d2)))) (q (q (q (w 0x138414b872f0c7a 0x2c601c84a50962 0x216a0cbc2b71025 0x16c4ff893500a2) (w 0x15f44a5833710ce 0x1d9c396830316f2 0x1f9411884b109c2 0x221405887fd0072)) (q (w 0x1eb4151863d12e6 0xb0c31f8883058a 0x2d5a1f9c63f1106 0x18cc2ba849913a2) (w 0x296443385e51296 0x62c04987ad016e 0x2c43fe80390fca 0x220c31e8973110a))) (q (q (w 0xfcc3c684150c7e 0x7ec334472f82ea 0x1740358211002e 0x1d6c518853b0ab2) (w 0x2dea02ec083074a 0x1cba108c5e5113e 0x2b84108805d05fa 0x219c078868f0bca)) (q (w 0x29645988a050d2e 0x2dc0bd823d036a 0xb0c3d688130f92 0x1e3420a82c5056e) (w 0x18f4442897307e6 0x211c3b3863f1106 0x2c43fe82310962 0x95a02ec0390fca))))) (q (q (q (q (w 0x109c48b40b18466 0x16c15181f887e7 0x1a3e2138b148963 0xa8c02d84210261) (w 0x174440472f830e 0xf5c1ec813080bb 0x179c30388d29053 0xb7417784b49067)) (q (w 0x2ecc52a87fd1026 0x21c401c87e50ece 0x279225ac78d00ba 0xcfc4c8815f11ba) (w 0xe8431c888506ca 0x3a402e88710ece 0x22043c680390fca 0x2eac02981d086cb))) (q (q (w 0x289403f81db0c96 0x1d9c19f87d70b12 0x211e02e88710072 0x23741f28047131d) (w 0xb440af489982ea 0x211c44c830314ee 0x1a645ab867908be 0x258c2c985590a92)) (q (w 0x22041d08595096a 0x21c401c87e50ece 0xd94441878d00ba 0x18ac1158bae82bf) (w 0xe844d988990606 0x19e439085f3111a 0x6d44e186991136 0x89c3b382c30f92)))) (q (q (q (w 0x57c209805d10e2 0xe43f2878d10f2 0xc0c315888486cb 0x19e44d988990c72) (w 0x12d64e188810d32 0x1744388767036a 0x1f943c6887902be 0x18ae1b288830072)) (q (w 0x17443887670969 0x220c01c87e502be 0x296a0afc78d06ca 0x2045ab88dd0922) (w 0x2a34295855d0452 0xe842c9892f03e2 0x220402e88710ece 0x18ac3e4815f0356))) (q (q (w 0x1f941b2888301d2 0x29540cb415f8072 0x23045f98978832f 0x2434348886701d6) (w 0x1ff41188bb30cee 0x21c41138767067e 0xe43f280bf00ba 0x11c324878d0826)) (w 0x220c0f881f903a6 0x174438888112ca 0x36582be 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019703812),(4,128657491853445),(8,128657491853459),(9,128657491853475),(10,131952268165252),(12,844301706370777187001479634969),(20,64684246675878354619572357),(22,125358554259597),(27,1261056275853246471),(28,15436521574),(29,1324114368627302439),(30,56826890396706565481745092898906619920),(37,145136608681988),(38,101166076797061),(40,117111277166725),(46,15435874401),(57,14610172612439680614406),(64,95668115996806),(79,124824727087445609443172371),(81,9224371956933029175443),(84,117658147291287),(87,169328347652115),(88,169328750534692),(90,169330495365139),(94,102762089264516544027893765),(98,1387155418031431685),(102,8264956585624875040796),(110,3501383072076922303766703468608220092350824471),(116,121504424173621),(123,10256777031044749778962),(124,10256777044239291965458),(128,534855083523274098506038673542),(130,9076626847213527654544),(132,999917878961954963),(134,819742003801809042),(135,963858841145106578),(136,33551602663466231138893870),(137,963870386419851410),(148,8302007694811517321352),(149,1053962173263577112),(158,10404346509174138716187),(160,8080516166485946712196),(161,139103322153086),(167,1139543211977121918),(170,9076798002144061104275),(171,74355948493304302486552710),(173,118211795673241),(175,8486529195786705354837),(176,4353823461293957480455),(180,125908041646213),(181,25234210844),(182,77077323008161509486805144),(190,237708063293524588113074192390),(203,93096623198711738578411545),(206,1148550411231879328),(207,9076653869361651818659),(210,128655344099495),(212,3210012722242485723161),(237,12282355848),(244,127006882062499),(245,1035927981531652258),(255,11585127269531094720547),(260,936836693692129420),(261,1130524467179200717),(264,9408965495707892056198),(272,14794766178158820032578),(273,140202833797307),(275,974901),(285,7971754532725210340484412470247428),(286,1387141124380139545),(287,84628054247696038992486420),(292,1107988325019869350),(305,1085493419378909382),(308,1148553160681832623),(323,855785096552431766),(327,1040454671507095686),(328,1148518522240229526),(341,94905178111042243969392659),(342,84628386433234242399084569),(356,1053962173867925638),(358,73752850809213623079706787),(362,119686534117683002794442758),(365,311984466277949301900057903110),(375,1107988325019869359),(376,1387210952025743396),(379,9076761955202818662552),(386,32946327948270095409659908),(387,21878325319),(388,7261360160768445546259188925120516),(389,1580818449889271812),(390,887298196832829572),(391,109412279795844),(392,950348591616016516),(393,1022406185653944452),(396,77076031605454366693408922),(398,631422266302709443537214627942),(399,1459221259950268420),(402,8449581680388623188102),(406,1053968221517553861),(407,114362498195589),(408,101166211170457),(410,21878194247),(411,15436792007),(413,89070240825423),(415,9408924968809475268742),(416,9076798001593969721481),(420,1112510068736827588),(428,15237560108916392214578),(429,628941247846624910751009652919),(430,923326993851793540),(433,2924825),(434,8486331026407984775253),(435,986377388634980484),(436,1058434982672908420),(438,128657491853447),(440,12544182333624451440660),(441,1031443076219535558),(447,9408938485109069856946),(456,77078097897524390775996594),(457,1139532766214004890),(458,77078245480456139744346246),(459,626471412839932633409230905446),(474,1825629815405912092242252031639556),(483,107598235323379625314517013),(489,1031443625975373988),(494,990910679573102740),(498,10330559516384881221640),(501,103367511432038939215175750),(505,1031441423663308934),(507,12483272762),(510,1693418338057379865),(517,84628386433217747979804692),(520,12544222866021097381913),(534,1022641234502095135462077472788),(538,10883876259756947587076),(547,12544222869320035377172),(556,37220919445650406879780707440288571408),(557,56494765991440855491439745914795950100),(567,131957100593356),(571,1053963823134769180),(572,114362498449553),(574,1135030266232471708),(576,9076766462650938220691),(577,104465953955993),(579,12913153249393756520478),(580,12913288357932669026334),(581,12913288357382577635358),(591,1008928926708973726),(592,1144037465621479582),(593,1144036915530088606),(595,93393098625440303915671572),(600,1343641),(603,626470506108471749212726517894),(604,1085489020862660816),(612,13134568228071808999492),(615,255045572327589054522597621764),(616,14647192232167689969698),(623,1053968771944571042),(629,107605761608481292780216356),(636,129757741613220),(639,140200283406496),(653,631422266524052355272494284934),(654,15973802119),(656,130857387614374),(658,187470289600532),(660,126941712560545388294848554),(664,28683385836118142332270315980964047803659843584004),(665,127006345199799),(666,77078097879502844098707639),(667,529870376669163829950157144080),(674,9297888682611179692156),(679,1026922973514604573),(680,15237582615918338859061),(688,139104126533676),(689,2721009455905194350496805312209032957884858520),(690,1135039063399366828),(691,77078097884008095074148565),(693,1139534415213011092),(696,1648378493627318318),(704,9408924976508807946374),(705,140204511649967),(706,1080995317913796782),(707,139105066270805),(708,1144045712696983726),(716,3210116308882340356121),(720,3984965149813752897572),(722,302086991478316143573624832025),(728,125906430910627),(750,1396185707433091110),(752,9408965512753342562463),(763,9408924949567954428038),(766,103368729025234195102474310),(767,1148555909125472358),(770,26599504347338682325344261),(774,102761941677051505598177305),(778,74357608907455764484284594),(794,140203706269886),(795,140203505017022),(801,9777071615334374490116),(802,3006743),(803,14647012050793696116740),(805,1107989974287311011),(806,10883966329550874533906),(807,15089733908562725355524),(808,15089787958356128956422),(809,16980517069),(810,3449141),(811,12544222867120810532893),(812,3547417),(813,841875700385926278049407082516),(816,1531272257522393108),(817,14462598659850004201478),(818,14499546213186808733714),(819,14794640053176776130566),(820,2877899257575297327108),(821,309521886412761358952064237618),(822,3186967),(823,9003002020299303198868),(824,127008023019673),(827,3210116305033915211784),(828,3514649),(829,11437373172956055093273),(830,3219739),(832,1022435876964696212),(833,3514653),(834,3547421),(835,140203907711207),(836,37783285735956404582653972),(837,3252519),(839,125908377190553),(841,64986552030362043277246598),(842,4482947375374922244458048463773841),(845,13909259411126936313876),(846,140203236540591),(848,123159665344601),(849,139104127500388),(850,3547447),(851,3383611),(852,3416379),(853,1080989263283986477),(854,132506520682669),(855,774708206148550700),(856,1148553159742546110),(857,1148557009375518854),(858,3219781),(859,604187585438372524096201154662),(861,76473450488750592482508852),(862,3285319),(864,107605761626497342771732516),(865,103367511405016791560798230),(866,6789149506834017755287),(867,15053020595190753755202),(868,3481959),(869,9335119977568653639776),(871,1148553159608295614),(872,3449173),(873,123155503587413),(875,140200082071712),(878,14499618272979467206722),(880,3318111),(881,75566940623005555088785586),(885,1144003375592931454),(886,8486529183691675041897),(888,3514721),(889,729668911339962396),(890,1035916984536039526),(892,7221379650771543236786418746949652),(893,3449189),(894,3481957),(897,3383655),(899,1053962173935091798),(901,954852191243370580),(902,11400637310795862392858),(904,1071983720276877478),(905,12617996332616766644249),(906,810737003167514676),(907,16175169741),(908,1053962173263822902),(909,729666712316706840),(910,1134996176338190460),(913,3449209),(914,1008895386771816544),(917,12349145127),(918,1148544361635717254),(919,118208037331092),(920,3416445),(921,1053962173800874068),(923,1148550411231879302),(924,3383679),(925,1396149973036736534),(930,990909029164671124),(935,1085491220020109472),(936,9003078578194030895252),(938,983017480915911197966488092676),(940,1031445275444158674),(941,16175169681),(959,986391134744920196),(961,8892402629996791455965),(975,1148550411231879381),(977,1053962173263609884),(989,75566940582470409327886514),(991,1053962173263740972),(1003,139654151848081),(1005,1053962173263806516),(1014,102266795630643),(1015,279253417023684628),(1017,1080995318115123374),(1026,84122707067025),(1028,5071211541165355067697820354396340),(1029,468422743449575460),(1030,8486515705332882202726),(1037,123159664853081),(1038,8264871011734195830873),(1039,12618536781614682906703),(1040,100063880069148),(1042,7895936130260004798553),(1044,66801010733993954571919496),(1045,8892344074404938121361),(1047,1130524467246309524),(1049,140204712902839),(1051,93998336303003415255498774),(1053,1135035763589218428),(1056,15503909047),(1058,1139541013557887076),(1061,35667148997748098599198745),(1063,140200014946454),(1065,1144042962843959422),(1095,131956832239721),(1096,56830784998207272559928974162472091673),(1097,1139531116543770772),(1098,117657945514073),(1099,127005942538376),(1101,3416373),(1102,3088693),(1103,140200551514246),(1104,1396185707433091094),(1105,15384998937023700443156),(1106,102816551452700),(1107,9408938480160462266546),(1108,1148541614467752093),(1110,2150158270771006118228631549427716),(1111,138548935122972),(1112,1139543212245655748),(1113,3416405),(1114,828753601908318341),(1115,1148550411634393278),(1116,169328482099220),(1117,4353900024138769514516),(1118,40545916536407217510339082344980717604),(1119,1085497264917741713),(1120,3383607),(1121,2941285),(1122,292185284589678529463749853209),(1123,8892344075504718184593),(1124,7010591510956984156304),(1125,169328750534676),(1126,3514709),(1127,37782916774040687840886804),(1128,37783433354950488090910740),(1129,1148555360443547831),(1130,101166211080337),(1131,7932955736791659724953),(1134,123706736386182),(1135,84631596171194570847207444),(1136,1387164214124494893),(1137,138548934877212),(1138,12751986841),(1139,132506923622615),(1140,8523427186984063484040),(1142,9002839869819446394901),(1143,240188176125331214833752940564),(1144,2531609),(1145,12348547105),(1146,465557787926264815280205399265674623598614),(1147,9076798002144061595846),(1148,3547445),(1149,9408852908468806017184),(1150,9076798002144061595798),(1151,1108016365720871078),(1152,9076770979996407218326),(1153,1148518522240082054),(1154,5111771406496881127739959891296404),(1155,9335178535360133816533),(1156,1135036313747824796),(1157,2150158270771006118235229424582662),(1159,134702322122836),(1160,12544222866020157857812),(1161,1013411081497002120),(1162,837758600931737658),(1163,8449581680387482132614),(1164,4611965274043434958874),(1165,954858789118541908),(1166,9003033546046450606276),(1167,1603338098971279396),(1168,132506252263577),(1169,468424944620576788),(1170,91270472212616),(1171,7859141721854412218504),(1172,125908847091925),(1173,14020088513050138288157),(1174,9408839395470833500310),(1175,16175169761),(1176,17047142519),(1177,1531271707766587412),(1178,8412544058910582046852),(1179,3416421),(1180,12282355862),(1181,855785096552407190),(1182,954846687443263509),(1183,105015910989958),(1184,1396149973036736550),(1185,7969723103255637049476),(1186,140204511707319),(1187,1387138925356941332),(1188,1697886199932551188),(1189,1148555359906619582),(1190,127008962683044),(1191,125909249728676),(1192,12148121753),(1193,1040450275608510614),(1194,7969961814379738636420),(1195,1148557009039958236),(1196,1148555360108110007),(1197,1148557009576886492),(1198,77077913394049357761151110),(1200,1139548161054449861),(1203,1535756613347213332),(1204,1139540462795399294),(1205,1148550411902910637),(1206,1107988325019869207),(1207,12349366408),(1208,1085491220019675289),(1209,16980598910),(1210,1139548709870731366),(1211,139104127590618),(1213,1148555359034204350),(1214,1148519072331612310),(1215,1396198906136059959),(1216,129757741490339),(1217,1040453574143393942),(1218,129757741859029),(1219,105015709917320),(1220,123707810316445),(1221,1603340847884836900),(1222,309521886043754414385807376404),(1224,140203907481775),(1225,11585127269531094761514),(1226,1540282755446382614),(1227,1040450275608150166),(1228,9297974263098257735804),(1229,12751995033),(1230,8892344075504449749137),(1231,125909249728645),(1232,9408965510005368668294),(1233,1085491220154351769),(1234,16175186065),(1235,1098995421160874117),(1236,139104396075216),(1237,77077323003656810347806872),(1238,1099008067222937796),(1239,1099010816002007236),(1240,9003002020299303198916),(1241,16175186145),(1242,140203907670224),(1243,1148557008972865765),(1244,1148557009375551696),(1245,1144045712361414830),(1246,73752924596188818204934349),(1247,12751937681),(1248,3383639),(1249,1387155418031357977),(1250,9335178535359798354125),(1251,127005875183766),(1252,7932928714643804045465),(1253,1099004218327728261),(1254,139654889193569),(1255,1099008066820260045),(1257,73753109104167449840492708),(1258,1031443076219551892),(1259,12544200349672563974212),(1260,14610298737421724516418),(1261,132506990682257),(1262,1040435979876753586),(1263,226507315019864),(1264,65289927187904617560309896),(1265,108203214782563847118823462),(1266,12349341759),(1267,3837377679276154200109),(1268,13208400242012121243718),(1269,15503646856),(1270,26598323548540835505274888),(1271,1008905833407463520),(1272,421969743184182849975524084990973204103172),(1273,169328482099236),(1274,12544339963460102823956),(1275,8707894648066151055508),(1276,9261121310098747441318),(1278,12544348967910376710169),(1279,3579060210200035606557),(1281,11437512780696078565398),(1282,26598323611591230288461832),(1283,29319587310865558299418632),(1284,127005942538419),(1285,27808540860944495759736852),(1286,9335178535360469369037),(1287,77078245471474781429055651),(1288,139649520476204),(1289,12349391001),(1290,3252549),(1291,1387141124380196884),(1292,12349390993),(1293,134706349531311),(1294,139103993372805),(1295,1387155418031472665),(1296,1085498367919530129),(1298,105015642554502),(1299,1026937276964839561),(1300,12752183456),(1301,121510532063430),(1302,9076793500193768792262),(1303,17047617661),(1304,114359947894924),(1305,7822230225905956069522),(1306,1085497816955330684),(1307,1139541013557977306),(1308,139104127500332),(1309,9076653869361651925167),(1310,1085493417432424612),(1311,187470289715220),(1312,27808540860944495759736861),(1313,9298154428528259072029),(1314,631423777976407215946939539619),(1315,972878685320454292),(1316,77077913394049357760962694),(1317,1099004218327867525),(1318,7099685189522523655457626275430420),(1319,85837312243812533516058644),(1320,10330856773201271357448),(1322,1387155418434150425),(1323,1139541008322428956),(1324,26599578012717786016718868),(1325,1085491220154384544),(1326,108207679151342560238952546),(1327,3490021404),(1328,1139548160853319900),(1329,11437512782895235981337),(1330,8276064954694311554513083642109972),(1331,7969822190145161576581),(1332,234970917046957106232311787439121556788302328103043078),(1333,564532698138107373520033136656),(1334,31060032041904160473561125012703293039438213578768),(1335,12147064860),(1336,132505648283793),(1337,1148553161084854494),(1338,1040454672580345942),(1339,1085491220020125856),(1340,76775681867052368005955670),(1341,14056833363716612849684),(1342,9408852908468738457753),(1343,75566940623001157109194899),(1344,12544200349122673451028),(1346,1139543212379906244),(1347,28412966877252667945926681),(1348,1031443076219175060),(1349,828762948495507592),(1350,12349374609),(1351,887309743919513732),(1353,1085491219751534728),(1354,1085497817693896828),(1355,1148555360443162791),(1356,84628386437707053687554068),(1357,12349374617),(1358,1139543212245614718),(1359,2393557092557860895833532154454036),(1360,1062975420436226181),(1361,13872483024816367525927),(1362,1144036915530088609),(1363,114358336675909),(1364,2793783),(1365,3579060210200169848857),(1366,1042378157802076468892043608100),(1367,1139531116745236628),(1369,9003002018649968648388),(1370,9002984003701568995421),(1371,4381530368342877992108847482986632),(1372,1026942225304035460),(1373,609131789255712101706524459157),(1374,9002984002601856040981),(1375,13134969048988400787554),(1376,12349390857),(1377,101166211047557),(1380,140203907711151),(1381,196270745256024),(1382,35667296643782474791059492),(1383,95668317429894),(1384,1108018015256764582),(1385,12148064420),(1386,1139540463466594500),(1387,27808540860944496162414612),(1388,1148557009375518910),(1389,9371648620262064889941),(1390,9408852906269715611846),(1391,9335137999113988522038),(1392,1148555360443703471),(1393,7969822189595405746312),(1394,7969817686545936883848),(1395,9408951989860101210270),(1396,1507463),(1397,671093525257576533),(1399,1067478470241067140),(1400,1058469072567173276),(1401,132505111470277),(1402,15369437317),(1403,13135149241901763043426),(1404,12349390981),(1405,1148519072331612335),(1406,6369444227231715122961091739967534),(1407,7859263336088861835398),(1408,77078245480485829914345686),(1409,7896030720696392024215),(1410,309521886043736399437541646361),(1412,135255904018595),(1413,125906430632069),(1414,129758144536789),(1415,135805525598372),(1416,1099010815599329485),(1417,1031448024156119197),(1419,1099008066954502349),(1420,1099008066954502308),(1421,1099010816002007204),(1422,1148550411903025342),(1424,1391671665398423588),(1425,16175186125),(1426,1148553161084461231),(1428,102762089264516544363667481),(1429,154484940767252),(1430,5071211541165170586751232246169757),(1431,11437373172956055117849),(1432,26598397412078324008796180),(1433,15369412774),(1434,1139539363417989216),(1435,1031445275444158612),(1436,1148550411634622630),(1437,74357940935343790536409266),(1439,114911314493585),(1440,9003002018649834406021),(1441,1387164214124453908),(1442,140204578832588),(1443,77078245457955184641704070),(1444,619044376439724661944037318790),(1445,990910679572750469),(1446,6641530511650326749316),(1448,1387155418165714973),(1449,1085489020862660753),(1450,1148557008570065101),(1451,1053968771273293926),(1454,73753109063630655013429458),(1455,139103656787996),(1456,1053965472738410592),(1457,1053967671761666148),(1460,544759509646406076895413289100),(1461,11400511223751936237593),(1463,1148548761762529414),(1464,75566940623001156840734867),(1465,9372085528807870210174),(1466,76473450488741795987030100),(1467,140203706245335),(1468,95668317397126),(1470,140203907670161),(1471,1144037465621479585),(1473,140204578537635),(1474,138548666441752),(1475,138553498730520),(1476,9371761230047717007486),(1477,9335106465120168116248),(1478,77078245340847849830817926),(1479,116558433886297),(1480,10404346509172259651611),(1481,11141414921),(1482,131953543389330),(1483,132506520780973),(1484,99516876472364),(1485,1531274456680013844),(1486,9224484556820459643050),(1487,1135006622973837436),(1488,1603411766384828452),(1489,1035951622642147430),(1490,7969822190145161560209),(1491,9408947483511224983702),(1492,828757999954935942),(1493,828762947757260934),(1494,8486515703133523968136),(1495,9372085532656764846254),(1496,8855396511171925418130),(1497,1387155418165714969),(1498,1067479570826682530),(1500,887299847174111366),(1501,1080981020705308821),(1502,604181238061297200779406622854),(1504,8265100711259184210016),(1505,604187585586005030628732084429),(1506,132506520756388),(1507,84628054238689389359341587),(1508,89070643503128),(1509,9335137992517120360656),(1510,824258248618262662),(1511,12618577296968697438233),(1512,1148557009375502556),(1513,3210116305033915269145),(1514,12544200351321898524692),(1515,631422266634732819714751594641),(1517,1085489020862660813),(1518,1387138925356883993),(1519,1107989974220185766),(1520,125906430894216),(1521,9408839397670125191322),(1522,108314244710533),(1523,76473561115161943271424196),(1525,1135037413527871660),(1526,1693418338057461785),(1527,1387164214527172653),(1528,73752592523240603133313113),(1530,4685738737340367683604),(1531,596756620582851308773912789128),(1532,237708063293524588113074135046),(1534,84628386433217749590450201),(1535,75566866790984467414089906),(1536,37886730296377636671839962307285270660)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400305,get4 s2400305 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400305 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x257225ac553125d 0x233a315c9db113e 0x4fc40987ad08ae 0x123c1e08be30282) (w 0x14ec2a3855516ae 0x3a431c88850c56 0x21c43b384b51106 0xe43f280bf00ba)) (q (w 0x6fc37a81ab0f1a 0x216c0af8365039a 0x103452c41419102 0xd963fe886702bf) (w 0x2204442833f0446 0x5d415b88830c72 0x1eb405b805d10e2 0x1f943c68767056a))) (q (q (w 0x13fc44242238072 0xadc44143c18c72 0x25d2111c2230782 0x22c4530859506ea) (w 0x1d3c44043c18aa6 0x50402e887108d2 0x1f245f7887889ff 0x11ac160889b063a)) (q (w 0x6a433d87ad0d3e 0xc0c3fe886705a2 0x2204442833f0f3e 0x1d9c27f88830c72) (w 0x5043c6805d10e2 0x1f9411188130466 0x1e7c1b2431d8072 0x18e44408885067e)))) (q (q (q (w 0x2dc0ba81410ece 0x21c418e818d0f5a 0xe43f2878d00ba 0x1740a1887086cb) (w 0x2abc60087fc8287 0x189c5ab8af905ae 0x12142b6852b0452 0x1adc25e89b3125e)) (q (w 0x61411384230742 0x1a4439c876711ba 0x180423482c30b92 0xd9444188810286) (w 0xc740c687ad047a 0xe43f2805d10e2 0x88c40981410f1a 0x220c23488810782))) (q (q (w 0x50402e887106ca 0x50e22b88a28283 0x88e02e84b510e1 0x29dc2608bcf10cd) (w 0xc7602e88710742 0x11c5fb8bad1525 0x117c18e817507ca 0x16542a4855916ae)) (q (w 0x88c14b83a10ffa 0x17443883c30282 0x1a6433c86911382 0x220401c87e50f1a) (w 0xe40cb87e48447 0x28c20cbc2230f1a 0x14ac0408b57070a 0x26cc4c8848f092e))))) (q (q (q (q (w 0x221449783a114b6 0x1d9c2f98639111e 0x104c02e8871044e 0x1f940cb888301d2) (w 0x1e340a083010072 0x1eb415a88128447 0x1c8447c81431196 0x1f9405f82230e52)) (q (w 0x220c3c684130072 0x123c52d4143832e 0x15d45248b570447 0x276c2c7839f113e) (w 0x17443887670b2a 0x18e4442888101d2 0x65c44180390fca 0x18d42c08a5a863b))) (q (q (w 0xbfc463889e86cb 0x151c5ab848f06ca 0x17443887670aaa 0x22040a180e90282) (w 0xe43f28639110a 0x50e18e81971106 0x21c40a1874f10b5 0x12b42c9419780ba)) (q (w 0x11745ab8575163a 0x21c40a1885b08ce 0x12cc2c9431d80ba 0x65c46e857d0c6a) (w 0x1744388767063a 0x11ac5eb8592863b 0x1a7c44d823d0f5a 0x1ff43cf88670cf6)))) (q (q (q (w 0xba440987ed074e 0xb4417f82e3113e 0x1f943c68767063a 0x50c42d81410072) (w 0x162218ec05d10e2 0x203443843658456 0x22140a1885b00ba 0xc040cb4143863a)) (q (w 0x50644081410286 0xcda0a1c1911339 0x1744388921033a 0x125c25f41978282) (w 0x21c45d18140833b 0xc761f3833700ba 0x151c1e0c5750b1d 0x21c42128396895b))) (q (q (w 0xe5e2e6814100ba 0x22042f2856711f5 0x13fe4418639110a 0x21c420f8193072e) (w 0x22121cbc14100ba 0x1f9431c80e914fa 0x21c40a081930072 0x12d4441456780ba)) (q (w 0x216c02e88710ace 0xc744338881072e 0x25ec0a1889e863b 0x1d9c44285870926) (w 0x50402e8871083e 0x21c44d181408287 0x191407b439780ba 0x2740ae82010ae2)))))) (q (q (q (q (q (w 0x1ce415482a70c4e 0x180434887ef0d4e 0x1fb4409821b128e 0x289449f80810ffa) (w 0x50408a82270ece 0x1f9418e8879036a 0x1a5207bc2d10072 0xe9c26284710546)) (q (w 0xe5c242849501ee 0x107c1f3820d0326 0x50c0a0805d10e2 0x3de2b388831102) (w 0x5040a1c1931335 0x3dc18ec05d10e2 0x11a44b8888081ef 0x50402e88710326))) (q (q (w 0x3dc42d84ff072f 0x21c40a08193083e 0x65c44040f780ba 0x64c4418639110a) (w 0xe5c0a0805d10e2 0x3dc19b8ba2832f 0x3de02e88710282 0x65c42d80c316bd)) (q (w 0xe5e01c87e501ee 0x2214151872d1311 0x21c40a087670c72 0x216c06187ad00ba) (w 0xe5c44180f7032e 0x2b8207bc0390fca 0x15d42a58203173a 0x123c0408b570bfe)))) (q (q (q (w 0x12fc0ce882b073e 0x5040c98767098a 0x3dc3e4805d10e2 0x65e4408639110a) (w 0x146c04a81250605 0x123c5ab855d00ca 0x1d9c1d388c712d6 0x17443881410326)) (q (w 0x1f244408639110a 0xc72032c19701ee 0x22143b38065113e 0x28845b740658c72) (w 0x2d5c2ba854b0f06 0x3a442d845d08ce 0x18e4442888100ca 0x21c401c87e50ece))) (q (q (w 0xe607b87c900ba 0x1f2401c82c31105 0x18e43b9403981ee 0x230433d875d1152) (w 0xfc14b81f680bb 0xdb2032c74d0086 0x16b41fd40f788e6 0xfc0f941258b4e)) (q (w 0x17941ff41418086 0x1041d483ab0eba 0xe841a54197808a 0x4920cec045007e) (w 0x4a2092c0450082 0x2dc48d8741084a 0x1d401f80410186 0x4a6056807d00f6))))) (q (q (q (q (w 0x46a101c44917a9 0x1d4c01a811917f2 0xc761c28594806b 0xd7c1cf814502b2) (w 0x5163b5800b00f6 0x1dac0a2822306d9 0x2c15a86390dd6 0x1dba0a2c00d0006)) (q (w 0x5160a28223858a 0x2c160806916d1 0xd8403d80750006 0x25c2034c14506d6) (w 0x3cc01a4075831a 0x1743ae882505a6 0x2f240738a631356 0x1a64460867900ea))) (q (q (w 0xaf43a588b90d22 0x1dbc31c86eb0ed6 0x2c48a8239058a 0x9cc022800d0006) (w 0x12940a380650bb6 0xad40c68069015a 0x3a415e874a806b 0x34005846b0e16)) (q (w 0xd400184710ede 0x1bb42bc851c806b 0x2fc0da894680bb 0x1c9431f822280d3) (w 0x34001800b006a 0xb0c0e88140806b 0x2f44001800d057e 0x1014092875c80eb)))) (q (q (q (w 0x1d43b5407b8802 0x202c28f86ec80eb 0x1c2c3b2807b036a 0x172c2e485c70e96) (w 0x11402185ab0b4e 0xc005800d00ca 0x13840e881f280f7 0x10c01f800d0006)) (q (w 0x39c25a876481cf 0x1d8416182bf01cf 0x1d43b9863d0ed6 0x3de23180f680eb) (w 0x1d41bb83810b29 0x1d2c1188a40824b 0x11143798065057e 0x1bac0cb840f006a))) (q (q (w 0x10dc22f87250c7a 0xc03a80f70e16 0x17203ac00d0016 0x17600680030016) (w 0x1dac092807506d9 0x6d4200880a80eb 0x2c043b2805d1202 0x1d2c29c85b309aa)) (q (w 0xadc15f8747040e 0x1bac2a485750586 0x129431e8af10ed6 0x3400180410016) (w 0xd4032807d008a 0x10603a860906d6 0x1043b082c301cd 0x1882020c76b057e))))))) (q (q (q (q (q (q (w 0xb0c2a4874700f6 0x1dac02080750c12 0x23840da8b208083 0x5b441240758462) (w 0x19413980450802 0xc00586390dd6 0x1dbc31f8761001a 0xa7457440458082)) (q (w 0x174279819c80f7 0xa8c02285f303e6 0x1bac2ed8043007e 0x226c390876b0c72) (w 0x18fc3b081291172 0x2c00680350de6 0x194020876f0006 0xe574807b0e96))) (q (q (w 0x1dac31f892f0ec1 0xe00180410ede 0xe2005c5010bdd 0x14042c4400d912e) (w 0xfe2808336806b 0xe2020c4d30071 0x140426f404389b2 0x17628a8038808b)) (q (w 0x223a032c5790071 0x146401c407b8a02 0x39e28f803880fb 0x161207bc50103d5) (w 0x17ac01c41258a02 0x506280872c8253 0xe20a2c5e90071 0x79c01c416d8bc6)))) (q (q (q (w 0x67626d8038832f 0xe20f3c5130071 0x15fc01c41eb8ae6 0x88e2bd8038840f) (w 0xe219bc3390071 0x145c01c41e183c2 0x7960f280388673 0xe21b6c9530071)) (q (w 0x265c01c4385936e 0xfee4a68038872f 0xe21ffca0f0071 0x1a7401c4449936a) (w 0x134e50d803888e3 0xe226cc6870071 0x29d401c44db962e 0x13fe359803889bf))) (q (q (w 0xe2289ca850071 0x2c6401c451595b2 0x146656880388a2f 0xe228dc8e70071) (w 0x268401c451d916e 0xa3e14780388a3f 0xe229cc5830071 0x260c01c45218a42)) (q (w 0x15ce42080388acf 0xe22bcc9c70071 0x19c401c457b93d6 0x7a60f480388aff) (w 0xe22c0c6370071 0x282401c458396fa 0x162647f80388b0b 0xe22d5c8e90071))))) (q (q (q (q (w 0x14045da45ad93ba 0x17a658480388bc7 0xe22f5c501175d 0x271401c45ef8e22) (w 0x18ae28087f28bff 0xe231bcb390071 0xdfc01c45338a66 0xdfe28087d68073)) (q (w 0x26321b2c50106c9 0x186a280c59d0b46 0x233439a859d93ea 0x140412e86990caa) (w 0x18d212ec4570186 0x2f9a322c57d05d6 0x104c40e870b0b92 0x1c6c18683110802))) (q (q (w 0x121431346498006 0x4a40cb80e68ce3 0x11e61d284788d0f 0x100440e8add1049) (w 0x1a760018311061e 0xfd2359c0b71531 0x104c2f946b78832 0x1f9c12187fe8ddb)) (q (w 0x299a379c2270bb6 0x1bd64aa81030532 0x115c20283ab1415 0x50c43947118186) (w 0x221a0a1c78f0c7e 0xc040472d8c7e 0x50600181408103 0x23723a0c003127d)))) (q (q (q (w 0xc0ab47478006 0x1d2e001889e82af 0xd723a6c0031449 0xc188435d8006) (w 0xda600183688623 0xd9a3a7c0031285 0xc18943678006 0xc36001830c8627)) (q (w 0x2a3a3a9c0030efd 0xc27f475d8006 0x1d860018ace89ff 0xa3a28fc0030a3d) (w 0xc481428f8006 0xe5600183948ecb 0x2d22349c0030d25 0xc5a347678006))) (q (q (w 0x1dbe0018b8c8ed7 0x2de2080c0030201 0xc57f47738006 0x1e0e0018baa8eff) (w 0x2ea23c6c0031779 0xc48b479f8006 0x1f260018bcc8f5b 0xcfa192c0030649)) (q (w 0xc5dc433f8006 0xb2600182c88faf 0x12da39bc0030e6d 0xc2fb44b78006) (w 0x84600182108bef 0x221a001c00307e5 0x118c23743f3945e 0x94400a47e588e6)))))) (q (q (q (q (q (w 0x3ac402424f849e 0x8342b242518e76 0x1fce15f88868acb 0xb043e547fd8d56) (w 0x203607988a09017 0x256a409c74b0c65 0x2d8240ec5c70a9a 0x16e430586091622)) (q (w 0xa6436b48258b8e 0xb0c5a187c49057 0x89c2f9872911f2 0x148c27f48418186) (w 0x2b5c40748419082 0x21bc54e82b7088a 0xeac31180c31082 0x17de17485f69083))) (q (q (w 0x215c43186a11081 0x230439582769083 0xb4402a8b510d22 0x1794570876f0422) (w 0x17dc3fc82311082 0x1ea415182270c0e 0x284a420c857058a 0x1a44460827703a6)) (q (w 0x2d4415b880f05ae 0x21dc42b82270462 0xa8c16287a91082 0x211e3a683029083) (w 0xbc49a84b70e49 0x7dc4b78281100a 0x1d3402a82a303f2 0x76a42dc2c304aa)))) (q (q (q (w 0xc0c46480810242 0x1fe442d89bf11ca 0x1d2a420c2a31082 0xb4413b81d311aa) (w 0x21ca42dc2a3044e 0x210643a87891082 0x5b2433c197050d 0x9ec36186ed0a12)) (q (w 0x23044e087211122 0x3cc20986911136 0x2c8c5bb86ca90e3 0x1d6a43cc06509b2) (w 0x21e4291886f0aa6 0x1bb42f28ae10422 0x226c438872110c6 0x148c26c48798c0e))) (q (q (w 0x89c43c88b89103 0x22e243cc231017e 0x2f2441c72911f2 0x191c36e888588aa) (w 0x80452686e70dca 0x7fc1538627085a 0x1ce446680f101da 0x1a642cc87ef0d4e)) (q (w 0x1ea430082d70d22 0xb144078bb30f8a 0x163c2b682b70586 0x8c43af8823107e) (w 0x2fc209887910ee 0x19c42b3488d844e 0x218c29083bd0ada 0x22842cc81d301d6))))) (q (q (q (q (w 0x203c30082d70bba 0x230439c8227056e 0x148c0da89470d22 0x156c365886f0f8a) (w 0x1bb444685530ab2 0x89c43c88771106 0x11c52843bd817e 0x4a42c2800d051a)) (q (w 0x28ec082400d832e 0x1d6c392874d049a 0x154c2d88af50cb6 0x1bb4006852310de) (w 0x226c33c88cd0e42 0xadc407823d0d32 0x1fe416282970f52 0x89c43a8873077a))) (q (q (w 0x210442b8413017e 0x17243058906851b 0x14865868b34877b 0xd722b3c2c310e9) (w 0x32c09180d912de 0x2cd45b083db07c6 0xa8c2e485bb0c12 0x16163b9812e8247)) (q (w 0x48c2e48a0d10e5 0x196e36586208b33 0x166609185c90b32 0x1dcc0c782e502ad) (w 0x55a365c5b50b86 0x1b2c09880550e9a 0x170c2da83d107aa 0x47c18141578546)))) (q (q (q (w 0x4ba08fc2a31276 0x1d34142877300aa 0x92c2e2811f05ca 0x32c06c872509ba) (w 0x2cd415185c907c2 0x7fc29840d982ae 0x36621380d8823f 0x55e2a481eb0b1d)) (q (w 0x2d4c47285770101 0xa1659a88730b1e 0x14ec2a6807510dd 0x1fe4213828507a3) (w 0x14c659a812301b2 0x14c42a6c15710e5 0x153459a4531966a 0x148c586886e8d97))) (q (q (w 0x230439589409083 0x2c3443788e10d22 0x1cae11882a300b6 0x14c416886cb07a2) (w 0x166459a80d90ff2 0x1caa06cc7c50246 0x3641eb828505a2 0x172432d87c507a2)) (q (w 0x196a091c60906c2 0xa1630483610b92 0x78c116857710e5 0x16c414877305fa) (w 0xfc347422d8546 0x8143eb81ee8a63 0x4b43b980fb03c6 0xa8c02d822d1052)))))))) (q (q (q (q (q (q (q (w 0x4b614283d907ae 0x36409681230ff1 0x165443941238a9a 0x2d841be8375025b) (w 0x144a06cc0d90246 0x3641464123864e 0x2d7206cc56710ea 0x2c340f7c5c9166a)) (q (w 0x148c43786a30832 0x8161db85f3001a 0x131c1ad83330a19 0x163c437876b0ada) (w 0x152458688410eb6 0x10040f785730c12 0x1a643818679040a 0x203c05b823d0d22))) (q (q (w 0x21cc16282b70f52 0xedc14b8789044e 0x1ea411e880e840b 0x23e4116c2c5056e) (w 0x8163c482050e52 0x2982116c22d0f11 0x21bc35188250a42 0x17cc439800d0a46)) (q (w 0x1a6444d86790e42 0xb143d480b7045a 0x89c14b82051036 0x21040f542058f12) (w 0x25dc530858f166a 0x2cd45068b60845b 0x8b4437852302ae 0x194c5b0422d8b92)))) (q (q (q (w 0x1992116c22d0c12 0x1ae415480ed0272 0xcd416b86011142 0x131c28688770aa2) (w 0x203c437856d0aea 0xf4415b8b0d0b1e 0x10341db81ef02ae 0x1c842f984011036)) (q (w 0x226c46086a70e06 0x1ea405b88b90d22 0xf0c113822d058a 0x21cc3fc82310f12) (w 0xa3443a80d9040a 0x189a06cc5670f8a 0x1a2c242870f0ae2 0x7ec100803b0726))) (q (q (w 0x177415489930266 0x21dc3fc860105ae 0x1bf44c584ff051e 0x1a5c46086a70e72) (w 0x6d41198bef0d22 0xadc29d886f101e 0x21cc3108a61058a 0x118c30585c9044e)) (q (w 0x1d2c2f08080840b 0x36410287c4845b 0x36643a828d0ace 0x21d406c82bf0fc1) (w 0x81620c836c81b3 0xa1612282470e49 0x1d52146c0410b89 0xbc412c801d0132))))) (q (q (q (q (w 0x27422c813a8133 0x1a9c15382a90402 0x1cc33f80990d22 0x20fc411875f0cce) (w 0x27606c880f0bf6 0x4ee26c8b230ad1 0x18dc03285890086 0x185c0ec804382da)) (q (w 0x1c32147c1d301b2 0x1cc04e8099085e 0x17ec41f88230ebe 0x249204cc0d9101e) (w 0x2e1c48c81ab00aa 0xa3c04c80f102ba 0x1f1413c894103a6 0x185c1188273044e))) (q (q (w 0x364439863910ee 0x7e204cc083101e 0x56417d808b8116 0x52409987a90316) (w 0x96415481ab015a 0x1a7c44d86a905e2 0x9cc16884450132 0x203c2fd874b0462)) (q (w 0x36431c887705c6 0xee419383e2813b 0x21cc2e68b1b16c2 0x1b1c1b7845310ae) (w 0x186c3278445085e 0xaa410782010136 0x208c3af85fb054e 0x21bc39886a9107e)))) (q (q (q (w 0x6b40d981ab11c2 0x226c12c80ad04ae 0x3643e282310d3e 0x5b403286308137) (w 0x2a241e983e28293 0x27da107c5cd064e 0x2d84196855508ea 0x2dc15a87a8851f)) (q (w 0x964258878905e3 0x1a7c44d82570356 0x26e04d880f0462 0x18dc2dc8ae10a3d) (w 0x18e443b432d82da 0x364439832d06b7 0xa8c509432d83a6 0x2d8413480808727))) (q (q (w 0xfe41ce874b093a 0x24a41db84b916a6 0x206c3698ba710ae 0x18e443b84010726) (w 0xf4606c887301d6 0xe4c40d85e506b5 0x1d21e8c0d907a2 0x2b8404043d38a82)) (q (w 0x186c24e8b530bea 0x106422283f9174e 0x10be2f28929076e 0x15f422ccb2316c1) (w 0x12740b9426984d2 0x26415480810266 0x1a9c3b082b5101e 0x186412e87a90d22)))))) (q (q (q (q (q (w 0x215c05f859d013a 0x1e245978863085e 0x21cc31c88770726 0xf4434c88cd01d6) (w 0x195439a83d310de 0x9e44a081d3065a 0x3644f982310136 0x9a204cc2270f8a)) (q (w 0x2640b9c57d16ee 0x215c05f859d013a 0x1a6446680eb085e 0x1e2459788630bca) (w 0x18e443b88730726 0x1cd41e9886f07a2 0x25040e9832d0caa 0x27cc118809b04f2))) (q (q (w 0x26606c82270f8a 0xe74108861116c1 0x16543ad85750afa 0x218c04c853b0b1e) (w 0x21dc1c98789165e 0x25040e988730c72 0xd0204cc0d90136 0x84404085bb093a)) (q (w 0x17943a581730bca 0x27c4431808306b6 0x7cc1518789165e 0x3ac41f882303e2) (w 0x9e44a0832d03a6 0x21cc06c82270462 0x26c04c81ab0366 0x135c18940998f8a)))) (q (q (q (w 0x27605b8a588137 0x21dc03285810275 0x185c43783d30c72 0x26443982d101b2) (w 0x184422c413b8f8a 0x5ce03281490b02 0x3620d9c0d906b6 0x6cc439432d8c72)) (q (w 0x21da0d9c09905a2 0x32c1f0434182e6 0x73401f874f076e 0x16c3d6868f037e) (w 0x2d821e8c3270b9a 0x2d4c108839d0c1e 0x179435882690972 0xb4406c863910ee))) (q (q (w 0x24a41e9c8730132 0x10040d983d11036 0xddc1a8442f8276 0x1794367437786f6) (w 0x36431c887706f7 0x183c4a5445985a2 0x18e443b84758aea 0xb4423a451381b2)) (q (w 0x11642898b6088eb 0x4ba191c2d10646 0xa8c07e815516fe 0x6fc0e685a70e4a) (w 0x151c27c89ad08ea 0x16c1a8839d16c2 0x1a84369832308b2 0x264200842f10ae))))) (q (q (q (q (w 0x120a07ec8730276 0x21c450f41558546 0x1c443d481550f12 0x89c308837b10c6) (w 0x364118863910ee 0xeac07988f48647 0x2d842aa871686f7 0x17cc1bd88630a26)) (q (w 0x226c46089c10e42 0x8c41138a1f0d22 0x1914573826886f7 0x1e2447289bf0102) (w 0x18e443b832306f6 0x106c1e8426981b2 0x9a442b83238a62 0x1194147437b85a2))) (q (q (w 0x2dc58d820f0f52 0x27cc12c81ab015a 0x8c439488f9051f 0xa3a1e8c7890b9a) (w 0xa3e3c485cd0462 0x199c05d80490235 0x122437386e90c8e 0xfc41d883b302c6)) (q (w 0x87c0eb850907de 0x23044e0867904f6 0x17cc14786910d32 0x20fc411875f07a2) (w 0x9a442b8231044e 0xdec3c480f305a2 0x21cc09d81b301fa 0x10641e940498132)))) (q (q (q (w 0xcb402488631252 0x6cc07e826910ae 0x26416888730276 0x2a418c82ce8093) (w 0x934240828b0eca 0x179c2d88af50e4a 0x18e443b829705d2 0x1fe406c82550c2e)) (q (w 0x1d3429940998092 0x2ee0cb82971432 0x6d42d080fd8a46 0x1f1404c886f0a82) (w 0x26602487f901b2 0x8c3c1827d03e5 0x4241fc80e30216 0x15545968b61086e))) (q (q (w 0x18544a784f90b72 0x97c117880f0356 0xf8405682591196 0x95419389290b9a) (w 0x203a085c3b70bda 0x6d45f7825f05e2 0x1e24439810b10de 0x6d44c580ba8217)) (q (w 0xdda09dc0d90a82 0x12745b0808100b2 0x2840848ba70522 0x2a842e081a30d3a) (w 0x17b44c284f9161a 0x173419383e11252 0x1b4c42b881b076e 0xb8c40741098802))))))) (q (q (q (q (q (q (w 0x186c5b085fb0d62 0x42429d85470aaa 0x24a4222863910ee 0x17b406c813b10de) (w 0x195439a86970dfa 0x206c36988570216 0x1f1404c88730802 0x21ca04cc0490ff2)) (q (w 0x1243fc80990bee 0x203a024c0d906b6 0x36204cc5fb0562 0x26430d410986b6) (w 0x109c42b409981b2 0x36415e87a908ae 0x5cc2c1874a8217 0x12c20b1c8730277))) (q (q (w 0x58c4c581738356 0x68e39a86fb0212 0xf7a0d9c18f1749 0x215c2e8877f0216) (w 0x36415e87a908ae 0x68c04c84450542 0x7e2085c0490fc2 0x72c1388285009e)) (q (w 0x1243f082a10b9e 0x21bc2a0810a809f 0x13e3e280d9009e 0x1c94150805b12dd) (w 0x1f8402780d70192 0x784198404f8092 0x17445e082708217 0x17044cf82848347)))) (q (q (q (w 0x1f840e5829d0346 0x24142ca41d78092 0x1b5c08283910126 0x68c57d877f13de) (w 0x90c14985e705d2 0x174443980d90c2e 0x68e02487e11782 0x176c2f985230275)) (q (w 0x21dc43981a30ff2 0x4ee43780d90c72 0x148c2638abf07c5 0x1dfc04c8163088a) (w 0x21bc5e085d1053a 0x4ec3908731126e 0x1f8431c887703ae 0x137a09dc0d90092))) (q (q (w 0xa1451688a7008a 0xf8419383290592 0x2fc41db85e51212 0x4ec200881b081a) (w 0x185c5e0863910ee 0x1744027878901b2 0x4ee0a380490fc2 0x291435882fb04e1)) (q (w 0xf8448483210592 0x58e12285d107be 0x12645d388d30219 0x171410882cd00ee) (w 0xf641908b8315c2 0x68e2f283b7001e 0x2e9c17482ed0219 0x4b2134c5e50d62))))) (q (q (q (q (w 0x9a423f839d0702 0x17940b181a307b6 0x185c200881b076e 0x3640a385d1009e) (w 0x1f8409d8245001e 0x9c2096c8730092 0x58e12281bd053a 0x68e0ce81e10c6d)) (q (w 0x9a60248ad30fc1 0x3cc0db844d0769 0x9ec4c5861b01da 0x23041ac89370e62) (w 0x8e42f9871f0e42 0x9a40e981df0ff2 0x68c2eb8523098e 0x6f4158880f0bf6))) (q (q (w 0x1e24411875f025a 0x1f841e18873009e 0x6643e280d90092 0x2b4a096c86f0276) (w 0x4220ccc1bd03c2 0x135c4a7412d825a 0x4ec09681c10347 0x75a096c0490fc2)) (q (w 0x14ec02487e11302 0x3643e2854110de 0xaf43d4412d825a 0x4b602487e1025a) (w 0x18e443b874b0a39 0x262c18a84df08f2 0x2c1439a86fb155a 0x72c43785410132)))) (q (q (q (w 0x1e2420988730356 0x215c22b87c5009e 0xac440785fb025a 0x4ee06c80490fc2) (w 0x21dc570804d0729 0x16dc2de82850c72 0xaf43d4813b04e2 0x1f8443980d9053a)) (q (w 0x115c04c404d8092 0x1cc404cc2bd0f52 0x104c29185f30e42 0x21bc2a0812d10ae) (w 0x3643e2804d0b9e 0x1e2402487e10bb6 0x26406c413b809e 0x134c28f835a8133))) (q (q (w 0x36402685a910e6 0x26209dc13b03af 0x4b442b86fb0e6a 0x21bc06c87c50a82) (w 0x1243f0804d0b9e 0x14c082872484d3 0x7e4546807f03be 0x262c0d5878315a6)) (q (w 0x21bc2a085a704d2 0x3643e2804d0b9e 0x1f8409d87f90526 0x1672026c1d70092) (w 0x1cc4459813b88ae 0x21dc2be839483af 0x16e431c858f117e 0x150443784f7161e)))))) (q (q (q (q (q (w 0x21cc3e280d90a76 0x134137826b053a 0xd6a134c0490fc2 0x3945b080a30932) (w 0x13e401185b90aaa 0x21cc5f084fb1636 0x11f4137826b053a 0x17ec58288630c2e)) (q (w 0xf3c18a82b1101e 0x9a404c87350da2 0x1e24209804d015a 0xaf43d48457009e) (w 0x4b442b80490fc2 0x74c56940a381b2 0xc6c0d7830904df 0x28c437852309d2))) (q (q (w 0x167c36886fb079e 0x75c4c687350e0a 0x17ec22b82690132 0xac415e880f0f52) (w 0x3643e2875f04d6 0x1f8409688570826 0x2b402787890092 0xb441a04099809a)) (q (w 0x1fe42ed82770c72 0x21cc04c81d3032e 0xac43f040a381b2 0x4a412442698092) (w 0x9f604c81968493 0x14ec0eb869f0145 0x21dc0cc80cd09b2 0x9f43fc86390472)))) (q (q (q (w 0x215c209887301b2 0x1e2402487e1025a 0x26402680ad009e 0x21da024c269101e) (w 0x36430b86390086 0x10e024809910e6 0x3da024c0411309 0xb04021404d8452)) (q (w 0x51419b8aba809f 0x28e15980428133 0x7ca066c6110459 0x2340488219034a) (w 0x15d45b080cd011b 0x2b242c78b0f06ea 0x71c2ab8a3d172e 0x24608480a30086))) (q (q (w 0x234066839d16c1 0x2b242c785950aea 0x23608480a30086 0x2a6c3c4881b0139) (w 0x13c3d4830302ea 0x179443185e70ff2 0x1d2c15d87e1011a 0x27602181090eb6)) (q (w 0xa8c3c4881b1095 0x179415d87e1013a 0x10c440808d0ba6 0x28c407804f0f52) (w 0x236048886f0212 0xd2404ecae10421 0x111442b84011036 0x186c49585f3062a))))) (q (q (q (q (w 0x1bf439a872109ce 0x8f434b86551136 0x14ec06c85fb0f12 0x52426385230bae) (w 0x15745b086110e96 0x12c406cc0430a96 0x13c3d482bb0fc2 0x24443780a3101e)) (q (w 0x2360848043011a 0x131c52e412d951a 0x160c2c981f30a46 0x1a443818059074a) (w 0x1f843c48227047a 0x234096829d0546 0x28c407804f0f52 0x236048886f0212))) (q (q (w 0x4b63ad8ba10b05 0x41c5b085e5174d 0x15d41ce84011036 0x163c2ca85f30102) (w 0x4b406c88811592 0x21bc084804f0f52 0x6ec0e287250122 0x1c8434b86fd044e)) (q (w 0x70c3f080b11136 0x203c04681ab0086 0x2b2407b404f8146 0x8542fb839309b2) (w 0x10c04681bb009e 0x24e2021c8730212 0x13e3b981e30d8a 0x236007800701c5)))) (q (q (q (w 0x2461c5838f0a19 0xedc4948b130ac5 0x98c21189af007e 0xcfa051c5cd064e) (w 0x214406cc7f1052e 0x12d442686391172 0xfa084c839017e 0x98c21184671566)) (q (w 0x4242e680a3064e 0x1e82084c11504aa 0xadc1628807047a 0x424021863f109a) (w 0x12ac0bd87a08213 0x21345e88445058a 0x105431e863f10a2 0x21420d2c38d0712))) (q (q (w 0x104c40f86390e6e 0x155442680a31072 0x45412a892f0aa6 0x10c34889c1044e) (w 0x42434c86f1034a 0x24bc27984b08147 0x1e04214805b1526 0x15f43b941098146)) (q (w 0x5042a983030b1e 0x18f442688510546 0x1e0408480430c7e 0x18e442640a38146) (w 0x69605188488213 0x101402187371079 0xb0c3de41bb881e 0x1fc411888e1038b))))))))) (q (q (q (q (q (q (q (q (w 0x179457087731056 0x2fb42048781107a 0x23e44b9814f0086 0x21440dd88390e12) (w 0x1c0c38f88490be6 0x69442185230122 0x1d2c181414f844e 0x1e0415181930366)) (q (w 0x36445c80ad016e 0x13a206cc2c10f42 0x3643de8541036a 0x53c426863f0086) (w 0x24dc38488f910a2 0x17cc20088490e0a 0x89c04887030e3e 0x3660d288430a46))) (q (q (w 0x2fbc0a7c2b7100d 0x89c048870911f2 0x7140d288430a46 0x210a06cc0d90212) (w 0x212406c84c70146 0x36631f884c8147 0x214405184ff1091 0x182430581ee834b)) (q (w 0x7a419d41b38b76 0x24045a080990142 0x51419b83b70ad6 0x20e441e85c908d2) (w 0x10043c08413081a 0x2b45fa88068377 0x244c09882b701d6 0x15ec15181930fe2)))) (q (q (q (w 0x10040dd81c580b6 0x7120ddc1a50146 0x28120e2c0a30852 0x2dc0ba83011582) (w 0x1d1c0c681e50f42 0x13120f4c2310146 0x7a442483a11796 0x7143c081bb0fe2)) (q (w 0x28c05d41bb834a 0x2a1c16b814e83d3 0x1074211883d1072 0x7a43f881bb0462) (w 0x6941c681c50f02 0x13fc31e8850829f 0x53c02180a31092 0x44004833a829f))) (q (q (w 0x108c02141a58026 0x6360c680428377 0x10a0e2c4690085 0x62402141e9884a) (w 0x86623580428313 0x10a116c39b0085 0x119c021426388da 0x9f61cf804284d3)) (q (w 0x10a142c4930085 0x1244021428f891e 0xb3624b80428523 0x10a178c4950085) (w 0xe8402142fb895e 0xc661d180428613 0x10a196c4b30085 0x12ec021433b874e))))) (q (q (q (q (w 0xd062148042867f 0x10a1a4c41d0085 0x105c021435b883e 0x64e0c9804286eb) (w 0x10a1bbc45d0085 0x1184021437b88be 0xe3e24680428713 0x10a0c2c1850085)) (q (w 0x65402141838306 0x6460c88042832b 0x10a1cdc4c50085 0x12fc021439f897a) (w 0xe8e26080428743 0x127a021c4c30085 0x129425043a7894a 0xece252847a8763))) (q (q (w 0x10aa1dac4a508fd 0x109c5a543d1894a 0x1e603c877287a7 0x7ba0d9c1bb0365) (w 0xa8c02741ef8376 0x105e1138688809f 0x12da20dc35f1785 0xb5c57e441d8546)) (q (w 0x108e2ef89f0883f 0x10961a081930735 0x204214c2230b25 0x53c15f87d88857) (w 0x10be1428536829f 0x1882226c3090b29 0x7be0f781b30a92 0x11662f2828514e5)))) (q (q (q (w 0x1d2a22ec63910a1 0x118631a845f8676 0x119e13e8269073d 0xe7c234c3770971) (w 0x11ae42481bb0612 0x2c6a236c14f0211 0x10bc42844758396 0x1bc03685d50bb2)) (q (w 0xd5c1aa835300e2 0x10dc21f83da885f 0x9a448e8b1088f7 0xc9c4d7847b034a) (w 0x212423585cd0376 0x64c234839a88fb 0x213c3f8447f8612 0x42407580f310a2))) (q (q (w 0xe341c589c107e2 0x10344ef840d029e 0x11ac217847f0f02 0x131c048442f9092) (w 0x6ec217883c8123 0xa142368850885f 0xd1a217c46b085e 0xe3c19b851b0592)) (q (w 0x69223fc3090376 0x88c0f580810522 0x29c41a383210b26 0x120e18481bb08d6) (w 0x59c0d282690735 0x16419e808108f6 0x25ba19ec1bb08d6 0x19bc2e2878d04c2)))))) (q (q (q (q (q (w 0xb242208437087e 0x88c0f3833d06a2 0x6ec2e8846b00ba 0xc242c984830612) (w 0x1740f5859280bb 0x10bc29188490612 0x117202ec47d1086 0x28c42483090892)) (q (w 0x53c426805d0fb2 0x246291809080bb 0xc4416481eb0bd1 0xca42da83bb0772) (w 0x3660a780d883cf 0xc24224405d80ba 0x2144426863f1092 0xd1a130c14f0212))) (q (q (w 0xcf619b83490612 0x10be19b8349068d 0xc22220c285073d 0x654021446b8c7e) (w 0x78c5ef447d8632 0xa5423e86930e9a 0x28c3ec82430bda 0x10a241c34904c2)) (q (w 0x694086822d030a 0x16ec307861107f2 0xd2423688510c66 0x64c181410d8906) (w 0x2042be8848834b 0x4342dd83f9020e 0x21442f286330c6a 0x1f6414e81a508da)))) (q (q (q (w 0xd2423e82610146 0x41c3a5845c820f 0xd240a7884d08fa 0x41c142845c820f) (w 0x202083c14f109a 0xc0c4c8810d830a 0x2a343a588490612 0x424428829d0396)) (q (w 0x1b240488a6b029e 0x20f420283eb0db6 0xe3402e8839020e 0xd5403785d70716) (w 0xd5c036807106a6 0x36413080a30fb2 0xfbc285827a80bb 0x104c1d580f306b2))) (q (q (w 0x1b64e088c10bb6 0x28da037c43f1675 0xf8a038c60b0c12 0x287c3ba409188e6) (w 0x157c27b40a38f4a 0x13f206cc5b90b8e 0x4c004830d108a 0x171c27080d90022)) (q (w 0x36630586090b72 0x4400987d709e9 0x182c30485b90b8e 0x273a06cc07101b2) (w 0x36403885b90b8e 0x3660c983a080e3 0x41e05f89490dd9 0x133a084c05d0cd1))))) (q (q (q (q (w 0x174039414f80ba 0x98602e89d880e7 0x199a1a9c05d0cc5 0x174328435580ba) (w 0xe2e02e86c686af 0x8821c6c05d0db9 0x174536422180ba 0x117602e890a887f)) (q (w 0xb520bec05d02f9 0x17453242d580ba 0xb6e02e82da88db 0x29a206ec05d01b9) (w 0x17422d448380ba 0x108e02e842288b7 0x62246c05d1159 0x17408f401980ba))) (q (q (w 0x6ac29283ce80bb 0x171c56a84f7062a 0x5f6043817c823f 0x19ec5e9867705a6) (w 0x1a444608a63094e 0x123e113823304b2 0x122418386bd0dd1 0x3cc38986c3047e)) (q (w 0x4a42e244898172 0x11fc35b44918486 0x11fe1db8145066e 0x124e134837710a5) (w 0x12561938929135e 0x125e1dc83770eb1 0x127e2e68b1b13a5 0x10ae0ca81850855)))) (q (q (q (w 0xe6c1a78a2b144d 0xd2419b842b085e 0xc2421544a18612 0x15c3a688d6894b) (w 0xa640c9812f0dea 0x103442a40578206 0xa6602c81f28207 0x129e2f282850c65)) (q (w 0x2342230c58b08c1 0xcfc42344af8bf6 0x18fc0c9433f8676 0x12d615f885e8967) (w 0x217a25bc309069d 0x15645ba44bb8c7e 0x12fe0388a60897b 0x202260c38f073d))) (q (q (w 0xe7a261c185032a 0x2e3c22044c58692 0xa141d144418802 0xa141fa44cf831a) (w 0x137e2be808089a7 0x4e609b81390919 0x1a3421886e1090d 0x8e4300841f0552)) (q (w 0x10c631c84b4883f 0x18e442f44e990c2 0x13d6041842289e7 0x12e227ec63f0969) (w 0x142e1cd8043086e 0x144e1a083090326 0x9ba28dc4fd10ba 0x24dc287898b0356))))))) (q (q (q (q (q (q (w 0x175c38f87210e06 0x12e2137c523098e 0x1794220847d019a 0x10042068855050a) (w 0x15b41378bed0be6 0x16542c989910a76 0x1e1442c85230bae 0x1106274885d0a36)) (q (w 0x217422084fd0611 0x191408680428883 0x13a6184828508fa 0xbc60c282f10085) (w 0x14b429784710a3d 0x19426c8b230ad2 0x217415d863910c2 0x110625a86170882))) (q (q (w 0x15a419d874b0b01 0x13640328b230b26 0x12d629c851e88e3 0x13dc2c782291375) (w 0x23e0478be089b3 0x204322832d1321 0x2184047863f030a 0x110415f885f0862)) (q (w 0xbac176879e811f 0x23c27bc1cb0606 0x23e220843110c2 0x23a218c34909d1) (w 0x16aa047c85d053a 0x1882220c57901f6 0x47a274c5c9038a 0x31c37544fd89aa)))) (q (q (q (w 0x7c12f40c781a6 0x72c54d401f8042 0xafc44540218542 0x109c259813081a7) (w 0x36c15082bf1116 0x91413844b380b6 0x12360d7848c8a1f 0x65c43682431391)) (q (w 0xa842eb85d91262 0x14760cb85188a37 0x193c22584550715 0x132c00e80b30792) (w 0x7627784c90b3e 0x222c2e585870c41 0x12cc430844508ae 0x14f424640b38a76))) (q (q (w 0x25443e7438b8a86 0xebc1e380c10716 0x2cc1e483cf075a 0x12cc43088350ee2) (w 0x222a059c02110fe 0xb1c3e785410596 0x2ca060c02110fe 0x146c06087b31596)) (q (w 0x30628d8aca8167 0x304273801d0df1 0x12cc43088350ee2 0x76059802110fe) (w 0x7600e82bd0f65 0x108422789d710d9 0x7940fb40b38682 0x16c15081f68183))))) (q (q (q (q (w 0x4c403c808083cb 0x7940f08b8915c6 0x8443f85230182 0xf2203cc2a100b6) (w 0x222c1d582cb15b6 0xd0421080b310da 0x12cc430801d00f2 0x2ce15f89cc803b)) (q (w 0xc241a840c18682 0x304059888903c3 0x7602d801d062a 0x30428d80790be5) (w 0x7600e88b30e42 0x2f9203ccaef0b29 0x78418480790066 0x74200840f1112))) (q (q (w 0x218401082a100b6 0x17e430d401d8966 0x1134436853b0912 0x17cc51785230942) (w 0x13841e188031262 0x11ac2c9407988ae 0x2ce444826f0ada 0x2224060c63f0899)) (q (w 0xafc44580b30a76 0x21b431f84a08167 0xf0c15e87b313fa 0x22cc270801d0f26) (w 0x148c05986ec83cb 0xafc445888903ca 0x2ce00e87931262 0x1cd443686d113f9)))) (q (q (q (w 0x28bc29180790942 0xaf431f85f30f66 0x2cc36c86750e42 0x138415f888b1262) (w 0x1e600e87930786 0x165c08e88f304ed 0x17ec29d8047131a 0x74c26c8be108ae)) (q (w 0x2e415f8b331116 0x206411c82bd0f66 0x1e4c14e85cf0562 0x19d434f81cb003a) (w 0x14ec09d40b39112 0xafc599888b09b2 0x2cc45987311112 0xaf43d980b90396))) (q (q (w 0x743c9887f0b9e 0x1e4c209880300f2 0x8643d94079803a 0xf7c1db886c8167) (w 0x1e7a09dc401081a 0xc2456982f103ba 0x1054206886d1112 0x9ac00e87930802)) (q (w 0x34407086eb053a 0x186c18a8ab483cb 0x1c8449b873109ce 0x150429184c70be6) (w 0x196446f827884df 0x1c7c39480f31182 0x148c13785f310da 0x1f3c2e8832510fe)))))) (q (q (q (q (q (w 0x20642fd82390576 0xa7413280ad0562 0x200c00e879303ca 0x38437581991262) (w 0x66603c886101a2 0x6640f2c63f0375 0x11a20ccc07910c2 0x100420a813b0612)) (q (w 0x6ec1ef413b8f26 0x12e2137c77f0ba2 0x9bc1bb81bb0612 0x664444829d0c7e) (w 0x1e6069807910c2 0xbc409d826b0f05 0x2184184886d0ba2 0x1e4c2008413081a))) (q (q (w 0x34e03c8295003a 0x21b43a88b0510c1 0x9b42da85ed0ad2 0x1e0c1448b3304d6) (w 0xd9401a807f03c6 0x11342c9853b0a56 0x743c980bb0612 0x185c03c8243052a)) (q (w 0x28ec349401d81a6 0x7203cc5ed0e9a 0x18fc2fd88890576 0x222c15887b31032) (w 0xe6a00ec2bd057e 0x2222069c1bb0926 0x4ee31f888b0aa6 0x2dcc1eb84d515a9)))) (q (q (q (w 0x1c42e4813b0c42 0x1f3a09dc63f1116 0x97c40c81b50572 0x2ff44364199847a) (w 0x148c05d84191006 0x226c33c87210be6 0x66411384010d32 0x18fc445813b10fe)) (q (w 0x743f5413b816e 0x9be1138a028333 0xb6a14ac24716e1 0x8fc08d8b31010e) (w 0x2dc45c86990cf2 0x922043c275043e 0x46a10fc297032e 0xd720bec11902fa))) (q (q (w 0x4c2068c0d101c2 0x132124c05b084e 0x1362c7805b12de 0x1fa213ac1cd1395) (w 0xd0452342a18c72 0xb1e21583a28573 0x9f41d181710945 0xc241cd42cb86be)) (q (w 0xe8a192c1bb05b7 0xc8c03d435d8612 0xe2e0658bb086cb 0xe5e03d8349072d) (w 0x74c2b685070bdd 0xf1e18c8080875f 0xf2643d86a312ad 0xf5e0df81cd0029))))) (q (q (q (q (w 0x1a02188c3bb0621 0x60c040444b8716 0x10bc55241838322 0x8b4190839b073e) (w 0x154423432186be 0x113e31e8888885f 0x1d3414d804f0605 0xc43ae404f80aa)) (q (w 0x11ae21b83a688ab 0x1512244c29b0605 0xd04097448d858a 0xe0c16544b380b6) (w 0x13c0fc42cb80d6 0x1d34143404f8536 0x13c14d81ed00aa 0x84c0a882ca83db))) (q (q (w 0x49c017833f0412 0x24e43b9829b03da 0x49a0a8c74d009e 0x49e14d89390ee6) (w 0x49a165c9390b09 0xe6a065c0fb0196 0xe9c0c943838d2a 0x17dc14d85350606)) (q (w 0xb2a264c5e705d2 0xa044df42cb8536 0x2b94265c08103ee 0x76c3b9829b0596) (w 0x18f426486ea8597 0x32e065815b06ce 0xa6c06582e70605 0xb2c0f481db0ee6)))) (q (q (q (w 0x56e14d896e8197 0xbc09380ff0995 0x13c14d80cb01ff 0x3fa065c15b03b6) (w 0x3fe0ed804f0536 0x217431e835b02a1 0x4bc4be848910c2 0x3fc385824d01f6)) (q (w 0x76c3b9815b0196 0x1dcc24440cb8536 0xcfc44340fb83c6 0x28ba07fc88b0c7a) (w 0x82407f863f067e 0x13c14d82c30426 0x4207fc1e30ee6 0x1354310826306f6))) (q (q (w 0x10742e2844f09e2 0x29c16780710b8e 0x29e027826b1466 0x29c06386390919) (w 0x32c1e180ff126a 0x78c3b9812f03be 0xba43a6802f0536 0x3ec141827f05ba)) (q (w 0x13e027812704d6 0x1dcc02782810605 0x7da027c29b03c6 0x10ba027c04f0536) (w 0x13c14d81ed0242 0x29e01f8196809f 0x31e02a8191025d 0x32e23c80330f3d)))))))) (q (q (q (q (q (q (w 0x3ee02d8341096d 0x4c41c181530735 0x3fe0c88055012a 0xcba090c3330bf9) (w 0x1e7c0408935074a 0x195c0618966824f 0x54e10a859482a3 0x56e14b8a190e99)) (q (w 0x6464be816f1065 0x77e20385411609 0xd1c5f5852b0591 0x7a6184844d0b26) (w 0x7b6181818d059d 0x1400781d10f05 0xa1c181810f02ca 0x2d341ef4005852e))) (q (q (w 0x65418141d19682 0x84c08683028427 0xedc087828a821b 0x43e2e185b50776) (w 0x1d32109c3a51461 0x6ec0f4421586fe 0x9fe027877683d3 0xec2140c4631361)) (q (w 0x18fc3e6416f82de 0xa6e31e87ce8507 0xcdc1b6816f11ed 0xa362e3828c82df) (w 0x10143bb80570f85 0x13a43378a3880af 0x1efa165c1c50376 0x182430582c90122)))) (q (q (q (w 0xa3c51c40918b76 0xcfe0d5878285cf 0x8d411b801f0609 0x7e12b84eb0d82) (w 0x154c5aa89690f7d 0x18e43e642358f9e 0xc161ba8ab2846f 0xdfe0e989e3032d)) (q (w 0xb9e30382e709d1 0x28e43df84730c41 0xa5c19f43838b92 0x14ec3e184090b42) (w 0xe0c4b484990936 0x8d43e3852305ce 0x20cc28a89450aea 0x8d617486230c0e))) (q (q (w 0x1844319828f0506 0xb9e3e085e705d2 0x18fc26182690649 0x25142ba87bf067f) (w 0x1f342f385a915c2 0x183c4ac43a5846a 0x8d419f87cc8763 0xf6a19fc5e715c2)) (q (w 0x18a42c8441d8376 0x191426183a2885f 0x10bc1be841c8913 0x9a413e84890b76) (w 0xec43df863f067e 0x8d43e682e7074a 0x100445d42358f82 0x89c1f183db015a))))) (q (q (q (q (w 0xa5c177810c85cf 0x1f2a19fc5e705d2 0x78c0864235846a 0xdf614b81f10c7a) (w 0xe960c682190649 0x5be1db841902dd 0x1f0a1d8c2351421 0x1efa20ec38f081a)) (q (w 0xc9c2398463135e 0x24e2231c5c9097e 0x7140dd810d03a2 0xb14181810f0c7a) (w 0x1f342e4804f052e 0x1f3c12a87c10762 0x65c0ad410f846a 0x56c10a87ca82b7))) (q (q (w 0x123616287948763 0x43e11a83b1021d 0x18e411ac2bf0f99 0x1ed417483b18f9e) (w 0x432264c10f096f 0x18fc3e784cb95f6 0xa4c275c2430c72 0x1ed415f87cd0992)) (q (w 0x18fc265410f821e 0x13ac3e644c98486 0x2c9408644eb857e 0x18fc3e787cb0bce) (w 0x13be15b87cd0c72 0x25f42d78a3912b5 0x2e6c4ca844501d6 0x43c253828f0f86)))) (q (q (q (w 0x1f1a278c833090a 0x12642918a3909f2 0x1f2c3e183150292 0x20cc27886571222) (w 0xdf43e78973021e 0x1a444e08795059e 0x1c842f98699119a 0x1ee411982591136)) (q (w 0x13ac3da822709de 0x13c631f81ec86fb 0x145627782c50f9a 0x14543ca80c306f9) (w 0xdf608784eb0f6a 0x187c2b686710745 0x1a4439c85950b26 0x1e5419d80c304b2))) (q (q (w 0x8dc31e82c50f96 0x18042ea810f0466 0x1f3c3dc82fd096e 0xb4417482dd0e9a) (w 0x15a1bec37d05bb 0x43c2008413081e 0xafc4fe87cc80af 0x270c08787b514be)) (q (w 0x6ac459889b021e 0x13c3bb805706fa 0x191408644b78f86 0x25f40758995090a) (w 0x1f3431c87cf0f96 0x1f0c3da8243057e 0x12dc16e86d9021e 0x20418c832e89d7)))))) (q (q (q (q (w 0xa1c1268a970d5e 0xfac075833312fa 0x67c24282cd07da 0x1f3c2c385e71066) (w 0x43c36c83ab06fa 0x145416787c30bb2 0x12dc16e805709de 0x1f1a197c4eb04aa)) (q (w 0x15443e584e3097e 0x2b5c3068445065e 0x1a643dc82cf119a 0x17cc27785150d22) (w 0x13ac12a80bf1386 0xeac25b872105ba 0x6ac08787c30bb2 0x13c3bb805706fa))) (q (q (w 0xd240f087ca85bb 0x120435780250fae 0xdf416e85ed033e 0x12e43e5432f80ae) (w 0xd2423e839b086e 0xc6417284c305ba 0xa6a16ec32f0e9a 0x1e5218cc2dd05d2)) (q (w 0x22cc20887b9056a 0x41c39085a30466 0x1ed43e385230be6 0x6ac0878b99039a) (w 0xdf40cf86af05ba 0xc642f6848100ae 0x10844f0432f8bae 0x12de038828c87db)))) (q (q (q (w 0xfb43bb832f0ae5 0x67c357802f004a 0x15c1be85ed0902 0x12a408c40258632) (w 0x1a644e08679132a 0x43c05f825f0d22 0xafc141419f80ae 0x3ac0cf82838f6a)) (q (w 0xb7402b837d0356 0x1e5202bc0250f86 0x25f4162822f13fe 0x18fc3e6863d0f9e) (w 0x943e182dd021e 0x25f414d402580ae 0x15c01287b50486 0x692012c27f05ba))) (q (q (w 0xa5c012405785d2 0x239426f858e804b 0x3fa087c141137e 0xc0c3a5833b0682) (w 0xa7427b419f8546 0xa3c1ae80e90f6a 0x148c3e385550f7e 0x113422485930a56)) (w 0x27f8612 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14499438098204019703812),(1,125908376912025),(2,564565342456069793723876425880),(4,128657491853445),(5,1144050109400924263),(6,84631596599057980152029204),(8,128657491853459),(9,128657491853475),(10,131952268165252),(12,103064173140964010541621273),(14,17047134334),(15,881506399096678759251625410566),(16,15369412761),(18,12282331180),(20,64684246675878354619572357),(22,125358554259597),(26,1144045712696524903),(27,1261056275853246471),(28,9408938485107660308582),(29,1324114368627302439),(30,56826890396706565481745092898906619920),(31,14362927207),(32,15369789542),(33,999917878492004448),(34,1053967672365301863),(36,129757741752422),(37,145136608681988),(38,72846488323746596887142503),(39,1499289),(40,117111277166725),(43,1148519072331407456),(46,427415755685924351888863206407067406483460),(50,140203907735654),(52,93091014735465544235196441),(54,1022575348487643492341189591065),(55,9076897086833958805682),(56,16980599013),(57,1783450743219552262),(58,3984960646211910934573),(60,968375087236792464),(61,131956697014375),(62,1108016365385072742),(64,11678236816),(67,20937125941655522748955155648575905798),(69,101166076797069),(70,810737553594581141),(71,14228562004),(72,76473819455145716105773100),(76,65289927304997658049028198),(77,125909316288644),(78,9408965512754819162256),(79,124824727087445609443172371),(81,93095110232458807612948508),(83,117661100335271),(84,117658147291287),(87,169328347652115),(88,169328750534692),(89,9371941402068545962012),(90,169330495365139),(93,1499238),(94,102762089264516544027893765),(96,16175169661),(98,1387155418031431685),(99,7969822186296669511776),(101,72845086371192596310663301),(102,1148553159607959696),(104,959379432719794325),(105,76775423581136529241653344),(108,999920078052073568),(110,427414925790639929054189556803002207272983),(115,1108009766435995750),(116,121504424173621),(123,819750800901554279),(124,10256777044239291965458),(125,132504439955552),(126,12281782373),(127,65289668933481538312609888),(128,65289927187899670227787924),(129,963886874463207449),(130,9076626847213527654544),(131,35667148984234000980934681),(132,207182076607275012),(133,828752502329647206),(134,104465954095200),(135,1148550411969568871),(136,33551602663466231138893870),(137,963870386419851410),(143,5132034006641756832386793865650196),(144,103370500061300551664197717),(145,1139543212245557350),(146,1080995317913337959),(147,4888625274986583989063512805851272),(148,16577388646),(149,1053962173263577112),(150,13135230330887062986788),(156,2150123604822501335320604474130436),(157,628939132041567755564671541273),(158,10404346509174138716187),(160,140200551587943),(161,131954147041304),(162,16577650790),(164,1148555360107741286),(167,31133492715769044853112836),(168,29319661241958691688972317),(169,132505111208101),(170,12751970457),(171,139104396075110),(173,12819292262),(175,3209981195944173182996),(176,4353823461293957480455),(177,134152566628500),(180,125908041646213),(181,25234210844),(182,17114783846),(183,76775866325516148255015009),(185,1253413),(190,46524927181685356780077201621201879046),(193,95668317397088),(194,10805829728),(196,88521223381088),(198,10805813344),(200,9408978989464948195487),(201,10805780576),(202,10805715040),(203,12282290278),(204,17046683700),(206,15235047526),(207,9408924939670806274144),(209,125908376912035),(210,104465953923168),(212,3210012722242485723161),(217,139105066983520),(221,14564368480),(226,139103053717600),(232,4949452702198146668784348896100503),(235,126035128867280662823149588),(237,12282355848),(239,309521885785477477703784570905),(240,1085486270606540896),(242,14564368509),(243,1085484622346231910),(244,76171218993302992328163424),(245,132507192090726),(246,76169337236240345477775456),(247,626471413245720466785702658144),(255,11585127269531094720547),(257,12544348970109601751060),(258,968391031967105126),(259,140203773485158),(260,936836693692129420),(261,1130524467179200717),(263,1031445275242430612),(264,1148555358362779792),(265,132501889753228),(266,1144046809322545255),(268,121510330343520),(271,12550856806),(272,1806001730732261442),(273,132507191599206),(275,974901),(278,14027432032),(282,99517346054188),(283,138550008864812),(285,7971754532725210340484412470247428),(286,1387141124380139545),(287,84628054247696038992486420),(292,959367886438342804),(295,131953946157188),(296,93697396390432779767570485),(302,37782916756040582982565917),(304,1783483732595408962),(305,139103053652064),(308,121510330736736),(311,1396146124611698710),(314,134155788370053),(318,132505178579040),(319,5172611188019825275939376249610284),(320,9335151500017132019908),(321,94564509974572),(322,140202699579488),(323,855785096552431766),(326,76473782570673566584815718),(327,140202699612256),(328,122610244640864),(330,75566940623001156840759443),(332,11141415057),(336,138550545735732),(341,94905178111042243969392659),(342,84628386433234242399084569),(348,828750302635262048),(355,8892330563605518663776),(356,128657491927237),(357,76473782561657567075631148),(358,140202699120736),(362,14610105065593773359110),(365,1085488470972170336),(371,604181237950603217836517531698),(375,1107988325019869359),(376,972895730971959392),(379,9076761955202818662552),(381,122610378874976),(386,9003002018100078477408),(387,21878325319),(388,16174948448),(389,1580818449889271812),(390,108312768168068),(391,109412279795844),(392,117112149655684),(393,124805442584708),(398,132505111470221),(399,1459221259950268420),(400,76774907085816016055091296),(401,125908376821863),(402,1085488470770843744),(406,122609573568608),(408,101166211170457),(410,21878194247),(411,14430036070),(412,131404995551334),(413,132505178087520),(414,1085485720850448480),(415,140200283398240),(416,14563876960),(420,14564384864),(425,1765436344710070278),(426,1805968741356404742),(427,1841997538375368710),(428,15237560108916392214578),(429,119311441272928),(430,1085489570752233568),(433,2924825),(434,1080981018825793639),(435,120407396073604),(436,129203489095812),(438,972895731106103398),(440,12544182333624451440660),(441,1031443076219535558),(442,119311441764448),(443,121510733455456),(445,139103053766752),(447,108205613116006305171832933),(449,76473782516624323943694380),(450,1148557008972849254),(452,121510732996704),(453,1080981019430166677),(454,1769972933713297474),(455,122610245099616),(456,77078097897524390775996594),(457,1360025),(458,9408965512750993621136),(459,72543961860540551454859360),(461,990910679237263456),(463,999920078052524128),(464,999920078052130912),(465,999920077515260000),(466,132505446621280),(467,1004422578033639521),(471,1031442519617773607),(472,139650124841004),(473,8154442781860312612961),(474,9298154428527721807969),(478,139104060399829),(480,140203907711211),(483,114910643339360),(484,9408979020253757128804),(488,977398781111894113),(489,120960574496901),(491,131956764614802),(494,990910679573102740),(498,10330559516384881221640),(501,103367511432038939215175750),(505,17047716080),(507,12483272762),(509,125908376911974),(510,1693418338057379865),(511,77078245471463234409357414),(517,84628386433217747979804692),(520,12544222866021097381913),(523,4612127416274806808596),(525,73753367381104129715380429),(526,67405694892091779712385049),(527,3501638967407853273494117010178284368358129694),(529,6287802012729674287392267459231748),(530,120960238952544),(532,132505111224422),(533,1085481870210941024),(534,1022641234502095135462077472788),(535,9408970013605331984592),(536,140203907539040),(538,10883876259756947587076),(543,3791507817615253964057754444230164371015368720),(544,1031424930250555494),(547,12544222869320035377172),(548,140203907481702),(549,72543924971581845273854105),(550,16175169632),(551,17047617633),(554,108314177724565),(556,1148550411902967904),(557,6896333739189557555107390053122068),(558,262470491963644309505084358662),(559,1148550410157940832),(560,9408924975409095385184),(561,9335137994715606384684),(563,8892330561406831796320),(564,8892326057807204450400),(565,1004424227301081185),(566,1010261835289832953430967541780),(567,131957100593356),(568,77078319244938625566949472),(570,1099010816002007221),(571,1053963823134769180),(572,132504440307857),(573,9003015531098185310404),(574,122060287385696),(575,1085485721991299168),(576,9076766462650938220691),(577,28682973269609710580374689862505882422717125361670),(579,12913153249393756520478),(580,9408924967162623950944),(581,12913288357382577635358),(582,139099763998748),(583,1764780103158059061400207181905926),(584,75566866754951270469378150),(585,9371999953267587006560),(586,628947293324331758082879111264),(587,1031444725688344672),(591,8892362092102117138596),(592,8892357582454772252768),(593,1144036915530088606),(594,132501956509792),(595,1148555358362910816),(598,140203907703013),(599,4612172457768638652436),(600,1343641),(601,828750302635278432),(602,140204511731814),(603,9335160512713541959782),(604,1085489020862660816),(605,138552692973652),(606,9335137999113988767828),(607,139104396026076),(608,8117553799512282759264),(609,11678261344),(610,999920077985415264),(612,9408695262688423878781),(613,9408695262688423854176),(615,9408830387721352749152),(616,14647192232167689969698),(617,77078097771412606093410400),(620,76775792642134190792695972),(621,1099008066820087910),(628,1139548160517644384),(632,76169337236240345477775485),(633,138552693219412),(634,6287906010875685696251216376569860),(635,1148543811410370720),(636,129757741613220),(638,5132034008455256242273179885019156),(639,140204713058406),(640,37782916774056632907096084),(645,1085486271412043872),(647,9002839869818506862740),(649,16174489696),(651,1099008066819752038),(652,1108018015256232038),(654,1108018015256371302),(660,126941712560545388294848554),(668,140204511191142),(679,1026922973514604573),(680,15237582615918338859061),(688,139104126533676),(690,1135039063399366701),(697,14429904998),(703,118210654576742),(704,140203504681062),(707,139105066270805),(720,3984965149813752897572),(722,302086991478316143573624832025),(726,855785096552530022),(728,125906430910627),(750,1396185707433091110),(753,1067478471247413351),(757,9372085532655288172647),(767,9335178535359663939686),(770,26599504347338682325344261),(774,102761941677051505598177305),(789,1080995318114664551),(794,140203706269886),(801,9777071615334374490116),(802,140203907596463),(803,14647012050793696116740),(804,9334782168009349824601),(805,1107989974287311011),(806,10883966329550874533906),(810,3449141),(811,12544222867120810532893),(812,3547417),(816,1531272257522393108),(821,309521886412761358952064237618),(822,3186967),(823,9003002020299303198868),(824,115460643593078191449555006),(827,3210116305033915211784),(828,3514649),(829,11437373172956055093273),(830,3219739),(833,3514653),(834,3547421),(835,124258102992998),(845,13909259411126936313876),(849,139104127500388),(850,3547447),(851,3383611),(852,3416379),(853,1080989263283986477),(854,132506520682669),(857,84628386437720248095547414),(858,3219781),(861,76473450488750592482508852),(865,103367511405016791560798230),(881,75566940623005555088785586),(886,1693418338057363481),(888,3514721),(889,16107593847),(893,3449189),(894,3481957),(897,3383655),(899,1053962173935091798),(904,4612077878327770497053),(905,12617996332616766644249),(906,810737003167514676),(907,16175169741),(908,1053962173263822902),(909,729666712316706840),(910,1134996176338190460),(913,3449209),(918,16913399905),(919,118208037331092),(920,3416445),(921,1053962173800874068),(924,3383679),(925,1396149973036736534),(928,12819325072),(930,990909029164671124),(933,17114325136),(934,12819292304),(937,120409074065540),(940,1031445275444158674),(941,16175169681),(947,75566940483364826897465493),(951,9408965495708966043801),(953,11678261401),(959,959382731456159892),(961,101167352021150),(966,73752592536779443454517410),(977,1053962173263609884),(989,75566940582470409327886514),(991,1053962173263740972),(996,100617461989534),(1005,1053962173263806516),(1010,1139542662825353429),(1014,102266795630643),(1015,279253417023684628),(1017,16107610236),(1022,1080989267042082861),(1026,84122707067025),(1028,5071211541165355067697820354396340),(1029,16107413548),(1030,11437553330685313736729),(1033,1148555360443547792),(1038,1148557008972849372),(1040,100063880069148),(1045,140200014774425),(1047,1130524467246309524),(1051,93998336303003415255498774),(1053,1135035763589218428),(1058,1139541013557887076),(1065,1144042962843959422),(1069,93701159719882998069764146),(1075,855785096552300646),(1090,102761941677048754201632773),(1096,56830784998207272559928974162472091673),(1097,1139531116543770772),(1098,117657945514073),(1101,3416373),(1102,3088693),(1104,1396185707433091094),(1105,15384998937023700443156),(1106,102816551452700),(1111,138548935122972),(1113,3416405),(1114,828753601908318341),(1116,169328482099220),(1118,40545916536407217510339082344980717604),(1120,3383607),(1121,2941285),(1122,292185284589678529463749853209),(1124,7010591510956984156304),(1125,169328750534676),(1126,3514709),(1136,1387164214124494893),(1137,138548934877212),(1142,9002839869819446394901),(1143,240188176125331214833752940564),(1144,2531609),(1148,3547445),(1150,9076798002144061595798),(1159,134702322122836),(1160,12544222866020157857812),(1167,1603338098971279396),(1169,468424944620576788),(1171,7859141721854412218504),(1172,125908847091925),(1173,14020088513050138288157),(1174,9408839395470833500310),(1177,1531271707766587412),(1178,8412544058910582046852),(1179,3416421),(1180,12282355862),(1182,954846687443263509),(1184,1396149973036736550),(1186,140204511707319),(1191,125909249728676),(1197,1148557009576886492),(1200,1139548161054449861),(1204,1139540462795399294),(1206,1107988325019869207),(1207,12349366408),(1209,16980598910),(1215,1396198906136059959),(1218,129757741859029),(1219,105015709917320),(1221,1603340847884836900),(1222,309521886043754414385807376404),(1224,140203907481775),(1225,11585127269531094761514),(1226,1540282755446382614),(1228,9297974263098257735804),(1231,125909249728645),(1234,16175186065),(1235,1098995421160874117),(1236,139104396075216),(1239,1099010816002007236),(1244,1148557009375551696),(1246,73752924596188818204934349),(1248,3383639),(1254,139654889193569),(1255,1099008066820260045),(1258,1031443076219551892),(1266,12349341759),(1267,3837377679276154200109),(1268,13208400242012121243718),(1270,26598323548540835505274888),(1274,12544339963460102823956),(1276,9261121310098747441318),(1278,12544348967910376710169),(1279,3579060210200035606557),(1282,26598323611591230288461832),(1283,29319587310865558299418632),(1285,27808540860944495759736852),(1286,9335178535360469369037),(1288,139649520476204),(1290,3252549),(1291,1387141124380196884),(1294,139103993372805),(1300,12752183456),(1301,121510532063430),(1303,17047617661),(1304,114359947894924),(1306,1085497816955330684),(1308,139104127500332),(1311,187470289715220),(1313,9298154428528259072029),(1317,1099004218327867525),(1318,7099685189522523655457626275430420),(1319,85837312243812533516058644),(1322,1387155418434150425),(1323,1139541008322428956),(1324,26599578012717786016718868),(1327,3490021404),(1328,1139548160853319900),(1329,11437512782895235981337),(1335,12147064860),(1340,76775681867052368005955670),(1341,14056833363716612849684),(1343,75566940623001157109194899),(1344,12544200349122673451028),(1348,1031443076219175060),(1349,828762948495507592),(1350,12349374609),(1354,1085497817693896828),(1357,12349374617),(1359,2393557092557860895833532154454036),(1361,13872483024816367525927),(1363,114358336675909),(1364,2793783),(1365,3579060210200169848857),(1367,1139531116745236628),(1371,4381530368342877992108847482986632),(1372,1026942225304035460),(1374,9002984002601856040981),(1377,101166211047557),(1381,196270745256024),(1382,35667296643782474791059492),(1386,1139540463466594500),(1387,27808540860944496162414612),(1391,9335137999113988522038),(1392,1148555360443703471),(1397,671093525257576533),(1399,1067478470241067140),(1401,132505111470277),(1402,15369437317),(1403,13135149241901763043426),(1405,1148519072331612335),(1409,7896030720696392024215),(1410,309521886043736399437541646361),(1413,125906430632069),(1414,129758144536789),(1415,135805525598372),(1416,1099010815599329485),(1421,1099010816002007204),(1425,16175186125),(1428,102762089264516544363667481),(1429,154484940767252),(1431,11437373172956055117849),(1432,26598397412078324008796180),(1433,15369412774),(1435,1031445275444158612),(1439,114911314493585),(1440,9003002018649834406021),(1441,1387164214124453908),(1442,140204578832588),(1448,1387155418165714973),(1457,1053967671761666148),(1461,11400511223751936237593),(1465,9372085528807870210174),(1467,140203706245335),(1474,138548666441752),(1477,9335106465120168116248),(1479,116558433886297),(1480,10404346509172259651611),(1481,11141414921),(1482,131953543389330),(1485,1531274456680013844),(1487,1135006622973837436),(1497,1387155418165714969),(1501,1080981020705308821),(1506,132506520756388),(1507,84628054238689389359341587),(1511,12618577296968697438233),(1513,3210116305033915269145),(1517,1085489020862660813),(1518,1387138925356883993),(1519,1107989974220185766),(1520,125906430894216),(1525,1135037413527871660),(1526,1693418338057461785),(1527,1387164214527172653),(1534,84628386433217749590450201),(1535,75566866790984467414089906)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2400305 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11144e08bcf06b9 0x9fc2f989230e3e 0x1edc2ed819f0eee 0x67e21887c3004a) (w 0x19143bb8485153d 0x67c0ba84c30326 0x176c21887c30756 0x1f2c50880250f6e)) (q (w 0x64c15c419f8c7e 0x2e43bb819f015a 0xa740cf863f14de 0x50419d844884ff) (w 0x18fc3e581550e96 0x30c3ca80bf0eee 0x1ed431c87cf033e 0x9443a5414184fe))) (q (q (w 0xddc3df415585a2 0x94625f87ca833f 0x1ee213fc04109f5 0x2b2c48f429b92fe) (w 0xc2402142dd8a46 0xcbe0dd84968633 0xe7a1bec40f0281 0xa1422c8467033e)) (q (w 0x7120cfc4190612 0x18f416543ed8c7a 0x1edc45c80ad0122 0x18e43e685c9004a) (w 0x28e420e87768123 0xc242748193073e 0x1f2c20081b3064a 0x1edc2ed85f30c7a)))) (q (q (q (w 0x23e404842cb804a 0x18e43e682cb0e52 0x24631c87cd07da 0x1f1a0b7c14502dd) (w 0xb2e29187cb08c6 0x7141f6c4a50649 0xb2c3e5863d083b 0x24631c87cd0122)) (q (w 0x1054206819f0f85 0x10c63e584b10eee 0x112629184ff0f95 0x122231c4630f95) (w 0x1efc1b98555007e 0x1f2c4d7819f0612 0x1f3431f81bb065e 0x118e2e6832708c6))) (q (q (w 0x67c231803f03d1 0x18fc3e580910f9e 0x18fc3e584710f9a 0x2443e784630f9a) (w 0x17cc0d58430833f 0x24dc47c872104ae 0xb9c18a84e70e02 0x14ec51c861f0772)) (q (w 0x943db82310bb6 0x13fc26382cb0b92 0x1f3c23187c7033e 0xf041c141e98122) (w 0x67c30381e912d2 0xf1a048c0910f9e 0x130c1d0839b059a 0x24604887ca833f))))) (q (q (q (q (w 0x174419480e107c1 0x264557816e81c3 0x79411a4099876e 0xa0a0b7c0910f6a) (w 0xc244c841e58122 0xc9426183b10f96 0x2443da84690f96 0x1f2c0f2830902de)) (q (w 0xd040c981308123 0x10c1c784b882df 0x10043e583090736 0x1ddc0c984050f86) (w 0x1f341be81410826 0x79604887c1057e 0x104c14280d90eed 0x3a40a0837d0802))) (q (q (w 0x7943da80910f82 0x129c23e874a81b3 0x1dda0f4c349050a 0x30c05f87950e5e) (w 0x1ed404887c1015a 0x15843ad423583ca 0x2b842f982110a46 0x226c3e5872109fe)) (q (w 0x7a420782351172 0x1ed404887c10bb6 0x179401287b703ca 0x1232141c0d90f9a) (w 0x161c14142cb96a2 0x2443e080d90f9a 0xb143e640d98f9e 0x3643e184050282)))) (q (q (q (w 0x1f1a141c0910f82 0x1c842f9844904a2 0x2d44505889b088a 0x1f3414187950186) (w 0x1f0c20283ab0282 0x1f042ed87cf01b2 0x7943da82310122 0x13f206cc0250f6e)) (q (w 0x15843ca87bf0186 0xb14222826306f6 0x2443e082510c7a 0x1f1c06c81e50f6a) (w 0x24416587c08283 0x7943da80250f6e 0x1214389877684a3 0xdec1cd83a30682))) (q (q (w 0xc243e18a390856 0x148c31e84a1089a 0x226c4e087210be6 0x13843e582510d22) (w 0x2443e085db0282 0x50606c80250f6e 0xa8c15b829b0965 0x64c06c80250f6e)) (q (w 0x50420784130eee 0x1a4446080910f82 0x94411a88b884a3 0x1f040a084050f86) (w 0x1edc0f287b50122 0x9606c8237004a 0x18bc31882ed074d 0x36624283a28123)))))) (q (q (q (q (q (w 0xe320a0c1bf0345 0x1f4a0f2c53d0a86 0xb0c40b4235856e 0x2dc5a142378566) (w 0xa0e11e854e84a3 0xb0c3cb8bef0049 0xb0c012429b857e 0x1ebc4ff885c8597)) (q (w 0x11f440942e790d2 0xace159802486fb 0x1aea1c1c4731419 0xb141d943b18a92) (w 0xf061b0836b103a 0x18443ed82690415 0xa843f581e90c1e 0x1f7420687df082a))) (q (q (w 0x13040f7420b8826 0xedc3f381ef8612 0x1f7410581c50b92 0x105420687df0826) (w 0xb5c4c9420b8802 0x60c02143c78472 0x112615181a48863 0x92231c96f01ed)) (q (w 0x8cc4ff4467838e 0x2ff405b8b2a88d3 0x6760ce831288e3 0xdf6308828f06f9) (w 0x4c0048011061d 0x15441f4848688e7 0x88426886270dd2 0x44639c82610222)))) (q (q (q (w 0x20da130c3090849 0xeac079867b080e 0x121416b862687d3 0x3cc203811a884b) (w 0x12360528252890f 0xa360b686070519 0x14a20e3c1c70961 0x10c20fec56f03fa)) (q (w 0x175c4f444318612 0x12a60e98298892f 0x12c61a4828508f9 0x75616981d51281) (w 0x1d62260c5570049 0x98c09544d18376 0xd2401f426386f6 0xa3c23044df86a2))) (q (q (w 0x12242ac85490256 0x15642a4812b051e 0xc244dc44e9889a 0x13a6274826309d7) (w 0x98e18489a904c5 0x1dea10ac21502b5 0x10ac05d83a3084a 0x164c29d856d1316)) (q (w 0x1bf43008309089a 0x2fbc34886970e72 0x6d415b877d044e 0xb0c01284bf0f16) (w 0x1e4c13182bf0ef2 0x1724140426389d2 0x98e131878e8503 0x18841d983b7074d))))) (q (q (q (q (w 0x18ac1b0836b0722 0x181c3198631024a 0x2e2c50e871a86c3 0xa5c3c784bf0b62) (w 0x2e2c25f878e8723 0xe4412683bb0f76 0x4b41ca439180e2 0x18f43c9897315c2)) (q (w 0x2fbc34b86fd0f1e 0x941c8878b036a 0x98c15f82c30ef2 0x4b615b877d052e) (w 0x1e1c14b875b00f1 0x13e42e081ab02a2 0xb143ba826315aa 0x154c15b877d0466))) (q (q (w 0x244203cc2bf0ef2 0x98c03c8315147e 0x30c15b877d0466 0x4b43c282c50eea) (w 0x27203cc2bf0ef2 0x18f43ad879312e6 0x1bf405d898b0a76 0x54450b87870d2e)) (q (w 0x9411980c3036a 0x98c15f82c30ef2 0x1e43c5812d0f0a 0xb143ba82b70efa) (w 0xcb421740798f1e 0x2762618ae10c8a 0x7142e483b703dd 0x12fc4948868825b)))) (q (q (q (w 0x9a45a24151838a 0xcb604787dc83df 0x4c21c8c2bb0049 0xfca050c12f0142) (w 0x82c3bc412f857e 0xe5616080248417 0x6920c4c1890571 0x18fc0c444258c7e)) (q (w 0x10ae16288868313 0x216c51741898312 0x96444386911182 0x1ffc11880ad058a) (w 0x62406a87e7009e 0x18fc21540d5834a 0xe8206ac2a301aa 0x10be1ba8189850a))) (q (q (w 0x14e443d86ab00e9 0x6ec0cf882f166e 0xa5c3ff829d0fce 0x8641f98025110e) (w 0xb06443863f0582 0x103433d82d302f9 0x634217886901e6 0x298c31f8a2f0432)) (q (w 0x1a4434c88c10cf2 0x221c16080ad04b2 0x3543c781470ed2 0xa5c3ff8231044e) (w 0xb1440a829d0fce 0xd241d0417d856a 0x6345178869050a 0x1da4074863f091e))))))) (q (q (q (q (q (q (w 0x2fc14b87ff028e 0x3543c7817d10ba 0xad440a829d0fce 0x18fc0c6417d8856) (w 0x7b2160c2c5110e 0xaf427844e985d2 0xa94443880b041a 0x562277c17d058a)) (q (w 0xaa40d581330116 0x2b444d86a90162 0x1d2c59787ef0d3e 0x1ffc07984ef05a2) (w 0x864217886909d2 0xaf43f382330c7e 0xa942fd880b041a 0xb040be80d50f1e))) (q (q (w 0x2052045c2c5110e 0x2cfa045c08b056a 0xb443a5827703a6 0x123c43484cf03da) (w 0x3a446084e90ffe 0x295444386910c7e 0x205410682c50466 0x89c05f82b51016)) (q (w 0x22c42e82bd0fce 0x3543c781470ed2 0x22e2158a2f02fa 0x24b206ac5cb07e5) (w 0x56c2d6413386ea 0x1c120acc29700f6 0x175c1bf87e71146 0x15b42d68289057e)))) (q (q (q (w 0x18fc4a282e9110e 0x2e42098451089e 0x22c3d7804f0f1e 0x21ec14b85a90b4e) (w 0x1bb20bec5af02b2 0x132a0f6c23d113a 0x16bc160c29705d2 0x7b406a87e68857)) (q (w 0x5f421588890baa 0x1e3c04587af02b2 0x35640a85af009e 0x221c31f842b145d) (w 0xf9206ac0d50b8e 0xc0c0ed8175008e 0x1a6433c8297021a 0xfcc15f87e7047a))) (q (q (w 0x22c3d788150582 0x10fa0bec04f0f1e 0x7ec09a805d110a 0xa9c15480830402) (w 0x10b40be82d10e9a 0x1a643538679119a 0x1f9c119823d0d22 0x180416182bf004a)) (q (w 0x1da4160888907e6 0x1e3c05c8413105a 0x205404587af009e 0x5f63ff863f00bb) (w 0x2bec0c883610519 0x22241d485ed05d2 0x8cc31e8ad705ce 0x5f444382bf0fce))))) (q (q (q (q (w 0xa5c40a805d08a2 0x13c3c780b90826 0x1ffc06a808b0f5e 0x9d400a405d90ba) (w 0x1742e0824b049a 0x17642e87ff01aa 0xa1c073812110d1 0x27040cb815b0ae6)) (q (w 0x8f40f6869100f6 0x16dc12186f30fce 0x205404587af0b82 0x13c3c78413052e) (w 0x39e11381ec81ab 0x39c090c12f0fcd 0x1ebc40a804f0f1e 0x18fc160415b8116))) (q (q (w 0x1f9c0ad82bf110e 0x17406a815901ce 0x21743ff804f0f1e 0x17604587af102a) (w 0x9c206ac1a50f1d 0x56e2e781cb15d6 0x21ec3fe84c70cd5 0x115c2ed83ab02b6)) (q (w 0x56e14e808b0f5e 0x1d2c0ad84b110d1 0x56e15d802510ba 0x10b429f805f087d) (w 0x22cc0eb8a63029a 0x1c8446086590d0a 0x2e4376871f0e52 0x86c0ba836f0826)))) (q (q (q (w 0x4341818b450f1e 0x1742ed84a7034a 0x22c3d78457102a 0x2e4491417d90ba) (w 0x5f443480d503af 0xa7415d802502b6 0x20542fd805d0472 0x22c3d7888708ae)) (q (w 0xd6c0c440d590ba 0x1c443c788690326 0x3543f380e701d2 0x8e442e808b0f5e) (w 0x356443881500ba 0x273c1168381073d 0x7a42dc85a9168a 0x1b320adc2850692))) (q (q (w 0x11220bec9fd00da 0x44a0c4c47d0e96 0xd040508189059a 0x64c151805b0966) (w 0x56c434817d0f1e 0x221c2fd80d500f6 0x9cc42e808b0f5e 0x35640a805d0472)) (q (w 0xeac1378aa307dd 0x12cc43480eb080a 0x23044e0872103d2 0x1f9c5a886911136) (w 0x1ebc0c982a3057e 0x161c02e85db0116 0x44e42e862301aa 0x5dc16986050211)))))) (q (q (q (q (q (w 0x29640d4867702f2 0x5de1d580b90472 0x5dc0c4c1e910d1 0x1e3c20982bf0fce) (w 0x1ebc06a85870226 0x17442e88150116 0x285416a40d58c46 0x17c031831f0846)) (q (w 0x5ec1f2814d0036 0x228c33a869f0472 0x1a6c2f985230d06 0x24442ed840f08a2) (w 0x30c5a88699119a 0x4d4185848a8227 0x52c255806300c2 0x2c2c18741ed829a))) (q (q (w 0x7b40ba81310142 0x10841a683510732 0x44c3c782a300b6 0xc542e2802509ae) (w 0x24442c385c70586 0x221c2f2807b0a46 0x17cc3778683119a 0x18fc1d483ad10d2)) (q (w 0x11a434d88a30d32 0x1da40618b5115ae 0x205402e85db105a 0x22c3d784510c46) (w 0x44e42e80d5081e 0x1f9c098c2bf0e59 0x49206ac0d50226 0x12645bb86330456)))) (q (q (q (w 0x148c08f83c10d46 0x11a42f9886900f6 0xafc3f380c30d36 0x1144207863f110e) (w 0x217440a808b0f5e 0x16dc2e0805d0bb6 0xdf2089c0d50b7a 0x1e3c29183c90682)) (q (w 0x2e6c44885f3088a 0x1c840f48869080a 0x226c46089c1119a 0x30c5a886910d32) (w 0x22c3d782bf0fce 0x17411c85db10ba 0x3542de85b7102a 0x1c440c441258226))) (q (q (w 0x22d20c4c08b0f5e 0x7b63a582eb01ee 0x21a40be84490f1d 0x2e5400a81ed094e) (w 0x1f9c14e8247048a 0x49444385fb0312 0x1ebc06a85bd0226 0x8e4139885d0116)) (q (w 0x17ca06ac81500ba 0x1b42d2871f0a06 0xeac20285db07d2 0x49607584b28227) (w 0x1ebc0bec0c30fde 0x1e3c15181930116 0x222430082d70226 0x17440a823901aa))))) (q (q (q (q (w 0x44e06a812110ba 0x1f9a090c0d5025d 0x64c151812102fa 0xb5c42e808b0f5e) (w 0x205402e80d51112 0x191c442838c8243 0x189c52686e70dca 0x10b40ff85070402)) (q (w 0x23340128941078e 0xb0c46086a70e72 0x3c407686910d32 0x1da43f780e7047a) (w 0xb5c30085db105a 0x18e444380b90226 0x174090878f0826 0x222440a808b0f5e))) (q (q (w 0x1f9a076c85d01aa 0x18e444380ed057e 0x1fca076c0d51112 0x18f407641138c72) (w 0xae206ac0d51112 0x52076c193053a 0x32406b8b950216 0x4c414e80d501da)) (q (w 0xcdc1a484d28193 0x77c4c688690752 0x5b415d80250d56 0x17ec22b86391112) (w 0x205443d82bf110e 0x2e4209813101aa 0x1e3c04587af10ba 0x29ec30d40d78192)))) (q (q (q (w 0xc5444385fb08ae 0x10427d853b057e 0x35c2e781cb0a2e 0x3243c784130172) (w 0x217440a808b0f5e 0x56c43d40c981aa 0x104c07383cf09ca 0x21a431f8699119a)) (q (w 0x186c30b83f30e22 0x195439a85fb08ae 0x22c3d780c304b2 0x217440a805d0472) (w 0xe8206bc0c90fce 0x35c3c7819306b6 0x3a443483f3050a 0x217430b87110c7e))) (q (q (w 0x205404587af0472 0x35e02e80c90fce 0x3b6303885b094d 0xec09a81370c99) (w 0x22841e382a9043a 0x222430082d70bba 0x230406a83e701da 0x30c12c86910d4e)) (q (w 0x17411c808b0f5e 0x3243f3885d102a 0x3b63c780d7110e 0x3d427185270221) (w 0xf1c2a8821d0336 0x180416b85dd1142 0x43207ac6a71182 0x22242c3853910b6)))))))) (q (q (q (q (q (q (q (w 0x10b42f9837101ea 0x21a420283ab1266 0x3542ed882d01da 0x1a6446686911182) (w 0x30c12c889b0e42 0x17411c808b0f5e 0x3243f3885d102a 0x1e3c15180d7110e)) (q (w 0x14e442d876e81db 0x11a4444858710d2 0x3543c780ed0c7a 0x30c12c86911182) (w 0x17411c808b0f5e 0x3243f3885d102a 0x190a076c0d7110e 0x214084804b03aa))) (q (q (w 0x5ec503814d0036 0x233434184511222 0x176c531809f0d32 0x30c12c86911182) (w 0xdc4110409f8472 0x19042cd86030e7a 0x9dc10e83c7054e 0x84207ac23905a6)) (q (w 0x1cf443483550106 0x19040b685391122 0x221c3b488890b0e 0xe5c1d786268217) (w 0x74c0758869083e 0xb5c2ee88a10352 0x27c07a810b0c02 0x104c0738a63085a)))) (q (q (q (w 0x1ce446680d701da 0x1a6446086a71382 0x1f9c06182590d22 0x176c11c80d50192) (w 0x20b43b4885d00ba 0x17640a808b0f5e 0xfcc1cb81c51251 0x96444d87210be6)) (q (w 0x2bda04fc1d30c46 0x21ec31083db098e 0x5442e481c50366 0xedc1ba83f30be2) (w 0x27c1b680c990d2 0x3ac4348375076e 0xb5c2ee88a10352 0x23042ed805d0c46))) (q (q (w 0x96434b86fd0d22 0x205411c808b0f5e 0x2d1413481d0813f 0xa140f481330b52) (w 0x10042068869076e 0x35608a805d0116 0x5d425381ef085d 0x3ac3f78b3105a2)) (q (w 0x35e1db82850266 0x14ec1038b0d00f5 0xddc134861b08de 0x3b632a8735088a) (w 0x18d407681bb0741 0xfc4284830681db 0x19042fd80ed090a 0x17440a86bf0e7e))))) (q (q (q (q (w 0x17cc44486911382 0x3b6434889b0e42 0x5e407682d306ad 0x2964168827b02ea) (w 0x35c434867b01e6 0x298c04f888901aa 0x9542ed805d0ed2 0x1ebc12c86911182)) (q (w 0x27e40a82390116 0x1a44460885b0891 0x49445040d584b2 0xa8c0c980d51112) (w 0x1a44460809f0f1e 0x27e40a823904b2 0x1e3c0c982a30491 0x2b404587af016e))) (q (q (w 0x2eea04fc05d013e 0x1f9c0e5805d0346 0x267c00a40d5813e 0x58c13885c1048e) (w 0x1742e881cb01aa 0x35604f87e7053a 0x91c00a81bb01c1 0x17440b1829d0efe)) (q (w 0x35e04f87e700ba 0x1bec4c58039145d 0xddc164861b0e6a 0x6ec3c683e1088a) (w 0x1aac43d88150bf6 0x221c15d802501aa 0x6ac0b1877f057e 0x174414e80d704e2)))) (q (q (q (w 0xe602e809f0fce 0x35e0cf81dd03e1 0x1c8c03d83fd10d1 0x2d1439a83ff03d2) (w 0x111413483d50c36 0x18e444481bb01ae 0x36c132826b0f1e 0x35435580391776)) (q (w 0x221c15d85fb004a 0x1f9c14e82bf0ba2 0x17440a85db013e 0x1740e283f28073) (w 0x27e01c87ff0582 0x13c04581130119 0x21a4064857281ab 0x175402e85f3081a))) (q (q (w 0x1c8434b86fd1112 0x1ebc40a823d1136 0x1ffc027878f0116 0x267c18840c98072) (w 0x3240ac84d10b7e 0x27c06a8bbb0fce 0x1ffc02e82c11112 0xba4086409f8072)) (q (w 0x8c0e283f31516 0x115407183db005e 0x16bc2e18243049a 0x17404581bb013e) (w 0xe43ff804f052e 0x1ffc160812e813f 0xeec1eb40d58072 0x3240ac89d51512)))))) (q (q (q (q (q (w 0x1740dd80d50fce 0xe43ff82c1013e 0xca40dd83e08193 0x170c125824d002a) (w 0x1ffc04f80c90b5e 0x219a01cc05d0072 0x4642f980eb00f6 0x113c33c872105d2)) (q (w 0x2dc13a86991136 0x5420a817b047a 0x92c126878f0fce 0x1ebc02782970486) (w 0x170401c88150116 0x94a00ac6f30b5e 0x27e00a80390262 0x2dc502804703e9))) (q (q (w 0x1e3a064c41502f6 0x8bc01c80c90662 0x1f9c04587af034e 0x17ca064c1a1048a) (w 0x21a4390820500f6 0x2cc452c889b01d6 0x10540bd823d016e 0x253c06482a30f1e)) (q (w 0x1ebc12281a10fce 0xe402e88150116 0x1ffc37985c30b82 0x275403d40c9802a) (w 0x1c8410284190be6 0x2dc52c889b10d2 0x17420a817b047a 0x29437985c30072)))) (q (q (q (w 0x205404587af0156 0x32404f82470fce 0x249a00ac0150ffe 0x543c782a300b6) (w 0x174064809f0156 0x27e0988038802b 0x21a407583b70409 0x5ec05b8a591662)) (q (w 0x17404587af082a 0x2ae04f87e70072 0x541ff838b0491 0x32602e85c90c0e) (w 0xde402d842706a1 0x1f94237862112c2 0xedc1dc8091040e 0x17240b680390192))) (q (q (w 0x181c29c877300ba 0x113c44380ab0f1e 0x21ea048c0390c7e 0x2c45f781ab0006) (w 0x1f9c40a872911f2 0xb0c012805d013e 0xc5422540038f1e 0x1bf43f2891f09ba)) (q (w 0x131c2e28697117a 0xedc2f281b517de 0x1024191886910f6 0xe440a85f30802) (w 0x27c3f38227002a 0x94303805d0b92 0x1e3c1b280030586 0x24401c844f00ba))))) (q (q (q (q (w 0x24a2001c0390e5a 0x171403d84d50fca 0x1ee1db85e517da 0x21a42e487210c0e) (w 0x2964443889b1112 0x18fc11e80b70c7a 0x244001841502f6 0x17440a808b0f5e)) (q (w 0x1f9c11380150072 0x1ec0554003813e 0x21a42e487210c0e 0x2964443889b1112) (w 0x18fc11e80b70c7a 0xa8c3c7841502f6 0x205404587af0006 0x89c00a803900ba))) (q (q (w 0x16b2001c09f0fce 0x179c57d819106c2 0x221c44485c905d2 0x1ffc14b863f0c7a) (w 0x17401c80150006 0x5615b80038116 0x21c34888c104dd 0x22e40d480f30073)) (q (w 0xc15287690ffe 0x103404587af016e 0x129c3f38869067e 0x18e430982b105c6) (w 0x221c001863f145e 0x22241718143002a 0x221a001c0030c72 0x92001c003002a)))) (q (q (q (w 0x156c01240158386 0x1ee2ae802480bb 0xb3a043c54b0049 0x19c012408b841a) (w 0x246106856880cf 0x1aa04fc2170049 0x83449a406b841a 0x32651a80248157)) (q (w 0x2faa06ac6ad0049 0x83400240d7841a 0x36e11b8024800b 0x49a070c20d01fd) (w 0x54c01240ed841a 0x960e3802481eb 0x2ae207fc5db1189 0x2bba018c3d90062))) (q (q (w 0x1dc3ad84790196 0x2194555878a80ef 0x42e23181f68197 0x1fb2088c0bf091d) (w 0x1252089c231114a 0xe943d941218b9a 0x104c4308125816e 0x2d0c1594127882a)) (q (w 0xd1a097c87f0506 0x139c24b83150666 0x11342c9853b0ada 0x1a4434b87030dfa) (w 0x10041d287b3025e 0x21fc26385230612 0x2184206886d08fe 0x48409384150826))))))) (q (q (q (q (q (q (w 0x1034209886d10c2 0x155426d4127882a 0x4844d78853007e 0x17341938373065e) (w 0x19a090c1bb0612 0x8c07189ed036a 0xf741c383bb015a 0x454249885307b6)) (q (w 0x1632011c04704aa 0x21fc093802303d6 0x6ec18483510242 0x2dc05983dc8047) (w 0x21c4294067815a 0x19c4f681b500f6 0x49c1a880470046 0x48443f81bb0612))) (q (q (w 0x19e094851c8047 0x2dc0f380b307bd 0x19c4018a59015a 0x6ec09380230592) (w 0x21c226402390da 0xc5416482dd036a 0x49c113803f068e 0x48443f81bb0612)) (q (w 0x49c0928a5880cf 0x2cc0cb88028167 0xc8442940b38a32 0x8c2d380b30926) (w 0x8e43681bb00ce 0x17cc29184a501a5 0x19e090887f0612 0x11c1a780a703e5)))) (q (q (q (w 0x200c12f811d0356 0x23e4436812714b2 0x19c39481250cb2 0x6ec1848127044e) (w 0x164a011c02306d6 0x1ae419a850d0ada 0x7c0d881b90002 0x1c0c47c8937015e)) (q (w 0x17cc38f87290e42 0xf9c23f8523098e 0xc24090887f0046 0x49c11388350ee2) (w 0xad43d9401f8786 0x8e465812f1032 0x2ea033c753055d 0x105c3028803029e))) (q (q (w 0x29e41d5811101de 0x24ac22987b3031a 0x17ec25780e90406 0x113429d85531116) (w 0x19e446687350232 0x295450286990caa 0x2fc09387710466 0x200a053c01f10c2)) (q (w 0x2ec53c80af97a6 0x2ce00f8861094a 0x14040d58b931409 0x8a43d9845704ba) (w 0x3a40598035056a 0x14ec2a985471116 0x49c184844d0b26 0x206400f8861017e))))) (q (q (q (q (w 0x2fc01140a7814e 0x2ec057886c8047 0x1c842f985230942 0x29c43f80231136) (w 0x7c4308127044e 0x264205886c803f 0x45429180bb1006 0xb143d9813b016e)) (q (w 0x154c5868b728047 0x17cc011887f14c2 0x1a6444d86790e42 0x2062011c973044e) (w 0x3e204cc23d056e 0x4336813d03aa 0x42432f865d0cfa 0x6c0a680850096))) (q (q (w 0x114432b8bc702ba 0xf9452784111222 0x1a0c46688610d66 0x1a6401188c10cf2) (w 0x20d43b880990d22 0x1ecc05b801f024e 0x66400f89cd058a 0x5d40e283248003)) (q (w 0x416287b302f6 0x29e40bb8802803f 0x1134291861f0176 0x5d415b881901ce) (w 0xb143d9841302f6 0x218400e87eb0002 0x154c226401f803e 0x1ecc0bd801f10fe)))) (q (q (q (w 0x2c6a00fc001058a 0xd2417840238356 0x3614b800c810b 0xc0a04ccb6b1765) (w 0x40ba8297042a 0x29e42428098814f 0x34c43080e90746 0xc2422685930a56)) (q (w 0x40ba80a71006 0x7c445801d0fd6 0x400f89cc8003 0x23e45f782ca8003) (w 0x1e5c00fc16b0e52 0x1e5a053c79b057e 0x29c3d540af857e 0x13640f840a7856e))) (q (q (w 0xa8c3d78a57021e 0x23e405182570356 0x13841e1816b0e52 0x1e6c05382330b8e) (w 0x29e15f8797056e 0x1ca447c804f0145 0x2ce11983c302d6 0x20ac3cc81550891)) (q (w 0x2b40c986390f66 0x8cc46580a30c7e 0x230405387b10786 0x5ac39488f90e3e) (w 0x28c19f811281a7 0xf0c0b5872911f2 0x18e43d982e30892 0x1ec4069879b0c7e)))))) (q (q (q (q (q (w 0xf1430d40d3814e 0x131c2a084e706b2 0x24dc38f85d70a46 0x1eaa077c7210e62) (w 0x64c0b580ef09ee 0x8e405387b10bf6 0x1e6c14f80570f32 0x15e06987970562)) (q (w 0x3e617482930991 0x19142aa828f0f45 0x276181810d013a 0x1e5c05380f90f61) (w 0xbf404e40f981a6 0x1eac2f2845909ee 0x8e403680ef0f4e 0xa74158879b0bf6))) (q (q (w 0x5ac38f80f90f32 0x34c3cb80570eea 0x15e05387b10f5e 0x297a036c9950f4d) (w 0x1ecc31f80d300ae 0x1ec431c80a70f62 0x10d401d4057814e 0x7fc06280b503f6)) (q (w 0x1a9c47c85dd078e 0x5ac38f87291182 0xb5c02b879d0e86 0x1214108806c8077) (w 0xb4416a86330106 0x2704460874304f2 0x15c29c816b0e3e 0x7e00f879a80db)))) (q (q (q (w 0x3ac40488050199 0xe14323806d0bfe 0x6b4056816d0a72 0x96405a80c50f66) (w 0x23e401d82570146 0x5ac05987290f32 0xf0c3ce87430596 0x8cc113825500ae)) (q (w 0x1eac2e380710f36 0x7e15b80af003e 0x1e8a01dc3150afd 0x1b60a485810c22) (w 0xcea04ec01f115d 0x164c036874b0c7e 0x2743d980651646 0x15c3d7801f0f62))) (q (q (w 0x8cc0118256803f 0xadc23b87970f36 0x185c3d784bf057e 0x17340b5872911f2) (w 0x1eca011c01f0f4a 0x1ec43d78639095a 0x118424440578046 0x15543d18377051e)) (q (w 0x1ecc31f801f0f4a 0x8c3d887af0c72 0x3043d7405780ae 0x8e02b80230f62) (w 0x191426181bb0631 0x67a02bc01f0f4a 0x6ec18489910972 0x7c3d28057051e))))) (q (q (q (q (w 0x7c16588e2803f 0x1e5c15f88e280af 0x1ca447c805717de 0x7c01187ab02d6) (w 0x1ec431f801e80af 0x7e02b879b056e 0x1eca02bc29b0f61 0x23e402b801f0c72)) (q (w 0x8c3d5816b0e52 0x1ecc15b88ae8047 0x1ebc011879b003e 0xa011c18d003f) (w 0x13c000c7930002 0x86400f40579006 0xedc4d380aa80db 0x279c204886d00b6))) (q (q (w 0x222c15185c909c2 0x743f580570c7e 0x16c1e980aa813b 0x274291815716e6) (w 0xa8c270863f1116 0x222c165844f003a 0xec488409d8c7e 0x1a642f988cd0a46)) (q (w 0x11a44368b510d36 0x30c22882b71032 0x1fac11382c5003e 0x18fc4458057003a) (w 0xee04e8861081e 0x21840d58b1b16e5 0x15c1188b5104ae 0xb1400f84bf0b8e)))) (q (q (q (w 0x279204ec01d0fd6 0x74c11489410ee6 0x154c151858f0726 0xc04e889b0d3e) (w 0x18fc445803b10fe 0x7602b801d0fd6 0x741a083090a15 0x4001801d0326)) (q (w 0x761ca801e8003 0x2d0a01dc0c31685 0x138c1e64057913a 0x10644ea409d8b3e) (w 0x18e400040a3876e 0x162c4ad40a7851e 0x181c31986350b4e 0x2ce2eb8acc815f))) (q (q (w 0x187c22640b58a46 0x31615f87da8183 0x181c42285230969 0x122422f80ae819b) (w 0x10342d040af8182 0x98413140d3836a 0x21141d880cd01a6 0x2bc142828f0e0e)) (q (w 0x156402e80c1057e 0x2be275844d0a76 0xc3c1848341068d 0x4c0048011061a) (w 0x6d406240c18ab2 0x211402e853b0166 0x4c00880c10c92 0x1a1a059c5590012))))))))) (q (q (q (q (q (q (q (q (w 0x4c008830f0626 0xec2062c5590012 0x31456f82bf13ce 0x4406086490166) (w 0x17442280130012 0x10b2059c44d0ab2 0x152422640c18172 0x1a8c22640b38166)) (q (w 0x33605980c58a46 0x2fc12d88f1090d 0x1c52077c1b50462 0x98c02380ef057e) (w 0x3ec3838adf0696 0x17419e86870612 0x44186819d061e 0x211425e80130012))) (q (q (w 0x3340ab844d0ab2 0x4e05980c5083a 0x1760c1835b0201 0x16c2c9833903ed) (w 0x10a2059c30901f6 0x232400540c58a46 0x1294052804500de 0x6140ca830105fa)) (q (w 0xc9404680e3073e 0x19bc5a081d10612 0xb141dc85c906d6 0xdec25f82bf015e) (w 0x4b2005c1bb0026 0xdec130800b06ea 0xdec130400b8026 0x2dc3ee40458026)))) (q (q (q (w 0x3cc3fa406f8172 0x164553408d90aa 0x233404083eb0c1a 0x1a4434c80c51382) (w 0x1f443fd803b01a6 0x7ca052c3ab01e6 0x1ac1a5802b0672 0x2045188059005a)) (q (w 0x21944f38075018a 0x23405287df0fee 0x5d41d184850522 0x12fc1af811d0236) (w 0x7c03785d50596 0x40228263058a 0xdec15f800b015e 0x33618485930026))) (q (q (w 0x1ac19c802b0531 0x20418a8a310696 0xe8c04e829109da 0x1a5c25288cd0dfa) (w 0x6d403a80c50d32 0x1fdc43289e716a2 0xb2c25f835f0fbe 0x98c162801f00de)) (q (w 0xdec15f800b008a 0xae18485930026 0x42432f82d90475 0x1984499801b0096) (w 0x1b7c36c86a51166 0x5e41d184850e26 0x3cc11f811902ea 0x265200dc0370baa))))) (q (q (q (q (w 0xe8c2428291014a 0x148c34884a51382 0x1f443fd803b01a6 0xb2c25f802b0036) (w 0xb1400f806f0baa 0x2bc000804504c6 0x4c1bd82bf0016 0x6e06680470612)) (q (w 0x189416c89c10079 0x29640d4869102f2 0x23403a8b43047e 0x1f7442c88550fea) (w 0x175416584bf0036 0x98c162801f00de 0x2c0578001008a 0x6e009837b057e))) (q (q (w 0xae3ee88b90fe9 0x148c38984a501b1 0x12fc45c87e30fbe 0x98c162801f00de) (w 0xdec15f800b008a 0x1fea01bc3090026 0xac01b87d11686 0x270444d87270be6)) (q (w 0x6c33986750cf2 0x1bc2ea82cb097e 0x11413182c5003e 0xafc00580af0002) (w 0x40a00dc01306f6 0x78c002402b8826 0x2bc05d82150bd6 0xdec15f82cb097e)))) (q (q (q (w 0x6c18480450026 0x2c02282630056 0x1312002c44d0a76 0xc24002800b871e) (w 0x26f2002c01306f6 0x7a009c5cd04d2 0x2a54443401b88ca 0xe3c021402b8d46)) (q (w 0x90415540378692 0x1cc22e86470402 0x18e4002887c8077 0xb1400f403d8c7a) (w 0x1ce2de89f8808b 0x4a052c2850001 0x26bc239841b0b7e 0x6ec193830906e6))) (q (q (w 0x12009c5cd065e 0x33600180af8c7a 0x1fba069c0050005 0x53206cc0eb015a) (w 0x2bca071c0b902f6 0xa4404040ef84fa 0x534030813881f3 0xa3c00040fb8296)) (q (w 0x40e15f87de8203 0xaa084c5ed0901 0x17241c1402b89c2 0x4561748214821f) (w 0x7f208dc3410861 0x11fc2504121899a 0x38e22880e2824b 0x62014c04f0051)))))) (q (q (q (q (q (w 0x101c5824019880e 0x3fe20680fe824f 0x2094c41911f9 0x179c000412d8c26) (w 0x4c62f28000825f 0x2099c60f0001 0x5b400041358c22 0x4e63168000826f)) (q (w 0x2032c0650001 0x15f4000413b8aea 0x50e1748000827b 0x20a4c2e30001) (w 0x1264000414b893a 0x53e17a8000829b 0x20a8c2eb0001 0xbcc000415385da))) (q (q (w 0x55e24d800082ab 0x20acc2cd0001 0x18c4000415b8c6a 0x58e319800082bb) (w 0x128a000c62f0001 0x188c01a416b8c46 0x5b631182f8806b 0x7a09fc13f003d)) (q (w 0xaf400f40cf819e 0x5e615a801e82ef 0x7a0bec187003d 0x37c00f41838316) (w 0x5fe0bf801e81bf 0x1aa00fc389003d 0x51c072406b828e 0x22e0a3808a81cb)))) (q (q (q (w 0xeca0c3c1470769 0x4f40ae4147828e 0x62e07784788313 0x62c02c80ef09bd) (w 0x2020c5c3090102 0xb4109418d82b2 0xb603b84790602 0x54c0a889a50101)) (q (w 0x4dc4b9806502ba 0x11cc03e4077815e 0x4dc2dc81350266 0x64631c887c80fb) (w 0x2e44068aa91735 0x1e44400881710d6 0x50c0b141978c72 0xd42c94199825e))) (q (q (w 0x66e3a682e50676 0x6762e780410921 0xbec0cfc13d02b5 0x68e0a18303021a) (w 0x16c15c803103c1 0xc242c940318682 0x54c0a88080834f 0x72c0488014835b)) (q (w 0x42c02a81ac802b 0x2a6a02ac22b006a 0xe042958005002a 0x26c0e5849e802b) (w 0x2441bb80090022 0x14ac00283810722 0x4652181768013 0x3941b381c10a1d))))) (q (q (q (q (w 0x3dc599409b8b9e 0x2440d1813d00ca 0x14ac00283810722 0x3de1148b3281cb) (w 0x5140cb41a3806a 0x68c020819d14fe 0x24422280e50b9e 0x10e421d808f0722)) (q (w 0x540048011003e 0xac400283810a56 0x1c072400f801e 0x4400f800f0136) (w 0xe4404880150012 0x1e29580050702 0xd413f802717c1 0x3c04d81cf0b9e))) (q (q (w 0x540048011003e 0x141c083910122 0x24407b80070a56 0x14ac00283810722) (w 0x260d38007853a 0x54417d819f0985 0x3a4399400f8986 0x20ec25c87db0376)) (q (w 0x14ac1848381000a 0x9ea008c1a7000e 0x270436185090a02 0x75c4fe86cd1182) (w 0x1f443bc80f30172 0x14ec22280e90fbe 0x6459440158bae 0x20043f487910756)))) (q (q (q (w 0x56222801510d6 0x2340d484af0071 0x1fd43c2893d17ba 0x2154196875710be) (w 0xdc0218401002a 0x14ec222800f0332 0x1400380650612 0x46c00f83770876)) (q (w 0x69c09e8011086e 0x19640068800801f 0x21ac5cd86d50032 0xdac01a84c3006e) (w 0x1fa400f80b90612 0x104c31c8005000e 0x205a006c00f088a 0x21f411e816900ce))) (q (q (w 0x248c36a852311f2 0x2e401f886b1736 0xabc2db83f88023 0x8f408c881701d6) (w 0x281200ac8f90cb2 0x168c18a8351008e 0x5436a83cb079e 0x441a4803702ea)) (q (w 0x341158223044a 0x10dc00280070fd2 0xc2421c843d0876 0x104c31c801f0172) (w 0x360d3800f088a 0x1e4407480090ef1 0x142798005001a 0x10a006c377001e))))))) (q (q (q (q (q (q (w 0xd0421b83090326 0x18e4007400d801a 0x20ec29581a68023 0x141c0800d0022) (w 0x200200ac44d001b 0x8cc1188817043e 0x2b0c0df871c804f 0x226c45c40378662)) (q (w 0xdc0e9826f0d3e 0x12cc05080ad01d6 0xd04151819302de 0xde02d84411002) (w 0x8f4359896d102d 0xe602782970f22 0x58a020c06502b9 0x342b24043814a))) (q (q (w 0x26e1238998811b 0x2862e785c11496 0x1940d6807d0081 0x4bc0ae4041826e) (w 0x4e42c9407d8286 0x3960d6833b0746 0x11aa079c14f0511 0x14ac000815d02a6)) (q (w 0x46e0c1808081ef 0x3460dd80d107b9 0x4f443280850315 0x34442c8191024e) (w 0x23406b8b6301de 0x69c226852b0a76 0x20442fd86170612 0x43401a81ac810b)))) (q (q (q (w 0x6f402c81f10452 0x1134042852b12de 0x5dc1588391034e 0xcec02040858c7e) (w 0x23603285931646 0x21ec31f80850c72 0xa7c2124085853a 0x1aa068c0850f16)) (q (w 0x3841ad8029063a 0x5dc31f833b0412 0x6b40a9818f0722 0x2143c5829f01a2) (w 0x21f2014c87b0c72 0x21ea014c029057e 0xf443d4085800a 0x34631e8084807b))) (q (q (w 0xeac2018ad71021 0x219415b80c308a2 0x6644b4814d10b2 0x11401487e301a2) (w 0x6b2070c0850c16 0x4c40a681630eb6 0x182c4ff886510f6 0x1f8c07087fb0462)) (q (w 0x1144b488590052 0x21ea070c0d1010a 0x3860708b630e2e 0x18f4077c13b0b1d) (w 0x38643d800501c2 0xa8c026c04d0725 0x269c02d80aa824f 0x6600c8a80828b))))) (q (q (q (q (w 0x620a7c14d10c9 0x1540004019817e 0x1dc2a4814d02c6 0x219443d86a30262) (w 0x25cc04280e113fe 0x1f8c02787ed0546 0x1560148045056e 0x216435183b90289)) (q (w 0xa8c165861d00aa 0x38202ac02901c2 0x1ac5c841458ac2 0x19f404a83590552) (w 0xd4c00b82ff08da 0x764211810b06ae 0x20c02c80f10a0a 0x162c3f789411022))) (q (q (w 0xb440a481ad02a2 0x5345f681630002 0x233439080770ab2 0x21ec35188c10d4e) (w 0x1a4434c889b0262 0x9cc1188bb30196 0x38411388270ec6 0x514042841512e6)) (q (w 0x1e2c01487e3017e 0x27fc0a7400180aa 0x204411980450d46 0x43fd82b70332) (w 0x1f8c4b9808501c2 0x53409440018052 0x219407586a30262 0x5ec05b8a591662)))) (q (q (q (w 0xa43f180e1008a 0x21402a878b082a 0x3b2000c00110b2 0x4f40a68157007e) (w 0x11c43d86a300ee 0x8cc0bd80b7140a 0x66403e8811008a 0x43fd82b7052e)) (q (w 0x1543c58415028a 0xa407087e312e6 0x21f2000c0d1010a 0x28a200bc0010c7e) (w 0xd72014c0230286 0x4f45b184c30202 0x69c008808700f6 0x443e887b089a))) (q (q (w 0x62c0ac83a280ab 0x14ac09e80910986 0x11340d383090022 0x21f402a887b011a) (w 0x982000c03d0002 0x2c8c02040118062 0x5540c44031934a 0x5c000403d825a)) (q (w 0x5e13187908003 0x10609781e301e5 0x16c1a08ab70965 0x2fc0b0811080ab) (w 0x100416d4059844e 0x1ee291808c80ef 0x392042c13d034d 0xc19d8591001e)))))) (q (q (q (q (q (w 0x21e0d68139032a 0xc19d80150745 0x21e04381ad032a 0x1da04ac0850219) (w 0xcec2854077802a 0x32c0dd802c8197 0x564046803f0102 0x3c1d1402d810a)) (q (w 0x3e016844d0612 0x125c199834907e9 0x58c0ad85bb0ada 0x1c0c0078131014a) (w 0x1ec03b85f30e3e 0xc04000808d0bae 0xc04a8003010e 0x4c4021400f810e))) (q (q (w 0x10e0468002805b 0x21ac0d48055002d 0x31a02ac1951002 0x1761ad805d01b2) (w 0x1de1448b03050d 0xf8a03cc12f00f1 0x1724449874517fe 0x21e4c3810a80f7)) (q (w 0x12aa04ac14b02c5 0x1b94025848b0112 0x3ac094404b8cbe 0x31e04383028113) (w 0xa8c02780cb82fa 0x4c414a40d180b6 0x1f744f387f481b3 0xd3420084ab08a2)))) (q (q (q (w 0x4055803300a2 0x3641b4403380b6 0x35c04883a70266 0xcc15f81c904da) (w 0x1c0c37885110666 0x175c4c586f70dfe 0x14ec2f184850a46 0x163c591815b0732)) (q (w 0x6040d5813d0b26 0x42c4b781d302ea 0xe4c0638a9b010e 0x16c151804f098e) (w 0xc000800f01a2 0x1461ce883a8067 0x1f6a043c63f0fd1 0x3bc09540918276))) (q (q (w 0x2e3c29d810f077a 0x1e43bd89e700ea 0x2ae00189730a46 0x105405b80570be5) (w 0x15e2eb85230156 0x27d402f81210075 0x2e418b80c101f6 0x1c8c0bd845101c6)) (q (w 0x1ca4342871f0d4e 0x24201dc7211166 0x1f7a02fc58f077a 0xa0405684190816) (w 0x187c2a483b100f6 0x1ca432c897300be 0xec3ee810f062a 0x1c7c46087d114c6))))) (q (q (q (q (w 0x139c4c581af036e 0x2fb42638721126e 0x82c3bc85d70a46 0x11402b87490faa) (w 0x25cc000800f0066 0xcc0228057046a 0x12a03dc001001e 0x30408e831b03ca)) (q (w 0x114415680b91222 0x43c02f409182f6 0x25cc53180910fba 0x196438f88c10faa) (w 0x1bc439088b30e52 0x175c2918bed0e4e 0x1f4403d82350a76 0x11402b87790416))) (q (q (w 0x17e00780330002 0x1f6c08c810f00dd 0x1dc143814d01d6 0x15b409d816706fe) (w 0xa5c03e81990606 0x196402f812f0286 0x2fb438f87290e06 0x82c4b985d70a46)) (q (w 0x11402b877902f6 0xc000800f0066 0x205c128817880af 0x2fb439488f917de) (w 0x175c291863f0f22 0x3c0008057010e 0x17e15f80578066 0xd141a18abd0239)))) (q (q (q (w 0x165409e810b008e 0x6bc01d40778b1e 0x2441e78061016a 0x196422880b901c6) (w 0x1c8445987290d0a 0x230453187270de2 0x105429185f30e3e 0x26c476403b8bae)) (q (w 0x7e40238053023a 0x5ec05a81ab00f7 0x1ca432c829d0c7e 0x10542eb85230be6) (w 0x1dc1dd8b9e80fb 0x23c03e853b00f6 0x1ca432c803b121e 0x1db40bd82730be6))) (q (q (w 0x105431f829d1062 0x5dc2eb8523170a 0x262c461837e8077 0x1e0c2c981ab0ada) (w 0x1d6c29d85d70a46 0xc0c0b280810126 0x90c5ef828b0082 0x1de14e812f0286)) (q (w 0x200401d82b1102d 0x3c001863f00ee 0x402f80570066 0xee04c886a8067) (w 0xc018c0650061 0x46a019c03300af 0xcc00e405f82fe 0xb4427a81ac80cb)))))))) (q (q (q (q (q (w 0x1ee01982ca80ef 0xe647c86590071 0xc44c5853b0099 0x2c434b86fd0006) (w 0x13c15182b3102e 0x1ec3f480010066 0x1340b98790809b 0x15a026c07b0f22)) (q (w 0x89c0078bed0a46 0x134000807b0fd2 0x23e4159828280fb 0xcc026807d0e52) (w 0x13603d80650fd2 0x132032c1430c95 0x3c31f80330722 0xce09e858e801f))) (q (q (w 0x4c409a814d02c5 0x1ee31e800e809b 0x1cec154843301b9 0x18042a888c10d4e) (w 0x205c348854305a2 0x5e44708075034a 0x1ec00288310546 0x131c02781131042)) (q (w 0x1d6001800f0002 0x1d403d82a30165 0x1b419240758006 0x8c4083885f00db) (w 0x8c0028523036a 0xa5c08a830280fb 0x5c011807d1042 0x3c2ea800100f6)))) (q (q (q (w 0x21aa03ec0750006 0x27409283590756 0x1a4434c88cd08b6 0x104c05f8069020e) (w 0x3c00081b50baa 0x217a034c0051062 0x14013806907da 0x2ec4004027802a)) (q (w 0x1ec0028017004e 0x18e4001807500fa 0x18e40074027801e 0x1f9c05787e880d3) (w 0x9e0348027001e 0x1d0416f805d00a9 0x22c0d282d105c2 0x13c15180051002))) (q (q (w 0x18e403d80270006 0x2644004055801e 0x217c242805d90d6 0xfb416381250176) (w 0x113429d800d1316 0x6d418480050002 0x412886970dfa 0x9c03d8003002e)) (q (w 0x9e007863900aa 0x9c3f380050541 0x5a013c00f00f6 0xe7a02ac07b0a26) (w 0x541a4856d0ce2 0x21ac39c8309034e 0xb5c37680ff0e3e 0x180400285d50472))))) (q (q (w 0x560008523001e 0x6ac08b83631315 0x5d43e480eb008e 0xc0c03f893903b6) (w 0x113408a853b021a 0xa740bb80b90826 0x205c00080151002 0x9c02a80050562)) (w 0x1580f6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1867876),(1,240),(2,16980516960),(3,8892407134145905860704),(4,1085497817156722784),(5,990912328974860384),(6,132507057758304),(7,1867902),(8,8892357565408852779104),(9,132506520821856),(10,8892357532419678183469),(11,83571205996568),(12,3394592769463074332697),(13,121510733455388),(14,360476),(15,121510732496924),(16,15369412761),(17,10805313564),(18,15369183276),(19,15302295597),(20,100613770444828),(21,130307497607292),(22,1126018117094326368),(24,16174268518),(25,132506990272638),(26,1076488965479981159),(27,76170775933626316535627829),(28,8782907354516663098358066919677981),(29,623986461906396956587882618905),(30,1108018012035080318),(31,14362927207),(32,828762948696924286),(33,8456552544),(34,2072604),(36,129757741752422),(37,4371425197421935372249707729618010740508139524),(38,120410953203838),(39,1499289),(40,9298244509317302198396),(43,1032294),(44,26297272788853333315256345),(46,623986464046354382076827312153),(47,11678261276),(50,1107986675685154942),(51,75565944255605353150103684),(52,1867901),(53,918811848412078109),(54,1085484618922852380),(55,954862078995406869),(56,16980599013),(57,1130507972424163494),(59,6288019908311988491096477866860548),(60,1139511321240256536),(61,1867873),(64,11678236816),(66,132502896230496),(68,1108007568553975831),(69,1135009372758712349),(70,132499607699552),(71,14228562004),(74,9224480040573360922750),(79,15905955884),(80,1135033012326916220),(81,125908511531156),(82,122609975935072),(83,122610244362336),(84,117658147291287),(93,1499238),(94,102762089264516544027893765),(98,1085481871150489701),(100,1085497816954929196),(101,6789221558379063599132),(102,2072703),(103,117107988783132),(105,2072672),(106,132506520682540),(107,1135037413527871533),(109,8321974316),(111,117107988668444),(113,10478187529762070798348),(115,3837305605739063255065),(116,121504424173621),(119,132506990764158),(122,132505111142444),(123,619044377325411595504963272801),(124,1004423125104984160),(126,12281782373),(128,122610244370528),(129,139102582915124),(130,9076626847213527654544),(132,968378385838825619),(133,828762398672355431),(135,1139548160853188813),(143,5132034006641756832386793865650196),(145,1139543212245557350),(147,1085497264783433831),(149,1053962173263577112),(151,16577388670),(152,16577650814),(153,16846250110),(154,16846119038),(155,16576921702),(157,132507192090750),(159,120406926319644),(160,15369674915),(161,12819292286),(163,8154442781860312129565),(166,122610245099646),(175,3209981195944173182996),(177,1126035161672564862),(180,125908041646213),(181,1004422578033639551),(182,7047494005754975993983),(187,1482780),(188,1531932),(194,10805829728),(195,9298154428527721324573),(198,1004398384079945824),(201,10805780576),(202,10805715040),(204,137453853139070),(205,72846414568296046511579232),(211,16175186016),(214,12818972798),(221,14564368480),(263,1031445275242430612),(265,132501889753228),(273,132507191599206),(295,131953946157188),(304,132505916350560),(328,122610244640864),(336,138550545735732),(342,84628386433234242399084569),(355,8892330563605518663776),(356,128657491927237),(375,1107988325019869359),(379,9076761955202818662552),(386,9003002018100078477408),(388,16174948448),(392,117112149655684),(393,124805442584708),(399,1459221259950268420),(401,125908376821863),(402,1085488470770843744),(416,14563876960),(420,14564384864),(455,122610245099616),(456,1482796),(461,990910679237263456),(463,999920078052524128),(465,999920077515260000),(478,139104060399829),(488,977398781111894113),(507,12483272762),(509,125908376911974),(547,12544222869320035377172),(550,16175169632),(563,15369281580),(568,29319661106850701928275993),(569,128657491853511),(570,1099010816002007221),(571,1053963823134769180),(572,132504440307857),(573,9003015531098185310404),(574,122060287385696),(577,28682973269609710580374689862505882422717125361670),(582,6863008549520194945173),(594,132501956509792),(596,11007041575),(603,9335160512713541959782),(604,1085489020862660816),(605,138552692973652),(607,139104396026076),(608,132507057823788),(609,11678261344),(633,138552693219412),(649,16174489696),(811,12544222867120810532893),(812,3547417),(833,3514653),(851,3383611),(858,3219781),(881,75566940623005555088785586),(888,3514721),(899,1053962173935091798),(908,1053962173263822902),(910,1134996176338190460),(921,1053962173800874068),(941,16175169681),(947,75566940483364826897465493),(961,101167352021150),(1005,1053962173263806516),(1014,102266795630643),(1053,1135035763589218428),(1097,1139531116543770772),(1098,117657945514073),(1113,3416405),(1116,169328482099220),(1120,3383607),(1124,7010591510956984156304),(1126,3514709),(1143,240188176125331214833752940564),(1148,3547445),(1159,134702322122836),(1160,12544222866020157857812),(1169,468424944620576788),(1172,125908847091925),(1184,1396149973036736550),(1191,125909249728676),(1218,129757741859029),(1279,3579060210200035606557),(1282,26598323611591230288461832),(1285,27808540860944495759736852),(1301,121510532063430),(1322,1387155418434150425),(1324,26599578012717786016718868),(1329,11437512782895235981337),(1344,12544200349122673451028),(1350,12349374609),(1354,1085497817693896828),(1386,1139540463466594500),(1402,15369437317),(1414,129758144536789),(1415,135805525598372),(1416,1099010815599329485),(1432,26598397412078324008796180),(1433,15369412774),(1479,116558433886297),(1506,132506520756388),(1517,1085489020862660813)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2400305 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x88c1d1817102d9 0x113405d8303000e 0xac418484a5034e 0x3c00a8007853a) (w 0x5aa00ac07b004e 0xe7c1648185060a 0x6ec06b852b064a 0xc240d3844d0012)) (q (w 0x1ec0028027001e 0x9c00a890f011e 0x2600786390006 0xd3200ac02300d9) (w 0xa441cf402780a6 0x3d400680c90f06 0xa5c18481bb089a 0x57c43540478012))) (q (q (w 0xe6c1cf8175071e 0x113405b800d0192 0x1fa418480150376 0x11c40080090722) (w 0x144c0028791000a 0x5600786390006 0x4615181930021 0x11e06780df0e39)) (q (w 0x1fa2008c0110005 0x84c07c405381a6 0x148c06284a5058e 0x32406d809f01ce) (w 0xc02983090b2a 0x4400b8001088a 0x3f440040558012 0x2c43580191246)))) (q (q (q (w 0xc242ca800d0192 0x1540018053000a 0x5c05c80090002 0x241c880690022) (w 0x4002885c8003 0x400a84f3002a 0x2400e4001801e 0x1384000c07b0002)) (q (w 0x18e431f808c800b 0x173400040098006 0x461938000801f 0x200ac5c70001) (w 0x72c000401d8b9e 0x1562a9800080a7 0x2034c4c10001 0x1554000406d89aa))) (q (q (w 0x16002831e80eb 0x203dc32b0001 0x6fc000407d839a 0x21e2a3800080ff) (w 0x2046cb110001 0x2614000408f897e 0x24e57a80008123 0x204cc1690001)) (q (w 0x2c3c000409b929e 0x27e54a8000813b 0x2055cb0d0001 0x24a400040af9666) (w 0x2ce06a80008163 0x205acad50001 0xc8c00040b987f6 0x31608f80008183))))) (q (q (q (q (w 0x2063c20f0001 0x1c400040c988ea 0x126024800080e3 0x2067c4b70001) (w 0x50400040218042 0x96012800081a3 0x206ac4670001 0x48c00040a38146)) (q (w 0xae015800081af 0x2009c0130001 0xdc00040d9978a 0x60508000806f) (w 0x18e4443863d0025 0x36e00980028143 0x221a050c0cd0141 0xc600480a10062))) (q (q (w 0x684133824f0919 0xee444980cf005e 0x12406b80b90056 0xc409b80090022) (w 0x15a004c0bb0142 0xa8402b402f8c7a 0x2c242803a8063 0x1134006809f0746)) (q (w 0x5c00184a50612 0x2004004885f006e 0x15c018802f0c72 0xbc00380028013) (w 0x34c01780430012 0x27fa003c0bb005e 0x263bd87870462 0x31c1f1807d0621)))) (q (q (q (w 0x5e0688011001e 0x11dc055852f01ed 0x11c05180170c7a 0xaa017c0d10c7e) (w 0x18fc02380170036 0x34401785b30122 0x78c2d98104802f 0x7c404d8a8d0626)) (q (w 0xa5c06880d50126 0x170403686e28037 0x12ea017c5b30b72 0x16a40464017802e) (w 0x12a44a040318b72 0x120a01bc2d1035a 0x20c22281d9017a 0x6b403b84431282))) (q (q (w 0x534026813f05a2 0x1a4435388c1026a 0x25c52a8699119a 0x20ea01dc007077e) (w 0xdc026802b01de 0x14201bc00301b2 0xac2c785950276 0x1fc03e871d0076)) (q (w 0x23345318447006e 0x1a6443580031182 0x295402c863d0d22 0x200440b80bf0fda) (w 0x1db441887910fd2 0x1c20785d70c7e 0x10200bc179002e 0x24c38e805f049a)))))) (q (q (q (q (q (w 0x50c14b80650606 0x5c31f863d025e 0xae0198080802f 0x32a00bc177002d) (w 0x5c003805b0546 0x40200bc017009e 0x1d41d187db0542 0x1134184800d010e)) (q (w 0xce00b80030046 0x1134043819b0605 0xc01dc007052e 0x1a422640298052) (w 0xe8c05387328087 0xc24006808700ea 0x8c0018013089a 0x1c6402c8706808f))) (q (q (w 0x5e408083f70256 0xe8c1cd83490c72 0x1134184808700ea 0x11c00180e90046) (w 0x11c0118028808f 0x172014c0170066 0x4041c784850076 0x217c006809f0746)) (q (w 0x4e0098309089a 0x1fa43c88023110e 0x8e0bb80170052 0x984184801f0971) (w 0x5c01180030682 0x7e5ed8186802f 0x222011c0530135 0x221c00f8b3108f6)))) (q (q (q (w 0x5ec20a863d0262 0x5c3c887e9016e 0x2c420c8011001e 0x1a7c4598910801f) (w 0x3540598037062a 0x1200fc887002e 0x184031804b0d6a 0x3c41d680e3079e)) (q (w 0x282c34188cd0de2 0x22e434c8b31140a 0x217c228863d003e 0xf9c4008231001e) (w 0x1fa405b817b082a 0x1c72002c0170f22 0x50c03281090126 0x142f682970c7a))) (q (q (w 0x32406c883a800b 0x18f40d68003009a 0x74029829d151a 0x2962002c63f000a) (w 0x412007c0b702f6 0x24c38e808b05de 0x18f4097888708f2 0x3c40082970036)) (q (w 0x1fa400b801101a2 0xe431e812e801f 0x6432b88010daa 0x5c007885f08a2) (w 0x1e4443588950fd2 0x1c002803f0c7e 0x17043b38270801f 0x34401185b30b72))))) (q (q (q (q (w 0x9a00cc053003a 0x41417b871d00f6 0x200431e8041025e 0x2a0436a8659055a) (w 0x2b442f83d108a2 0x454682710032 0x7401f8053053a 0x1e44002886b001e)) (q (w 0x600380170c7e 0x13c045803d0215 0xc002c0070546 0x16c012863b0262) (w 0x254015400f802e 0x3a00cc75b035a 0x221a007c0010042 0x9431e8131000a))) (q (q (w 0x3c010801700b6 0x30400040058002 0x22e4400400f800e 0x1b5447c87e9009e) (w 0x3c42f86570186 0x21ac00080170fd2 0x4010863f000a 0xa002c0db0003)) (q (w 0x4cc1fa84730062 0x6b4026802d0b76 0xd24052813108fa 0x84c0c6400f8002) (w 0x130c03a806b0746 0x5c042844d0132 0x6e00083090086 0x2bc0d382290069)))) (q (q (q (w 0x76003801d0192 0x4226800d0035 0x3e001800f007e 0xa00dc639000e) (w 0x19a00fc0010a26 0x2324039808b0152 0x26452c8801052e 0x8ac005803f10d6)) (q (w 0x3404f82250452 0x5d40c284c3032a 0x2dc009844d034e 0x402183090f22) (w 0x104c00387e9002e 0x217c443801b0f22 0xa002c01b000a 0x3c0028001003a))) (q (q (w 0xba000c01f000e 0x15408780b5077a 0x40018071002a 0x15400c40058022) (w 0x2e098800100e2 0x3642a80c50205 0x1bc3ee88ef0fa1 0x31423887f4801f)) (q (w 0x2740d5800d001e 0x51c21b81630b66 0x6b401f83d11456 0x23c3ad800b088a) (w 0x2e3c038800300aa 0x18f4022800500de 0x28aa006c0070002 0x10dc0a3803f07a2))))))) (q (q (w 0x664001808f0016 0x18f40228071001a 0x3600380050002 0x1de4004800b0f1d) (w 0x11400680790f0a 0x1600280010c7a 0x34c00282bf0001 0x15409340058002)) (q (w 0x1400180070002 0x5009e 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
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
  intro h28 h56 h58 h60 h64 h84 h88 h94 h96 h100 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2400305 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4048,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1032,Z2223,(R u57 Z3118 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4158 u56 56),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1384,Z2380,Z3449⟩,⟨Z526,(R u96 (R u94 Z1644 94) 96),Z2594,Z3783⟩,⟨(R u96 Z790 96),(R u101 Z1939 101),Z2847,Z3949⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4088,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u71 Z1167 71),(R u100 Z2258 100),(R Z3205 u128 128)⟩,⟨(R u65 Z415 65),(R u84 Z1434 84),Z2432,Z3575⟩,⟨Z577,(R u100 Z1749 100),(R Z2645 u116 116),Z3859⟩,⟨(R u65 Z845 65),(R u100 Z2054 100),(R u57 Z2927 57),Z3969⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4119,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u57 Z1254 57),(R u101 Z2316 101),(R u64 (R (R Z3288 u32 32) u56 56) 64)⟩,⟨Z458,(R u96 (R u94 Z1540 94) 96),(R Z2485 u128 128),Z3663⟩,⟨Z644,(R u100 Z1853 100),Z2771,Z3896⟩,⟨Z899,(R u121 Z2109 121),(R u121 Z2943 121),Z4008⟩⟩,⟨⟨⟨Z264,Z4139,Z264,Z264⟩,Z1317,Z2359,Z3382⟩,⟨Z486,(R u96 Z1582 96),Z2541,Z3733⟩,⟨(R u7 Z722 7),(R u101 Z1892 101),Z2797,Z3926⟩,⟨(R u84 Z947 84),Z2167,(R u57 Z3015 57),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4055,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1072 u69 69),(R u60 Z2229 60),(R u121 Z3136 121)⟩,⟨⟨(R u7 Z341 7),(R Z4164 u56 56),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1389,Z2406,Z3500⟩,⟨Z535,(R u37 (R u1 Z1677 1) 37),Z2604,Z3792⟩,⟨Z797,(R u37 (R u7 Z1962 7) 37),Z2858,Z3953⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4092,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u71 Z1174 71),(R u100 Z2267 100),Z3251⟩,⟨(R u65 Z424 65),(R Z1470 u30 30),(R u64 Z2445 64),Z3591⟩,⟨Z594,(R u100 Z1753 100),Z2722,Z3864⟩,⟨Z859,Z2064,(R u121 Z2931 121),Z3973⟩⟩,⟨⟨⟨Z152,(R Z4124 u56 56),Z152,Z152⟩,(R u121 Z1274 121),Z2335,Z3322⟩,⟨Z469,(R u94 Z1544 94),(R u57 Z2493 57),Z3699⟩,⟨Z659,(R u100 Z1866 100),Z2781,Z3903⟩,⟨(R u84 Z904 84),(R Z2138 u58 58),(R u121 Z2978 121),Z4012⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z4143 u56 56),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u94 Z1326 94),Z2367,Z3390⟩,⟨Z491,(R u96 Z1586 96),(R Z2563 u58 58),Z3754⟩,⟨(R u71 Z742 71),(R u101 Z1899 101),Z2804,(R Z3931 u56 56)⟩,⟨Z958,Z2183,(R u121 Z3039 121),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4059,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1101 u30 30),Z2236,(R u121 Z3143 121)⟩,⟨(R u71 Z367 71),Z1393,Z2412,Z3563⟩,⟨Z543,(R u101 (R u65 Z1703 65) 101),Z2618,Z3823⟩,⟨Z802,(R u101 (R u71 Z1988 71) 101),(R (R Z2909 u88 88) u128 128),Z3958⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4099,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u57 Z1239 57),(R u37 Z2291 37),(R Z3259 u128 128)⟩,⟨Z444,(R u96 (R u94 Z1527 94) 96),Z2468,Z3620⟩,⟨Z598,Z1763,(R u101 Z2736 101),Z3874⟩,⟨Z873,(R u57 Z2076 57),(R u121 Z2935 121),Z3978⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4130,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u121 Z1280 121),Z2342,Z3328⟩,⟨Z476,Z1553,Z2511,Z3710⟩,⟨(R u94 Z695 94),(R (R u100 Z1870 100) u116 116),Z2788,Z3914⟩,⟨Z915,Z2144,(R u121 Z2982 121),Z4017⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4148,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1338,Z2371,Z3430⟩,⟨Z499,Z1592,Z2574,Z3762⟩,⟨(R u71 Z751 71),(R u37 Z1910 37),(R Z2829 u56 56),Z3937⟩,⟨(R (R (R u84 Z1018 84) u88 88) u116 116),Z2195,(R u64 (R u60 Z3069 60) 64),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4064,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1125 u88 88),(R u100 Z2251 100),(R u64 Z3161 64)⟩,⟨(R u1 Z389 1),(R u96 Z1426 96),Z2420,Z3569⟩,⟨(R Z569 u28 28),Z1730,(R Z2641 u116 116),Z3837⟩,⟨Z811,Z2011,(R u57 Z2922 57),Z3963⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4114,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u57 Z1248 57),(R u101 Z2307 101),(R u64 (R u60 Z3265 60) 64)⟩,⟨Z453,(R u94 Z1535 94),Z2476,Z3644⟩,⟨Z609,(R u100 Z1799 100),Z2748,Z3880⟩,⟨Z884,(R u121 Z2096 121),(R u121 Z2939 121),Z4001⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z4134,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2349,Z3339⟩,⟨Z481,Z1571,(R u121 Z2525 121),Z3718⟩,⟨Z700,(R u37 (R Z1888 u5 5) 37),Z2793,Z3922⟩,⟨Z935,Z2161,(R u60 (R u57 Z3002 57) 60),Z4023⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4153,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1364 u28 28),Z2376,Z3437⟩,⟨Z519,Z1605,(R Z2590 u116 116),Z3776⟩,⟨Z769,(R u101 Z1934 101),Z2837,Z3942⟩,⟨(R (R (R u84 Z1022 84) u88 88) u116 116),Z2219,(R u57 Z3111 57),Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4049,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1053,Z2224,(R u57 Z3123 57)⟩,⟨⟨Z334,Z4160,Z334,Z334⟩,Z1385,Z2381,Z3456⟩,⟨Z529,(R (R u96 (R Z1657 u88 88) 96) u128 128),Z2597,Z3784⟩,⟨Z791,(R u101 Z1940 101),Z2850,Z3950⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4089,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u71 Z1169 71),(R u100 Z2260 100),Z3211⟩,⟨(R u65 Z418 65),(R u96 (R u84 Z1437 84) 96),Z2434,Z3578⟩,⟨Z587,(R u100 Z1750 100),(R u60 Z2649 60),Z3860⟩,⟨(R u65 Z847 65),(R u100 Z2055 100),(R u57 Z2928 57),Z3970⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4120,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u121 Z1265 121),Z2325,Z3317⟩,⟨Z459,(R u96 (R u94 Z1541 94) 96),(R Z2486 u128 128),Z3665⟩,⟨(R Z646 u69 69),(R u100 Z1857 100),Z2772,Z3897⟩,⟨(R u84 Z901 84),Z2117,(R u121 Z2944 121),Z4009⟩⟩,⟨⟨⟨Z267,Z4140,Z267,Z267⟩,(R u94 Z1319 94),Z2361,Z3384⟩,⟨Z487,(R u96 Z1583 96),Z2544,Z3746⟩,⟨(R u7 Z725 7),(R u101 Z1895 101),Z2799,Z3927⟩,⟨(R u84 Z948 84),Z2168,(R u121 Z3036 121),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4056,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1075 u69 69),Z2230,(R u121 Z3137 121)⟩,⟨⟨(R u71 Z361 71),Z4167,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1390,Z2408,Z3501⟩,⟨Z538,(R u37 (R u1 Z1678 1) 37),Z2610,Z3805⟩,⟨(R u96 Z798 96),(R u37 (R u7 Z1971 7) 37),Z2888,Z3954⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4094,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u71 Z1175 71),(R Z2272 u124 124),Z3255⟩,⟨(R u65 Z427 65),(R Z1472 u30 30),Z2457,Z3593⟩,⟨Z595,(R u100 Z1754 100),(R u101 Z2729 101),Z3866⟩,⟨Z864,(R u57 Z2067 57),(R u121 Z2932 121),Z3974⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4125 u56 56),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R u121 Z1276 121),Z2336,Z3324⟩,⟨Z470,(R u94 Z1545 94),(R u57 Z2497 57),Z3706⟩,⟨(R Z675 u30 30),(R (R u100 Z1867 100) u116 116),Z2783,Z3904⟩,⟨(R u84 Z905 84),(R Z2140 u58 58),(R u121 Z2979 121),(R Z4013 u56 56)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4145,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u94 Z1331 94),Z2368,Z3401⟩,⟨Z493,(R u96 Z1588 96),(R Z2565 u58 58),Z3755⟩,⟨(R u71 Z745 71),(R u101 Z1901 101),Z2805,(R Z3932 u56 56)⟩,⟨Z969,Z2191,(R u121 Z3040 121),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4060,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u94 Z1119 94),(R u60 Z2239 60),(R u121 Z3144 121)⟩,⟨(R u71 Z369 71),(R u96 Z1421 96),Z2414,Z3564⟩,⟨Z545,(R u101 (R u65 Z1704 65) 101),Z2632,Z3825⟩,⟨(R u96 Z803 96),(R u101 (R u71 Z1997 71) 101),(R (R (R Z2910 u88 88) u116 116) u128 128),Z3959⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4100,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u57 Z1242 57),(R u37 Z2294 37),(R Z3260 u128 128)⟩,⟨Z447,(R u96 (R u94 Z1528 94) 96),Z2470,Z3632⟩,⟨Z599,Z1765,(R u101 Z2738 101),Z3875⟩,⟨Z881,(R u57 Z2080 57),(R u121 Z2936 121),Z3979⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4131,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,Z1282,Z2346,Z3331⟩,⟨Z477,Z1564,(R u121 Z2516 121),Z3713⟩,⟨Z696,(R u37 Z1873 37),Z2790,Z3919⟩,⟨Z917,Z2145,Z2999,Z4018⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4149 u56 56),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1341,Z2372,Z3432⟩,⟨Z503,Z1594,Z2586,Z3763⟩,⟨Z754,(R u37 Z1911 37),Z2833,Z3938⟩,⟨(R (R (R u84 Z1019 84) u88 88) u116 116),Z2201,(R u60 (R (R Z3076 u28 28) u58 58) 60),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4083,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1129,Z2253,(R (R Z3183 u30 30) u58 58)⟩,⟨(R u1 Z392 1),(R u84 Z1428 84),Z2424,Z3570⟩,⟨(R Z570 u28 28),Z1732,(R Z2642 u116 116),Z3841⟩,⟨(R u1 Z823 1),(R u100 Z2048 100),(R u57 Z2924 57),Z3964⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4115,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u57 Z1250 57),(R u101 Z2310 101),(R u64 Z3267 64)⟩,⟨Z454,(R u96 (R u94 Z1537 94) 96),Z2479,Z3645⟩,⟨(R Z621 u5 5),Z1817,Z2753,Z3881⟩,⟨(R u84 Z891 84),(R u121 Z2100 121),(R u121 Z2940 121),Z4004⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z4135,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,(R (R Z1312 u28 28) u58 58),Z2353,Z3341⟩,⟨Z482,(R Z1577 u32 32),(R u121 Z2529 121),Z3721⟩,⟨(R u7 Z713 7),(R u101 Z1889 101),Z2794,Z3923⟩,⟨(R Z940 u20 20),Z2164,(R u60 (R u57 Z3003 57) 60),Z4024⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z4154 u56 56),(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1365 u28 28),Z2377,Z3439⟩,⟨Z522,(R u96 (R u94 Z1633 94) 96),(R Z2591 u116 116),Z3778⟩,⟨Z771,(R u101 Z1936 101),Z2839,Z3943⟩,⟨Z1025,Z2220,(R u57 Z3112 57),Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4052,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1062,(R u60 Z2226 60),(R u57 Z3124 57)⟩,⟨⟨(R u7 Z335 7),Z4161,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1386,Z2382,Z3458⟩,⟨Z531,(R u37 (R u1 Z1666 1) 37),Z2598,Z3786⟩,⟨(R u96 Z794 96),(R u101 Z1941 101),Z2855,Z3951⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4090,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u71 Z1171 71),Z2262,(R u64 Z3221 64)⟩,⟨(R u65 Z421 65),Z1447,Z2435,Z3579⟩,⟨Z592,(R u100 Z1751 100),(R u37 Z2710 37),Z3861⟩,⟨(R u65 Z849 65),(R u100 Z2056 100),(R (R u57 Z2929 57) u58 58),Z3971⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4121,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u121 Z1270 121),Z2329,Z3319⟩,⟨Z460,(R u96 (R u94 Z1542 94) 96),(R Z2487 u128 128),Z3666⟩,⟨(R Z651 u69 69),(R u100 Z1862 100),Z2773,Z3898⟩,⟨(R u84 Z902 84),Z2122,(R u121 Z2945 121),Z4010⟩⟩,⟨⟨⟨Z289,Z4141,Z289,Z289⟩,(R u94 Z1320 94),Z2362,Z3385⟩,⟨Z488,(R u96 Z1584 96),Z2553,Z3752⟩,⟨(R u71 Z736 71),(R u101 Z1896 101),Z2801,Z3928⟩,⟨(R u84 Z950 84),Z2169,(R u121 Z3037 121),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4057,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1076,(R u60 Z2233 60),(R u121 Z3138 121)⟩,⟨(R u71 Z364 71),Z1391,Z2409,Z3505⟩,⟨Z540,(R u101 (R u65 Z1692 65) 101),Z2615,Z3820⟩,⟨(R u96 Z800 96),(R u37 (R u7 Z1973 7) 37),(R (R Z2906 u116 116) u128 128),Z3955⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4095 u56 56),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1177 u88 88),(R u37 Z2278 37),Z3257⟩,⟨Z440,(R u94 Z1475 94),Z2463,Z3610⟩,⟨Z596,Z1755,(R u101 Z2732 101),Z3868⟩,⟨Z869,(R u57 Z2070 57),(R u121 Z2933 121),Z3975⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4128,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u121 Z1277 121),Z2339,Z3326⟩,⟨Z472,(R u94 Z1546 94),(R u57 Z2499 57),Z3707⟩,⟨(R Z678 u30 30),(R (R u100 Z1868 100) u116 116),Z2784,Z3906⟩,⟨(R u84 Z906 84),(R Z2141 u58 58),(R u121 Z2980 121),Z4015⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4146,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u94 Z1332 94),Z2369,Z3422⟩,⟨Z496,(R u96 Z1589 96),(R Z2566 u58 58),Z3756⟩,⟨(R u71 Z748 71),(R u101 (R Z1904 u69 69) 101),Z2806,Z3935⟩,⟨(R u84 Z999 84),Z2193,(R u121 Z3041 121),Z4034⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4061 u56 56),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u94 Z1120 94),(R u60 Z2242 60),(R u121 Z3149 121)⟩,⟨(R Z386 u88 88),(R u84 Z1422 84),Z2415,Z3566⟩,⟨Z546,Z1712,Z2637,Z3830⟩,⟨(R u96 Z804 96),(R u101 (R u71 Z1999 71) 101),(R (R (R Z2911 u88 88) u116 116) u128 128),Z3961⟩⟩,⟨⟨⟨Z88,Z4101,Z88,Z88⟩,(R u57 Z1244 57),Z2299,(R Z3261 u128 128)⟩,⟨Z450,(R u96 (R u94 Z1529 94) 96),Z2472,Z3633⟩,⟨Z602,(R Z1787 u36 36),(R u101 Z2740 101),Z3876⟩,⟨Z882,Z2086,(R u121 Z2937 121),Z3999⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4132,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1288,Z2347,Z3333⟩,⟨Z478,Z1565,(R u121 Z2519 121),Z3715⟩,⟨(R u94 Z697 94),(R u37 Z1879 37),Z2791,Z3920⟩,⟨Z928,Z2150,(R u60 (R u57 Z3000 57) 60),Z4020⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4151,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1358,Z2373,Z3433⟩,⟨Z512,Z1597,(R Z2588 u116 116),Z3769⟩,⟨Z758,(R u101 Z1932 101),Z2834,Z3939⟩,⟨(R (R u84 Z1020 84) u116 116),Z2217,Z3105,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4086,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u7 Z1141 7),(R u100 Z2254 100),(R u94 Z3202 94)⟩,⟨(R u1 Z398 1),(R u96 (R u84 Z1431 84) 96),Z2427,Z3572⟩,⟨(R Z572 u28 28),(R Z1734 u36 36),(R Z2643 u116 116),Z3854⟩,⟨(R u1 Z830 1),(R u100 Z2049 100),(R u57 Z2925 57),Z3966⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4116,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u57 Z1251 57),(R u101 Z2311 101),(R u64 (R u60 Z3270 60) 64)⟩,⟨Z455,(R u96 (R u94 Z1538 94) 96),(R Z2482 u128 128),Z3647⟩,⟨(R Z625 u5 5),(R u100 Z1848 100),Z2760,Z3890⟩,⟨(R u84 Z892 84),(R u121 Z2102 121),(R u121 Z2941 121),Z4006⟩⟩,⟨⟨⟨Z247,(R Z4136 u56 56),Z247,Z247⟩,(R (R Z1313 u30 30) u58 58),Z2356,Z3351⟩,⟨Z483,(R u96 Z1580 96),(R u121 Z2532 121),Z3722⟩,⟨(R u7 Z716 7),(R u101 Z1890 101),Z2795,Z3924⟩,⟨(R u84 Z944 84),Z2165,(R u57 Z3012 57),Z4025⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4156,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1375,Z2378,Z3443⟩,⟨Z523,(R u96 (R u94 Z1635 94) 96),Z2592,Z3780⟩,⟨(R Z782 u32 32),(R u101 Z1937 101),Z2841,Z3944⟩,⟨Z1027,Z2221,(R u57 Z3116 57),Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4054,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1070 u69 69),Z2227,(R u121 Z3132 121)⟩,⟨⟨(R u7 Z339 7),(R Z4163 u56 56),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1388,Z2404,Z3469⟩,⟨Z532,(R u37 (R u1 Z1672 1) 37),Z2601,Z3789⟩,⟨(R u96 Z796 96),Z1957,Z2856,Z3952⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4091,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u71 Z1172 71),(R u100 Z2264 100),Z3237⟩,⟨(R u65 Z422 65),(R Z1469 u30 30),Z2439,Z3589⟩,⟨Z593,(R u100 Z1752 100),(R u37 Z2719 37),Z3863⟩,⟨(R u65 Z851 65),Z2057,(R u121 Z2930 121),Z3972⟩⟩,⟨⟨⟨Z141,Z4122,Z141,Z141⟩,(R u121 Z1271 121),Z2330,Z3321⟩,⟨Z467,(R u94 Z1543 94),(R u57 Z2490 57),Z3670⟩,⟨Z652,(R (R u100 Z1865 100) u116 116),Z2780,Z3902⟩,⟨(R u84 Z903 84),Z2126,(R u121 Z2977 121),Z4011⟩⟩,⟨⟨⟨Z293,Z4142,Z293,Z293⟩,Z1322,Z2366,Z3386⟩,⟨Z490,(R u96 Z1585 96),(R Z2562 u58 58),Z3753⟩,⟨(R u71 Z740 71),(R u101 Z1898 101),Z2802,Z3930⟩,⟨(R u84 Z952 84),Z2170,(R u121 Z3038 121),(R Z4030 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4058,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1083,(R u60 Z2235 60),(R u121 Z3142 121)⟩,⟨(R u71 Z365 71),Z1392,Z2411,Z3531⟩,⟨Z541,(R u101 (R u65 Z1698 65) 101),Z2616,Z3821⟩,⟨(R u96 Z801 96),(R u37 (R u7 Z1974 7) 37),(R (R (R Z2907 u88 88) u116 116) u128 128),(R Z3956 u56 56)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4096 u56 56),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1235,(R u37 Z2285 37),(R Z3258 u128 128)⟩,⟨Z443,Z1499,Z2465,Z3613⟩,⟨Z597,Z1758,(R u101 Z2734 101),Z3873⟩,⟨Z871,(R u57 Z2074 57),(R u121 Z2934 121),(R Z3976 u56 56)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4129,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u121 Z1279 121),Z2341,Z3327⟩,⟨Z473,(R u94 Z1551 94),(R u57 Z2503 57),Z3708⟩,⟨(R u94 Z690 94),(R (R u100 Z1869 100) u116 116),Z2786,Z3908⟩,⟨Z910,(R Z2143 u58 58),(R u121 Z2981 121),Z4016⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4147,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u94 Z1333 94),Z2370,Z3428⟩,⟨Z497,Z1590,(R Z2567 u58 58),Z3759⟩,⟨(R u71 Z749 71),Z1905,Z2819,Z3936⟩,⟨(R (R u84 Z1017 84) u88 88),Z2194,(R Z3050 u124 124),Z4037⟩⟩⟩,⟨⟨⟨⟨Z35,Z4063,Z35,Z35⟩,(R u94 Z1122 94),Z2250,Z3158⟩,⟨Z387,(R u96 (R u84 Z1425 84) 96),Z2418,Z3568⟩,⟨Z568,Z1729,Z2639,Z3833⟩,⟨Z806,(R u101 (R u71 Z2000 71) 101),(R u57 Z2921 57),Z3962⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4102,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u57 Z1245 57),(R u101 Z2304 101),(R Z3262 u128 128)⟩,⟨Z452,(R u96 (R u94 Z1530 94) 96),Z2474,Z3635⟩,⟨Z605,(R Z1788 u36 36),(R u101 Z2742 101),Z3879⟩,⟨Z883,(R u121 Z2093 121),(R u121 Z2938 121),Z4000⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4133,(R u100 Z185 100),(R u100 Z185 100)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2348,Z3337⟩,⟨Z480,Z1566,(R u121 Z2523 121),Z3716⟩,⟨(R u94 Z698 94),(R u37 Z1880 37),Z2792,Z3921⟩,⟨Z932,Z2154,(R u60 (R u57 Z3001 57) 60),Z4021⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4152,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1363 u28 28),Z2374,Z3436⟩,⟨Z515,Z1598,(R Z2589 u116 116),Z3775⟩,⟨Z759,(R u101 Z1933 101),Z2836,Z3941⟩,⟨(R (R (R u84 Z1021 84) u88 88) u116 116),Z2218,(R u57 Z3106 57),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4087,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u7 Z1146 7),Z2256,(R u94 Z3204 94)⟩,⟨Z410,(R u96 Z1432 96),Z2430,Z3574⟩,⟨Z573,(R Z1735 u36 36),(R Z2644 u116 116),Z3858⟩,⟨(R u65 Z840 65),Z2051,(R u57 Z2926 57),Z3967⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4118,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u57 Z1253 57),(R u101 Z2313 101),(R u64 (R u60 Z3276 60) 64)⟩,⟨Z456,(R u96 (R u94 Z1539 94) 96),(R Z2484 u128 128),Z3651⟩,⟨Z632,(R u100 Z1849 100),Z2762,Z3892⟩,⟨(R u84 Z894 84),(R u121 Z2106 121),(R u121 Z2942 121),Z4007⟩⟩,⟨⟨⟨Z261,Z4138,Z261,Z261⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2358,Z3352⟩,⟨Z484,(R u96 Z1581 96),Z2537,Z3724⟩,⟨(R u7 Z720 7),(R u101 Z1891 101),Z2796,Z3925⟩,⟨(R u84 Z945 84),Z2166,(R u57 Z3014 57),Z4026⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4157,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1378,Z2379,Z3446⟩,⟨Z525,(R u96 Z1638 96),(R Z2593 u116 116),Z3782⟩,⟨(R u96 Z787 96),(R u101 Z1938 101),Z2843,Z3947⟩,⟨Z1028,Z2222,(R u57 Z3117 57),(R Z4046 u56 56)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
