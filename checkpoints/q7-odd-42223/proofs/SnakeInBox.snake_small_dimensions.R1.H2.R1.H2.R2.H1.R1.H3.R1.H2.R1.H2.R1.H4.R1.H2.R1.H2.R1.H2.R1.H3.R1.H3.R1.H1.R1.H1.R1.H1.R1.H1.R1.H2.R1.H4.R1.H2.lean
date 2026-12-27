import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2455598 : Store4 := (node (node (node (node (node (lf 155653) (lf 7449468967) (lf 139103322218653) (lf 3506547)) (node (lf 10805715085) (lf 106115288703129) (lf 8389501035) (lf 98966515908636)) (node (lf 88521223397525) (lf 140200686117047) (lf 208915598770268) (lf 12885450816)) (node (lf 1351717) (lf 7315628109) (lf 3260711) (lf 1351717))) (node (node (lf 73735) (lf 4362477585) (lf 123160269275294) (lf 3506559)) (node (lf 29139004465157) (lf 855787295844155546) (lf 130307497500845) (lf 102266124582956)) (node (lf 4228112407) (lf 175926223028256) (lf 140754602934462) (lf 17046683715)) (node (lf 15369412773) (lf 1958095) (lf 3506487) (lf 15369412773))) (node (node (lf 13490069641) (lf 1482805) (lf 7181459491) (lf 13422362631)) (node (lf 47830433718291) (lf 106115557073053) (lf 909361) (lf 109963242962996)) (node (lf 53328528793625) (lf 811075) (lf 3285391) (lf 16912449615)) (node (lf 12416491657) (lf 12618104422856315822150) (lf 3293511) (lf 12416491657))) (node (node (lf 1433745) (lf 11437512784544503578646) (lf 15503769766) (lf 94568200896536)) (node (lf 10330573015638421438472) (lf 69823350956087) (lf 2097336) (lf 123157516910646)) (node (lf 123705863938201) (lf 1646665) (lf 3326223) (lf 138553901154406)) (node (lf 1053937981860438178) (lf 6376104027) (lf 3408225) (lf 1053937981860438178)))) (node (node (node (lf 1335431) (lf 16040468655) (lf 139103053652125) (lf 3219847)) (node (lf 14027071633) (lf 12416622745) (lf 8389501029) (lf 10469531676)) (node (lf 88521223348365) (lf 105015911309471) (lf 140754468700348) (lf 12885606464)) (node (lf 55528894341157) (lf 14027432077) (lf 3391789) (lf 55528894341157))) (node (node (lf 1122439) (lf 12953460909) (lf 53332555800609) (lf 10469212167)) (node (lf 99516339658901) (lf 106115557187757) (lf 1135037413930401964) (lf 11543371820)) (node (lf 10805829783) (lf 141300197744829) (lf 141304359002305) (lf 123158724870216)) (node (lf 125905692565637) (lf 6510223377) (lf 3522875) (lf 125905692565637))) (node (node (lf 9887797121271134789636) (lf 169328347742228) (lf 15839568036) (lf 1106006)) (node (lf 47832447049751) (lf 139100905971885) (lf 974899) (lf 123157382692916)) (node (lf 35736342732817) (lf 15369576645) (lf 3416479) (lf 15033172054)) (node (lf 101166882275464) (lf 1777753) (lf 3342667) (lf 101166882275464))) (node (node (lf 1695903) (lf 104465954168998) (lf 6913040457) (lf 105563317338136)) (node (lf 1269787) (lf 69823216705583) (lf 17181638840) (lf 139650191573046)) (node (lf 123708011454617) (lf 972891882211819716) (lf 3375385) (lf 123708011454617)) (node (lf 11068532859376786243596) (lf 68725987057755) (lf 3539297) (lf 11068532859376786243596)))) (node (node (node (lf 2483101701) (lf 12819226791) (lf 69825498701915) (lf 3441021)) (node (lf 1812127763) (lf 1515673) (lf 68726792429645) (lf 10469687324)) (node (lf 8117414155484147122316) (lf 140200551833775) (lf 14093884496544902529118) (lf 138551351017536)) (node (lf 12148056227) (lf 15906480269) (lf 3391797) (lf 12148056227))) (node (node (lf 1122313) (lf 864788446912544912) (lf 12986944728738332016672) (lf 12080021511)) (node (lf 12147957909) (lf 103916399665309) (lf 8523735143) (lf 125355869110316)) (node (lf 12819095707) (lf 7121298999747529801888) (lf 17249050849) (lf 139651399532616)) (node (lf 10847144907794593103878) (lf 1777861) (lf 3375425) (lf 10847144907794593103878))) (node (node (lf 918820095555379332) (lf 846777897163456660) (lf 129757741613220) (lf 15301927012)) (node (lf 18143619768341) (lf 9298023808193998979228) (lf 8523800679) (lf 139650057355316)) (node (lf 53328528744465) (lf 15369543813) (lf 3383707) (lf 17046683734)) (node (lf 10994736874783114616866) (lf 53332287234073) (lf 3490135) (lf 10994736874783114616866))) (node (node (lf 2214731789) (lf 12416639157) (lf 7449976939) (lf 13892780056)) (node (lf 102815008792731) (lf 96114251527134608856825886) (lf 8389615675) (lf 12482895930)) (node (lf 2617548835) (lf 647245) (lf 3522841) (lf 2617548835)) (node (lf 8707709976289488486564) (lf 53332555702301) (lf 3244399) (lf 8707709976289488486564)))) (node (node (node (lf 10000375941) (lf 35737416622125) (lf 69825364451415) (lf 3359103)) (node (lf 29139004465171) (lf 11585104749883086422042) (lf 130307900350637) (lf 138548935098396)) (node (lf 4228128799) (lf 1581121) (lf 14093884494345342271550) (lf 15033172035)) (node (lf 12148121765) (lf 909391) (lf 3522869) (lf 12148121765))) (node (node (lf 9731907717) (lf 3557187603) (lf 9445746396616225063072) (lf 12482723847)) (node (lf 12147925125) (lf 139100906021021) (lf 131407411994799) (lf 100067638165556)) (node (lf 1318945) (lf 9445602264933327044768) (lf 3162371) (lf 15301640271)) (node (lf 15503646887) (lf 14832836805) (lf 3506497) (lf 15503646887))) (node (node (lf 647215) (lf 103366241058964) (lf 61029808365607) (lf 16912539772)) (node (lf 10330320810210796666888) (lf 35738356244511) (lf 7986798647) (lf 109963377180726)) (node (lf 106113677910173) (lf 98530627489893313900199942) (lf 3211535) (lf 139653010145376)) (node (lf 129204227498147) (lf 1777817) (lf 3244383) (lf 129204227498147))) (node (node (lf 3288604689) (lf 12416639129) (lf 15906726059) (lf 126454038577176)) (node (lf 51129237020685) (lf 106115691405471) (lf 2072701) (lf 125356808634426)) (node (lf 11208532131) (lf 1695949) (lf 3490077) (lf 11208532131)) (node (lf 3288719399) (lf 15101305037) (lf 3482023) (lf 3288719399))))) (node (node (node (node (lf 9518817198302440767492) (lf 7449600047) (lf 16980353229) (lf 3252619)) (node (lf 14026940557) (lf 12953526453) (lf 7315742765) (lf 100066027552796)) (node (lf 88521223397517) (lf 140200686117039) (lf 141304224653501) (lf 109964048269376)) (node (lf 29140078338083) (lf 6241755149) (lf 3309863) (lf 29140078338083))) (node (node (lf 188423) (lf 11879702701) (lf 1843297) (lf 3539327)) (node (lf 10182728842672787832836) (lf 103366643761306) (lf 139104127393965) (lf 105564659515436)) (node (lf 6375596055) (lf 1441187619047604256) (lf 140203706269886) (lf 13422420040)) (node (lf 15369281669) (lf 1712209) (lf 3522871) (lf 15369281669))) (node (node (lf 13490135177) (lf 169328347856932) (lf 1876069) (lf 13422878792)) (node (lf 30238650343447) (lf 139101174472877) (lf 663601) (lf 12080242740)) (node (lf 53330676293663) (lf 1613893) (lf 3293443) (lf 16913129596)) (node (lf 101166882275492) (lf 12618104422856315822102) (lf 3195211) (lf 101166882275492))) (node (node (lf 1695889) (lf 11437512780695877238806) (lf 130857387475110) (lf 98966247473176)) (node (lf 7969822190145161576596) (lf 69823350956079) (lf 17181638840) (lf 125356540198966)) (node (lf 106113677893777) (lf 4899528713) (lf 3457297) (lf 139653412798566)) (node (lf 1053944579064422562) (lf 6241869851) (lf 3440993) (lf 1053944579064422562)))) (node (node (node (lf 10872733828) (lf 11745452199) (lf 1135030266232406172) (lf 3375485)) (node (lf 7674638256168252833928) (lf 12953526425) (lf 7315693613) (lf 109961632350236)) (node (lf 6936696433977169445004) (lf 140200551866551) (lf 139104060407996) (lf 123158187999296)) (node (lf 55528894275589) (lf 14832738501) (lf 3457325) (lf 55528894275589))) (node (node (lf 1237127) (lf 11879686289) (lf 53332555735073) (lf 10470088732)) (node (lf 10537345173) (lf 106115557187741) (lf 1957999) (lf 13892943916)) (node (lf 12819112095) (lf 141300197744801) (lf 17249067233) (lf 125357748158536)) (node (lf 125906229436549) (lf 1008921229322191048) (lf 3277119) (lf 125906229436549))) (node (node (lf 95118293082253) (lf 103916265447589) (lf 129757741613220) (lf 15033171975)) (node (lf 100615985504407) (lf 139100905971869) (lf 1007667) (lf 125356405981236)) (node (lf 53328528777233) (lf 13490495621) (lf 3449251) (lf 15301640278)) (node (lf 101166882259080) (lf 53332287348809) (lf 3359063) (lf 101166882259080))) (node (node (lf 1695919) (lf 104465954168982) (lf 843849) (lf 10201096216)) (node (lf 32437673631771) (lf 69823216705567) (lf 8523849851) (lf 105565599039546)) (node (lf 8264866511433774596240) (lf 972888033719779464) (lf 3408153) (lf 8264866511433774596240)) (node (lf 97318390292621) (lf 53332555816989) (lf 3375461) (lf 97318390292621)))) (node (node (node (lf 2483200005) (lf 16040452263) (lf 69825498701911) (lf 3473789)) (node (lf 1220629) (lf 1531963) (lf 68726792429613) (lf 123155772080156)) (node (lf 8117414157133615890572) (lf 140200551833759) (lf 14093884496544902529086) (lf 139650862661696)) (node (lf 15369281699) (lf 663631) (lf 3424565) (lf 15369281699))) (node (node (lf 40133852209157) (lf 3691421747) (lf 12986944727638820388896) (lf 12080701492)) (node (lf 99516339626117) (lf 139100906021045) (lf 8523735087) (lf 126455380754476)) (node (lf 12819095703) (lf 9445602264933595545776) (lf 17249050817) (lf 704591)) (node (lf 12282290339) (lf 1810629) (lf 3408193) (lf 12282290339))) (node (node (lf 918828891648401540) (lf 103366442524836) (lf 1892455) (lf 15435874311)) (node (lf 13745439023113) (lf 1564735) (lf 8523800663) (lf 102266795671606)) (node (lf 53330676293657) (lf 1026932878649892996) (lf 3178761) (lf 125359358771296)) (node (lf 10994736881380318601250) (lf 1843417) (lf 3539287) (lf 10994736881380318601250))) (node (node (lf 2214731785) (lf 12416639157) (lf 7315742763) (lf 10201251864)) (node (lf 10604478619) (lf 96114251522628260181950494) (lf 8523833451) (lf 13893058618)) (node (lf 2885984291) (lf 745551) (lf 3195163) (lf 2885984291)) (node (lf 8707709976289488486540) (lf 68725987057693) (lf 3285391) (lf 8707709976289488486540)))) (node (node (node (lf 11074183301) (lf 4362477615) (lf 69825364418591) (lf 3383707)) (node (lf 15944596496389) (lf 105015911211163) (lf 139104127639725) (lf 139648446742556)) (node (lf 6375612447) (lf 35738356162593) (lf 141304358887615) (lf 15301640259)) (node (lf 11611185285) (lf 1712335) (lf 3359031) (lf 11611185285))) (node (node (lf 10268778629) (lf 3959873587) (lf 6913040483) (lf 12483354682)) (node (lf 810733705035423876) (lf 106115557138605) (lf 1076488969238724782) (lf 102266661453876)) (node (lf 18144022470681) (lf 9445602263833815416992) (lf 3195139) (lf 15302516836)) (node (lf 127005875298467) (lf 14832836757) (lf 3522881) (lf 127005875298467))) (node (node (lf 9961593105864873607174) (lf 1499191) (lf 56631493189671) (lf 17046683655)) (node (lf 10330573015638421454868) (lf 69823350956091) (lf 7986667575) (lf 12214460470)) (node (lf 106113677910169) (lf 98531217785703672605851654) (lf 3244303) (lf 126459138850916)) (node (lf 129205167038635) (lf 15101272265) (lf 3318163) (lf 129205167038635))) (node (node (lf 5436219409) (lf 1515703) (lf 16040943787) (lf 138548666662936)) (node (lf 10477894764999764770828) (lf 140200686117051) (lf 1711436586065690716) (lf 126456320278586)) (node (lf 11476967587) (lf 1925327) (lf 3178785) (lf 11476967587)) (node (lf 4228259887) (lf 16980386013) (lf 3359091) (lf 4228259887))))) (node (node (node (node (lf 1106053) (lf 91277957943850287122169894) (lf 14832738461) (lf 3449251)) (node (lf 11879456905) (lf 12416622745) (lf 68726792478821) (lf 102265050841116)) (node (lf 121506840682651) (lf 140200686117023) (lf 140754468831452) (lf 12885549120)) (node (lf 55528894275619) (lf 7315496973) (lf 3195179) (lf 55528894275619))) (node (node (lf 319495) (lf 106114751783085) (lf 53332690051153) (lf 10200743943)) (node (lf 10182836931262867980292) (lf 104466155389082) (lf 1135037413930598604) (lf 11543273516)) (node (lf 6375858207) (lf 1441187619047604256) (lf 17249067261) (lf 13893173320)) (node (lf 99517413499013) (lf 6510223437) (lf 3359035) (lf 99517413499013))) (node (node (lf 7379382255801213173892) (lf 169328347856916) (lf 13134568224772871192612) (lf 1695879)) (node (lf 47830836387863) (lf 139101174472861) (lf 1657385143260282928) (lf 13893009460)) (node (lf 35736342732825) (lf 13758963909) (lf 3326211) (lf 17046683727)) (node (lf 96768164659336) (lf 12618104419557713690646) (lf 3244363) (lf 96768164659336))) (node (node (lf 1302663) (lf 11437512784544503480342) (lf 130857387475110) (lf 100065759117336)) (node (lf 7969822186296669536392) (lf 69823350956063) (lf 1769656) (lf 126456051843126)) (node (lf 123708011454621) (lf 5436416009) (lf 3178773) (lf 139654889193596)) (node (lf 1417261) (lf 6376087579) (lf 3490145) (lf 1417261)))) (node (node (node (lf 1089541) (lf 12819226795) (lf 1826911) (lf 3391869)) (node (lf 1543675923) (lf 1581241) (lf 8389501005) (lf 10469629980)) (node (lf 8117414157133615939732) (lf 140200551866543) (lf 2089087) (lf 125357211287616)) (node (lf 10773348923200854310916) (lf 15906480325) (lf 3457327) (lf 10773348923200854310916))) (node (node (lf 1368199) (lf 106114751766673) (lf 12986944728738600517712) (lf 11543085063)) (node (lf 99516071190661) (lf 139101174472891) (lf 8523735147) (lf 11543429164)) (node (lf 14966595743) (lf 141300197695649) (lf 17249067201) (lf 126457259802696)) (node (lf 1368103) (lf 941365585509941392) (lf 3326271) (lf 1368103))) (node (node (lf 95118293049477) (lf 103916265447573) (lf 15369535652) (lf 15033491552)) (node (lf 86871620378758) (lf 139100905906333) (lf 811059) (lf 126455917625396)) (node (lf 53330676293661) (lf 15369609413) (lf 3514795) (lf 15435874390)) (node (lf 1400875) (lf 53332287348761) (lf 3408215) (lf 1400875))) (node (node (lf 927837191354318982) (lf 101167352037526) (lf 827465) (lf 109961363914776)) (node (lf 10404368998033204142098) (lf 69823216672815) (lf 8389615723) (lf 12482797626)) (node (lf 8265006124671624741008) (lf 972891882211819656) (lf 3424537) (lf 8265006124671624741008)) (node (lf 130303739076749) (lf 68725718605853) (lf 3391845) (lf 130303739076749)))) (node (node (node (lf 11074084997) (lf 16040583343) (lf 53332690001951) (lf 3506557)) (node (lf 15944596496403) (lf 11585104751532957909034) (lf 68726792233005) (lf 125354795368476)) (node (lf 1302559) (lf 9371810785588751483038) (lf 14093884496544902398014) (lf 13422362691)) (node (lf 99517413499043) (lf 647239) (lf 3473717) (lf 99517413499043))) (node (node (lf 40133852274697) (lf 3959857203) (lf 141302345474257) (lf 12214255623)) (node (lf 10537312389) (lf 103916399599773) (lf 110621361574202983892762670) (lf 138550008840236)) (node (lf 14966579351) (lf 9445602264933595545760) (lf 17248821441) (lf 15033172047)) (node (lf 15503515811) (lf 1810581) (lf 3440961) (lf 15503515811))) (node (node (lf 647185) (lf 103366442524820) (lf 7449927719) (lf 15436144742)) (node (lf 18143619768329) (lf 35738356244535) (lf 8523800631) (lf 105565330604086)) (node (lf 53330676293649) (lf 1630279) (lf 3326221) (lf 126458870415456)) (node (lf 102816082665643) (lf 15101272217) (lf 3277149) (lf 102816082665643))) (node (node (lf 3288473609) (lf 12953526455) (lf 7449960491) (lf 123155503644696)) (node (lf 12483543195) (lf 106115691405495) (lf 8523833435) (lf 12482953274)) (node (lf 6644080675) (lf 876623) (lf 3277083) (lf 6644080675)) (node (lf 8707709974640019669132) (lf 68725718491165) (lf 3375473) (lf 8707709974640019669132)))) (node (node (node (lf 13221798021) (lf 35737416605713) (lf 105785658223678075989245982) (lf 3408255)) (node (lf 29139004497941) (lf 104466222637226) (lf 139104127590605) (lf 98967589650476)) (node (lf 2080595991) (lf 1441187619047604256) (lf 140754603065566) (lf 15435874371)) (node (lf 15369347237) (lf 1695943) (lf 3408183) (lf 15369347237))) (node (node (lf 13490004101) (lf 3691405347) (lf 7181475939) (lf 12885426183)) (node (lf 1237015) (lf 106115557138589) (lf 1144045712696787118) (lf 105565196386356)) (node (lf 35736342749213) (lf 565315) (lf 3227907) (lf 15435874383)) (node (lf 12416508069) (lf 14564237461) (lf 3547567) (lf 12416508069))) (node (node (lf 1187975) (lf 11437260579116744491030) (lf 15973802182) (lf 17046757502)) (node (lf 10330573011789929414664) (lf 35738356211759) (lf 17248755897) (lf 13893025846)) (node (lf 123708011454623) (lf 113263121064070) (lf 3260687) (lf 138553766936676)) (node (lf 102816082649251) (lf 15101272217) (lf 3342687) (lf 102816082649251))) (node (node (lf 82209907429036952849055752) (lf 12416639129) (lf 130857723322538) (lf 139648178307096)) (node (lf 10478164982626875818004) (lf 106115691372719) (lf 208915598884972) (lf 138550948364346)) (node (lf 11476983971) (lf 15705161932) (lf 3178789) (lf 11476983971)) (node (lf 7449468971) (lf 15101304989) (lf 3391859) (lf 7449468971))))) (node (node (node (node (lf 1335429) (lf 12819243183) (lf 16980353181) (lf 3187075)) (node (lf 11879587985) (lf 1515701) (lf 68726792478765) (lf 105563585773596)) (node (lf 86322065875085) (lf 105015911309487) (lf 140754468831420) (lf 13893107776)) (node (lf 29140078338053) (lf 15906513101) (lf 3309867) (lf 29140078338053))) (node (node (lf 581639) (lf 12953460911) (lf 53332690018337) (lf 10201653272)) (node (lf 86321931657349) (lf 106115557187765) (lf 1067481769849749676) (lf 109962706092076)) (node (lf 10805829787) (lf 175926222913568) (lf 141304359002337) (lf 13422477384)) (node (lf 125906229502117) (lf 6510223433) (lf 3440955) (lf 125906229502117))) (node (node (lf 24740957888517) (lf 1387137825643986964) (lf 15839568068) (lf 704519)) (node (lf 47832447000599) (lf 103915996946589) (lf 1007735) (lf 12080300084)) (node (lf 53328528777241) (lf 125907840344261) (lf 3350935) (lf 17047347326)) (node (lf 101166211170440) (lf 103367511432038939215052822) (lf 3260747) (lf 101166211170440))) (node (node (lf 1433759) (lf 93696104730988573316399126) (lf 843877) (lf 102264782405656)) (node (lf 7969822190145161560200) (lf 69823216705591) (lf 17181638840) (lf 138550679928886)) (node (lf 106113677861009) (lf 119310502125705) (lf 3227925) (lf 106113677861009)) (node (lf 11068532859376786292748) (lf 1810525) (lf 3514795) (lf 11068532859376786292748)))) (node (node (node (lf 1409359877) (lf 16040452267) (lf 53332690034775) (lf 3416479)) (node (lf 1812111379) (lf 12953526425) (lf 8389500973) (lf 13892812828)) (node (lf 8117414157133615939724) (lf 140200551866527) (lf 69826438225983) (lf 126456722931776)) (node (lf 11611185315) (lf 15906611405) (lf 3375413) (lf 11611185315))) (node (node (lf 1630343) (lf 12953460881) (lf 12986944728738600517664) (lf 11543830572)) (node (lf 10268876933) (lf 103916399665325) (lf 7449960495) (lf 123156845821996)) (node (lf 10671579287) (lf 141300197630113) (lf 141304358772929) (lf 138551887888456)) (node (lf 30239724199971) (lf 1008921229322190992) (lf 3350935) (lf 30239724199971))) (node (node (lf 112711552966797) (lf 103915996881045) (lf 129757741613220) (lf 15301640199)) (node (lf 1253401) (lf 9298023808194401697964) (lf 1666398940256026674) (lf 138550545711156)) (node (lf 35736342700049) (lf 13758931077) (lf 3547567) (lf 16912449622)) (node (lf 58826892337187) (lf 48934106505241) (lf 3424599) (lf 58826892337187))) (node (node (lf 1187857) (lf 104465886920854) (lf 1925227) (lf 10201194520)) (node (lf 10404369013426501148690) (lf 69823216672799) (lf 8389615707) (lf 109963645616186)) (node (lf 1335331) (lf 972891882211803272) (lf 3490073) (lf 1335331)) (node (lf 6936768500368374268044) (lf 68725987057741) (lf 3457381) (lf 6936768500368374268044)))) (node (node (node (lf 13221568645) (lf 1450033) (lf 69825498701855) (lf 3539325)) (node (lf 29138736029715) (lf 11585104751532957909018) (lf 139104127639781) (lf 126454307012636)) (node (lf 2214846491) (lf 9371810785588483047582) (lf 14093884496544365527102) (lf 704579)) (node (lf 125906229436579) (lf 778319) (lf 3506485) (lf 125906229436579))) (node (node (lf 9740205138888510980100) (lf 3557187619) (lf 9445746397716005191840) (lf 12214919222)) (node (lf 12147990677) (lf 139100906021037) (lf 140203773485287) (lf 139649520484396)) (node (lf 14966841503) (lf 9445602264933595480224) (lf 1157564759124213952) (lf 15034081376)) (node (lf 12282355879) (lf 1613973) (lf 3473729) (lf 12282355879))) (node (node (lf 647199) (lf 101167217803412) (lf 6912794663) (lf 16912449543)) (node (lf 48929945329673) (lf 35738356244527) (lf 7986798679) (lf 12214362166)) (node (lf 87046200935750735069642768) (lf 56630687899719) (lf 3162383) (lf 138553498501216)) (node (lf 102815948431523) (lf 1777865) (lf 3211615) (lf 102815948431523))) (node (node (lf 5435957257) (lf 12953526455) (lf 16040960235) (lf 125354526933016)) (node (lf 1286173) (lf 106115691405487) (lf 8523833403) (lf 123157785346106)) (node (lf 2886000675) (lf 12175328519692063703106) (lf 3326235) (lf 2886000675)) (node (lf 8707709976289488437388) (lf 12839366271999406604316) (lf 3457393) (lf 8707709976289488437388)))) (node (node (node (lf 7231862348606289805445) (lf 4362477613) (lf 140202833862815) (lf 3441023)) (node (lf 29138736029701) (lf 104466222637210) (lf 139104127590573) (lf 100067101294636)) (node (lf 6375596059) (lf 175926223028272) (lf 140754603065534) (lf 16912449603)) (node (lf 12148056197) (lf 1827023) (lf 3424567) (lf 12148056197))) (node (node (lf 10268844169) (lf 3691405331) (lf 6778806307) (lf 12886007872)) (node (lf 30238247673875) (lf 139101174472885) (lf 7449976881) (lf 12080144436)) (node (lf 35736342749209) (lf 581699) (lf 3252619) (lf 15436734566)) (node (lf 12416589991) (lf 120960776175764) (lf 3227975) (lf 12416589991))) (node (node (lf 1302673) (lf 11437512784544503578662) (lf 15973802150) (lf 85772107743256)) (node (lf 10330573015638421454856) (lf 35738356211743) (lf 2097368) (lf 12214517814)) (node (lf 106113677893785) (lf 126457663250566) (lf 3293455) (lf 139653278580836)) (node (lf 129205167022243) (lf 14564270233) (lf 3375457) (lf 129205167022243))) (node (node (lf 9731940489) (lf 12953526453) (lf 1941613) (lf 94568469331996)) (node (lf 10478164982626875768844) (lf 106115691372703) (lf 208915598884956) (lf 139650460008506)) (node (lf 93469629776035) (lf 6241787981) (lf 3227943) (lf 93469629776035)) (node (lf 4228243495) (lf 139103322218701) (lf 3424627) (lf 4228243495))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10ba3b3c21f063d 0x10ca3b4c3eb081e 0xf0a1f8c3a507e2 0xf123b5c0c9082a) (w 0x1db626d80c7079a 0x2a3b7c19f0015 0xa1c272477182f6 0x1dbe0c8876e8ee7)) (q (w 0x9823bac60f0b21 0x151c2a247778b36 0x13c427e45458006 0x1dee2a585928ef3) (w 0x17123bec3fb0a09 0xc1bb853d0c06 0x1e06201837c8eff 0x9122ddc54f0b75))) (q (q (w 0x8d412147838466 0x17be2fc85ee8f0b 0x14f6001853f0a79 0x16c29d86090ab1) (w 0x18142da453f8006 0x1e2630d859a8f0f 0x1e3612f878b8b62 0x13823c7c28709c1)) (q (w 0xf64271479184e6 0x1e56307860c8f27 0x1e6619087978b66 0x18423cdc2350489) (w 0x54c190479d8ef6 0x15242fe84ce8f3f 0x1e860c482428bfb 0x15823d1c3f3085d)))) (q (q (q (w 0x7da2a3c05b0a8e 0x2dc12c45618096 0x155c30385528f4b 0x133a01bc05b006e) (w 0x13822a9c5510bf6 0x2c412b45fb851e 0x1ea60c9800a8f4f 0x14823d5c61b0c15)) (q (w 0x183c2b547ad8602 0x153c2cc47af8b22 0x65c0d5800a8b33 0x6ae30d85b0832f) (w 0xdf23d8c78b0f3d 0x18142e747b3893a 0x11823dbc61f0f6b 0x18142cf47b98372))) (q (q (w 0x142a3ddc61f0b3f 0x125c3d947bd880e 0x1efe209842e8f67 0x1f062a885cb0785) (w 0x168a3e1c61b0c31 0xafc12a45a38a9e 0x6ae0d586188f8b 0xc9a30cc3b7089d)) (q (w 0x183c2f047c78b66 0x1f2e21787c98c1a 0xa243e6c3d909c9 0x17962f385e48f9f) (w 0x1e3418f47d18b72 0xc9a3e9c2e10f1b 0x101c28447d58f2e 0x1f661d8844c8faf))))) (q (q (q (q (w 0x166c2a885b1063d 0x9b409980cc8fb7 0x18242e147dd84d2 0x1f7e02d83770ab2) (w 0x36c2cd861b0ad1 0x1f8617385148b37 0x177a3f1c3bb0a11 0x17cc2c047e58f86)) (q (w 0x116622c85128b03 0x1f9e35e85330d9d 0x111a3f4c2bf0a11 0x18fc00547eb8692) (w 0x1fbe29984e88fdb 0x94a274c53109d1 0xd2422647f18576 0xd240ce844c8fe7))) (q (q (w 0x161630485848feb 0x16ca317c62f0015 0x18cc00547f78eea 0x1fee0cc82568ff3) (w 0x15ca2c4c60f0b11 0xf7c27245738c12 0x152e2a585e28ffb 0x11323ffc19104a5)) (q (w 0x17b23d4c3490f52 0x17e42c545ed8c1e 0xe6c1ce836c8b17 0x89c0db81c88c1f) (w 0x81c095806c9003 0x200e17c806c840f 0x7bc0f8839100a1 0xe462f0843280a3)))) (q (q (q (w 0xc0629483010a3d 0xeba402c233048d 0x201e1b6836b068a 0x13fa404c3d709c9) (w 0x124c27e480b89e2 0x15243e3480d89d6 0x1dbe3b782568f8f 0x1f1c2c8480f8162)) (q (w 0x1f323e3c2490b23 0xb2412948118522 0xe341c585049027 0x205624f84488717) (w 0x205e164819504b1 0x72a40cc20d00d9 0xae414f481b833a 0x207e29284de903b))) (q (q (w 0x9aa410c1b700d9 0xa34404482385ea 0x7240bc81ca904b 0xc0c182806c82f3) (w 0x20a63e1860a904f 0xb14284482b8a2a 0x15241c8482d880e 0x152605b876e8723)) (q (w 0xa540d681cd02fd 0xd241df482f84be 0x100620085089063 0x1422419c30b04d5) (w 0x206241ac4070572 0x49c14f82a30256 0x4ae2098514824f 0xa5a401c2f71005)))))) (q (q (q (q (q (w 0x1b22a8c5510b4a 0x95a40cc30d061e 0x149428448378342 0x126c251837c9073) (w 0x15362a685789077 0x9622bcc3070539 0xb5414b483d8342 0x170c1bb483f8476)) (q (w 0xd2423f84468b87 0x20560ce88149083 0x15e2421c28f0fdd 0xc2414f457983aa) (w 0xc262bc806d01e2 0x9822bcc4cb09fd 0x722422c4d505ce 0x1c2a423c2130412))) (q (q (w 0x1452424c15f02c2 0xa52425c4c90996 0x131c28b484d89ee 0x83c14e45178a32) (w 0x146623b84bd042a 0x13f2427c6050c21 0x104c28b485189d6 0x1e2430548538962)) (q (w 0x215e0c9844890ab 0xc7a3d5c7ab0b49 0x68c226485985c2 0x11323d4c3490f52) (w 0x159242dc1a306a2 0xc05185390c0e 0x4b4043806c8147 0x15742f985aa825b)))) (q (q (q (w 0xa7a179c05b05e6 0x186c2e5455d85ea 0x54c3ea84fc8acb 0x172e11987d28b57) (w 0x17ce011802504c5 0x13f43e9c797063d 0x13f242ec4f105aa 0x13c417384d51056)) (q (w 0x87c247885c9057 0xadc0ed81f490bb 0x1e1e3c3856c83eb 0x15ba42fc0db063a) (w 0x15042e3456f8bce 0x113a2a0c5d506ee 0x6cc13445c7869a 0x218604981128bab))) (q (q (w 0xdda431c1450641 0xe9c21945c58b8a 0x219e298875890cb 0x684434c27f04a5) (w 0x21b614184e090d7 0x9a2437c53309c1 0x2dc12a48718372 0x21d6058825490e7)) (q (w 0x3823c9c2910f25 0x156402d48778f5e 0x153e2a785708ab3 0x13f22b6c6050ad9) (w 0xf4443245718912 0x21ee0a3843290f3 0x21f6116822500d9 0x21fe06384db04c1))))) (q (q (q (q (w 0x94a440c1b30fb9 0x2fc29f4883858e 0x8cc12148858186 0xc743c5887e910f) (w 0x94218ec2d50476 0x21fc3a84889857a 0xc72445c23b05aa 0x8cc131488d843e)) (q (w 0x22463d78244911f 0x1e1c193489381c2 0xabc12c489581be 0x22663c58320912f) (w 0x1ebc06c489b90fe 0x17241bb40d9848a 0x172613f825086ef 0x13c444ec3f309fd))) (q (q (w 0x22862dd8320913f 0x1832451c28704ad 0x1d421c8c3a70722 0x942306c6e909b6) (w 0x8cc06c48a5850e 0x152c2e740d9818e 0x181c29c80028a97 0x229e27585148b9f)) (q (w 0x5fa454c40f0781 0x75c0f748ab83ae 0x11ec0f048ad831e 0x164c42784fe915f) (w 0xc44189806c8b27 0xbfc17e806c8623 0xc4e275859285fb 0x9ac13480cb1041)))) (q (q (q (w 0xe841ce84628197 0x112e0ce844a8b27 0x1bdc37f84130de9 0x213e27584fe9043) (w 0x15ea3bbc61b0eed 0x11922abc5570c0e 0x155c02d44658956 0x15ee0ce81f68aaf)) (q (w 0x7ba458c1db0539 0x7640bf48b38536 0x22d60eb829c83b3 0x15f245bc1ad04c5) (w 0xc0c685390c0e 0x21e04382068a73 0x16a2103c61b0b49 0x185c14b85a58b7a))) (q (q (w 0x73423f81f08b53 0x14ee29d8002839b 0x98a2dec0c70de9 0x148a303c1ad018e) (w 0x31c1e1461b8956 0x22be10788ae9173 0x12f2210c39f0841 0xe8425d44bd8742)) (q (w 0x33601580cc8977 0xeba1d5c39b0755 0xe6c1d643af8736 0x1160148044875b) (w 0x148a096c39f0259 0x9c1ac48bb8616 0xd6e013835a86b3 0x12d220ec3970839))))))) (q (q (q (q (q (q (w 0x940d844b58732 0x200613a88008363 0x7d2422c23b1089 0x8401b41f58936) (w 0x49e0348126806f 0x1daa28cc3a10a31 0x13542e5476b89b6 0x221601188848b97)) (q (w 0xa065c2790195 0x156c02d40038a86 0x16e2af805a84f3 0x81203ec56300f9) (w 0x17fc26742058b1a 0x133e30084ce8a87 0x1f22adc5f90bed 0x17e4102407d8bf2))) (q (q (w 0x157e2f385d0840b 0x14ea2a1c6050a85 0x18242e1453b8c12 0x163630185be8ac7) (w 0x15fa2b3c6030acd 0x176c2e0457f8c06 0xe2ed80028b7f 0x155202dc5db00b5)) (q (w 0x16bc2bb45558b5e 0x16b62d785ac8aef 0xd6a1acc33f06b1 0xe541ac435b867e) (w 0xd6e1ca835a86b3 0xd7a1aec39d06b9 0xbc005435f873a 0x1706322837c8b5f)))) (q (q (q (w 0x2a2e1c6430015 0x194400545d18cba 0x179e315800a8bb7 0x2a2fbc6550015) (w 0x18dc00545f98c92 0x1806313800a8bff 0x2a301c6590015 0x19409346058c9a)) (q (w 0x49e15a830880cb 0x15f42e284910319 0x97a0c6c5cf0a7a 0x8cc13043098466) (w 0xfd427685c48923 0x15f628084fd07da 0x1b42e7c0f10541 0x89411686099006))) (q (q (w 0xe404542258552 0x189e185829c8117 0x18ae11b82390a79 0x1672321c30b0549) (w 0x124412286458eea 0xa2c19846498466 0x151c2ee46518452 0x86c24087de8cbb)) (q (w 0x1cd4325853e917b 0x22fe3a981850e32 0x230615a804b03dd 0x97a461c4b708b9) (w 0x1e1c07048c589aa 0x16842af83c4918f 0x14cc298870a9193 0x233643f86f49197))))) (q (q (q (q (w 0x742467c87f0d8d 0x11d4001c0030b0e 0x23461d287de8b0f 0x1c4a469c19504a5) (w 0xd6a46ac5330a4a 0x144a46bc2790b1a 0x4aa46cc4d10962 0x82425d412b89a6)) (q (w 0x14443db83c08413 0x118410984bc91b7 0x4ac36f421388ba 0x237e139825291bb) (w 0x1392470c4f711b1 0x13dc09548e384e6 0x239e2b2856891cb 0x1b741be48e98786))) (q (q (w 0x54c0a286928dbb 0x9b409980cc91d7 0x1b141be48ed84d2 0x13dc16d812a91df) (w 0x23ce255845c91e3 0x1fdc19048f586aa 0x16462c8879a91ef 0x23da47cc7f7063d)) (q (w 0xdf247dc79b05b6 0x9dc27048fd8e0e 0xcd417f887c91ff 0x218a480c2770676) (w 0x1fdc121490385b6 0x241e1ed84de920b 0x1ad40d281950c05 0x242e1ed84e49213)))) (q (q (q (w 0x15d2486c2db11c1 0xf9407681b10b02 0x2fc061820102ee 0xa5c48685150a26) (w 0x1f0c422825f109a 0xc842d88789040e 0x13dc26a82d50476 0x11960d684648403)) (q (w 0x117a2bac49f0a15 0x12cc28945818956 0x244627b82e9121f 0x1442489c3410aa5) (w 0x36a48ac399072e 0xc8248bc13f0246 0x10c248cc13f05b2 0x10c248dc393072e))) (q (q (w 0xb2c33f491d8bca 0x8406f491f8592 0x2cc30049218046 0x24960a683209247) (w 0x249e17782ed0ab1 0x9aa494c49b11dd 0x1d0c1be492b817a 0x24be0a78278925b)) (q (w 0x1f7a1e2c5650789 0x24c639c871b0c9e 0xa5a2f9c5f30c69 0x15041fb411d823a) (w 0x15060ba855287ef 0x24ce0a080c301bd 0x1fc249ac14f064d 0x16142ac47f1834e)))))) (q (q (q (q (q (w 0x24e624386a0926f 0x158c493890f0fbd 0xc8408b8296921f 0x8b42b0411785b2) (w 0x158629684e0845b 0x8ec47287bb10fd 0x4ec07e492785ce 0x9cc12b40eb81d6)) (q (w 0x1a2c05985c281fb 0x1a0c05985fe9277 0x24fe2af85a0927b 0x11cc076857706ed) (w 0x244076c295052e 0x1e744054091852e 0xf0447a85108aef 0x23d626985650f86))) (q (q (w 0x250627e879d0485 0x250e26984130a21 0x14024a2c2bd0d09 0x157c1e147d58faa) (w 0x8fc29d49478b42 0x30429f4949847a 0x77c0bf40c1818a 0x252e2658512818b)) (q (w 0x94a4a6c09d0489 0x138a4a7c199055e 0x5f40f0495184ee 0x91e0c5824682fb) (w 0x231a0bec20b02f9 0x27c3e383270022 0x82e143894e8023 0xc82463c55b0b6d)))) (q (q (q (w 0x1b9a4a7c2df0286 0x10ba4a9c6d309e2 0x149427149559042 0xfec298850892af) (w 0x256e143883692b3 0x1e024aec14701b5 0x9c444047818de6 0x25861eb84de92bf)) (q (w 0x36a4b1c3d70ddd 0x1e024b2c3c311ce 0x1e0628385090936 0x1be24b3c3d309c5) (w 0x14c44b349698892 0x25b61e984de92d7 0xf4c4b7c53109bd 0x25ce14684e092e3))) (q (q (w 0x14cc26f49758a66 0x14cc436497787ae 0x25e61ec866690db 0xcea4bdc1ad08c1) (w 0x12ea4bec163045e 0xf64421497f8606 0x26060a983269087 0xc924c1c7f70489)) (q (w 0x103416984310fa2 0x37a4c2c51d0a3e 0x15942a783c706c6 0xe9c21885df0bd2) (w 0xd8e06384db07a2 0x261e192878b0921 0x1bfc290840d06c5 0x31c4c382d305c2))))) (q (q (q (q (w 0x54c4b086ef09b6 0x25c437b89750dd6 0x262613d84e086c7 0xd8e37a83630da6) (w 0x147428f81370841 0xd8c3c986669317 0xd8c3c786ba86c7 0x26361eb84e686c7)) (q (w 0x1a1404e889101b5 0x54c0638781059a 0x25d437589710dee 0x1bbc1e886f50466) (w 0x1b4c4b886f712c2 0x199c14386bb04f6 0xd8c10f86a10522 0xd8e27089750dd6))) (q (q (w 0xf343cf87c10b61 0x22461d884468f03 0x31c4c7c3cd0785 0x23461d488d09323) (w 0xc7a4c9c3c909c9 0x142a4cac6230b76 0x86c1924997859a 0x674224499985c6)) (q (w 0xb84425825e9337 0x6b40dc86d309aa 0x267e1d38962933b 0x145a4bcc15312f1) (w 0xb8c259821b132a 0x26741ae8460932b 0x10c42ef87890f86 0x1bc44ca855902aa)))) (q (q (q (w 0x158c410863b0c72 0xd8437f86ed0de2 0x265637d86f7074e 0x120c224819d0d41) (w 0x231c262448388fe 0x250c37a48c7864a 0x87c26285f50f86 0x12b424188150d42)) (q (w 0x11ac37c899509e6 0x1bfc37b83a708da 0x25c44ba86eb0a4a 0x13944b183631326) (w 0x12c447a86fa8907 0x104427a87c31286 0x25e64bc843091eb 0x25e42ef88f50de9))) (q (q (w 0x1bfc37b8411133e 0x25c44ba86eb0a4a 0x23d61b184e51326 0x11ac37d899d08c1) (w 0x1f0c1eb86ef06ba 0x1bfc31d85df0f12 0x13944ba86eb0a4a 0x25d4375897906c6)) (q (w 0x1bdc1d284e51326 0x25c4292882112e2 0x130419243a586c6 0x17a43e185bb0a2e) (w 0x267c21849798bbe 0xb9420b814312f2 0x139447a83a50906 0x1bac4b886f71326)))))))) (q (q (q (q (q (q (q (w 0xd8c29286ff12ea 0x105e4b184e4874b 0x204a241c35d08b9 0x1f4421848138332) (w 0x6b410f85ca8fa3 0x10c4261898691eb 0x20841e680c712f2 0x54c26a82e10dea)) (q (w 0x9ec33386bb0da6 0x25c437b8291050e 0x149437f89750dd6 0x1e7a1b1c3a506c6) (w 0x166c24843a59306 0x166e1d384308987 0x17ea4b1c87d0665 0xb843cc49798a5a))) (q (q (w 0xa243fe479990a2 0x265613e84e49307 0x15c24cec3cd0de9 0xf644ca499f89d6) (w 0x114400b8044932b 0x8a40ce81cb045a 0x8b61eb8772802f 0xc5628d82150629)) (q (w 0x11464ca863b0fb9 0x114228dc1470f45 0x1f0c453445184f6 0x1f2e3e584fe8f47) (w 0x1f7a4d0c1810fe5 0x14424d1c4b3095a 0x1bfc41084eb0962 0x13b427e49a58a5a)))) (q (q (q (w 0x86c45e87df134f 0x120624089a69353 0x1bec13d846b082d 0x236a228c4510372) (w 0x106426984b106ae 0x12243f586f88833 0x92246dc85108fe 0x1fcc1df81810126)) (q (w 0x60412449a78692 0x26b613d84e49357 0xf4c27249af87a6 0x56417e89629363) (w 0x4a4135496382c6 0x18ac04b82449367 0x26d62ac82790a76 0x90c4dbc09f0c55))) (q (q (w 0x21dc12449b98492 0x1f7a43bc09d028a 0x138a4ddc415081e 0x5543ef49bd8a5a) (w 0xc7c193894f05ba 0x270623f8448937f 0x13f41c083e90b89 0x123428049c389fe)) (q (w 0x13bc27f49c587de 0x27264088666938f 0x1ff2441c1991105 0x1e5427e47fd8522) (w 0x27362de82649397 0x1e924e7c4cb09f9 0x14ac26f49d1858e 0x54c06380de93a7))))) (q (q (q (q (w 0x16d437b86f50ada 0x1b4c272831f07a6 0x10ba4eac9c908a2 0x263a4ebc5150fca) (w 0x208409586210abe 0x272406384db0dee 0x13ac28684510da6 0x236a4c7c3630dfa)) (q (w 0x12244b448db8f2a 0x14d44d2496988fe 0x1b4c26c83630dfa 0xa0c4de49a588a2) (w 0x276629a8966937b 0x1bfc4edc28d0ac1 0xb7c17786eb13bb 0x1b4c4e4878910fe))) (q (q (w 0xf2427149df88a2 0x1bfc06f828d0a5a 0xb7c17781190dd6 0x114436989c90186) (w 0xa3429a84e693c3 0x1bfc20d88a689cf 0xf3437b84df0a56 0x136c1b186fd0792)) (q (w 0x278443f859f0c3e 0x1b4c4e489df0ad2 0x46c1e149e388a2 0x16842af89e301be) (w 0x277c2b489e110fe 0x1b4c26d89c90186 0xaf419d45a188a2 0x4ec37586850a6a)))) (q (q (q (w 0xa1c4e48139027e 0x1bfc29584e28277 0x15a42b283c30836 0x2724061813b01be) (w 0x8cc35d828709b6 0x4ee22886d30b42 0x105420dc8e901bd 0xf4c09d48e98282)) (q (w 0x272406188e90dee 0x4ee22886d309b6 0xa1c09d83cf082d 0x1b4c2d082330d76) (w 0x85c37a89c908a2 0x105e24688bc8277 0xfbc3ef45a18442 0x13f4280848109de))) (q (q (w 0x5c411089b4917b 0x21fc131824305ba 0x15a42b587890eea 0xf3406c80df013e) (w 0x1bc437a84db018e 0x54c09d86390dda 0x114436986bb0466 0x272414686eb050e)) (q (w 0x22f4207841681b3 0xc8416e82210b36 0x15b43ca85b50bc6 0x1bc406380df0ad6) (w 0x114436986390dda 0xd8c37e81530276 0x1bbc37a89c907a2 0x37a09dc0d91012)))))) (q (q (q (q (q (w 0x12fc4a148bd8a9e 0x1ed43ca861f10a2 0x20841e184eb0b9a 0x136c1b186fd0dfe) (w 0xf3422886d3018e 0x158421189c90dea 0x36606c813b0dd6 0xf841c0847107ed)) (q (w 0x214427f88a70a26 0x167c04e87950c3e 0x31c43f86490b3a 0x4ee11984d509d6) (w 0x1bac35d82e10dea 0x1bb4378828d050e 0x1b4c4e483630dfa 0x1bdc4d883e188a2))) (q (q (w 0xf4c4e984bf8dfe 0x1be206cc0d90dee 0x2722249c6a10926 0x139c37b45cd933a) (w 0x139a474c3c90b9a 0x4e420d44e787a6 0x104c4c782d30662 0x31c26d86f711d2)) (q (w 0x139c14686f50da6 0x1bfa20dc4511392 0x106e146841b0ac2 0x209c19a812d0a41) (w 0x8bc113828d0a5a 0xfcc41087ca825b 0x56437b86850b9a 0x89c036813902ba)))) (q (q (q (w 0x4b437f84eb045e 0x1bf420d863b0de6 0x263c37a415d86c6 0x139c37b48e98846) (w 0xcd416988e9133b 0x1bcc09686ff051a 0x5760ae841b0c76 0x1bec25588090905)) (q (w 0x1bf427589a51286 0xa3437a86f706c6 0x1312241c63b0a6a 0x10ae0a8842b1346) (w 0x13ec1f483ef117a 0x120c311861d0f2a 0x36431c86ed0de2 0x45411486a1091e))) (q (q (w 0x13ac117822700da 0x106c379812d0dfe 0x1bdc2e683630dfa 0x57429a86f5018e) (w 0x114436989c90c76 0x4543e085f4822b 0x173437a8821018e 0x13540ae85350dee)) (q (w 0x18ec20d812d0dfe 0x272422886d30de6 0x10ac2de80de822b 0x1bb437883e907de) (w 0x272422886d30c72 0x156c30b854f01b2 0x1bf427584fd0c26 0x2552096c5cd06c6))))) (q (q (q (q (w 0x57621186150bca 0x60c24882ed1369 0x914121809f01a2 0xb0435d86a10466) (w 0x5440a38685057a 0x1bb4378812d02ba 0x135428689c90c72 0x182c3c484510da6)) (q (w 0x13ac27e86170b32 0x17341b186fd022a 0x114436985cd1266 0x13f430b854f1392) (w 0x26741b186fd09d6 0x57626a87c0825b 0xfbc16089390fbd 0x13fc0a8868507d2))) (q (q (w 0x177c30580df0a36 0xbbc176815d0ad2 0x1bd441080c7131e 0x1b4c31c86ed0de2) (w 0x143408a89c908a2 0x17341b186fd09d6 0x277409684e70dee 0x31c1e680de822b)) (q (w 0xc9c2da856d0dea 0x114436986f702a6 0x45437580d91392 0x106e295896c825b) (w 0x108c1f082e113a9 0x1b4c06c81150dd6 0x1bfa215c12d08a2 0x4b41e9842b13a6)))) (q (q (q (w 0xc7c46d85b28857 0x1bbc4e986ff05c2 0x1b4c21583c9079e 0x1bac06c89c908a2) (w 0x4b41b186fd022a 0x106c37b40d98dea 0x4b64e48981022b 0x98c2e281710a79)) (q (w 0x140426384ef07de 0x25c06989690b56 0x90c12281810026 0xa1c35d84810466) (w 0x18e437686f109ca 0x3644e484510da6 0x1e543ba85b10f12 0xd8c37e812d0b66))) (q (q (w 0x292215c41b0dee 0xb744c3887f047e 0xfbc2e287df0ace 0x166c219840f07e6) (w 0x136c0a98481074e 0xd401980db018e 0x1bd437780c70ed6 0x1bc421583c907ae)) (q (w 0x114436986390dda 0x16c42b2878901b2 0x16d42b685b30f2a 0x54c09685b90bca) (w 0x1bf420d86f71392 0x13bc20b40a586c6 0x13f2096c4ff0a02 0x26a2207c4ed090e))))))) (q (q (q (q (q (q (w 0xb7c09683e907de 0x1bb437888cd025b 0x1d422886d30c72 0x272406c83630dfa) (w 0x116c22081b0882f 0x136c2b285530eda 0x13b437a84db04c6 0x1bc41f483ef06ee)) (q (w 0x1b4c1b186fd0dda 0x272406c80d308a2 0x9e401b857f10ca 0x253c19082dd0a8e) (w 0x185c30a85bb0bca 0x18e437884170c16 0x29403a84510da6 0x3c4e480d702a6))) (q (q (w 0x4b419040d781b2 0x16743c487950b62 0x114446686d2882f 0x6640e5442b9392) (w 0x1aec143821f0d42 0x185c2cc82450883 0xc406b842b025a 0x27240a98417042e)) (q (w 0x1b4c05280d900ea 0x18e41b186fd08a2 0x110206bc6f10dda 0x114436980d70466) (w 0x29410b80d90062 0x276c37540a5822a 0x12fa052c6ff014a 0x1baa06bc5b10f3e)))) (q (q (q (w 0x114436988590906 0x185c2dd860b0f86 0x138405284eb09fa 0x57208ac3630dfa) (w 0x1b4c37a8821018e 0x29428689c908a2 0x182c29a86f70b9a 0x138405284eb09fa)) (q (w 0x9920aec3630dfa 0x1bac170879901aa 0x85c0e481ad02ba 0x13f43058789022a) (w 0x13ac06c80311392 0x29426a83630dfa 0x124a08ac4510da6 0x1aec0aec1a10332))) (q (q (w 0x72c0e481ad0612 0x36401883630dfa 0x114436980a509aa 0x13544e689c88393) (w 0x105e22886d3014a 0x5761b1815d0df9 0x6040ae88870d75 0x1dd420b81ad038e)) (q (w 0x72410b88590b66 0x45406c80310f12 0x29422886d305c2 0x114436982e101ae) (w 0x35e052850d1392 0x1a8437c82291035 0x35c375848f0912 0xc41b186fd022a))))) (q (q (q (q (w 0x23dc12240d781b2 0xf82069c0d301aa 0x8cc06984910f62 0xa1c37586bb05c2) (w 0x29426a80d7051a 0x272422886d301b2 0x3561ab83c0814b 0x1ce03b80730861)) (q (w 0x1de0b1815900d9 0x91206bc1850a79 0x62c315853b0132 0x4d421040d9830a) (w 0x4d61108326822b 0xfb44e3415d8292 0xd8e1d3842c8393 0xf86276848509f9))) (q (q (w 0xfb6106821102fd 0xdf220bc01d0015 0xd9c1ae442b8d1e 0x64c2d7846086cf) (w 0x13ac44e44418346 0x116e1f987ca88a3 0xbc1ae83df0fb9 0x120e27281b908c2)) (q (w 0x2160e18085038d 0x121604f803301c1 0x72a249c12f0199 0xb9c13344bf8082) (w 0xb1c12842678476 0x16f629284e08acf 0x23822e6c8cb0ead 0x1dc19845f585ce)))) (q (q (q (w 0x87c35946138556 0x149435b46398e1e 0x87c356463b8d6a 0xfcc32f46858e12) (w 0x9540c8893c8d1f 0x67c45246a184a6 0x1a0c16586a08ddb 0x1bb605986ec8d43)) (q (w 0x1bc60c8819f0ba1 0xeba379c19f0c01 0x11fc26243af870e 0x1b4097855c8deb) (w 0x9a40db8613045e 0x4be17a82ab04d6 0x9a413681330629 0x2142099c1b908be))) (q (q (w 0x266c3654315891e 0x1bf6249826a8c27 0x8c60e180850461 0xfcc21987c90a01) (w 0xef422647b1828e 0x1f2e05b8256877b 0x1f761d383d10f61 0x2a40dc0b701f9)) (q (w 0xb413648218172 0xf2c339402b8056 0x233605c8600913b 0x133a46dc2c90a0d) (w 0x13ac28844cf8abe 0xf0620983c08abf 0xf1a470c3e11385 0x1e54280454b8a96)))))) (q (q (q (q (q (w 0x23de0da845e91d3 0x1da499c19f04a5 0x24e61998335044e 0x123c224819d0d3d) (w 0x24f624486e308fe 0x1572231c1b908c5 0x166a37ec2ad0dfa 0xc1c13449558826)) (q (w 0xbd41344307836e 0x21402281c692d3 0x1840228800930f 0xd76017835c931f) (w 0x70a37ec2f50df9 0x6dc113898f002a 0x124c2ae40159002 0x12fe11784be836f))) (q (q (w 0x1b022aec46b0e55 0x123c474480188d6 0x226644c830891d3 0x257606383cd12b9) (w 0xdb24c7c49b0a0d 0x10c07388070112 0xb5432440438522 0x269646a8508933b)) (q (w 0xd9a1afc02f06bd 0x2a44914367805e 0x17e02f80649247 0x99a032c27b0905) (w 0x9d400a426789aa 0x22060048880802b 0x1062304c2ab0c11 0x9d4097441989ea)))) (q (q (q (w 0x13d63078806825f 0x2642060c0230181 0x136c1e1460f89b6 0x26461cb89ba900f) (w 0x268a1c9c39311a1 0xb044b143998732 0xf0626983c091a3 0x5a3c0c4130f01)) (q (w 0x24544874017851a 0x258e11089a8921f 0x1e024afc00912bd 0xb0400b478189a6) (w 0x243e26a890e802f 0x16024d1c4790549 0x63c4554581835a 0x26c616985209353))) (q (q (w 0x26ee3ff86ed0c05 0x25420abc55702ad 0x275a2abc53507a6 0xfcc0a684130796) (w 0x90c4db88e0938f 0x26de3ba87950492 0x16c24e4c3ef0a01 0x1b8a3d1c79f0f46)) (q (w 0x1b924e6c75f05c2 0xa724eac76305c2 0x7540f7447988f2 0x277e0bd85fe93bb) (w 0x15424f0c4050db9 0x80c288455181d2 0x1340fb42038a2a 0x1dec308880c8a23))))) (q (q (q (q (w 0x11cc1f183f693c7 0xbde17b82a093cb 0x117c113847b0979 0x89e0da817f0386) (w 0x1b724f3c0a10c55 0x15e412249e98806 0x23124f5c7750f2a 0x14ac37049ed85ce)) (q (w 0x14ac38549ef8dd2 0x131c27e49f18e26 0x141c1c7850893e7 0xd724fbc52513eb) (w 0x241442c43df87be 0x5143e349f98466 0x237437047c7813a 0x27ee46c86cc91bb))) (q (q (w 0xdf24fec4890e95 0x6544e849ff8942 0x1c0c235870e93a3 0x280e20987a29403) (w 0x11f2502c46b0ec1 0xc5c1f6821503da 0x20641518131024e 0x13c025837d1006)) (q (w 0x49e0eb8009056a 0x27fa0f6c23310fd 0xad415142158932 0x11b43a949ff83ae) (w 0x4aa504c729140f 0x11b43864a0b89d6 0x171a507c703141b 0xfb403644a18942)))) (q (q (q (w 0x171e0c788ad0456 0x28461db83b30225 0x244ff81310b8d 0xad445a8127056a) (w 0x171e0da89a8824f 0x36a4d4c4d30d8d 0xf6c1b747af8f5e 0x994264825c86df)) (q (w 0x1e0a132c78904bb 0x48406d49ff8fee 0x285614387fe9427 0x12e414e80f1062d) (w 0xdf40ef82a308fa 0x182223ec50b0812 0x5e4423817b045e 0x164c0048367044e))) (q (q (w 0x13940da846108be 0xd720bcc28d0ac2 0x146423e42279012 0x6d41138460845f) (w 0x8be15c822e86cf 0x8bc4fb84b706f9 0xf5c1ae422f8572 0x15943b6874e88fb)) (q (w 0x12e60a983270b62 0x5fc06281dd0979 0x1d944fc818102ff 0x11f425c875713a6) (w 0x1b9c33d821f06aa 0x8bc35a87110d9e 0xd9c143827b0522 0x164c22f846102f2))))))))) (q (q (q (q (q (q (q (q (w 0x24e20bcc5c7036a 0x776155897d1006 0x112440184790951 0x64c22684bf068e) (w 0x119c235875d0e5e 0xaac14687430012 0x1d0c09381790ec2 0x8c60c98230845f)) (q (w 0xd1e11881ad0f19 0x1d821b3c2b11429 0x12e60bc847d88ce 0x87c25ec7db0611) (w 0x1b9c26c822f0e22 0x31416981ad0366 0x11341c684a908f2 0x12e43ae81930892))) (q (q (w 0x49c35a81790ec2 0x8be1b386cf0e86 0x6b40d985cb0dcd 0x11341c684a9018a) (w 0x119c3ae81930892 0x108225fc6b5043e 0x148c28f80f10a56 0x64c22484771346)) (q (w 0x164c16984bc8b27 0x3140d986e7035a 0x1b3c15587110326 0x6cc37384d906ce) (w 0x11341c684a9018a 0x1ad410f81930892 0xaac38884bf0eca 0x49c1b386cf045e)))) (q (q (q (w 0x3160bc87610e86 0x31606284b90eb9 0x221a117c5250fad 0x189c16986e511f2) (w 0x141c25381df08f2 0x1d8c0c4852513ee 0x119c35986cd0c72 0x31415c836702f2)) (q (w 0x1472254c4430632 0xe841cf87470a4a 0x8be15c822e873f 0x1d7c0c987b30891) (w 0xe7c09384a9045e 0x15743ad439f818a 0x19e411983a48953 0x1b343aa89d50dca))) (q (q (w 0x11ac35344b98a1a 0x12a423384b8897b 0xefc1af809306d2 0xd9c13d829109ba) (w 0x119c236872c8973 0x12e625c88090952 0x142c24e838d070e 0xae44fa84090a62)) (q (w 0x10c020816c897f 0xedc50883b106da 0xc6400384b906a6 0x28441b5404386be) (w 0xeac020808907ae 0x10e1af8043075e 0x6cc47683d901cd 0x41c030831704f6))))) (q (q (q (q (w 0x10c029807f0206 0x143400384070fae 0xa8c078829d024e 0xdf424b81df0572) (w 0x1002021c319097e 0x63c253407f8a62 0x8c425340898326 0x6cc45581b304f6)) (q (w 0xde41bd808900d6 0x5b443083a48113 0x87c1a382910ce2 0x22d435584a700a6) (w 0x1b7418b82e10466 0x143418c80070112 0x1a4031837b06f2 0x1cdc1b386c500d6))) (q (q (w 0x101c26882b900fe 0xae403f80430e7e 0x5e41cf82b90f7a 0x14cc0ee4043818a) (w 0xf5c1b44053851a 0x1024285838d070e 0xfb40e084f480c7 0xc5c40483d700c2)) (q (w 0x77c151829d01e2 0xd7c500806306fa 0x14c28682b900fe 0x119c38640638012) (w 0x6cc183823100d3 0x49c387806304f6 0x1c4a031c00900a6 0x240298063045e)))) (q (q (q (w 0x14c4ba870680a7 0x10e0bc80c50086 0x1172029c27f0ffd 0x2142031c3a1073a) (w 0x70a035c8590f2e 0xfcc3ea408984f6 0xacc50a40c5829a 0x5b60a2831c820f)) (q (w 0x23120bcc2d31415 0x98a0d9c23305c2 0x8ec4f641dd811a 0x8be0cc85c883bf) (w 0x151a118c19b0a21 0xacc12a431782aa 0xd4e16a8924868f 0x1cfa1b3c2db0f45))) (q (q (w 0x119c39d406380c6 0xde616587d686db 0x13f21bdc9e70491 0x5cc001439f891e) (w 0xeae1fa85008743 0x13c41cf43ed891a 0xfd6177890e873f 0x14fa200c17104c5)) (q (w 0x228431144a782e2 0x12fe1f185a08973 0xdb2288c1ad03bd 0x1c941eb83690692) (w 0x18c1ce839b08d6 0xdb60af865080c7 0x26d20aac1550269 0xadc285439b830a)))))) (q (q (q (q (q (w 0x14fe2098946873b 0x10ae20384030855 0x1576217837f0861 0xc9a2c9c3d71061) (w 0x189e2648609920a 0x18e637384070d05 0x1b7a328c1811381 0x1182338c4d509a6)) (q (w 0xcac13546ab805a 0xc4c12146c5865a 0x1c1e13d88088627 0x1d32392c85b130d) (w 0x19c426984d100ca 0x11141a183be8e6f 0xdf6031837c8687 0xefa39dc4db0d59))) (q (q (w 0x1d3a39fc0b5069e 0x1a7a3a1c6e709b6 0x9ec306473b8e76 0x1b5426d87088e8f) (w 0x1d8c26b87508f1b 0x1b6031806c8f2f 0x32a3d9c0631005 0x18c41340cb80c6)) (q (w 0x1f6e03188188f7b 0x21a188c0630621 0x18c17e408780c6 0x896031822485fb) (w 0x2402401c06310f9 0x18c03b481980c6 0x209e03188d080ef 0x24e2097c063025d)))) (q (q (q (w 0x18c093484780c6 0x8560318214824f 0x1d1a031c0631075 0xd341be47478e6e) (w 0x131c4e085aa869b 0x20ee26482430302 0x1d1c3a1c5250e85 0x1c54096486184f6)) (q (w 0x21f636c87230c82 0xcfc36b876d0839 0x4942a387df0bba 0xf44490891b0b36) (w 0x12341f487eb10fa 0x13fc240821b08fe 0x5544c0832109fa 0x15bc2f285b50c22))) (q (q (w 0x163c2cb877b0aca 0x1c9a2a3c153098e 0x11222eec6d909b6 0x87c39d887d842a) (w 0x151c121883b0302 0x218413d87370992 0x1c6c4a789629077 0xfa437187390c9e)) (q (w 0x13f427f8489091a 0x131c2da86111302 0x12944f0873e9143 0x1340f781f703b6) (w 0x29409382b50bfe 0x156410385bb022e 0x88410d860b0c2e 0x27cc34f853b042e))))) (q (q (q (q (w 0x12243d081850b56 0x1b5c31a86830dc6 0x27404f84c70db6 0x90c0c08245012e) (w 0x129626488a10ef6 0x22ae26389fd0b55 0x231626389fd09f9 0x1d2c0c287170a75)) (q (w 0x25c04f82430ab2 0x253c32384c9048a 0x1ccc10d822109b6 0x22ac46286170b76) (w 0x22843bd84a509b6 0x9ec3a384dd0a4a 0x1aba252c83b10c2 0x11fc2478449033a))) (q (q (w 0x1b8426d87489077 0x1d1c29584a510c3 0x1d1c296878d04f6 0xb343eb44a584f6) (w 0x1f5e0c087d88e8f 0x22863b084d70e9d 0x1b7a430c3d310c1 0x100c1be48ab89ae)) (q (w 0x23461dc8446918b 0x23e637284db0e99 0xc8226cc4d91155 0x1d6a3e8c1530fa2) (w 0x1d22455c74b09ae 0x1d2a480c75509ae 0x137a482c6e309b6 0x1f5c12144a5894a)))) (q (q (q (w 0x11840de87d88faf 0xd7413d84d911f2 0x241226cc4a507ae 0x177426c88f988da) (w 0x129613d84a507ae 0x136639684d70e4d 0x241638484d70e1d 0x23f2487c40311f9)) (q (w 0x87c4c04939893a 0x14942958756928f 0x25f4433876492fb 0x14d4296875890cf) (w 0x135c241876292fb 0x120c45049a38ea2 0x1cdc25289a30a4a 0x22843a1860c9143))) (q (q (w 0x12944d147438e6e 0x86c4c848a18e6e 0x26040aa848107de 0x16d430884330b36) (w 0x54c2cb877b0bca 0x1f642724991874e 0x6044eac4a51347 0x1c743a689910486)) (q (w 0xf243a184c90ca6 0x120c40484d909ca 0x1a143134991894a 0x135c4ea8181033a) (w 0x54c450852d1322 0x189c23688aa8c4f 0x1294241880909b2 0x2284241852b1202))))))) (q (q (q (q (q (q (w 0x120c48244d9894a 0x129445084d90a5a 0x13942a387d68907 0x129424187430992) (w 0x23e42ee44d98e6e 0x120c26c84a51012 0x151e43084e489b3 0x17763af852b0ea5)) (q (w 0x136425284830a8d 0x1834296878c89b3 0x120e39b84d90906 0x138226cc97d13e1) (w 0x2062241c4a50906 0x131c2b844a5904e 0xd2c05a83be898f 0x189e1a583be8a8f))) (q (q (w 0x1cfa0ddc1bb11d9 0x14a44164737880a 0x100c24e85048a53 0x1d0e251837c8e7f) (w 0x1cfc3be849706f9 0x1f5e0c087848e7f 0x127624b849d06f9 0x126c1be48278fd6)) (q (w 0x22ae031850a9143 0x9d4097802d12d1 0x23e61cd8242825f 0x102625184090a15) (w 0x19ca458c8b106fa 0x9f4480c67d09a6 0x134c3a6427d8906 0x2402268c79709a2)))) (q (q (q (w 0x9f613e87cd0906 0x11823cbc4d30e9d 0x18321efc9ad07be 0x9f613e860d8ce2) (w 0x19e2291c4210a45 0x16ba26bc67309ae 0x19c60dc846110b6 0x214014831104d1)) (q (w 0x16641218181038e 0x6e426484c70c2e 0x19c433b85bd0cf6 0x216241827b1102) (w 0x21604281b907bd 0x214241899509ad 0x186c262408584fa 0x199426d8672838f))) (q (q (w 0x9f64fb837c84d3 0x9a2188c2b70a0d 0xc7a134c4831022 0x9a21efc2dd0436) (w 0xb540524085810a 0x120e3cb876484d3 0x131e3b284d50dcd 0x1b2264c27710dd)) (q (w 0x113a26bc16702b6 0x113a0d4c3510352 0x101c4cb461b8932 0x1ad416086988ce3) (w 0x2144d486d08f2f 0x241620288ee9203 0x1742048c11d0121 0x29208ec195034a))))) (q (q (q (q (w 0x13ac22d497d856a 0x24940d588f09323 0x13ac4e3499785b6 0xdee1bd82429353) (w 0x160a46bc39511ad 0xadc2ba45bf8b7e 0x48609083c2938f 0x10f416b893703a1)) (q (w 0x81c2a982970532 0x104c0a6845a83a3 0x9c1e3429989d6 0xd5c1e0443d8046) (w 0x1594453874f0e5e 0x24c12b43c18f86 0x6440cf85f888b7 0x6440cf87ec926f))) (q (q (w 0x29e053860493ab 0x27860c8819f0c09 0xc824f3c4670e95 0xd2c00f4427884e) (w 0x1ee03d843093db 0x94a4f8c79508a1 0x123c28049f98566 0x28463b487de93fb)) (q (w 0xfcc4f5455d8aba 0x1aec47886c6942f 0x286625585168d77 0x16ca50dc7f70491) (w 0x11ac34548e991d2 0x90a50fc697143b 0x16cc3e187751096 0x1aca510c3210b62)))) (q (q (q (w 0x20043664a23897a 0xdae1a4836a944b 0x1d4a513c0630621 0x279c3a64a2988ce) (w 0xb8416d86d293cf 0x1ee03c807a9457 0x28b6011802504b9 0xc820a1c143062d)) (q (w 0x4c4079431793fe 0x28be29f849093ff 0x2372518c4970891 0x19c246ec5b10f86) (w 0x27fc151467180c6 0x76c1be42a3853a 0xad4005829d0e6e 0x160428b49ff824e))) (q (q (w 0x28ce3c487c30612 0xd8a49cc4971271 0x1e0a1b1c4130796 0x60c1214a358f3a) (w 0x64c2ff4a378c56 0x277611189dc9473 0x28e251dc1b508c1 0x109c4534a398346)) (q (w 0x182c30b87c30b76 0x9e406c837a884f 0x11ac36c40d98ab2 0x1c9a51ec6e506f7) (w 0x1e8251fc74d08d6 0x64c30249e393c6 0x362520c7f30346 0xf7c03c8a43827a)))))) (q (q (q (q (q (w 0x6ca522c31f0642 0x1e243e1855308b2 0x144a22cc23305c2 0x1f0c0d985538b02) (w 0x11620d9c2e10f12 0x7e4253445989d6 0xc7c190830900f2 0x1a6c33886b680f3)) (q (w 0x2b605685d0894f 0x4c248808d00f1 0x2a6054856680f3 0x1f0c425411d823a) (w 0x128c28545678b62 0x2260dc8088948f 0xf9c28786f50a15 0x10ce1d480730866))) (q (q (w 0x221a287c0c7145d 0x71203cc78300f2 0x384018c1ad0062 0x16d43c4856d04be) (w 0x1cc06f41c58b62 0x1bd625685c484bf 0x952524c48d0731 0xa1c12a4a4b84e6)) (q (w 0xb2c50a8922949b 0x1bca491c2cb149a 0x3c01b46f38322 0x127e24f844a801f) (w 0xd0419e84450e35 0x11161388812867b 0x237c015801b0ee1 0x18123b8ca4b04e6)))) (q (q (q (w 0xa72376ca150dda 0x1dc605282b30ee2 0x26ea409c7b71095 0xb84373484b8562) (w 0x292e2f2891a9377 0x1e243e1855303bd 0x293e47583208aa7 0x6640c8819f0c5d)) (q (w 0x2a60cc80a894a3 0x225201fc03f01cd 0x1fe2073c14f006a 0x294e0938113009a) (w 0x12cc08d822102ad 0x144c453831f0642 0x182c30b87c30b76 0x31c356411b89d6))) (q (q (w 0xa540bb81b094ab 0x295e0c589b482ef 0x225a497c13f125d 0x86c5214a59834a) (w 0x166418f83210442 0x24bc09a4a438b76 0x26b209ac62b136a 0x290c08d4a5b87b6)) (q (w 0x1894335866505c2 0x182c3e189150c2e 0x46e275848910a2 0x1f0c12e84650a25) (w 0xa1c3314a5d8f12 0x6243564a5f8522 0xa1c0d0872494c3 0x87c3e983148e4b))))) (q (q (q (q (w 0x2a614280a88fa7 0x16ec28984c1063d 0xa1630586170f86 0xc960a782210649) (w 0xc9a09ac2370269 0xaec11741498292 0x14e15f8052845f 0x124211bc0850611)) (q (w 0xaf44394309810a 0x9e01388d68923 0x2672204c2cd0811 0xa1c42544c1810a) (w 0x22c615c88b09097 0x130a324c0850c91 0x134c22c44c3810a 0x235e15a8a5288b3))) (q (q (w 0x22624cec4d31351 0x2140d94899810a 0x26a60428a328367 0x1572519c4d514b9) (w 0x5dc0ef455d9236 0x9820bbc23b09ee 0x6c4ef4a538996 0xacc4fc8347053a)) (q (w 0x277e16982e11456 0x1dc616982db0ee1 0x1e243e1894b10fd 0x15fc0bb494b89aa) (w 0x15fe138887082ef 0x3b248fc767123d 0x11ac33640ed8702 0x20dc33b4a5d87ae)))) (q (q (q (w 0x1942358678906f 0x298e3e788090cda 0xb1c330880d106d 0x197c3ca80b7149a) (w 0x19cc505899d0c3a 0xf4c33a83d70cda 0x1bce37989f8906f 0x197c37989970ccd)) (q (w 0x19cc41b867b1246 0x199417083d30cea 0x1b62379ca6309ca 0x277c4dd483788da) (w 0x1bce40886f29247 0x1bca4cec3b70899 0x101c45546f3850e 0x4a609480cc9377))) (q (q (w 0x14124efc0b50c01 0x11a4336449d893a 0x1ee433c4a6387ae 0x298e1eb835d14c6) (w 0x16ec2cc85a300f1 0x28bc50580c90c46 0x19ac312866505c2 0x1e633180850cde)) (q (w 0x220433b885b0c01 0x1e4064c27b14c6 0xf4c33a86730792 0xf5c236866c94c7) (w 0x118447a866094cb 0xd7452e8679102a 0x19dc064866507ae 0x198c531867b14ca)))))))) (q (q (q (q (q (q (q (w 0x46e042811a8193 0x213c2dd84290641 0x1e450584270c46 0x1994170811b0ce6) (w 0x198c0648085135a 0x221c328885080f3 0x19e208dc58f0c16 0x116411b85130b02)) (q (w 0x19cc08d87890f86 0x19dc4d6866505c2 0x198c04284eb00f2 0x19c433040798192) (w 0x16c452287670cbe 0x19ac31289a90b1e 0x26b433282e10cde 0x137c29886750826))) (q (q (w 0x19cc33d84670cf2 0x198c06480790cee 0x1d9c33042378de6 0x188c1a485bb093e) (w 0x19d423588530cda 0x26b433282e112de 0x286422f44278ce6 0x16c420981ad0f86)) (q (w 0x87c3b386750b96 0x205426f86610a62 0x8dc33984270cf2 0x19ec4d6866505c2) (w 0x1bcc33180c900f2 0x3263fb888680f3 0x1f0c10142378ece 0x109e29889068407)))) (q (q (q (w 0x2142214c4770891 0x204403c44599082 0x252c232825c80f3 0x24ba232c0c70f12) (w 0x122403587990436 0xf441e7874880d7 0x194650587268b03 0x1bce23380650e59)) (q (w 0x31c3c047f788da 0x1ae4364878185c2 0xf4c3b948418d8e 0x241e305857091eb) (w 0x1b3417080c71466 0x13ac47a86c70d72 0x286629b878e9353 0x26a442083190a1a))) (q (q (w 0x1fdc03c835d08ce 0x44404388b28fef 0x2d40cd804d11ae 0xf4c1fe89ff0ff2) (w 0x183a043c1270c66 0x159406a48b38f6e 0x146c03285df0eb6 0x35620983cf09a6)) (q (w 0x21cc15883670149 0x134c39580d50d2a 0x23d43a98413050e 0x1e8a06ac74b00f2) (w 0x134c28680d5139a 0x1e447a87530826 0x3563fb86cb0e96 0x354397846d0eb9))))) (q (q (q (q (w 0x27450d832081ab 0x239c21e4367828a 0x2d4302443d9242 0x1fde0428a028a37) (w 0x21ce37189cd0276 0x63246bc4670e99 0x21441f081c90472 0x16cc3ba8795048a)) (q (w 0x6240a2809d0642 0x1cb211cc1850316 0x9ec43848e788ce 0x18840a98a4a9353) (w 0x188627589150e6a 0x37c06d807b001d 0x16cc2b585e11302 0x18ac2fe400f82a6))) (q (q (w 0x1e544db88e10316 0x1cb405e843b001e 0xb94171887104d6 0xf3420987f705a6) (w 0x1904393872904f6 0x26bc23687230e2a 0x3542758079010a 0x1ee170813a801f)) (q (w 0x1c8c38a87270db2 0x1fda21dc42308da 0x1c9c36c872905c2 0x1e4007843b08da) (w 0x21c4254400f81aa 0x26bc3a987f705a6 0x21cc03c874b04f6 0x3c38d87390e96)))) (q (q (q (w 0x3e06a80790a1a 0x185c13c85991371 0x29221dc80d043a 0x17f616982db13fe) (w 0x1d3a439c0b50225 0x21fc3a748e1818e 0x8cc443858f0f12 0x1e44d786e705c2)) (q (w 0x1b9c032847c936f 0x27418b447d85c2 0x16c41904317828a 0x44c3c481391407) (w 0x1d3c05a804d10fe 0xff409382b50c06 0x286e11983170d32 0x1e423e89af0dce))) (q (q (w 0x1d744db81890d6a 0x16c223ec00f01aa 0x1d3c25983df1296 0x195c38f8741136a) (w 0x244444244b385b6 0x163c3c487c30612 0x80409f814f0966 0x1d0404283170caf)) (q (w 0x26bc37382db0e3e 0x62c0c2847d014a 0x3543ae8079136e 0x14dc4c4447d801e) (w 0x1e7a442c3190a1a 0x143a4a5c2e10192 0xb843a7850f810a 0x1d5c1e888850dce)))))) (q (q (q (q (q (w 0x354007847d0e5e 0x514501400f80f2 0x11f626a855281ab 0x1a7434082b5010d) (w 0x2164190821f028a 0x236431185bb010f 0xf122a9c2e109d6 0x154c35c43c5818e)) (q (w 0x21a442c3d3135a 0x23dc3fc408785c2 0x16c43e185130956 0x2214366885b010e) (w 0x1ae426a82e109d6 0x221647a83d3135a 0x27ea467c23b119d 0x13ac467859f0c3e))) (q (q (w 0x21f60ce887c935f 0x16c442c821f0d3a 0x23d435c89af08fa 0x26b444280a51456) (w 0xf4c275800f00f2 0x17f62fe869e88fb 0x47c1f2809701d9 0x229c3cd88511016)) (q (w 0x1f0c3ba8795052e 0x13ac2d885b3040e 0x3b611a82db010a 0xf960a2809d11f5) (w 0x106242cc2e11479 0x1b7c09f85a1079e 0x1b6436d86d70c6a 0x46c190831f10a2)))) (q (q (q (w 0x18743e185bb0f2a 0x106627588d90c46 0x1cf438e813b0e99 0x1e442c84190dca) (w 0x4ec34844198846 0x4ee34186890d1a 0xf4c4d6841908f9 0x28ec2ff4419801e)) (q (w 0x21640d9811a90b3 0xf4c4d684eb06ba 0x3c23e841910b6 0x16041e687268237) (w 0x3b20d9c5810e52 0x21427585b11226 0x1812076c3e5046a 0xef407e43e590b6))) (q (q (w 0x2a1dec9ad0342 0x2204015841990b6 0x293a23ec27b019e 0x68414382530562) (w 0x6b413285b08b03 0x1ec36487250b02 0x1d2437082e1018e 0x183431080cf0e32)) (q (w 0x4aa132c1b30a1a 0x1b1c17084131166 0x1b92095c4eb0d72 0x1b6442d846b10b2) (w 0x22161ae82e10b03 0x25c29e84711385 0xe9400981710a26 0x1e6444c87c30f2a))))) (q (q (q (q (w 0x16c42d982331296 0x1e7c36f87170c8e 0x143430684eb0fee 0x1e66442847182a6) (w 0x9943cc8a190255 0x14340d9860d0c42 0x1aea132c31908fa 0x1e7c2d880ed0f86)) (q (w 0x13441de862107ca 0x26b409988810792 0x143418c898904f6 0x3b616d8265019e) (w 0x16c448187cb0d25 0x1b243c481a1050e 0x1b8411d807b10fe 0x4ce16d87190e92))) (q (q (w 0x1e2436f85110e49 0x11c42d884130256 0x1884099879f0f46 0x33c28681b30c1a) (w 0x99405280ed05b6 0x3b600780790236 0xa1c36788c90611 0x143426380c709ca)) (q (w 0xf4c4d686e705c2 0x46e39783cf06ae 0x84c22e81bd0851 0x4ce1e984e508c2) (w 0x1d3c099811b0ec1 0x3c03c850d06ba 0x16c43cf411b81da 0x11ac39742658782)))) (q (q (q (w 0x37c1b284308783 0x174c2b2854f0bbe 0xb4c13580bd078e 0xd5c20983d102a6) (w 0x9ec3dc876104ca 0x104c1ae872f07a2 0x143424187570e9e 0x1c940d6825c84cb)) (q (w 0x143c06386cf0a7e 0x1d3c13286e705c2 0xf44067850d0906 0x3b408d872f0eae) (w 0x24ba007c079001e 0x16ec2cc83271372 0x20340c486170876 0xd9a076c2e305ca))) (q (q (w 0x121c1bb411b8472 0xd5e1f48265892a 0x124c23c817d04dd 0xae440e850b053a) (w 0x3620bec8b1080e 0x17a42dd859902aa 0x1dc4491426f8b36 0x28921b2c4f9050e)) (q (w 0xf9635c827b10e2 0x1c6c39c80c10e95 0x36c0c48183006a 0x30604e87c701c2) (w 0x10a63418065143d 0x442da856d0181 0x288a060c21f064e 0x9ac249829f056e))))))) (q (q (q (q (q (q (w 0x9ba218c27b00ca 0x18d436f86e10826 0x10c437186db0dae 0x23ac0d980cf0182) (w 0xb94298826f8852 0xb841b283e505c6 0x514060443b85a6 0x1b7c341869f079e)) (q (w 0x13a4284827b056e 0x10ec13783d307f6 0xd941f282e305ca 0x23e2060c2d305c2) (w 0x16ec2cc8155026a 0x17fc2cd800d0bd2 0x1b8402181530826 0x1b6c36b86350dbe))) (q (q (w 0x1fc0be81b30dc6 0x13e406780c10572 0xd941f282e305ca 0x1b62006c2d305c2) (w 0xb84006872b0de6 0x87c0c487c6801b 0x306298873e80ff 0x28c209ac971001d)) (q (w 0x15ac0f087751356 0x79404e80db054a 0xf2421480bd0926 0x9ac06088eb0862) (w 0x5f42ea8307135a 0x3061f280cf04f6 0xd94060835d0b01 0xb6c17080a5001a)))) (q (q (q (w 0x36007807905a6 0x30636389550d91 0x27449285670749 0xb2c12c417d8826) (w 0x12e447841e1816e 0x104c3e8426f82a6 0x234428242a5874e 0xfc437a851286cb)) (q (w 0x188c20884cb0c56 0x1f441d2818b0bd2 0x54c04e83671486 0x27426143a5810a) (w 0xa1c4b543e5828a 0x24dc15285c28823 0x41c4fc819f13c2 0x41e20881b3050e))) (q (q (w 0x1ee4218c46d0951 0x247c376443b86ba 0x11942d888630d26 0x293223ec7490dc2) (w 0x8043504483816e 0x1d2a243c153050e 0x11f4243899708da 0x10441ae843b0862)) (q (w 0x10ee49386d88863 0x1114353821f0645 0x54c31185bb0876 0x10c4393872911e2) (w 0x3403c8107014a 0xd1a083c00f0822 0x287a191c2b30fc6 0x77c3c485b110c6))))) (q (q (q (q (w 0x2941de8213147a 0x6b451889f903c2 0xd7408387250342 0x3403c80cf0a1a) (w 0x1b92083c00f050e 0x142a0f0c6e308ce 0x12a21a3c4091142 0x119c3aa441191ae)) (q (w 0x6cc20882a50863 0x104625488e70952 0x1b04393850f0e51 0x146422e443b8366) (w 0x1a4420382b90a16 0x1d2436383a7074a 0x1ccc38b86470e96 0x126c10943a58a1a))) (q (q (w 0x101c15c86af0a16 0xc5c2d886930ece 0x143436486e108ca 0xe9603283a5054a) (w 0xe9421dc43b0db1 0x6cc1ae841100ca 0x1b840be8682874b 0x1a420bec6b90dbe)) (q (w 0x1a4a208c6c7062e 0x1044063850f07ca 0x1f94060444582fa 0x1b0436481530d76) (w 0x1ee43aa447d8366 0x121e1ae875308ce 0x144c3a684ab08c5 0x16c43e1890d11e2)))) (q (q (q (w 0x24041ae84870f3e 0x22fa231c4f70a1a 0x163c2d8888707be 0x4fc0a78097013e) (w 0x80432484311466 0x1d243a986e1018e 0x80446e443189ee 0x3dc21881530f3e)) (q (w 0x6cc1ae847d088a 0xe94052846309ee 0x340078079026a 0xee44e34201820e) (w 0x11ac3aa43a5893e 0x166c39644318e52 0x10c40a9841310a6 0x16c42dc87c30bca))) (q (q (w 0x288c51f84638ece 0xd743dc89ad074a 0x177c06043a58366 0x1ae4512815308ca) (w 0x6cc1ae86c70d92 0x6b42e540c18876 0x205451f868508c2 0x11961ae83190dbe)) (q (w 0x6744e38a310855 0x143c06386af07ca 0x11940d98a3d08c6 0x60411b86ae87cb) (w 0x84c42c8a310a1e 0x14341f2881510b6 0x30423281b306ba 0x6ac48640c1874a)))))) (q (q (q (q (q (w 0x6ae3a4874d0f3e 0xb3421489970861 0x288c24f83b90aea 0x1ee44d681ab08c6) (w 0xe960d9835d04b6 0x6ac0a9897b1131 0x1aba0d5c7490dbe 0x1e242d88767102a)) (q (w 0xa9411a86e110fe 0x11f41d2843b0356 0x29406081b306ba 0x1e410081350182) (w 0x36083800d001e 0x3e37083170d25 0x14fc43f88130c1d 0x41e0c48a208183))) (q (q (w 0x242a09ac2db04dd 0x2920d5c00d050e 0x21c1ef806b02ee 0x296c23386b905c2) (w 0x185c3c482070b76 0x3403c85710c16 0x1b2c27586310d86 0x64c2d7406b8d9e)) (q (w 0x21e3f981330346 0x188c05285a3119d 0x21c36689fb0aa6 0x143452d86b905c2) (w 0x1b3c275800d00f2 0x3421381ab00d6 0xb9411080d88267 0x51408d83271332)))) (q (q (q (w 0x15c430b85990b76 0xa142b8411b89d6 0x24bc4d089b882ef 0x1a7a0d5c21f064e) (w 0x46c0768683056a 0x273436d86350dae 0x1ab2100c50d05c2 0x9be34f86a500f6)) (q (w 0x1b8c36b86350471 0xad409d831706ce 0x1e542b8413b84de 0x245439c861d0473) (w 0x1f4c09d428589d6 0x4ee04282850402 0x806275808502ed 0x1b8c3a5871b00f5))) (q (q (w 0x4ec5158201054b 0x4cc0428423050a 0x4ee0068a5b00f2 0x286c18b86570149) (w 0x1c7c3a08079010a 0x3452d86e705c2 0x62435a81850316 0x4ec3ae8133136e)) (q (w 0x8063fa826e8277 0xb8c31a86d70356 0x296c211807905c2 0x245430b85990b76) (w 0x4ec22c860b0f86 0x4cc04284eb001a 0x6ac3e982008357 0x245452d80790846))))) (q (q (q (q (w 0x4ec22c860b0f86 0x4cc04284eb001a 0x216c021800a8357 0x80450d82d08403) (w 0x296c37382e100f2 0x4cc120813b0cb2 0x6ae0d58319001a 0x4ec0d587f5059d)) (q (w 0x4cc120800d0632 0x4ce00683db12de 0xc6429b89610019 0x21fa09dc50d0266) (w 0x16cc3c487950af2 0x1ec37041ab8b62 0x8063a487190e6a 0x9be26f85030fd5))) (q (q (w 0x32142c7070019 0xb3434942cf845a 0x1e0c0c4809d0d5e 0xf5c13742d1910e) (w 0xb44322830884df 0x1b843a982e1018e 0xb3453042d18e92 0x1b7c17084111296)) (q (w 0x3bc07d42db8e96 0x402385730ed2 0xdc2ac854d0bca 0x1f1c12480750b2e) (w 0xb94171809d10ee 0x1a7c22286830312 0x1b8c36d82b70572 0x104c3c080a5087a)))) (q (w 0x54c16d8135079a 0xb3c420826f05a2 0x1e428682850c1a 0x4ec099800d06c2) (w 0x3 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,12684615745),(1,2150098839976533167854894152990724),(6,13422813249),(7,554652149480459361082153541657),(8,26598766346968594762637317),(10,900826040628535448),(11,71335072866874920239603864),(19,3763460089245669244944),(21,12349530247),(24,96768029417481),(27,23576710020813959689478148),(31,7969822190145161560209),(33,102815277228156),(34,900803498022609028),(40,465518653890705178656339263620),(41,139101174407331),(45,14942214005766452543494),(47,103366643687583),(49,16980484269),(50,1892535),(52,125357211312192),(53,76170739364428130290245684),(54,95668115996806),(57,12986944728738331500553),(59,869290396399935622),(60,8523358232),(61,21104029971996780498509910265458761753),(62,128451320029296518781566984),(63,3726535066005186781209),(66,974901),(67,1144041314314887369),(68,127005875372196),(69,7674638256168252833925),(72,3501383072076922303766703468608220092350824471),(81,163418362088262686699541282820),(82,1523770),(83,8264871014483444801632),(84,99517413433497),(86,9371761230047717007486),(96,21103887997607551004601484202651885590),(98,4612172460517820334109),(100,176475307679780),(101,855784544783171718),(102,10604445847),(105,19647332203721133792616457),(106,1855518784765534233),(107,982954919004746136508650536964),(108,51177326554227825285614408649511403526),(115,26599061548916969174122513),(117,85837127659277656353087508),(118,172884213631987387314530038829092002013190),(126,100617461989524),(131,314467298823712513132631269408),(138,15034212503),(139,96725650673923516201844767),(141,21104029984373460365543212131335479302),(142,76773578762594728556044414),(144,103367511432038939214995487),(147,102815948365981),(148,10805772439),(149,450664580647797076382466867225),(150,517249968874847473924858459855352206852102),(151,106115422937245),(161,123616244075262640916799494),(164,1441187618107924497),(170,175928370536465),(171,1947304454500553425822304321011718),(174,175926222757905),(182,26296534919090384597655577),(187,38388007008286936188592190),(188,14094172729670302965847),(190,4543710415799691892186448776314905),(191,9372022452570872381603),(198,1393944955634238029669111417706056277599240196),(203,125906229436550),(212,129757741424773),(213,97020909124471417293168665),(216,1324114368627269666),(217,123158724812825),(219,7121289991998451941527),(221,1040432681274597528),(226,436951805468999610682977854482393227010068),(227,111230584243927054073593904),(228,208915598630941),(230,6936768500367971164203),(232,309054435489309509357263969192755336566393591541399558),(236,1058441031329284259),(238,93696104699460626340290579),(239,1396185707433091110),(240,126459139506230),(246,11437373172956055117849),(250,9335110950025413558412),(256,554652148410678826238824849433),(257,15237582629114894598191),(258,128452426897000134244384806),(259,3383611),(260,131407344877745),(261,12550840493),(265,139653682094278),(266,15906676909),(274,58337570675921678262050950),(275,1630392),(278,1646773),(279,106115020202132),(280,8707709976289488380037),(283,2398355982999265583140),(284,229256563998821),(291,11363649242107861958661),(302,1396149973036613654),(303,7140101456227307312058351917121553),(306,123315045777652445849600045),(307,11437553315291882373142),(308,102258943975479),(316,14610172612439680614406),(318,140204713001148),(322,12281962561),(332,38388006895680451890389021),(337,103366643761308),(338,37886689592892519581906409795264880665),(359,12147744833),(377,2555776747748960717202868393869318),(379,7121289991997915218074),(382,869299743725060230),(384,1148557009173881015),(387,102816686727343),(388,1396149973036736534),(392,1153060608666984621),(393,4686035995256739479588),(394,208915733127213),(395,2398355982999265452057),(398,26296534919090384597680153),(401,9445872495754577641653),(402,1441187619047415825),(414,1603406818917769252),(417,881479806860929592300569116708),(419,1139531664621674653),(422,15705350341),(425,11806353092076055748637),(427,1010196855010560369844457848877),(428,179226167279687),(429,179227241021511),(430,1638599),(431,1884359),(433,12987079838376689066057),(434,1153060608667328729),(437,1031443075414147208),(438,7121298999746791448729),(439,1013424278858137736),(443,15053020595190753755202),(444,140754468380829),(445,109963377434678),(446,1917132),(453,140754468577477),(456,14056855883913974325280),(457,262472608100405034160608231430),(460,314470320990737138909272211462),(461,3434452247611263752108058764759410025710010372),(462,1139540462862295213),(463,208915598368813),(464,2150098839976533167856543420432388),(469,1711436585125912605),(470,114912656949392),(471,130307161989264),(478,15369429173),(480,138551887888487),(482,124825944703176458405077017),(495,175926222970927),(496,208915598762085),(502,208915598516253),(504,12986944725439058542621),(506,519972560624343499848986184133241045385222),(507,262472305979671133941301526556),(512,93696104699460626273296406),(516,139101979648157),(519,208915598762029),(520,54407417654154616484847641),(523,108312969625734),(524,15369257094),(525,2089185),(526,12913288357382577635358),(528,15034212510),(537,4103816276142908113568669264760117533046087689),(544,127008962298021),(549,129757741613229),(552,1711437685778554909),(556,1711493765972091005),(557,101167217803285),(568,3691713022417093386372194698174489),(572,1067482317055295675),(576,25502392427),(577,12617949341),(578,84628054328772927114387461),(584,106115221594269),(585,10403119255),(590,140754468774108),(592,125907840114852),(594,633883637721715641269183815814),(595,1144053402029096988),(596,126459139653732),(601,28136716585398942782210889952394891547554529542148),(602,13503584176538450182190),(605,131407344877742),(606,109962706346028),(607,20771398447066532342024390612902699014),(608,2398342472200383283220),(609,217896187293811511616619069460),(612,16980123831),(615,1544801750317023282),(619,869290396399902854),(620,141295700672576),(627,1843393),(634,8265114233055598477448),(647,314466089676631048810878378009),(651,1720444884026638398),(652,1144045712897966267),(653,1008895387510153312),(657,1148548761897123998),(660,140204712665245),(668,247607956756579826726766428164),(669,14499438098204019703812),(670,14647012050793696116740),(672,15237560108913170620451),(673,1896082521251921970),(674,15089733908562725355524),(675,990910678767476869),(676,101167217746054),(677,106692057435979169445494806),(678,3514653),(679,3547417),(680,15237708729900702588978),(682,3350797),(683,15101075639),(684,14462598659850004201478),(685,3481969),(686,32154218092820564902849630935278565915110611746822),(687,14093884498194169970782),(688,17114341560),(689,14499618272979467206722),(690,3383639),(694,3449113),(695,3514649),(696,208915598884965),(699,169882935853115),(701,8707894630471481794700),(702,119697676230353639839383581),(703,127006345191605),(706,3219755),(707,2251510887994791519974630409420804),(708,3416365),(709,3481901),(710,3252551),(712,2398342471100536193044),(713,125908846977172),(716,3547445),(717,12986944728738331959328),(719,3449143),(720,2535571098588731946571302363709446),(721,3547447),(722,3547451),(724,14056968457410037825562),(725,37783433354953237272592409),(726,3350847),(727,13355991172),(733,3547457),(734,17114833080),(735,2679079),(736,15705145479),(737,109962035494984),(738,14610298737421724516418),(739,127006143783075),(740,869298094323564692),(742,1157548257858814016),(743,7010609527555322273949),(744,139648849444990),(749,125355198283876),(750,1157550457016320096),(754,3514721),(755,89070911914012),(758,3416421),(759,3481957),(761,1396215947962236935),(762,1720444883556589623),(763,126454709911654),(764,10872717398),(765,17181450393),(766,4381451132018343409271509858304044),(767,100066430844982),(768,89070643478552),(769,138549337817212),(770,123156175028320),(771,93697912764126968506892313),(772,2398315447853504561184),(774,17047142519),(777,1062948479716589620),(780,129757741351061),(781,1058471819668201636),(787,990910678767403141),(789,14647012061241271173124),(791,94568872706092),(796,995395581528948764),(797,1157519670690938924),(801,1148520721598988442),(804,279253417023684628),(808,115459795042852448668024894),(814,12949965645805820968966),(824,16979959965),(839,5756068766866727477272),(853,15503769735),(866,1157531219388539030),(878,128656552149046),(888,139650124783742),(894,9334921798841802350744),(899,1646775),(923,118761014403205),(925,100067101827116),(929,139104127631533),(931,140754468315293),(947,175926223028269),(948,106389051204313617468227613),(949,12618009843965538787359),(950,12618009843414642122777),(951,101167217672326),(953,1769653),(954,3416373),(955,15237542063728671211542),(956,208915598770235),(957,3449141),(958,140754468831457),(959,2150158270771006118228631549427716),(961,169328482099220),(962,169328750534692),(963,2629913),(964,3383607),(965,2629943),(966,105565331054656),(967,2097333),(968,17181368501),(969,2097305),(970,3416445),(971,9298028311789867204636),(973,169328750534676),(974,3121461),(975,1441205211435089945),(976,1387164214124494893),(977,314474553264218049226805329945),(978,103366241058973),(979,101167217803417),(980,15369576582),(981,3121467),(982,1153061707239137463),(983,11400484171913575448596),(984,37782916796574630708224025),(985,869299743993495686),(986,3449175),(987,3137879),(988,15503769783),(989,3137847),(990,1148524020670529670),(991,106390158035981836896362528),(992,15237542081323072151574),(993,3383679),(994,1139516820946329748),(995,2398315446753187569689),(996,3121505),(998,1507481),(999,1482905),(1002,4612172457769041264672),(1003,169335864123445),(1004,15369707684),(1005,1148522920890466438),(1006,4612172460518357049369),(1007,2150158270771006118235229424582662),(1008,115457101795695840444506167),(1009,1153060607391924373),(1011,1157524068602740788),(1012,1153060607593291957),(1013,15839568073),(1014,105563988983872),(1015,139102718009528),(1016,1031430429889437869),(1017,15369576612),(1018,15369576621),(1020,98966919217204),(1021,101167217877140),(1022,1646745),(1023,103366442524835),(1024,109963243216948),(1025,869292046472691846),(1026,1387138925356941332),(1027,12617996333166656675862),(1028,1646776),(1029,208915598639163),(1031,101167217713286),(1032,153),(1035,1139510223138218132),(1036,77378373745326065938858118),(1037,100617461989533),(1039,17114833112),(1040,99516675170438),(1041,869297544769233046),(1042,1646785),(1043,16980418761),(1044,3137917),(1045,4686036004055584038967),(1046,140754468479133),(1047,52178486787628681143596889899664859186),(1048,1031445275444060308),(1049,1148520721666203798),(1050,140754468429981),(1051,109963377418294),(1052,140204712886460),(1053,1031447468359655520),(1054,125906699329684),(1055,11585104753182225391642),(1057,16980123801),(1058,1396185707433091094),(1059,77378373754336014710841478),(1060,725165861937872960),(1061,1135009922582552700),(1062,11585127269531094761514),(1063,208915733127260),(1064,208915733127276),(1065,14093884486098132590654),(1066,3121463),(1067,15839568035),(1069,1876101),(1070,562985691509088301),(1071,217897094246408121622296969236),(1072,119309226401888),(1073,1441187619047448601),(1074,12986944727638820331552),(1075,141295700901984),(1076,106115490029732),(1077,125907034931381),(1078,16980123829),(1079,16980123832),(1080,127006345199799),(1081,8117414157133615825029),(1082,103366442524825),(1084,12986944727637813362713),(1085,106389051208817216625811481),(1086,1876141),(1087,11437373172956055093273),(1088,101167352012952),(1089,101167217877149),(1091,169328482099236),(1092,7121271974300132548756),(1093,93701122533612496628408345),(1094,26296534919090384396353561),(1095,11437512780696078565398),(1096,15839568089),(1097,26598323611591230288461832),(1098,26598766324441800062976008),(1099,842272647731773588),(1101,26296534932601183614009369),(1102,684600475647549464),(1103,1711436584387567645),(1104,139104127385773),(1105,12148048020),(1106,103366241058964),(1108,103367511445551387431854150),(1109,139102986404013),(1110,6936818041613744103564),(1111,131403183644834),(1114,855787295844180131),(1115,11437733491712570310678),(1116,103367511432038939214929945),(1117,1148548761762881719),(1118,15975276702193544249352),(1119,37887541377321827859103476480848560132),(1120,56523776100114064710279313),(1121,140203505017030),(1122,16980459741),(1123,33249444896445932046254112),(1125,141304223498304),(1126,815240603197677592),(1129,846777897163530403),(1130,141304223744064),(1133,1153060608666935469),(1135,103366375415972),(1136,1134975279509479447),(1137,14497013941),(1138,14093884482798926413883),(1140,176480005619757),(1141,1008892082800304153),(1142,101167352037528),(1143,128656552132660),(1145,15503769711),(1147,15973802147),(1150,128656552230976),(1151,17181450423),(1154,1053963820920447028),(1155,226507784929381),(1156,1135006622973657132),(1159,1139539363417817152),(1160,1720444884563222575),(1161,1860053724232704050),(1162,1720444884832141391),(1163,84628312650750550461325332),(1164,1441187618846138393),(1165,1585320401054588960),(1166,15827743316089602965536),(1168,1261056276323049479),(1170,1441205211435089949),(1171,4685909891718796730393),(1172,9335119966570986971188),(1173,104465954168855),(1174,138554170245244),(1175,119686534126683053747281926),(1176,564532698138107373520033136656),(1177,103366442524805),(1178,1441187618107891729),(1180,1139541013222129728),(1181,7379512870086816366620),(1182,100063947628598),(1183,2810167),(1184,4612235516959112183844),(1185,14093884496544365551703),(1186,7121294495048188510236),(1187,1441205211434950681),(1188,14499438109751106387972),(1189,38386973733878991855845401),(1190,1387137825643929625),(1191,1441205211435032607),(1192,140751985451191),(1193,1135009372893569078),(1195,140204712853688),(1196,16980385980),(1197,15369412756),(1198,84628386433217747979804692),(1199,100617461981336),(1200,2097353),(1201,63140865323836744350787136037151031302),(1202,292182262275129476396125175828),(1203,17181712568),(1204,869297544769233062),(1206,2097377),(1208,2072801),(1209,2097345),(1210,2072769),(1211,16980189377),(1212,17114341529),(1214,103915459944506),(1215,9408915966561109942463),(1216,1441205211434975257),(1217,13490364569),(1218,5192928279889528504252182466789408),(1219,7379526383085729022084),(1220,2097335),(1221,140754603065568),(1222,17181515960),(1223,1153060608599883949),(1224,38388006895683750492110877),(1225,1507417),(1226,1499289),(1229,15839568045),(1230,15369273493),(1231,208915733127269),(1233,15369437348),(1234,1139531664621289536),(1235,11364225794680527855669),(1236,15503704247),(1238,1769655),(1240,140754602934335),(1241,855785096552390815),(1242,419240837358325359305714266051415610802180),(1243,76170628242580134064201764),(1244,119997251088368065554096134),(1245,139100838797469),(1246,140202229637301),(1247,435579043897361967706576557386363226685446),(1248,15369273453),(1249,980563363679120083354257047618),(1250,208915598680141),(1252,1711436585126076493),(1253,229256563998828),(1255,208915598770227),(1256,99517413482653),(1257,17114603736),(1258,105565264322624),(1259,2576168112700238546999185020272672),(1260,15101075640),(1261,2089153),(1262,6936818041063988297868),(1263,729669461498568728),(1264,123157450367072),(1265,4686036000204541804589),(1266,2211020359395978209648516473782299),(1267,15436906582),(1268,1139539363417735222),(1269,1878069770264682516),(1270,7416329789343385321605),(1271,1157525168248848438),(1272,1878070871991263261),(1273,208915598860396),(1274,140754468577468),(1275,140204712763580),(1276,1139513522411446436),(1278,208915598639149),(1279,7969849226587675009158),(1280,126457260539968),(1282,138553901154377),(1283,125359358738505),(1284,125359359590496),(1285,14093884498192760496190),(1286,125357211066432),(1287,125357748912192),(1288,263407354616377900741002057703977473162736818802786310),(1289,84628054283725385901482004),(1290,12617949347),(1291,15385147560757058314260),(1293,41875245872427536931831164398748475417),(1294,109961632604188),(1298,126457260441652),(1299,140754468429997),(1300,125359358795872),(1301,837769594772398143),(1302,170428463505415),(1303,2576158202832731638045163607466006),(1304,139103993372836),(1306,209460656513044),(1307,983017480915911197967628943364),(1308,125906296545334),(1309,15503769763),(1312,125909115412576),(1313,8782533445845597685855752194072582),(1315,1139531665762648237),(1316,2576175538225296778784306335186950),(1318,12617949332),(1320,12148056108),(1321,11437535333329435811862),(1322,774649375430483991),(1323,3434452247611263752108058764777427173602623494),(1324,842272647731642501),(1327,12415565848)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2455598,get4 s2455598 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2455598 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x295a023c2d313fd 0x17da03ac9b9030a 0x10cc07040ef824e 0x15b42ad85e501b2) (w 0x16d42db85b90eea 0xb940a989810b66 0x30207dc09d05c6 0xa9436540c18826)) (q (w 0x119c099c7390eba 0x1e41428423059e 0x1b9403d86cc826b 0x1cf43b0874d0e3a) (w 0xa1421182cf026a 0x704226407b80f2 0xdac1a483d709ca 0x341eb835f00f6))) (q (q (w 0x1a7c4ff868280f7 0x3b414c82d31456 0x1b5c37183cd08e2 0x1b7c35c86db0c6a) (w 0x4d637086e70c6e 0x4ee3ab82010d91 0x4ac23883970f45 0x28ba095c50d0c1a)) (q (w 0x1d3c36780c7079a 0x143430682e10256 0x18541d1891c8257 0x104c1a4845906d2) (w 0x1b9c36f8135079a 0xb3c09d81530256 0xd7c142807900f6 0x1aba03dc00d07ae)))) (q (q (q (w 0x25645144201868e 0x2314284426f8002 0x256413787548533 0x1572137c00100f6) (w 0x1f0c2f2894309e6 0x104c06c858f0b2e 0x782152c2e305ca 0x1edc40341e1850a)) (q (w 0x31c1e6841310a6 0x1ab2168c6c70d9a 0xf3428742db9376 0xb3c03c82d113ce) (w 0x7860f082e104de 0xda402083af0fd5 0x25640f0834906d6 0x41af83d700f6))) (q (q (w 0x3b42fe4041801a 0x18d436d863700f2 0x1d413c407b8dae 0xc7c192813f0436) (w 0x46c341807b0642 0x1b5c31a86db00f2 0x214430b85990b76 0x1dcc14286b9127a)) (q (w 0xdba03ac00d07ae 0x1fcc4d381c1086a 0x166403a86e30692 0x258449e88510c2e) (w 0x1dcc14286b91012 0x1fca03ac00d07ae 0x1b9c03a81351472 0xf5c3b9828500f2))))) (q (q (q (q (w 0x1ac09d4075801a 0xf5c3b980750256 0x1ae03c8285001a 0x1ee17084eb02ed) (w 0xc9405289190965 0x1ad43ba85b11436 0x62c0c4859d0f12 0x1d3c4db887f030a)) (q (w 0x4cc035823300f6 0x4ec170850d0c1a 0xf5c3b980750256 0x21c03c800d050a) (w 0x143403a812b0276 0xf5c3b9828500f2 0x1572035c041001a 0xa942cb84ad0bca))) (q (q (w 0x54c07d822101b2 0xb8c1728413079a 0x10c2a385fe80eb 0x28ac03a86830c72) (w 0x1ae436f84f900f2 0x18d436d83d70ee6 0x44ac86e10dae 0x1d6142800d00d6)) (q (w 0x142c204849b0db9 0x5f408384070d3e 0x1b8c0a9841300ea 0x1e436f86b90dc2) (w 0x25641eb8773050a 0x1d6006806b0002 0x4fc04b809f117d 0xc84324888707be)))) (q (q (q (w 0x16c4192859d0eea 0x80203dc3090f12 0x101c3c485b10ece 0x1b24063800f0612) (w 0xf34060400f8e92 0x62416d4087818e 0x1d2c20886c71296 0x1d4170800f010e)) (q (w 0x1434142860d00f2 0x44ac83d70ee6 0x1102000c00d00d6 0x202400087f3037a) (w 0x1efa000c00d0082 0x62411b400d879a 0x1060028600801f 0x1d02035ca370a79))) (q (q (w 0x1f7a03ac91509d6 0x24d2060c7170c8e 0x1eba076c7df12c6 0x1ccc06040fb818e) (w 0x13bc27680ec8183 0x41e08c8a1281db 0x16ca08cc61112c5 0x83c25d411b93d6)) (q (w 0x11dc1be412b88f6 0x4d64fa85070267 0x96209dc65d0839 0xb5437041778332) (w 0xd409d417d8dee 0x1784217413b8b36 0xffc25185048383 0x806378825283c3)))))) (q (q (q (q (q (w 0x21fa015c2710055 0x16cc3c48795139e 0x87c247831f0b62 0x13142558984841f) (w 0x8cc11a86d2846f 0x46e08d832084df 0x1d3c4ae87870641 0x7a142c1450dce)) (q (w 0x40400fc0390336 0x8c41c3838d0116 0x3c4026806d0456 0x1fe40ea81db11de) (w 0x49c319829d053e 0x22e06384c28073 0x44608880810219 0x113a152c22b1181))) (q (q (w 0x2cc2e842cf842a 0x35e0c580d68167 0xb46190878b0611 0x1e0a16dc2b10905) (w 0x83c36340fb81f6 0x98c22a84b485c3 0x83c06384c505ba 0x1dfc3a485f106fe)) (q (w 0x61c04b84ef0a7a 0x1e0c24084fd0306 0x1dd43ca855b110e 0x16c42d985b70f12) (w 0x8cc10f87d5064e 0x192c357848f010a 0x1d5c36487190e6a 0x1b82107c50d0836)))) (q (q (q (w 0x83c171c9ef12da 0x259a172c50d05b6 0x217435743258a56 0xc943ab86e1068f) (w 0xd7e17280a5050e 0x1d221b3c00f0e95 0x1b2437082d1018e 0xb941af841b02fa)) (q (w 0xc7c10c892e85cb 0x26d210cc5b100d6 0x8621afc887030e 0x1e2404b809f0eea) (w 0x31c0f686490b3a 0xd9e1b386c68433 0xd7e443818306bd 0x79c0f4817303a5))) (q (q (w 0x140427e80ed0706 0x16d4308840f091e 0xd7c2ca877b0b16 0xb7418d85590b0a) (w 0x1cd438c814f027e 0x8643a440ed8c96 0x1cd432586c901da 0xb6c149841b0e32)) (q (w 0x3b420d86ae81db 0x25b2076c50d05c6 0x3b40e9c75710ce 0xd1c3ab40ed8a1a) (w 0x3b405282e30836 0xd7a076c2e50a1a 0xb7410e812d0f3a 0xfbc3ea41e785be))))) (q (q (q (q (w 0x270c27782650efe 0x61c04b853d0a8a 0x221c3c1840f0306 0x26042d987750f2a) (w 0x22bc291418382a6 0xa7c3d2817b01e2 0xb5405282b1053a 0x2dc4ad421985a6)) (q (w 0xb6c1cf80a4843b 0x54c19085b30f2a 0x1d3a14fc4230432 0x212c052821f063a) (w 0x1ac214fc153053e 0x13c43ca8571043a 0xb6c19080a50b66 0x108c10c829f0d6a))) (q (q (w 0x79c0c1421982a6 0x876474894683cf 0x1c5c363864703cd 0x10940e341e78e66) (w 0x15942ad83c3081a 0x16c42db848f043e 0x136c1698947043a 0x71e0f383cd018e)) (q (w 0x1ccc38b821f0305 0x1e2451682e103da 0x71c0a983210b62 0x85c0c080308307) (w 0xc9c44380df04c6 0x16ec2cc854f0b46 0x180a018c233010a 0x251a0e3c85b0086)))) (q (q (q (w 0x624443877b0b6a 0xb5405281c70eba 0x79e06382d0838f 0x1b3c14fc1530e9e) (w 0x8640c186cf038e 0x554096418381da 0x5c429c412d9302 0x1e0c443809f012e)) (q (w 0x16cc3c4877504c6 0xc430b812d0b62 0x110c35680c7079a 0x1aa4352862d02a6) (w 0x86434e8233010a 0xc60c186b501da 0x1e0c443809f0735 0x55409686170b32))) (q (q (w 0x1dfa0e3c2df05ba 0xb860c284ef07de 0x15c4280809f012e 0x1e543c1888707c2) (w 0x12240e385b30eea 0x1a9431680310d62 0x3b410c869d0d52 0xb42018c1830d6a)) (q (w 0x60c34e803114aa 0xc607681530432 0x123c10f89530b55 0x1aa0c1c6e705b6) (w 0x1714035c245012e 0xfa426584ed0433 0x16ac008877507de 0x123c10f85b30faa))))))) (q (q (q (q (q (q (w 0x54c36f83cd128e 0x1a7c36d86350dae 0xfbc10c42db8dce 0x103c27e85010996) (w 0x60c16d86b88433 0xc607680310d3e 0x231a076c189110d 0x149424e418388fe)) (q (w 0xb96292896c85b7 0x1b240a9888d0d8d 0xb96292837905ca 0x1d4a18dc96d0e91) (w 0x16743ba80ed12da 0xd1e292831b03da 0xd1c0a9888d06cd 0x29416d82e505aa))) (q (q (w 0x14941bc8407106a 0x156c11b42db8062 0x1b640a985b7074e 0xf241eb86e11302) (w 0x11fc40f896d043e 0x18e411bc5250a0a 0xc427c80f705b6 0x1ab40a981e685b7)) (q (w 0x29416a896d0d5e 0xb6c34f869d106a 0xc6018852506f2 0x1e54122809f0431) (w 0x16cc26584ef0eea 0x123c10f89470b56 0x1ae315806a83cf 0xdf210cc1a11035)))) (q (q (q (w 0x11ac38e42db880a 0x281439742e58e2a 0x246c17281e7068f 0x16e42b685e51242) (w 0x54c51289470b6a 0x1ee4440860505cb 0x86442d82270792 0xc9440480cf09ca)) (q (w 0x2024504421984f6 0xc410c827b064a 0x9ec01585488433 0x1ee4172402b8062) (w 0x864015835d0366 0xc413d83251012 0x216c440862e8057 0x119c359421984f6))) (q (q (w 0x13c44e5435f90e2 0xc2c19080a50b66 0x1abc0a9835f05a6 0x864358827b064a) (w 0xac35a80cf0062 0x1ad410c86b10912 0xae01880cf0056 0xac10cc27b0b79)) (q (w 0x294c27e402b8062 0x16cc3c4879513e6 0x7a2018c3210b62 0x15644a4853b0802) (w 0x39c019809501f2 0x16c43c4889501b6 0x16d42b685b30b12 0x1a4a04ac145064e))))) (q (q (q (q (w 0xb7c04a40e78836 0x6cc063803105ba 0x1c6439a864b0e92 0x27cc40483250e52) (w 0xc9c2d987950a02 0xa1c2478145043e 0x1aba018c145041e 0x83c1438031064a)) (q (w 0x74c28682e3028a 0x1a5a018c50d01ce 0x11ac255822708ba 0x202434583a7098a) (w 0x1a042db82870ab6 0x79c247821f128e 0x1a24314868d0cfe 0x4b449240958d32))) (q (q (w 0x17a42f085bb0f2a 0x202435383d110ca 0x1a943168153050e 0x3e61f9821d0d52) (w 0x16cc0e9c6110259 0xc5c12289eb0ef6 0x3e434e8233013a 0x87435486a50c5a)) (q (w 0xfcc10e869f07e6 0x1d3c22d895c81f3 0x1cbc236875d0342 0x15b437382871012) (w 0x1d3a0d0c9470b6a 0x684367809d12ba 0x1b9c4a385b50ada 0xc404a80f90d6a)))) (q (q (q (w 0x12bc10240318056 0x14f42b181af039e 0x107416e85d90bae 0x245c09d8033017e) (w 0x166c10f80e101b6 0x21941f883eb07a2 0x17942db814507a2 0x16d42b6895d0b72)) (q (w 0x10343e04033928e 0x22c06d89b10ad2 0x31c26d8145017f 0xc7405240e1813a) (w 0xa1c191895681f3 0x1cc01b413b8a4a 0x26c42f2840d0b36 0x442dc82dd05be))) (q (q (w 0x1a044a3889505a2 0x31c1e680f90276 0x39c10f81530d22 0xac346867f0d06) (w 0x2fa008c0310a4a 0x14943c74073818e 0xcc4b08726817f 0x1ccc38b809d0636)) (q (w 0x1ca019c6c70c8e 0xf241e986c9013a 0x60a073c4db028a 0x103425585051362) (w 0x21942cd898507ce 0x16e436085e5074e 0xf5c073894701c2 0x87c019881f0792)))))) (q (q (q (q (q (w 0xce0a285250a1a 0x27403983c9103d 0xcc39d86ad0d3a 0x8da019c1450a4a) (w 0x6043718a3113d2 0x1ae410f87c700fe 0x4405f80330d3e 0x1e743cd40118062)) (q (w 0x15f2019c80b0063 0xfcc10e407380d6 0x25604a869280ff 0x1f7203fc07f068d) (w 0x1abc35380f98912 0x4209dc6b50d62 0x11a42ee41839312 0x143403f87290eaa))) (q (q (w 0x25409d852b0a4a 0x1942958525077a 0x9ec01581831012 0x1214039407f8022) (w 0x1c6439a86c9091e 0xb9449088670e52 0x16d43ba87950ada 0x6cc10f83270b66)) (q (w 0x21944f585e080e7 0x1a7409dc3f3013a 0x1cc35a86af0d4e 0x20240d9807f012a) (w 0x44286827b00ca 0x60c29588eb0a4a 0x16d40e940118056 0x1ce04e87828057)))) (q (q (q (w 0xabc44b88b51041 0x1fe16982d5014a 0x258a01ec03d13d9 0xc9c0e485a10756) (w 0xb7c3bd85b50c22 0x25604e83170f06 0x23c1f1809f0319 0x202c27e817308e6)) (q (w 0xa5414b879b0f0a 0x16cc10387750f2a 0x8d427883210b62 0xfbc1f481188307) (w 0x1e6c01985910ef6 0xf344f581c08233 0x13f20c6c09d07e6 0x184414b831f097e))) (q (q (w 0x163c3bd82070b6a 0x8d4278879b0066 0x26d40ba85428343 0x16c43c2831f0436) (w 0x2142d382070ef6 0x68404f823509e2 0x6be3d7878282eb 0x26d20e0c3cd01b5)) (q (w 0xc9c12182210a82 0x182c30b85bb0b32 0xbca0e7c235010a 0x6c20e9c21b0442) (w 0x81602d858308ae 0x3f2107c2d505a1 0xad401c421d8332 0xc9c3b485a08073))))) (q (q (q (q (w 0x16d42f1876b0a02 0x15ac2b685650f2a 0xf344ae83f30ad2 0x1a040a2841b0d92) (w 0x1b0c35f86c70072 0x4410586b90c62 0xb8e1438882846f 0xb5411d81531135)) (q (w 0xb9635c86c90d8e 0x1a0c36c80f90dc5 0xc8410b81c485e7 0x5f4430823b063a) (w 0x1f720bec6e10e92 0x1a0c36c82f31382 0x1c9c1f98864838b 0x179443f82178d22))) (q (q (w 0xc842d885b90f12 0x5f40e282d50476 0x202447581b309ca 0xb94143819905c6) (w 0x4411b80a50836 0x1a641428756846f 0x664171832500fe 0x196437386cf050e)) (q (w 0x8f40fc820480ff 0xf1443f876b04ba 0x36c2b487890aca 0x136c0a983cd10be) (w 0x106c36441f9818e 0x1b403786c703f2 0x1ae431886c30c66 0x44105830d061e)))) (q (q (q (w 0x31c10b41f985a6 0x15b42f281c501b6 0xc842da85b902fa 0x202447581b309ca) (w 0xb94143819905c6 0xb4c0fc80a50836 0x1fe008807f046e 0x76c14d89050221)) (q (w 0x66c3fc4111856a 0x8ac025811103de 0x49c15a80390fb6 0x122430940398c66) (w 0x22f2088c7dd08fe 0x14041d48617006e 0x1b2a0bec3f30f62 0x1b040be84890fea))) (q (q (w 0x31c36180110222 0xb7c16e83cd028a 0x6ac49241118d8e 0x106c36483f30222) (w 0x1a0404d86c70d72 0x4410586cf0072 0x1fea01cc07f0126 0xb9204dc093050e)) (q (w 0xe4052809b0836 0x176a01cc01100fe 0x179c03fc5c301f2 0xef405c86030c0a) (w 0x9ec404821d05c6 0x9ec0ce89a28137 0x5f623686ca8223 0x9ec40486c10222)))))))) (q (q (q (q (q (q (q (w 0x9ec19288810136 0xe600880cf0072 0x1cd432580950d25 0x23ac43386e10e32) (w 0xe142448930812b 0x3fc24085010392 0x165c3bd854d0c22 0x7ec0aa878305be)) (q (w 0xfcc4f585b3064e 0x3fe24c84488137 0x1b5c36d81190dcd 0x17cc190891905aa) (w 0x163c3bd87890b6a 0x4460a98085048a 0x46606383cd035d 0x54c04985f90bfe))) (q (q (w 0x1ccc38b802a8357 0x8c063877b01a6 0x8cc0d787831126 0x11c03d402b82a6) (w 0x1b843268749018e 0x1ee05a81aa808f 0x34e2ed846d0b85 0xdf43ed81db0549)) (q (w 0x140cd873713fe 0x44093887d01a6 0xa402e84f48357 0x716093800b0b5e) (w 0x7140cd804d0079 0x274c023807b0356 0xe4008812710fa 0x11e03d851a807b)))) (q (q (q (w 0x128407f85c10831 0x1b203dc127033a 0x101400f811300be 0x1344ee8005069e) (w 0x1b200fc2b50336 0x7bc11587db0b9e 0x277400f837d03b6 0x34c002819b009a)) (q (w 0xf4c1eb804700f6 0x4409382b5007a 0x25426f401f8072 0x23840d7403d8a1a) (w 0x26c3a7402b8056 0xc8401583cd0d22 0xae3c1877b0b6a 0x46c3ea841503a5))) (q (q (w 0x1b7c1f98489031a 0x1b6c34186e70dc6 0x1402015c02b0c6a 0x90c240857105c2) (w 0x71c2d987750f2a 0x122411980c705a2 0x1a4434a8683008f 0x1a6434486290d1a)) (q (w 0xac04e809f012e 0x274c475887d007a 0x7c14980110a1a 0x39c3a4405f8072) (w 0x9042868693012a 0x4ec36c407b87a6 0x23ac34186e70dc2 0x1a440238694812b))))) (q (q (q (q (w 0x1a6434486290d1a 0xac04e809f012e 0x23ac04a807b10fa 0x17c1e483d307ae) (w 0x14340088293003e 0x1c5c0d0401f8072 0x31c061874f0e66 0xae16a84c10046)) (q (w 0x31c39987170305 0x11e16a82d10046 0x1d5a02fc0c7041d 0xf7c1d04095853e) (w 0x1e542d882430902 0x16743c482950eea 0x1cd4325830902ea 0x27c04b80d10e32))) (q (q (w 0xac09f814f02a6 0xb5404a84f1008e 0x16dc01a807c8057 0x1fac19380490db2) (w 0x11fc2d087df0aaa 0xfa41bb83930dc6 0x12042b884fd07de 0xb5c16c81cf1016)) (q (w 0x4440c1809d013e 0x1b9c370895302a6 0xac36b86350db6 0x7c052826f0836) (w 0x7e01c801103ca 0x76c25d81151175 0x20cc43884930c86 0x44067830b060e)))) (q (q (q (w 0xae00f827b064a 0x19343948419140d 0x11e13d83251012 0x216c4c3802d0831) (w 0xb613d8809033a 0x184448d891912c5 0x8448985e50b6a 0x165c3bd83ef07d2)) (q (w 0x1e6c01988930b1e 0x13c411a80850b22 0x15c4254402182a6 0x1260a984f1039e) (w 0x1f638d8913120d 0x25632984670c9d 0x246c39c82390bc1 0x26a404a8048812f))) (q (q (w 0x1f416982d705b2 0x54c04b8085046a 0x15b4490404989e2 0x1243cf81830b6a) (w 0x214016807d012e 0x27c0a984f1046a 0x33c44080470042 0x9ec40483250366)) (q (w 0x8600881e5014a 0x67425080ff1259 0xb4234875c805b 0x8439780650ec2) (w 0x7c13d88090056 0x352010c0110072 0x1862015c87f0f12 0x27dc494402d842a)))))) (q (q (q (q (q (w 0x149415b820b0622 0x255c3f188a48073 0x149414381990592 0x8ec16a802a808f) (w 0x11c34086b90d8e 0x29410c85250e8e 0x1494513402b8072 0x784450877c8073)) (q (w 0xb5418b40478a4a 0x1a0a024c6df0d22 0xf203ec8eb00be 0x4201ec6e100f6) (w 0x2842031c02100c6 0x15342f280eb07e2 0x16442cb821b0442 0x1b5c31a86db048a))) (q (q (w 0x1f41e6809d01c2 0x100c1be846f0092 0xf4031850507ce 0x294137804711d6) (w 0xac29287470072 0x8410c80110042 0x1ac0c389b88043 0xe6096879e8057)) (q (w 0x145a01ec40f1385 0x1c42023c62311e6 0x12ac23b855f0a0a 0x9ac26e845d0426) (w 0x31c36a804705a6 0x174c28683c3017a 0xd8c1f384d30c46 0x1c3c20985e9079a)))) (q (q (q (w 0x2d43f6404788d6 0x1b5402389ac8093 0x1c0c1ae83c3018e 0xf3420984d30ba6) (w 0x89c51d870e808f 0x1fb40c9870d08ce 0x64c3f640638036 0x1ee506806b8036)) (q (w 0x232c26c899f0e21 0x41c0a8805a80fb 0x160c03e83cd01b6 0x7b413181ff0362) (w 0x119c4b08709018e 0x1dec3c4856f0c22 0x8cc402858f0b2e 0x1c140b7827b0daa))) (q (q (w 0x1c0c04280930c7a 0x1c34148866900f6 0x6044ea86bd00c6 0x18e035801b0fda) (w 0x22e2035c95d0e11 0x1ee04283cd0826 0x144a03ec5650e12 0x256174829503fa)) (q (w 0xc9a04bc34506f9 0x75417b409b829a 0x7ca061c2b500ee 0x1e82069c1db044a) (w 0x4f44b140d5846a 0x3860e4831f0642 0xbac14b811f0a29 0x16942d1882e81cf))))) (q (q (q (q (w 0x104c1e340eb8476 0x24c2668342820f 0x1982088c2490486 0x4ac28f4115824e) (w 0x11b4381411b853a 0x4ae49386d4823f 0x1a1a096c1471321 0x2744ae413b8562)) (q (w 0xd40a880de827b 0x84c0de8a30806b 0x1ea4272835d08c2 0xefa06fc81f0c7e) (w 0x1fcc24b8063121e 0x28020bac3490fd6 0x47a06fc17501be 0x125c448417587ae))) (q (q (w 0x14dc0ba870d0426 0x1c0c235870f06ba 0x5d6211850d07ae 0x26d20c1c4d30f81) (w 0x31c26041878026 0x1f7c4b18148831b 0x52624081c907da 0x144c04681710b0d)) (q (w 0xb9c42281df109a 0xa046c0950026 0x144c23a8173011e 0x254009884d052e) (w 0x282c4f8861c8007 0xccc0b387b28027 0xfcc4fe40958676 0x61c068840082e7)))) (q (q (q (w 0x61e04282330f06 0x66627f835709f9 0x13ac42782030c15 0x6ae01086788343) (w 0x6be00080210ec5 0x21ca0e2c52d0a41 0x1eac27e41c7809a 0x202439641cf852e)) (q (w 0x1d8c000870e83a7 0x6440cf85f683bf 0x2c44af85f683c3 0x9c40f082570172) (w 0x7e605c825083c3 0x7ee3ff89330bed 0x13ac37d82fb0ec5 0x101c34b41fd89e2))) (q (q (w 0x1cb41eb89bc8407 0x123c15e86970fba 0xaec35982bf0ec2 0x14bc4b3420583f6) (w 0x275a102c2050eaa 0x1d541f98413028e 0x13c415e869713b2 0x1bec173874d09b6)) (q (w 0x1d8c0f086e5054e 0xafc3b08679040a 0x27643aa420583f6 0x1d3433c8205079a) (w 0x21443bb860a840b 0x2c41ea80e3017a 0x1d84247823b02d2 0x136c15d86b3057e))))))) (q (q (q (q (q (q (w 0x1bec17382050e9a 0x78437281fb054e 0x5cc4148a0a81c7 0x1b9417380e30eaa) (w 0x1a5c15386fb03c2 0x1acc15f8761057a 0x38e3a681fb0576 0x38c3b189790409)) (q (w 0x19c0b540e384fe 0x13dc3f0406180c2 0x40d5876280cf 0x38e071870f02d3) (w 0x19540718289101d 0x7863c981aa81c7 0x252015c02b0079 0x17ec33c403d8516))) (q (q (w 0xdf402680d2812b 0xb0432a84050bee 0x2d407740d3824e 0x7ee0d7870e81df) (w 0x36c17a82771255 0x27ac07d856b0dca 0xf340fd80e30d9a 0x8160a383f30e9a)) (q (w 0x1d841ce81f50e85 0x6c00c8679040a 0x3bc34b8093015e 0x6440880ba8033) (w 0xa7200cc0ef01c6 0x28d40b9401b85ea 0x2ee2998508815f 0x19e40fd80ef855a)))) (q (q (q (w 0x14b408d41f59022 0x214427e876303fa 0x1c3c34b86110556 0x1e0c0f380af0ef6) (w 0x24c39e871d0ca6 0x1d8424788110cf2 0x1b3400c86b303ea 0x6dc41140af81c6)) (q (w 0x7043a6411b84ee 0x51c1f989eb0ad6 0x2f408d82ab0d2e 0x79c38782771046) (w 0x24c39e871d0ca6 0x7d43b088110cf2 0x38c36680190d66 0x1d8a00cc0af0dca))) (q (q (w 0x210c3b040af8602 0x147424b897e8237 0x104c3b18505038a 0xce20dbc533081a) (w 0x8240308303051a 0x22c37240618976 0x18428f80af05a6 0x1b343b18505092e)) (q (w 0x14cc33c842301c6 0x19c4c486e480c3 0x166c2ef87c300c2 0x1b340428533036e) (w 0x19e40a380f701c6 0x227c3e4887880c3 0x1843b083f30117 0x18633c814703f6))))) (q (q (q (q (w 0x184427e847f10ad 0x8d427882450ef6 0x2ea057c0e30d9a 0x2bc3b081fb058a) (w 0x18434b80b50bee 0x1bec04988110cf2 0x9dc19a40618032 0x166c37282d30272)) (q (w 0x2694209892711ca 0x6bc38782c50a66 0x163c2cb87c30bca 0x24c0558679048a) (w 0x1b3400c86fb046a 0x1eb43b140af81c6 0x17942cd840d0826 0x3ec12286e50b2e))) (q (q (w 0x6de07186cd028e 0x19e204ac533012a 0x7160fd81c19022 0x24c0578697012a) (w 0x1b3400c86fb046a 0xc42b840af81c6 0x1d6c057876109e2 0x24c07186cd00c2)) (q (w 0xe4a018c0190df6 0x250c21688a9095a 0x15943e185e5004e 0x182c30a82eb0296) (w 0x227c00989910342 0x104c27b808507e6 0x25e434b87630236 0x1b3438e86530156)))) (q (q (q (w 0xc400c86fb01c6 0x1a5c0a380fa8027 0x1b9449387630a52 0x38c366853312a2) (w 0x1fac3ad406187ae 0x184427e857108fe 0x1d84278879b0ef6 0x1b34009867900c2)) (q (w 0x6437d809301c6 0xca009c0310e5a 0x6ac055869707e6 0xc604980e30d9a) (w 0xc43b0852503c1 0x4c38780010ec6 0x4e3a680190df6 0x19e400cc3cd0e99))) (q (q (w 0x4e00980319022 0x2772030c2770949 0xa3c3e640af8336 0x52e292898a8237) (w 0x254437d89270dc9 0x4387853301de 0x14120d5c8110cf2 0x14940a5838b0266)) (q (w 0xefc3a681ab0ec6 0x252009c0130846 0x8d4396874d0062 0x1a5c04e80ef0df6) (w 0xf5c0d7870f105a 0x1b3440886790026 0x14940ef401381c6 0x5a009c0130a66)))))) (q (q (q (q (q (w 0x123c3ad86b30fd6 0xe6200bc47f0912 0xfbc1f481510282 0x179420983630b36) (w 0x182c3e189430c2a 0x13f40e9809589d6 0x1c74329828d002e 0x104c096869709d6)) (q (w 0x71429687630e9a 0x1d8440886790062 0x20440b440138026 0xa3400984e0802f) (w 0x34a009c0170e1e 0x202c28086fb08fe 0x7fc0c3401787ce 0xd443c842d024a))) (q (q (w 0x17940f682630486 0x18543c485990a9e 0x31c00b860b0c2e 0xb0403086e50466) (w 0x1cf438e86550ca6 0x1b3400983e7010a 0x1d8a00bc3a701c6 0x123c28080950ac2)) (q (w 0x1c7432980170d66 0x6cc3a6801307ce 0x5e4c6872d0846 0x51c4f585e110f1) (w 0x1cb400b8697013a 0x1b3400983e7131a 0x4a00bc1fb01c6 0xc600b8761080e)))) (q (q (q (w 0xf5c11a81b70e59 0x1b9437e89510df6 0x1b3404e80cf01f6 0xc434b814701c6) (w 0x1d341e680170ec2 0xb0c4c7401783f6 0x5c14681fa8063 0x1b3404e8202802f)) (q (w 0x343a6403581c6 0x51c0978696801b 0x9dc41180bd01b6 0x185c2cc87830dca) (w 0xcc427856b0df6 0x14b43b0876313d6 0xf9c07186cd0a66 0x32030c0170026))) (q (q (w 0x363b1801307ce 0xf9c39683630e99 0x68401340958026 0xd843a68413020e) (w 0x5440a080d1012a 0x18542b285e5001a 0x14b43b1884f0c16 0x21403080350ec2)) (q (w 0x4c1f380e30d9a 0x7040fd8019002e 0xe27b8002801b 0x1d52009c4f70119) (w 0x77a00bc00d12da 0x343aa85350a56 0x27c123400d802e 0x660a8825e802f))))) (q (q (q (q (w 0xd632a802f0d55 0x1861ad85bf0361 0xeb204ac1a70c35 0x8a419b40cf8712) (w 0x1e4c010804081a3 0x1fb400085d10a56 0xf5c27a404189ce 0xa602e802f0052)) (q (w 0x32017c45d0019 0x117c006405d88c2 0x38e0dc800c81a7 0x32077c4b70019) (w 0x230c0064125836a 0x4ce109800c825f 0x32032c0650019 0x21c400641418b8e))) (q (q (w 0x5a60dd800c8297 0x320c3ca3b0019 0x1ee400640898112 0x69e2bf800c8343) (w 0x2802006c8f70019 0x1402041ab88a6 0x170a014c0290012 0x1401a802908d6)) (q (w 0x13ac01540058012 0x2e002800a8013 0x1eca014c00500d9 0x14065402b800a) (w 0x10600287bc806b 0x200a036c00505f9 0x1440c40cb800a 0x1de0028076835f)))) (q (q (q (w 0x20820dac005108d 0x1426b41b7800a 0x6ee002876e8373 0x30a0e0c005082d) (w 0x140cb40c3800a 0x71600287a8832f 0x4b2002c0050079 0x49c151403d8826)) (q (w 0x8a4456412d83ae 0x77e071826c83a7 0x7863ac83d9103d 0x19d44b980110e15) (w 0x1d643ab886703c2 0xb0c018827c8023 0x7ee010870a83eb 0x78433a801103ea))) (q (q (w 0x463ab875910ce 0x25ca0f0c0c71089 0x44000870b0b9a 0x7d6093851a8023) (w 0x66c0fec18f0c09 0x816233814a8407 0x7e2104c4791189 0xa62107c60513c2)) (q (w 0x843ac40318062 0x7ee4de81fa8427 0x4385828309c9 0x84a0fdc1fb0eb2) (w 0x65c3ec42138002 0x2154133419783f6 0x1e3c10984d9133e 0x1d4c008805d035a))))))))) (q (q (q (q (q (q (q (q (w 0x1b8406386e1032e 0xca415381a7014a 0x61c109820f0e16 0x1d241ae82870f1e) (w 0x28a20d3c77307ae 0x19d20cbc1a7032e 0x21d20cbc1970f9e 0x7d434941a78512)) (q (w 0x18140cd88c083eb 0x12c0fa810b0536 0xac0b182ab024e 0x13644b941f58d26) (w 0x204433a41fb8632 0x261a10bc213042b 0x1fcc42d87490c0e 0x7ec428860b0f12))) (q (q (w 0x604109870b051a 0x442478233010a 0x7ec38542198cea 0x1844428821303f7) (w 0x86412182138ef6 0x19d4008848f0466 0x1d4c10987a08433 0x123c40886750432)) (q (w 0x84e11980110d5e 0x1ca4235835d0341 0x8661eb82130dc2 0x84c10c89ad0dc1) (w 0x866036826a8427 0x86e14080b10375 0x1b2201fc167007d 0x202a109c213032e)))) (q (q (q (w 0x42c1f380e90b52 0x87611a84f10226 0x1e2410387c30119 0x202c01983130c16) (w 0x23611a84f1010a 0x8343bd87d703e1 0xa5c014847f0b4e 0x4340748131039e)) (q (w 0x1d64370808d07ce 0x874025804100da 0xb040f287190c96 0x4427882d30426) (w 0x7343bc4041846a 0x1dec1038611052a 0x29c3cd818f0b1e 0x13c411a80410126))) (q (q (w 0x1b2416981f50dee 0x4442480a906da 0x1c2c16080f70452 0xa5a053c213042e) (w 0x1c64169829513ca 0x4427880f70e6a 0xcc2054c381046a 0xb0411480e9851a)) (q (w 0x4c610982170e16 0x4c408481fd03ed 0x1de423f82310152 0x1e6c019877b0c22) (w 0x1c2c16082290126 0x2a60088213042e 0x1d4a084c4890021 0x84c23f81091336))))) (q (q (q (q (w 0x72c0b180448263 0x2904146833110b6 0x85c38582c10452 0x222022c0a70426) (w 0x136400986e108ce 0x8a40f287190c96 0x21410982170e16 0x1143a98181046a)) (q (w 0x16643cd87850302 0x182c30b87890f86 0x22600881310ef2 0x224020c32b0081) (w 0x85c38582290152 0x1143a940898426 0x24c0c080410212 0x182c3cd87850ef2))) (q (q (w 0x2242d382070ef6 0x85c38582290022 0x2dc11740418426 0x85c38580410d92) (w 0x21fc3a440418426 0x1dc10881c2808b 0x104114828d0676 0x85c38582130582)) (q (w 0x6d2044c2130406 0x84c1608089051a 0x10610b870b0082 0x71c0f781db05b5) (w 0x8a4302819b009a 0x84c093870b0582 0x40c05786048113 0x49c16080770186)))) (q (q (q (w 0x10437b80890426 0x2922020c2170e16 0x144c0e484fd0246 0x1dec3e186110a2a) (w 0x2143c186490b1e 0xf6401f407789d6 0x1dc049809d0cea 0xbd401586e100de)) (q (w 0xcec19884d905a6 0x4438c864b051a 0xaa402086930452 0xfe10b870b0426) (w 0x754150804101e5 0x140ad81b90656 0x1c2c10982a90452 0x20ec3a94005842e))) (q (q (w 0x1364044c99f10a2 0x8a4008802b0666 0x1c2c14682130552 0x13ac1fa40a7842e) (w 0x7241f6848100ee 0x1f0c38c864b09b2 0x1e0c3bd86110b1e 0xb4c02240778022)) (q (w 0x29c03780770666 0x163c3bd87890c22 0x1433a809d0f06 0x8a43708233051a) (w 0x85c38582130552 0x1601f80410d26 0x21443a9847f0af5 0x1161098011133e)))))) (q (q (q (q (q (w 0x185c2a7899301b5 0x136436280bd008a 0x8a417a83330272 0x1c2c10982a904ea) (w 0x20433a809d042e 0x1c2c020869302ce 0xd40b54045842e 0xbd413a80451366)) (q (w 0x1c2c020803f000a 0x9fc1074005842e 0x84c15480050d92 0x1b22002c2170e16) (w 0x1440408197007e 0x1040c7822903ae 0xaa400281d3000e 0x1610982170e16))) (q (q (w 0x852003c0890021 0x185c2cc879b013a 0x1bdc0cb86c9000e 0x1d640208693000a) (w 0x143410b81fa800b 0x88c0144005800a 0x2e452c40078456 0xd617380ea8023)) (q (w 0x1c0c1ae846b005d 0x1243f683bf0696 0x142c0ba85190086 0x13e420388350572) (w 0x1b5201fc0050e26 0x2144b280c7135a 0x11ac0324041879a 0x1b5402083d70e06)))) (q (q (q (w 0x2140a38965018e 0xf34343809d0826 0x20443348709007e 0x262201fc0050e26) (w 0x1c2409589ad02ea 0x204401f80a50cd2 0x22da01fc0050e26 0x31c023805d0b46)) (q (w 0x1b544b0870906ba 0x25840d540419312 0x262436a82330082 0x19a4389803f0a6e) (w 0xfe0428811000a 0x44b0846b0e61 0x119c3af4041807e 0x1cc40208537104e))) (q (q (w 0x10601f800108d6 0x10e413835d030d 0x11b408883d70e61 0x1dd42f681890916) (w 0x18ea022c9470b66 0x11e3af80450ce2 0x1d94203867d0086 0x111a021c0010016)) (q (w 0x126017813308ee 0x11c413835106ba 0x19f400284070086 0x43b280411022) (w 0x1943744043807e 0x11e34d809d01f6 0x19f40a98751079a 0x204400280430002))))) (q (q (q (q (w 0x1ada021c03f0082 0x11c3a38407008a 0x258439883d102a6 0x4cc24b8364808b) (w 0xd7426f80450ebe 0x1d9402189610ea2 0x440880050cfa 0x4ca021c041007e)) (q (w 0x13e429b896106ba 0xd72022c0410086 0x68429b804792c2 0x146020804309f2) (w 0x1dec2da86110071 0x1d1402886e90f06 0x433e87210cb6 0x10c002803f1022))) (q (q (w 0x7c402f897c8073 0x9ec0de81bf0dd2 0x1d4423d84770002 0x11c35b802f00ba) (w 0x1d1429b81e709c2 0x13e40a987210cb6 0x1040218005008a 0x19f401c809d0d36)) (q (w 0xe601f80011022 0x1c1201fc9710009 0x14d4020c7450002 0x11e4b680458a56) (w 0xa3423588090e45 0x1c14010803880a3 0x2044337804700a2 0x11e2ab80048073)))) (q (q (q (w 0x54c3a2852d0e09 0x177c30f891b00ea 0x11400285650f6a 0x31c0ef86da80a3) (w 0x6cc02883c7017a 0xe5c1ca88090e66 0x1384022c4f9008a 0xe404288110cde)) (q (w 0x400f87448073 0xa3413d866f0e0a 0x7e27c80390522 0x1c1400080210e89) (w 0x14c40214039851a 0x10e2de886f09c2 0x10c14880390cdd 0x1200fc01f0e82))) (q (q (w 0x14ac002403987b6 0x196298800480bf 0x1203ac1650009 0x14d4002407787a6) (w 0x22629380048103 0x12053c3dd0009 0x58400240a987f6 0x30e1fe8004815f)) (q (w 0x12075c3f90009 0x10e400240f3883e 0x1621b800481f7 0x102a084c4230841) (w 0x108c29b41118846 0x19e26a80668247 0x41a021c4f90085 0x136c043410789a6))))))) (q (q (q (q (q (q (w 0x39e27b80e6810f 0x4a095c52d0265 0x2a4284401389aa 0x4ce1eb881e8263) (w 0x1b0c000886d0e09 0x2fc361415b803e 0x2fe0ad8745003e 0x56e00f878f0d85)) (q (w 0x56c040805f0081 0x136c47186da8083 0x154060801f0d86 0xdcc1b8805900ae) (w 0x1b0a060c3d706ea 0x56e1eb801f11c6 0x31c1e3805109bd 0xe5c1ca815b0db6))) (q (q (w 0xf3406083d7017e 0x246a060c0410e66 0x1b6c0a980c70a96 0xe5414182730e0a) (w 0xf3400f86c3072e 0x260c337415b8082 0x30600f86c30182 0x586060846d0e45)) (q (w 0x1ccc26d83bd0db5 0x15c02a81611262 0xdd41b9837100b2 0x1b0a02ac01f0d86) (w 0x1ce202bc01f0f9e 0x1d0402283bd08d2 0x31c36d801f0d86 0xf2c05f8051078e)))) (q (q (q (w 0x19bc1cb83950082 0x19bc0ad84e10e66 0x1c8c02a873300ae 0xbfc065401f8182) (w 0xda020c3350676 0x7c13c4037803e 0x14600f85c4808b 0xdda02ac01f00b5)) (q (w 0x7c1fb4057803e 0x16e00f87de80b3 0x26fa048c01f0121 0x7c4da40bf803e) (w 0x55e00f81568183 0x50a0adc01f03a1 0x7c06c4143803e 0x58600f8a4281b3))) (q (q (w 0x3820b2c01f04c9 0x7c0a440e1803e 0x2600f80088293 0xd9200fc01f0331) (w 0x59e49c80df09ba 0x87c0b5c0210d6d 0x1dc26f41758002 0xe601c84de832f)) (q (w 0xba0bdc17b0381 0x5944e4419986ba 0x2a6054850482cb 0x1ffc37880b31111) (w 0x222a059c2bd04fe 0x27e20d0c5b10f12 0x68443141b38de2 0x8020d0c69b05aa))))) (q (q (q (q (w 0x1bfa0dac27f057e 0x8040d982cb0342 0x19f40da87130dd2 0x6863b282870f9e) (w 0x5140a380810e25 0x6ce3c787cf0cfa 0x1a6c05b82870375 0x8ec44d41b38366)) (q (w 0x24c0dd41b585aa 0x6cc2da856d01b6 0xa1c4048731079e 0x19f43748751018e) (w 0x5d419340db8f9e 0x6d437f820b01b6 0x19f40d986e90ea2 0x1f7439840db8f9e))) (q (q (w 0x1adc26c8809091e 0x2cc100869b0576 0x68406d871304fe 0x2ce3e7867d0f1e) (w 0x3f405c88810ba1 0x1bc405982710f9e 0x36e042888e8167 0xb1c4e881c70ba1)) (q (w 0x1a6c144811c8343 0x4760a9814d0cfa 0x174414481a504ad 0x6543d340ad815a) (w 0x682056c289015a 0x19f40a2869b0186 0x2b609c811d015a 0x47613a80e312d1)))) (q (q (q (w 0x1a0a0d0c4dd0085 0x7e20d9c6b90922 0x6e646985e7034a 0x6fe15982bf0dd5) (w 0xdf205ec0bd01c9 0x251437540e5871e 0x70c153813a8387 0x197c08a89de8277)) (q (w 0x6e433f41158cce 0x70e1a5800a8373 0x71e0d281950015 0xf20e4c0e311d9) (w 0x4a4135403d879a 0x5ae000816a8253 0x65a0e5c8110cc1 0x5ac0e541cd80be))) (q (q (w 0x11b4358416b8d46 0x12f40c3862e8397 0x1a9c0e5885b044e 0x5ae0b5828d1012) (w 0x20f40e5c24b1011 0x5ec14e41cf8fe6 0x70c1df417b877e 0x74611f81dc8387)) (q (w 0x14627684ef00a1 0x362009c0130f09 0x5840ae83df05be 0x21ea06cc5990b76) (w 0x9fc12a415d87e6 0x74e23b802e82c3 0x59c06f81a109c1 0x1a606f806883bb)))))) (q (q (q (q (q (w 0x1c2206fc00d0015 0x13dc01a41df91ca 0x4c61598130806b 0x10a0f3c07709c5) (w 0xb0c0b541f5851a 0x7e604081e683ef 0x1b0202ec22700b9 0x13920fdc28d1012)) (q (w 0x5aa0fec02114be 0x7f436842018622 0x7ee0fd86bd0002 0x7ea0fec2a902d5) (w 0x1af20fdc6c107ae 0x166a101c9db0042 0x2044331420b8a96 0x266c0b542038406))) (q (q (w 0x5f2107c47f091e 0xec40fd82030092 0xa341aa804989ca 0x80c36880010d7a) (w 0x5f60fd83611002 0x250c1f783e90731 0x5442ef861f06c6 0xbbc10585650f6a)) (q (w 0x1b1c0438413020e 0x135435f863102fa 0x1b4427581fb07a2 0x1b4400087e70406) (w 0x25cc35e41518406 0x54410186d10002 0x1af413b804882a3 0x7ec1b0880106ba)))) (q (q (q (w 0x12610186d10002 0x54636380c702a1 0x1260a880490d71 0x1af4024811b0cc5) (w 0x12610186d10002 0x1240a8c081032d 0x80c36880010d7a 0x48620a81208093)) (q (w 0xaec46981b704a9 0x1f3c334417d8506 0x5341c884fe83f7 0x19ec32f866d09e2) (w 0x4b40db420383f6 0x112a105c2af112e 0x1c3423f84e50772 0x202438180f90fba))) (q (q (w 0x84417186868423 0x1c443e78669050e 0xa1c3d3421182fa 0x19b444e82028427) (w 0x84c101c2871012 0x5f41f3802105c6 0x71c108820b014a 0x6760ce816a82fb)) (q (w 0x7c2778165017d 0x5f40b5401f881e 0x5962bb8784817f 0x2502072c0e51061) (w 0xfbc048417d891e 0xb9c4058779108a 0x81c3c4823309d6 0x71e3bd86110b1e))))) (q (q (q (q (w 0x1c32105c23313c5 0x8563af82118002 0x85e38b84cf0ed9 0x95209dc13b04a9) (w 0x199210ec25300c6 0x185c52f827b01b2 0x189433584890a02 0x886308814881b3)) (q (w 0x141a04ac09502d5 0xcca104c5090412 0x424290422380da 0x8ae338816a844b) (w 0x8be00084c90cd1 0x9ec11785bd0cf9 0x8c6164816a845f 0x14cc33e80010cd1))) (q (q (w 0xb0c01842378a4a 0x82615982088063 0x5aa11cc2cf02d5 0x7540b541ef83de) (w 0x8f6153886a83ab 0x5aa11fc2bb02d5 0xad40b54247858e 0x92e160816a8493)) (q (w 0x5aa0d2c1a502d5 0x63c0b54195832a 0x66e0cd816a831f 0x5aa128c2af02d5) (w 0x7c40b54253856e 0x95e251816a83e3 0x5aa027c04f02d5 0x8a40b541f383e6)))) (q (q (q (w 0x976166816a8453 0x5aa0ebc1d702d5 0x12640b5404d809a 0x99624d816a84bf) (w 0x5aa0edc1db02d5 0x12c0b541eb83d6 0x99e40b816a8097 0x5aa135c8ad02d5)) (q (w 0x1fc40b540cb8196 0x6be0d7816a84db 0x5aa137c8b502d5 0x49c0b5427193a2) (w 0x3fe07f816a824f 0x5aa13cc9dd02d5 0x7640b5417782ee 0x9f6455816a83b3))) (q (q (w 0x5aa068c0d102d5 0x234c0b541418282 0xb6016816a8503 0x5aa020c04102d5) (w 0x4b40b54007800e 0x46008816a825b 0x5aa0d4c1a902d5 0x2b40b54285948e)) (q (w 0xa2646d816a815b 0x5aa0bac1e502e9 0x70412c40318062 0x30c05b8271077e) (w 0x7020b5c077048e 0xd436a41c1832a 0x6d44f740358e26 0x4056867d0ea2)))))))) (q (q (q (q (q (q (w 0x228a01ac617006a 0x2b603b83bf0382 0x204278803509f9 0xa8a01ac60d032a) (w 0x5a20f2c25103ae 0x122401a827308ce 0x8e410a81e5014a 0x2040db83b7032a)) (q (w 0xd4052416982d6 0xd60ca81e501fa 0xd400581a51145 0xdf404a82150912) (w 0x5a405680eb0766 0x228a01ac16b0102 0xd4388409594a2 0x2b604080650f9e))) (q (q (w 0x43b280b10069 0xd60328095015a 0x46008812d0015 0xd60e68035032d) (w 0xa2441c82651189 0x4204ac2310a4a 0x6dc313401184a2 0x5da056c3d70016)) (q (w 0x19ea0b4c247016e 0xc6401082030d1e 0x2540b48011014a 0x7041df4011806a) (w 0x4405883d90426 0x4601a8095017e 0x25605c81a504b1 0x2ca058c12d0149)))) (q (q (q (w 0x21a2008c0010022 0x48c3c74169847e 0x5ae528803502d2 0x2c0b582310129) (w 0x2541da8266812b 0x5ac118827d02d6 0x242403f88cc812b 0x5a414081b904da)) (q (w 0x2e40d380350506 0x1fb203fc3d7016e 0x2e4008807f142a 0x1e5444f80b080ff) (w 0x237c36a806b0ad6 0x7ec38889d50d0e 0x2dc03f89bd0016 0x4401a80930172))) (q (q (w 0x1ae0bb80951072 0x1ae03583b502ed 0xd407c802d0e19 0x1a1c0fd82310e22) (w 0x1ac11f824f048e 0x934272402d8022 0xb438183d700d6 0xb6035823f0022)) (q (w 0x1c243c6860703b1 0x7ec1df80ad012e 0x15c4305878907ae 0x1c4427881cf0e1a) (w 0x3f436a823b0462 0x29411f8011005a 0x25405f806b04a2 0x72c0358231006a))))) (q (q (q (q (w 0x22c381402d80d6 0x1a1c0a383f3005a 0x91c052871103f6 0x1ac1288231047e) (w 0x1cba008c0350022 0x285a016c7030a66 0x50c00f4035813a 0x1ae01e8726803f)) (q (w 0x1fe0c981a30bcd 0x1a6c01088110cbd 0x1122045c6870002 0x256270812b03a6) (w 0x89c04a88091439 0x1fe045828d00fe 0x1a2c03f846d0d29 0x434d407f9012))) (q (q (w 0xa3432f86870042 0x137a03fc07f0522 0x224054408b814e 0x25623f81f08113) (w 0x1fa03ac07500fd 0x6b40ec40a7816e 0x8d4278817c8153 0x14041c18058815b)) (q (w 0x13b42c5861103d2 0x5f42ca877b09de 0x26b202cc48f0486 0x1fa058c6e900ee) (w 0x9ec02140b78186 0x1ba405986d1017f 0x1ba413a880881f3 0x9d4071805c8287)))) (q (q (q (w 0x1cc423586e900bb 0x48c27040e38286 0x2c407186e904f6 0x253c02240b181f2) (w 0x38e41a807e808b 0x129a07cc12700fd 0x92c03f409d813a 0x1dc43384de824f)) (q (w 0x16c41ef80c08287 0x27c0a7813f0eea 0x6340da859d0f12 0x27e16a823310fe) (w 0xb7c16e85b50441 0x30603983170ef6 0xfb40a482df01c1 0x3862da861107be))) (q (q (w 0x276059809d0da1 0x1b4404e81190ea1 0x1d9433e80b10166 0x4664138730813b) (w 0x16d414889810cf9 0x4643af80ed0ef6 0x1b4402180b1043e 0x54c04e41198166)) (q (w 0x25dc38984f90cfa 0x25dc38981191022 0x61c005409d8e62 0x216c1b0835d0233) (w 0x4fe235846d0ebe 0x27627c8143013a 0x1d4404f817f0dfd 0x196c0b78125001a)))))) (q (q (q (q (q (w 0x2cc36880b10e42 0x63c0ba8058801b 0x151c005800d0302 0x30c0e2875f08ce) (w 0x1c4c09180c100fe 0xa4414684df0cfa 0x1c8432d880907ae 0x2743b280b10466)) (q (w 0x1cc2006c0b30da2 0x1fa006c00d027e 0x202439540598156 0xb9c3e181de813b) (w 0x2ae057807e813f 0x123c415841303f1 0x2c60cd8278815f 0x1e003819b03dd))) (q (q (w 0x1be43a581e10dc5 0x30611483308167 0x4e11980130f35 0xe2061c25f0351) (w 0x24fc08340398102 0x7f414e410781b6 0x44e089807e8247 0x176a092c19f0b91)) (q (w 0xac403f413f8322 0x526124807e8287 0x8c01280db0c69 0x9620182848047) (w 0x40a7c5250019 0x941be82650402 0x84006402584a6 0xf2c43240218002)))) (q (q (q (w 0x54c099866c82a7 0xd4c2dc85e50ce6 0x8bc282866507ce 0x2240a680210a4a) (w 0x1fc1328001001a 0x96012822b014a 0x100c2828021046d 0x96012837d04ae)) (q (w 0xa82044c2250019 0xf7c022413383b6 0xd74235812e808b 0x1fcc226866d069a) (w 0x3442d800b0326 0x1e6408802100f2 0x9841f1848d0121 0x13c40b2883f0ef2))) (q (q (w 0x1e24119808505aa 0x1dec308858f040e 0x7c0ab4091910e 0x7a430482df00e2) (w 0x8cc010821f0ece 0xf7c30885950b16 0x7e443877b0b6a 0x1e5a038c083019d)) (q (w 0x204400a408383ee 0x33e296800c802b 0x32097c2fb0019 0xc14006414d8606) (w 0x55e187800c82a7 0x320b4c30d0019 0x17c00640ef81de 0x3ce079800c80bf))))) (q (q (q (q (w 0x1fa006c51d0019 0x3c403f41038206 0x416082807e81e3 0x1fa0b5c40500fd) (w 0xaf403f404f809e 0x5de165807e82eb 0x1fa0bec2ab00fd 0x101c03f417f8572)) (q (w 0x57e0af807e831b 0x1fa0b1c16300fd 0x2d403f41018202 0x136026807e816b) (w 0x1fa025c04b00fd 0x97403f415982b2 0x436086807e831f 0x1fa087c10f00fd))) (q (q (w 0x3dc088407f8216 0x1af4063810681ef 0xf344d687730daa 0x1b5409e8668820f) (w 0x42e1eb89ad1022 0x63c0bf80d50dd5 0x4460df821c81ab 0x258438181671419)) (q (w 0x3520b3c8d509c2 0x8b438140d5929a 0x1b544938110831f 0x59c38482870392) (w 0x1e3c03281fb0f9e 0x1af2032c18f08d6 0x1c22088c06503ba 0x27c375817f0216)))) (q (w 0x165c2b7858f02ce 0x1c34408866901aa 0x9ec36a82330222 0x1c0c03286bd0086) (w 0x27e088870d08da 0x3dc56500f5 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1040449),(1,4259869748676089639589028280855962115845038086),(2,9445732885817342558304),(3,6936741470522259316780),(4,63144577096415981166736575117937287174),(5,1327236),(6,140753462083710),(7,3726535070953660391469),(8,1482796),(9,520003635142338116702095508980667689304070),(10,109964116287663),(11,11363649242107861999621),(12,871594416043372474616028250129),(13,869298094726373546),(15,20771378097804237154147269260521734150),(16,532505),(17,170436516552711),(18,139098421993516),(19,3763460089245669244944),(20,11678236816),(21,106115691405456),(22,1157535063719084096),(23,15973531750),(24,140754468479020),(25,563000534916046868),(26,15385147560757058314265),(27,2656538328690782707716),(28,13490462816),(30,4686035998007800078361),(31,2072672),(32,77378373745326616365760556),(33,16980049973),(34,119695462494940364082905094),(35,12953509984),(36,1474612),(37,79724055724060),(38,77524495597596),(39,112709404557340),(40,1783494180170465346),(41,139101174407331),(42,1823983139865886726),(43,1837526928123854914),(44,10268876828),(45,262470491963644309505084358662),(46,12953509990),(47,17248010336),(48,3763460089245669318690),(49,105564190449728),(50,139101107298368),(51,1720444882952609847),(52,1139529465866281024),(53,60450977016729465528754201),(54,106115691372688),(56,14027391117),(57,1387138925356883993),(58,106113677393948),(59,1777760),(60,1876033),(61,124826276785102180816691225),(62,1022596505574975488341207064601),(63,6936696432327499284508),(64,17248559200),(65,869298640253190172),(66,974901),(67,4685909891718998056985),(68,1153025968815718497),(69,17181122656),(70,2576175532481312576006844515188742),(72,309504959495711182306547105820),(74,6936768498718703722540),(75,15705120965),(77,1441205211434975261),(78,125356674416712),(79,1139516271525371968),(81,163418362088262686699541282820),(82,1523770),(83,12147925020),(84,1058436083324649511),(85,88520954478620),(86,562982392571469860),(87,477900470437895051561461538861),(88,6936818041061773451308),(89,93700163573200967367950361),(90,10000310300),(91,14831845404),(93,139102986444988),(94,7969822186296535220247),(95,16980041781),(96,7121298999747529670700),(97,129207985283116),(98,4612172460517820334109),(100,176475307679780),(101,106114751643692),(102,10604445847),(103,17248559230),(104,9445602264933595349036),(105,15973269606),(107,119989614136321549866778630),(108,458083758328876990192964313112),(109,1396146124611698710),(111,15972991078),(112,126941823042827803957633030),(113,140754468429852),(114,8744810659159710703764),(115,115464000900497403604779039),(116,869299194305052832),(117,14832738400),(118,1387164214258737197),(119,131407411134566),(120,102815008776220),(121,122606217838688),(123,1135028615823237149),(124,102815276302364),(125,9445723876418527690848),(126,100617461989524),(127,129207985537068),(128,88521089130524),(129,88521089064988),(130,121506840666140),(131,4381475881750820230564598274899993),(132,14966571105),(134,8117414157133414563868),(135,8117414157133414498332),(136,139103590416448),(137,8117414157133011845148),(138,5608481266640972120088),(139,96725650673923516201844767),(140,13288636518),(141,1581209),(142,106115422937190),(143,109964048506944),(144,103367511445549738097106975),(145,869299194237894700),(146,869298094323433605),(147,106115556016156),(148,855785096552390808),(149,1157553760383803494),(150,103366643703852),(151,106115691405438),(152,1153060605378601056),(153,8670825501939333283884),(154,140754468855996),(157,6789217052025824952348),(158,84628386433217749590450201),(159,1026920231916830820),(160,102815276777516),(161,103916399665180),(164,103916398542876),(165,104465954168934),(166,106115691307134),(167,17249050750),(168,1581152),(169,106115691176062),(170,175928370536465),(171,105015911112830),(172,106113677910044),(173,37726371519691101952776704016102376496093563322374),(174,106390084249003342497554457),(175,106113677860892),(176,106115490029716),(177,106113677795356),(178,563000534916046884),(179,139101106847808),(180,105015911243902),(181,14832738332),(182,26296534919090384597655577),(185,1711436584387452957),(186,106115557138460),(187,139100905971740),(188,14094172729670302965847),(189,66498889928031742979252372),(190,106115557187612),(193,15237582613719718486038),(195,13288890470),(198,16980353052),(203,2097248),(204,15973548134),(206,15369281580),(208,141304224489525),(213,109964048523328),(215,9445602263833748176940),(216,1324114368627269666),(217,7121271974842505527324),(221,12349513876),(225,990910678767517844),(226,1876169),(227,51344007512726368946235315768919498780),(228,101167351922790),(232,11437512780695071793171),(233,130307900096614),(234,102816082649132),(235,102815814148140),(237,129205167022124),(243,17181376608),(245,97318255829036),(246,11437373172956055117849),(247,6936768498718703976492),(249,8707709976289286914092),(250,16980123701),(252,12953518176),(258,104465954168933),(259,3383611),(260,1153060605579976885),(261,4686036000204676046893),(263,15368953965),(264,125357211508836),(267,2474746155117036705663966530387993),(268,869295895434412176),(269,12953493657),(273,77378373745326616365891728),(275,1630392),(276,12953460780),(278,1646773),(279,139100503080984),(286,125907034923189),(308,102258943975479),(309,6936818041613072826412),(311,855787295844098092),(316,6936818041063384121388),(318,139102986403884),(387,102816686727343),(394,208915733127213),(414,1603406818917769252),(417,881479806860929592300569116708),(422,15705350341),(428,179226167279687),(430,1638599),(433,12987079838376689066057),(445,109963377434678),(446,1917132),(463,208915598368813),(480,138551887888487),(552,1711437685778554909),(576,25502392427),(585,10403119255),(620,141295700672576),(668,247607956756579826726766428164),(680,15237708729900702588978),(687,14093884498194169970782),(690,3383639),(710,3252551),(713,125908846977172),(716,3547445),(717,12986944728738331959328),(719,3449143),(726,3350847),(733,3547457),(737,109962035494984),(740,869298094323564692),(749,125355198283876),(754,3514721),(759,3481957),(762,1720444883556589623),(764,10872717398),(769,138549337817212),(804,279253417023684628),(808,115459795042852448668024894),(899,1646775),(950,12618009843414642122777),(953,1769653),(956,208915598770235),(957,3449141),(961,169328482099220),(964,3383607),(967,2097333),(968,17181368501),(969,2097305),(970,3416445),(973,169328750534676),(976,1387164214124494893),(989,3137847),(993,3383679),(994,1139516820946329748),(998,1507481),(1006,4612172460518357049369),(1012,1153060607593291957),(1013,15839568073),(1014,105563988983872),(1015,139102718009528),(1017,15369576612),(1022,1646745),(1023,103366442524835),(1028,1646776),(1029,208915598639163),(1032,153),(1041,869297544769233046),(1042,1646785),(1044,3137917),(1045,4686036004055584038967),(1051,109963377418294),(1063,208915733127260),(1064,208915733127276),(1067,15839568035),(1069,1876101),(1070,562985691509088301),(1078,16980123829),(1084,12986944727637813362713),(1088,101167352012952),(1091,169328482099236),(1150,128656552230976),(1151,17181450423),(1160,1720444884563222575),(1171,4685909891718796730393),(1181,7379512870086816366620),(1185,14093884496544365551703),(1200,2097353),(1209,2097345),(1210,2072769),(1226,1499289),(1230,15369273493),(1231,208915733127269),(1238,1769655),(1250,208915598680141),(1286,125357211066432),(1287,125357748912192),(1290,12617949347),(1318,12617949332)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2455598 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x2044334807d02cd 0x1af4021827b0daa 0x444506407d80ca 0x10fc0b8834281ab) (w 0x41c06e81b10126 0x68406a8027006e 0x142c284858308fe 0xbbc176818d00aa)) (q (w 0x21c1e6813d0032 0x5c38480c70826 0x15a42c785df0bd6 0x444386863d00fa) (w 0x8cc408866902ce 0x1af4021827b0daa 0x5e01f809f00ca 0xf5c0d5401980d2))) (q (q (w 0x5e00b8019004f 0xd740c3885b0fd9 0x11b4386802707ae 0x4ea00cc3d70e06) (w 0xe7c0b98027814e 0xfe00c8772806f 0xbc202ac0f10541 0xd641e681ed0242)) (q (w 0x14402b858d0b5a 0x137a028c4ed010a 0x12344e2885109b2 0x6043f981aa80af) (w 0x1c32032c5990486 0x1a60318467133a 0x14041f385930355 0x119c386820f00d2)))) (q (q (q (w 0x185a034c0170e22 0x1b54119806900ca 0xfc35e8019135a 0x2a032c4670e1a) (w 0x90c06d81810152 0x8cc3bd859f0f42 0x267c07780de80d3 0x1c2406380690c22)) (q (w 0x20444d686690daa 0x6400b87110696 0x1c34032803f0d7a 0x2a034c70d023e) (w 0x11dc0cc407d90ae 0xd441a4806500fa 0x283c1a6806980d2 0x146028876c80fb))) (q (q (w 0x1a6034809700f9 0x7fc26c83e900a1 0x15c3bc850109fa 0x159430880db133e) (w 0x163c3bd86490f12 0x19a436a8783018e 0x1c342448811135a 0x24c0318709089a)) (q (w 0x1af400c8701077e 0x1a400b8711007e 0x1b52028c96106c2 0x185c4d685990f06) (w 0x113438684890a02 0x1af400c809300c6 0x1a400b8711007e 0x18202bc05107ce))))) (q (q (q (q (w 0x36c0c2876d03fe 0x1cc0638243016e 0x19a436a81ed0466 0x26b43c485650b32) (w 0x140430586171022 0x1c4401f86bd0912 0xf9c0328361002e 0xfe00c870900a2)) (q (w 0x39423b81bd01a5 0xfc38687eb089a 0x2024034801900ae 0x3bc017403f80ca) (w 0x140430a85e506c6 0xf9c3818065091e 0x2dc01f835d0e12 0x5ac47e80170e22))) (q (q (w 0x1460348019077e 0x23f402880c31419 0xefc01f870302d6 0x111a028c0690032) (w 0x283202bc70d03a6 0x5c07b838f088e 0x641df803f0e06 0xfc08f401780d2)) (q (w 0x3ac47e805700c3 0xefc0328051002e 0xfc034801906ba 0xfc032835d0232) (w 0x1134030870c802f 0x5e034801700c6 0x6608781eb0541 0x1fa01fc04b021d)))) (q (q (q (w 0x534014405181ea 0x9bc301405782a6 0x18e053825480c3 0x12c026802b00c1) (w 0x75414e40618106 0xbc23b812a80cb 0x44c02685da805f 0x1960b4806480d3)) (q (w 0x1d7203ec19f027d 0x50c0bb86f910ba 0x44371807d04b2 0x1f407e4083814e) (w 0x137a041c0a70106 0x1e4204bc07700be 0x40b9875d029e 0x79a04fc0830022))) (q (q (w 0x16cc3ca809f00be 0x204433b8145064e 0x4410f80010106 0x16ec04d409f84e6) (w 0x87c3ae81730c2e 0x1d740b981968153 0x87c19385b30f2a 0x4d400640c3828a)) (q (w 0x4c410481570212 0x5b405280c30566 0x204433b809f0dc6 0x40418011043e) (w 0x17c0b9875c801b 0x343a5409f829e 0xc9c2d98795013e 0x20c4088677028a)))))) (q (q (q (q (q (w 0x36008821f0002 0x1c3414183bb0fdd 0xa0c3f487c5001a 0x20e006870d0a66) (w 0x1f42ed80b90b91 0x1f6006870d142a 0x7e424787dd0139 0x1f40ba811b0cee)) (q (w 0x1d74006870d0506 0x492006c0110106 0x5d4031407d8172 0x20e0b1802880c7) (w 0x5640b180cb0445 0x13c08940418082 0x249c3a5404f82d6 0x19dc0a78792813f))) (q (q (w 0x25d438680010042 0x40a780e28173 0x2d409685da8187 0x1dc07d80710226) (w 0x1c340a48075016e 0x13400540d592c2 0x164026c113025a 0x19dc0558149016e)) (q (w 0xfa02cc0d50042 0x7ca055c0b701ea 0x83401c847f00e2 0x2ac02b80291056) (w 0x2e43ae81370196 0x3ec09381af0dc6 0x1d405b8005081a 0x2ca01cc6f900ee)))) (q (q (q (w 0x32c07980670f76 0x142068039066e 0x46c03b80b70cee 0x49c03a81af0dc6) (w 0x22c33b40058df2 0x164002870d0042 0x17c0408210800b 0x5240344005800a)) (q (w 0x6607880188073 0xe402cc0b50bb5 0x8a413a83308073 0xdf4078813280bf) (w 0xcdc01c816b0196 0xa2033c70d024e 0x19c0b1815900ca 0x1c34093812f04de))) (q (q (w 0x1c34093805080cb 0x163c2a8803e80a3 0x24c019879b07ce 0x54c02b804b00a2) (w 0x1be4278823505a6 0x1d7400686cb00ca 0x34438681270172 0x1201fc70d024e)) (q (w 0x58c02b81590112 0x1c34067870d007e 0x14608d870c807f 0x1416980870e95) (w 0x75c02a4057807e 0x49c19b80670196 0x15c37140558e1a 0x14433b8127035e))))) (q (q (q (q (w 0x1b8a028c70d00aa 0x140d78055813e 0x19dc01f870d024e 0x14602886f91022) (w 0x176a032c07b0bbd 0xa8408180b104d6 0x32c093802b03aa 0x1440b181590052)) (q (w 0x9dc02040678e1a 0xfc0028055024e 0x1c34028815f0cee 0x19da020c0670df2) (w 0x48c386811b00ae 0x49c027837d03b6 0x6c37180590e1a 0xe40b5837d03b6))) (q (q (w 0x6e386812701f2 0x208c2cd80650dc5 0x1d2c066872b0826 0x7bc0bd83c907ae) (w 0xa8408281030202 0x56433b802903aa 0xcb4195832f02c6 0x1b2c00d813902be)) (q (w 0x1c340938005001a 0x17a00dc041007e 0x81c3e1800305a6 0x594046860b0dc6) (w 0x193c1f3880b0066 0xfc09380850e36 0x1b2c00d86f9046a 0x1c3405c875d001a)))) (q (q (q (w 0x1b8c13b82188007 0x12c3a58493124e 0x140018113021a 0x6c37c803f024e) (w 0xe386811b0cee 0x16c037806d00bd 0x39c48884810dc6 0x81c3e18611038e)) (q (w 0x163c3bd83ef07d2 0xc049879b0066 0x14042871b0c9e 0x8d401f870d024e) (w 0x34365801b0df2 0x1b8a001c0b90eba 0x19dc3a589270252 0x57c386832b065a))) (q (q (w 0x10400d86f90006 0xe01f870d000a 0xc01082910ced 0xc01086770f9a) (w 0x1606789728007 0x204433b80210e1a 0x2e418a875c8037 0x840a8870c8067)) (q (w 0x1d2a01cc8110cee 0x182c00686cb00f6 0xc40886770066 0x6e01c801b0dc6) (w 0x1c340108677132a 0x9d406784e0807f 0xfe01f801b0083 0x6c00080470e19))))))) (q (q (q (q (q (q (w 0x5e43a54047807e 0x2024395846b0296 0x9ec019860b0f86 0x6c05c875d0006) (w 0x2f2001c047007e 0x5c42ed82630076 0x1b2c119808502de 0x2a429c401b801a)) (q (w 0x24c04c80a10036 0x167c3c1888707b2 0x1c6c32780e10ef6 0xe405c875d0006) (w 0x1b2c01086770522 0x2654371401b801a 0x1c3401086770036 0x178443c809c8037))) (q (q (w 0x204433b8147006a 0xfcc00686cb051a 0x2e43ae80030072 0xa0c0d940038036) (w 0x11b4404866c801b 0xce236872e8037 0x914051808f02b5 0x16ec2cc811702aa)) (q (w 0x1de43058617040e 0x614042823509e2 0xd605280910316 0x1e0c0d681d101ad) (w 0x34c0aa8045110e 0x3bc3c485bb0b32 0x14041be860b0c2e 0x4540e183e702d6)))) (q (q (q (w 0x21424482930282 0x19941eb86250cd6 0x19ac24480350e0e 0x199400880490c4a) (w 0xfcc06c40358e0e 0x20443368809006a 0x25c001846d08ce 0x204433d4035802e)) (q (w 0xd600b8021006a 0x12401a82910085 0x5c01a80250022 0x1cbc3fe867a804b) (w 0x8c19e846d003e 0x163c2ca87890bde 0x84245825b01da 0x7e0018189002e))) (q (q (w 0xd623687070cd9 0x8400f88110cca 0x5c01280030092 0xa1c05381ba803f) (w 0x84332401f803e 0x3c06182688073 0x84408822f0cca 0x7c01280030092)) (q (w 0x29c526400f802e 0x3e00f800f02ee 0xd401c80c90135 0x840c48811043e) (w 0x9404b80030092 0x53c3c7401f801e 0x8b400f4021803e 0x87c0628032803f))))) (q (q (q (q (w 0xc010801f0916 0x5c0078025012e 0x7e2338002801f 0x3a006c2410019) (w 0x2b4052400f800a 0x960ac80828043 0x92019c27f00c5 0x82c0244035860e)) (q (w 0x5a01cc00f0006 0xee0078001104a 0xc23681f50e5d 0xec0078001002e) (w 0x474010403f8092 0x12400080170db2 0x119c01d803908da 0x3c01f80490312))) (q (q (w 0x1f42e140218006 0x11b439782bf00a6 0x400b803b0006 0x9a01cc021001e) (w 0x19b439380af007a 0x400b811b0506 0x3c010803b08da 0x1942013c0030072)) (q (w 0xc36c820505a6 0x574006403f801e 0x13941e481c90cca 0x9c01f83a708d6) (w 0x182c30a87c30bca 0xa0c01d811b006e 0xe40108001002e 0x2043c7400d801e)))) (q (q (q (w 0x400b8021001a 0x754150400d801e 0x2d430140218052 0x40a88016804f) (w 0x400b4037801e 0x49c00c80ca8003 0xe608d867a8033 0x6a01dc11b0cc9)) (q (w 0x6e001828d0236 0x634006812704f9 0x116006804c807f 0x2a023c9270e9d) (w 0x2094393404b8162 0x13ec305846d00f6 0x34093804507ce 0x6c01b800f09d6))) (q (q (w 0x1392022c0030912 0x3a2026c3bb051a 0x3c04382d30032 0x660068127006e) (w 0x13400c81410bf1 0x6c0068045016a 0x40c0a0804a8033 0xac01481d50542)) (q (w 0x49c00c815902c6 0x8c0094019801a 0x1e2410387c30b32 0x2943bc860b0c2e) (w 0x3c00184890032 0x7c00680110092 0xc40488368027 0x2a009c013051a)))))) (q (q (q (q (q (w 0x1fc17c829b000e 0x49c135828d0662 0x180a003c00d0452 0x5640b180290162) (w 0x1841358027000e 0x1e0068229024e 0x1b9c00380470149 0x6c01b800f0026)) (q (w 0xbd401a805e800f 0x1a009c275024e 0x1e01f801f00ba 0xcfc38f84eb042d) (w 0x19ac00780370682 0x12436b8233010a 0x2ea00cc00d0022 0x17200dc127031a))) (q (q (w 0x46c00d801908ce 0x40068003000e 0x340084007801e 0x19b41b18672801b) (w 0xa3401b811b1012 0x1794039800f0002 0x114430b86150b32 0x3c003803707e6)) (q (w 0x4f403d85688023 0x1c01b874f0033 0x3c00081f5001e 0xa3402180388037) (w 0x3c00880010036 0xc2008c00d0092 0xf436f401b8a66 0x1c01b81f50dce)))) (q (q (q (w 0x4400780010076 0x2003c00d0092 0xc233800f00ba 0xe0e28001800e) (w 0x2003c19d0001 0x111c000400d8892 0x4607f8000801f 0x200fc8570001)) (q (w 0x1e40004023847a 0x2a013c0170003 0x34007801d003e 0xa34113802e8017) (w 0x2e013800b12e6 0x58c0ac802b0041 0x1e54427400d82fa 0x762fa800a801f))) (q (q (w 0x9e200fc28d0181 0x1c012800d0206 0x86235800a801b 0xb4c052800d003d) (w 0x19b43938087124e 0xdec01081270006 0x1c9a006c00b0006 0x11ac00cc66d0032)) (q (w 0xc1bd8049001a 0xb4071400d8016 0x163c30580090782 0xf344938183014a) (w 0x19043938413018e 0x12418c866d0e2a 0x2c006800306f6 0x8400c40098042))))) (q (q (q (q (w 0x124001837b0012 0x2543bc40098016 0x54052801103c6 0x4c11480071102) (w 0x1e5409382770006 0x1c9c01e89430c3a 0xf0427584b10cda 0x2c00180090036)) (q (w 0xc52003c00b08d6 0x12c4042855f1052 0x2fc1e0400d8016 0x1243938413001a) (w 0x2c00380030012 0x2a003c1510042 0x46c00340098782 0x1ffc49d4005800a))) (q (q (w 0x5d4001827f02c2 0x3c30e4007800a 0x8c37783f3003a 0x1b640038003000a) (w 0x544005846b0006 0x360198004800f 0x21b400380030011 0x14cc0044007800a)) (q (w 0x1e3c00380ce8013 0x1ac3364007800a 0x2c2358003001a 0x2c00180088017) (w 0x1410d800711fe 0x5c0a880070082 0x2 0x0)))) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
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
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h52 h56 h58 h64 h73 h84 h105 h107 h109 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u116 := (R u52 Z2647 52)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u105 (R u101 (R u65 Z1703 65) 101) 105)
  have u106 := (R (R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107) u109 109)
  have u42 := (R u106 Z2117 106)
  have good : Claims4 f s2455598 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u7 Z1148 7),Z2371,Z3840⟩,⟨(R u71 Z362 71),Z1432,(R u56 Z2755 56),Z3962⟩,⟨Z679,Z1586,(R (R (R Z3184 u30 30) u58 58) u64 64),Z4065⟩,⟨Z864,(R u37 Z1913 37),Z3503,Z864⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u56 Z1202 56),(R (R Z2430 u107 107) u109 109),Z3885⟩,⟨Z457,(R Z1497 u125 125),Z2798,Z4001⟩,⟨(R u7 Z722 7),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z3260 u123 123) u125 125),Z4101⟩,⟨(R u84 Z905 84),(R u101 (R u71 Z2000 71) 101),Z3578,(R u84 Z905 84)⟩⟩,⟨⟨(R u84 Z186 84),Z1288,(R u57 Z2506 57),Z3915⟩,⟨Z497,Z1540,(R u56 (R u52 Z2866 52) 56),Z4022⟩,⟨Z765,(R u37 (R u1 Z1678 1) 37),Z3324,Z4128⟩,⟨(R u84 Z1010 84),(R Z2191 u41 41),Z3649,(R u84 Z1010 84)⟩⟩,⟨⟨(R u71 Z321 71),(R Z1364 u28 28),(R (R (R Z2644 u113 113) u116 116) u123 123),Z3941⟩,⟨(R Z572 u28 28),Z1560,(R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124),Z4043⟩,⟨Z797,Z1818,Z3390,Z4160⟩,⟨(R Z1072 u69 69),(R u37 Z2278 37),Z3759,(R Z1072 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u71 Z1165 71),Z2375,Z3868⟩,⟨(R u71 Z369 71),(R u124 Z1436 124),(R u56 Z2764 56),Z3966⟩,⟨Z689,Z1591,(R (R Z3207 u122 122) u125 125),(R Z4071 u107 107)⟩,⟨Z882,(R u101 Z1935 101),Z3528,Z882⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u84 Z1219 84),Z2448,Z3897⟩,⟨Z478,Z1528,(R Z2803 u120 120),Z4006⟩,⟨(R u71 Z736 71),Z1636,Z3294,Z4107⟩,⟨Z909,(R u56 Z2031 56),Z3596,Z909⟩⟩,⟨⟨(R Z272 u5 5),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z2589 u113 113) u116 116) u122 122),(R Z3924 u107 107)⟩,⟨Z512,Z1544,(R u57 Z2922 57),Z4027⟩,⟨Z772,(R u106 Z1752 106),Z3331,(R Z4140 u107 107)⟩,⟨(R (R u84 Z1021 84) u116 116),Z2223,Z3670,(R (R u84 Z1021 84) u116 116)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z1389 u89 89) u123 123),(R u52 Z2650 52),Z3945⟩,⟨Z599,Z1568,(R u124 (R (R Z3104 u116 116) u122 122) 124),Z4049⟩,⟨Z803,(R Z1865 u116 116),Z3432,Z803⟩,⟨(R Z1102 u30 30),Z2332,Z3764,(R Z1102 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u71 Z1172 71),Z2385,Z3876⟩,⟨(R u1 Z398 1),(R u124 (R u84 Z1440 84) 124),Z2770,(R Z3972 u107 107)⟩,⟨Z703,Z1597,(R Z3232 u64 64),Z4077⟩,⟨(R u84 Z892 84),(R u101 Z1941 101),Z3564,(R u84 Z892 84)⟩⟩,⟨⟨Z141,(R Z1232 u120 120),(R Z2460 u64 64),Z3903⟩,⟨(R u106 Z482 106),Z1532,(R u56 Z2811 56),Z4011⟩,⟨(R u71 Z745 71),Z1653,(R u124 Z3302 124),Z4113⟩,⟨(R Z940 u20 20),(R u106 (R u105 Z2145 105) 106),Z3614,(R Z940 u20 20)⟩⟩,⟨⟨(R Z295 u69 69),(R Z1335 u89 89),(R (R Z2593 u116 116) u122 122),Z3928⟩,⟨Z547,Z1552,(R u57 Z3010 57),Z4033⟩,⟨Z776,(R u106 Z1758 106),Z3341,(R Z4146 u107 107)⟩,⟨(R Z1046 u5 5),Z2241,Z3722,(R Z1046 u5 5)⟩⟩,⟨⟨(R u7 Z336 7),(R u84 Z1422 84),(R u37 Z2703 37),Z3950⟩,⟨Z628,Z1577,(R u57 Z3112 57),Z4054⟩,⟨(R u1 Z814 1),(R u37 Z1873 37),Z3439,(R u1 Z814 1)⟩,⟨Z1124,Z2344,Z3821,Z1124⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1184,Z2394,Z3880⟩,⟨Z446,(R Z1472 u30 30),Z2786,Z3978⟩,⟨(R u7 Z713 7),Z1606,(R Z3236 u64 64),Z4089⟩,⟨(R u84 Z901 84),(R u37 (R u7 Z1974 7) 37),Z3570,(R u84 Z901 84)⟩⟩,⟨⟨(R u84 Z179 84),(R u57 Z1245 57),Z2487,Z3907⟩,⟨(R u106 Z486 106),Z1536,Z2845,Z4017⟩,⟨Z758,Z1657,Z3317,Z4120⟩,⟨(R u84 Z952 84),(R u106 Z2154 106),Z3618,(R u84 Z952 84)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z1339 u89 89) u122 122),Z2607,Z3936⟩,⟨(R Z567 u28 28),Z1556,(R u57 Z3014 57),Z4038⟩,⟨Z787,Z1787,Z3384,Z4152⟩,⟨Z1056,(R u124 (R u106 Z2265 106) 124),Z3753,Z1056⟩⟩,⟨⟨(R u7 Z342 7),(R u84 Z1428 84),(R u101 Z2736 101),Z3955⟩,⟨Z670,Z1582,Z3158,Z4059⟩,⟨(R u65 Z840 65),(R u101 Z1889 101),Z3456,(R u65 Z840 65)⟩,⟨(R u7 Z1135 7),(R u106 Z2366 106),Z3830,(R u7 Z1135 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u7 Z1149 7),(R u106 Z2372 106),Z3854⟩,⟨(R u71 Z364 71),(R u124 Z1433 124),(R u56 Z2757 56),Z3963⟩,⟨Z680,Z1588,Z3199,Z4067⟩,⟨Z869,(R u37 Z1914 37),Z3505,Z869⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u84 Z1209 84),Z2435,Z3886⟩,⟨(R Z462 u42 42),(R (R Z1498 u89 89) u125 125),Z2799,Z4002⟩,⟨(R u7 Z723 7),(R (R Z1630 u30 30) u64 64),(R (R Z3263 u123 123) u125 125),Z4103⟩,⟨(R u84 Z906 84),Z2011,Z3579,(R u84 Z906 84)⟩⟩,⟨⟨(R u84 Z187 84),(R (R (R Z1310 u28 28) u30 30) u58 58),Z2541,Z3916⟩,⟨Z499,Z1541,(R u56 (R u52 Z2878 52) 56),Z4023⟩,⟨Z768,Z1712,Z3325,Z4129⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z2193 u41 41),Z3663,(R (R u84 Z1018 84) u116 116)⟩⟩,⟨⟨(R u71 Z322 71),(R Z1365 u28 28),(R (R Z2645 u116 116) u123 123),Z3942⟩,⟨Z595,Z1562,(R u124 (R (R Z3101 u122 122) u123 123) 124),Z4044⟩,⟨Z798,(R u52 Z1828 52),Z3395,Z4161⟩,⟨(R Z1075 u69 69),(R u37 Z2285 37),Z3760,(R Z1075 u69 69)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R u71 Z1167 71),(R Z2379 u109 109),Z3873⟩,⟨Z386,(R u84 Z1437 84),(R u56 Z2766 56),Z3968⟩,⟨Z699,Z1592,(R (R Z3209 u122 122) u125 125),Z4072⟩,⟨Z884,(R u101 Z1936 101),Z3531,Z884⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u84 Z1220 84),Z2450,Z3898⟩,⟨(R u106 Z479 106),Z1529,Z2806,Z4007⟩,⟨(R u71 Z739 71),Z1642,(R u124 Z3296 124),Z4108⟩,⟨Z910,(R Z2058 u120 120),Z3610,Z910⟩⟩,⟨⟨Z287,Z1325,(R (R Z2590 u113 113) u116 116),Z3925⟩,⟨Z525,Z1545,(R u57 Z2925 57),Z4028⟩,⟨Z773,(R u106 Z1753 106),Z3333,(R Z4141 u107 107)⟩,⟨(R (R u84 Z1022 84) u116 116),Z2228,Z3716,(R (R u84 Z1022 84) u116 116)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z1390 u89 89) u123 123),(R u56 (R u52 Z2653 52) 56),Z3946⟩,⟨Z602,Z1569,(R u57 Z3106 57),Z4050⟩,⟨Z806,(R Z1868 u116 116),Z3433,Z806⟩,⟨Z1105,Z2333,Z3775,Z1105⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u71 Z1174 71),Z2388,Z3877⟩,⟨Z440,Z1447,Z2771,Z3973⟩,⟨Z704,Z1598,(R Z3233 u64 64),Z4078⟩,⟨(R u84 Z894 84),(R u37 (R u7 Z1962 7) 37),Z3566,(R u84 Z894 84)⟩⟩,⟨⟨Z156,(R u57 Z1239 57),(R Z2461 u64 64),Z3904⟩,⟨Z483,Z1533,(R u56 Z2815 56),Z4012⟩,⟨(R u71 Z748 71),Z1654,(R u124 Z3303 124),(R Z4116 u107 107)⟩,⟨(R u84 Z945 84),(R u106 (R u105 Z2148 105) 106),Z3615,(R u84 Z945 84)⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z1336 u89 89) u122 122),Z2594,Z3929⟩,⟨Z548,Z1553,(R u57 Z3011 57),Z4034⟩,⟨Z777,(R Z1761 u97 97),Z3351,Z4147⟩,⟨(R Z1049 u5 5),(R u124 (R u106 Z2261 106) 124),Z3724,(R Z1049 u5 5)⟩⟩,⟨⟨(R u7 Z339 7),(R u124 Z1424 124),(R u37 Z2710 37),(R Z3952 u107 107)⟩,⟨(R (R (R Z647 u69 69) u73 73) u109 109),Z1579,(R u57 Z3116 57),Z4055⟩,⟨(R u1 Z817 1),(R u37 Z1879 37),Z3443,(R u1 Z817 1)⟩,⟨Z1126,Z2345,Z3823,Z1126⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u56 Z1191 56),Z2401,Z3881⟩,⟨Z451,Z1487,Z2788,Z3979⟩,⟨(R u7 Z714 7),Z1614,Z3246,Z4091⟩,⟨(R u84 Z902 84),(R u101 (R u71 Z1988 71) 101),Z3572,(R u84 Z902 84)⟩⟩,⟨⟨(R u84 Z181 84),(R u57 Z1248 57),(R u57 Z2490 57),Z3908⟩,⟨(R Z487 u73 73),Z1537,(R Z2855 u120 120),Z4018⟩,⟨Z759,Z1658,Z3319,Z4121⟩,⟨Z958,(R u106 Z2156 106),Z3619,Z958⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1341,Z2610,Z3937⟩,⟨(R Z569 u28 28),Z1557,(R u57 Z3015 57),Z4039⟩,⟨Z790,Z1788,Z3385,Z4153⟩,⟨Z1058,(R u124 Z2266 124),Z3756,Z1058⟩⟩,⟨⟨(R u7 Z344 7),(R u124 (R u84 Z1429 84) 124),(R u101 Z2742 101),Z3958⟩,⟨(R Z673 u30 30),Z1583,(R (R Z3179 u58 58) u64 64),Z4060⟩,⟨(R u65 Z843 65),(R u101 Z1896 101),Z3469,(R u65 Z843 65)⟩,⟨(R u7 Z1137 7),(R u106 Z2367 106),Z3833,(R u7 Z1137 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1151,(R u106 Z2373 106),Z3861⟩,⟨(R u71 Z366 71),(R u84 Z1434 84),Z2758,Z3964⟩,⟨Z682,Z1589,(R (R Z3205 u122 122) u125 125),Z4068⟩,⟨Z873,(R u37 Z1915 37),Z3519,Z873⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1210,Z2437,Z3895⟩,⟨(R Z465 u42 42),(R (R Z1499 u89 89) u125 125),(R Z2800 u120 120),Z4003⟩,⟨(R u7 Z725 7),(R (R Z1631 u28 28) u64 64),(R u124 Z3291 124),Z4104⟩,⟨Z907,(R u56 Z2025 56),Z3589,Z907⟩⟩,⟨⟨Z189,(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z2566 u58 58),Z3920⟩,⟨Z500,Z1542,(R (R u56 Z2883 56) u64 64),Z4024⟩,⟨Z770,(R u106 Z1749 106),Z3327,Z4130⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z2194 u41 41),Z3665,(R (R u84 Z1019 84) u116 116)⟩⟩,⟨⟨(R u71 Z327 71),(R Z1366 u28 28),(R (R Z2646 u113 113) u123 123),Z3943⟩,⟨Z596,Z1563,(R u124 (R (R (R Z3102 u116 116) u122 122) u123 123) 124),Z4045⟩,⟨Z800,(R u52 Z1837 52),Z3412,Z4167⟩,⟨Z1076,(R u37 Z2291 37),Z3762,Z1076⟩⟩⟩,⟨⟨⟨Z35,(R u71 Z1169 71),Z2382,Z3874⟩,⟨(R u1 Z389 1),(R u124 (R u84 Z1438 84) 124),(R u56 Z2767 56),Z3969⟩,⟨Z701,Z1594,Z3211,Z4073⟩,⟨(R Z887 u20 20),(R u101 Z1937 101),Z3540,(R Z887 u20 20)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1222,(R Z2456 u64 64),Z3901⟩,⟨Z480,Z1530,(R u56 Z2808 56),(R Z4009 u107 107)⟩,⟨(R u71 Z740 71),Z1651,(R u124 Z3297 124),Z4109⟩,⟨Z917,(R Z2060 u120 120),Z3612,Z917⟩⟩,⟨⟨Z290,Z1326,(R (R (R Z2591 u113 113) u116 116) u122 122),Z3926⟩,⟨(R (R Z541 u73 73) u107 107),Z1546,(R u57 Z2927 57),Z4029⟩,⟨Z774,(R u106 Z1755 106),Z3337,(R Z4142 u107 107)⟩,⟨Z1023,Z2230,Z3718,Z1023⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z1391 u89 89) u123 123),(R u56 (R u52 Z2659 52) 56),Z3948⟩,⟨(R Z621 u5 5),Z1571,(R u57 Z3110 57),Z4051⟩,⟨Z809,(R Z1869 u116 116),Z3434,Z809⟩,⟨Z1121,Z2339,Z3776,Z1121⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u71 Z1175 71),Z2389,Z3878⟩,⟨Z441,(R Z1469 u30 30),Z2773,Z3974⟩,⟨Z705,Z1603,(R Z3234 u64 64),Z4079⟩,⟨Z895,(R u37 (R u7 Z1971 7) 37),Z3568,Z895⟩⟩,⟨⟨Z159,(R u57 Z1242 57),Z2475,Z3905⟩,⟨(R u106 Z484 106),Z1534,Z2832,Z4015⟩,⟨(R u71 Z749 71),Z1655,(R u124 Z3309 124),Z4118⟩,⟨(R u84 Z947 84),(R u106 (R u105 Z2150 105) 106),Z3616,(R u84 Z947 84)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z1337 u89 89) u122 122),(R u52 Z2601 52),Z3930⟩,⟨Z551,Z1554,(R u57 Z3012 57),Z4035⟩,⟨Z778,Z1765,Z3380,Z4148⟩,⟨Z1051,(R u106 Z2262 106),Z3746,Z1051⟩⟩,⟨⟨(R u7 Z340 7),(R u84 Z1425 84),(R u37 Z2716 37),Z3953⟩,⟨(R (R (R Z651 u69 69) u73 73) u109 109),Z1580,(R u57 Z3117 57),(R Z4057 u107 107)⟩,⟨(R u1 Z821 1),(R u37 Z1880 37),Z3446,(R u1 Z821 1)⟩,⟨Z1127,Z2349,Z3826,Z1127⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1196,Z2408,Z3882⟩,⟨Z452,(R (R Z1495 u89 89) u125 125),Z2796,Z3999⟩,⟨(R u7 Z716 7),(R (R Z1627 u28 28) u30 30),(R (R Z3258 u123 123) u125 125),Z4093⟩,⟨(R u84 Z903 84),(R u101 (R u71 Z1997 71) 101),Z3574,(R u84 Z903 84)⟩⟩,⟨⟨(R u84 Z183 84),(R u57 Z1250 57),(R u57 Z2493 57),Z3909⟩,⟨Z493,Z1538,(R Z2856 u120 120),Z4019⟩,⟨Z761,(R u37 (R u1 Z1666 1) 37),Z3321,Z4122⟩,⟨(R u84 Z998 84),(R u106 Z2158 106),Z3620,(R u84 Z998 84)⟩⟩,⟨⟨(R u71 Z319 71),(R Z1362 u28 28),(R (R (R Z2641 u113 113) u116 116) u123 123),Z3938⟩,⟨(R Z570 u28 28),Z1558,(R u124 Z3097 124),Z4040⟩,⟨Z794,(R (R Z1813 u97 97) u107 107),Z3386,Z4156⟩,⟨Z1060,(R u124 Z2268 124),Z3757,Z1060⟩⟩,⟨⟨Z360,(R u124 Z1430 124),(R (R Z2748 u113 113) u125 125),Z3959⟩,⟨(R Z675 u30 30),Z1584,(R (R (R Z3180 u30 30) u58 58) u64 64),Z4063⟩,⟨(R u65 Z849 65),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u109 109),Z3488,(R u65 Z849 65)⟩,⟨(R u7 Z1145 7),(R u106 Z2368 106),Z3835,(R u7 Z1145 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u71 Z1163 71),(R u106 Z2374 106),Z3866⟩,⟨(R u71 Z368 71),(R u124 (R u84 Z1435 84) 124),Z2762,Z3965⟩,⟨Z683,Z1590,(R (R Z3206 u122 122) u125 125),Z4069⟩,⟨Z881,(R u101 Z1934 101),Z3524,Z881⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u84 Z1213 84),Z2442,Z3896⟩,⟨Z477,Z1527,(R Z2802 u120 120),Z4005⟩,⟨(R u71 Z733 71),(R (R (R Z1632 u28 28) u30 30) u64 64),Z3293,(R Z4106 u107 107)⟩,⟨Z908,(R u56 Z2028 56),Z3593,Z908⟩⟩,⟨⟨Z264,(R (R Z1312 u28 28) u58 58),(R (R (R Z2588 u113 113) u116 116) u122 122),(R Z3923 u107 107)⟩,⟨Z503,Z1543,(R u57 Z2919 57),(R Z4026 u107 107)⟩,⟨Z771,Z1750,Z3328,Z4131⟩,⟨(R (R u84 Z1020 84) u116 116),Z2195,Z3666,(R (R u84 Z1020 84) u116 116)⟩⟩,⟨⟨(R u71 Z330 71),Z1367,(R u56 (R u52 Z2648 52) 56),Z3944⟩,⟨Z598,Z1566,(R u124 (R (R Z3103 u116 116) u123 123) 124),Z4048⟩,⟨Z801,Z1853,Z3415,Z801⟩,⟨(R Z1100 u30 30),Z2329,Z3763,(R Z1100 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u71 Z1171 71),Z2383,Z3875⟩,⟨(R u1 Z392 1),(R u124 Z1439 124),(R u56 Z2768 56),Z3970⟩,⟨Z702,Z1595,Z3231,Z4074⟩,⟨(R u84 Z891 84),(R u101 Z1939 101),Z3563,(R u84 Z891 84)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u84 Z1225 84),(R Z2458 u64 64),Z3902⟩,⟨(R u106 Z481 106),Z1531,(R u56 Z2810 56),Z4010⟩,⟨(R u71 Z742 71),Z1652,Z3300,Z4112⟩,⟨Z928,(R Z2061 u120 120),Z3613,Z928⟩⟩,⟨⟨Z293,Z1331,(R (R Z2592 u113 113) u122 122),Z3927⟩,⟨Z546,Z1548,(R (R u57 (R Z2929 u41 41) 57) u58 58),Z4032⟩,⟨Z775,(R u106 Z1756 106),Z3339,(R Z4145 u107 107)⟩,⟨Z1030,Z2232,Z3719,Z1030⟩⟩,⟨⟨Z334,(R (R Z1393 u89 89) u123 123),Z2700,Z3949⟩,⟨(R Z625 u5 5),Z1572,(R u57 Z3111 57),Z4053⟩,⟨Z811,(R Z1870 u116 116),Z3437,Z811⟩,⟨Z1123,Z2343,Z3780,Z1123⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1182,Z2392,Z3879⟩,⟨Z443,(R Z1470 u30 30),Z2784,Z3975⟩,⟨(R u7 Z707 7),Z1604,(R Z3235 u64 64),(R Z4087 u107 107)⟩,⟨Z899,(R u37 (R u7 Z1973 7) 37),Z3569,Z899⟩⟩,⟨⟨(R Z164 u20 20),(R u57 Z1244 57),Z2484,Z3906⟩,⟨(R u106 Z485 106),Z1535,Z2843,Z4016⟩,⟨(R u71 Z751 71),Z1656,(R Z3314 u120 120),Z4119⟩,⟨(R u84 Z948 84),(R u106 (R u105 Z2152 105) 106),Z3617,(R u84 Z948 84)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z1338 u89 89) u122 122),(R u52 Z2604 52),Z3935⟩,⟨Z561,Z1555,(R u57 Z3013 57),Z4036⟩,⟨Z780,Z1773,Z3382,Z4151⟩,⟨Z1054,(R u124 (R u106 Z2263 106) 124),Z3752,Z1054⟩⟩,⟨⟨(R u7 Z341 7),(R u124 Z1427 124),(R u101 Z2729 101),Z3954⟩,⟨Z652,Z1581,(R u57 Z3118 57),Z4058⟩,⟨(R u1 Z823 1),(R u37 (R Z1888 u5 5) 37),Z3449,(R u1 Z823 1)⟩,⟨Z1128,(R Z2351 u42 42),Z3829,Z1128⟩⟩⟩,⟨⟨⟨Z87,(R u56 Z1197 56),Z2418,Z3883⟩,⟨Z454,(R (R Z1496 u89 89) u125 125),Z2797,Z4000⟩,⟨(R u7 Z720 7),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z3259 u123 123) u125 125),Z4099⟩,⟨(R u84 Z904 84),(R u101 (R u71 Z1999 71) 101),Z3575,(R u84 Z904 84)⟩⟩,⟨⟨(R u84 Z184 84),(R u57 Z1251 57),(R u57 Z2497 57),Z3910⟩,⟨Z496,Z1539,(R u56 Z2863 56),Z4020⟩,⟨Z764,(R u37 (R u1 Z1672 1) 37),Z3322,Z4123⟩,⟨(R u84 Z1001 84),(R (R u106 Z2169 106) u122 122),Z3645,(R u84 Z1001 84)⟩⟩,⟨⟨(R u71 Z320 71),(R Z1363 u28 28),(R (R (R Z2642 u113 113) u116 116) u123 123),Z3939⟩,⟨(R Z571 u28 28),Z1559,(R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124),(R Z4042 u107 107)⟩,⟨Z796,(R (R Z1817 u97 97) u107 107),Z3388,Z4157⟩,⟨Z1067,(R u124 Z2269 124),Z3758,Z1067⟩⟩,⟨⟨(R u71 Z361 71),(R u84 Z1431 84),Z2753,Z3961⟩,⟨(R Z678 u30 30),Z1585,(R (R (R Z3181 u30 30) u58 58) u64 64),Z4064⟩,⟨(R (R Z859 u89 89) u113 113),(R u37 Z1907 37),Z3501,(R (R Z859 u89 89) u113 113)⟩,⟨(R u7 Z1146 7),Z2369,Z3837,(R u7 Z1146 7)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
