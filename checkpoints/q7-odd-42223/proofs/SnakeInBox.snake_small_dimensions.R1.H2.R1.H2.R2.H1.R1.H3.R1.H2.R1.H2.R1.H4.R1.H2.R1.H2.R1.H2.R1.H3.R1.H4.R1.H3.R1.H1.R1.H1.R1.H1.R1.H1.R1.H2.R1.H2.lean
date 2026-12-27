import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2292738 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3309933) (lf 286725) (lf 286725)) (lf 53330676293657) (lf 105015911309471) (lf 123709890896033)) (node (node (lf 95118293049477) (lf 94568469331996) (lf 95118293049477) (lf 95118293049477)) (lf 11879637157) (lf 40136939708425) (lf 15906726059)) (node (node (lf 10182728842672787832836) (lf 109964048269376) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1433647) (lf 1958095) (lf 8389615723)) (node (node (lf 87421711769747) (lf 14362116182) (lf 87421711769747) (lf 87421711769747)) (lf 101167352037526) (lf 1810525) (lf 3227925))) (node (node (node (lf 2483134469) (lf 12214919222) (lf 2483134469) (lf 2483134469)) (lf 123708011454621) (lf 292768064666468384) (lf 7181459491)) (node (node (lf 1187975) (lf 139648446742556) (lf 1187975) (lf 1187975)) (lf 1400875) (lf 8560262142083443769540) (lf 131957302050988)) (node (node (lf 84022336846697872777953286) (lf 14362001475) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12819226795) (lf 5839167571) (lf 2089087)) (node (node (lf 88521223397525) (lf 139653412798566) (lf 88521223397525) (lf 88521223397525)) (lf 4501284810151336230954) (lf 68725718491165) (lf 3227943))) (node (node (node (lf 73735) (lf 14362001415) (lf 73735) (lf 73735)) (lf 11476967587) (lf 9445602264933327044768) (lf 495453140528414790)) (node (node (lf 3288604689) (lf 139649520484396) (lf 3288604689) (lf 3288604689)) (lf 129205167022243) (lf 1794255) (lf 140203773485287)) (node (node (lf 1253401) (lf 13422461000) (lf 1253401) (lf 1253401)) (lf 12953460909) (lf 51682885648454) (lf 1153061708313116862)) (node (lf 4228128799) (lf 35738221912093) (lf 69825364451415) (lf 3326269))) (node (node (node (lf 13490004101) (lf 100065759117336) (lf 13490004101) (lf 13490004101)) (lf 1368103) (lf 97926681079912863791333380) (lf 7047274569)) (node (node (lf 3422724115) (lf 105565599039546) (lf 3422724115) (lf 3422724115)) (lf 3984766962290204688420) (lf 14027432077) (lf 141303419314385)) (node (node (lf 101715631349897) (lf 15435874383) (lf 101715631349897) (lf 101715631349897)) (lf 1515669) (lf 119311374549144) (lf 3285391)) (node (lf 12819095703) (lf 34638576148511) (lf 9371950412022486253726) (lf 3342667)))) (node (node (node (node (lf 1335429) (lf 3309935) (lf 1335429) (lf 1335429)) (lf 87046201075363972919820304) (lf 140200551833775) (lf 141302345441441)) (node (node (lf 918820095555379332) (lf 10469531676) (lf 918820095555379332) (lf 918820095555379332)) (lf 12416508041) (lf 57729259970569) (lf 68726792478821)) (node (node (lf 10537345173) (lf 123158187999296) (lf 10537345173) (lf 10537345173)) (lf 7449485359) (lf 53331750363153) (lf 8523833435)) (node (node (lf 120407060603027) (lf 139652339056726) (lf 120407060603027) (lf 120407060603027)) (lf 1515703) (lf 68725718605909) (lf 3277079))) (node (node (node (lf 9463472261) (lf 12886007872) (lf 9463472261) (lf 9463472261)) (lf 123708011454609) (lf 35738289045536) (lf 59930430971973)) (node (node (lf 1302663) (lf 11543273516) (lf 1302663) (lf 1302663)) (lf 58827831877675) (lf 8560262142083443769480) (lf 69826438324327)) (node (node (lf 100615582834835) (lf 819267) (lf 100615582834835) (lf 100615582834835)) (lf 16040583343) (lf 5839151123) (lf 69827176546398)) (node (lf 121506572230797) (lf 105015911211163) (lf 123709890863261) (lf 3260715))) (node (node (node (lf 1122439) (lf 819207) (lf 1122439) (lf 1122439)) (lf 55528357404707) (lf 680003) (lf 131407277777095)) (node (node (lf 9731940489) (lf 13087719478) (lf 9731940489) (lf 9731940489)) (lf 1417261) (lf 1925339) (lf 9372026984762365821102)) (node (node (lf 17593863946260) (lf 126457259802696) (lf 17593863946260) (lf 17593863946260)) (lf 132504104607917) (lf 122610110881943) (lf 141304358772929)) (node (lf 6375596059) (lf 11658630518499585654812) (lf 105785658223678075989245982) (lf 3178821))) (node (node (node (lf 13490135177) (lf 13087473688) (lf 13490135177) (lf 13490135177)) (lf 10846928735012479320070) (lf 112163408068740) (lf 15638257865)) (node (node (lf 5570256915) (lf 12482895930) (lf 5570256915) (lf 5570256915)) (lf 97318390292645) (lf 15906611405) (lf 8892402629997261095088)) (node (node (lf 7969714099905612644488) (lf 1015887) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 34638307680295) (lf 6241869907) (lf 3178761)) (node (lf 1318945) (lf 69823216672799) (lf 436900847076114464) (lf 3178845)))) (node (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (lf 106113677910169) (lf 9371810785588751548574) (lf 9445746397716005126304)) (node (node (lf 253969) (lf 13892812828) (lf 253969) (lf 253969)) (lf 15637881009) (lf 468414498119122952) (lf 68726792429613)) (node (node (lf 1237015) (lf 12885917760) (lf 1237015) (lf 1237015)) (lf 7449468967) (lf 123709085556881) (lf 68727732019293)) (node (node (lf 120409073868947) (lf 15033401440) (lf 120409073868947) (lf 120409073868947)) (lf 12416639129) (lf 68725987057749) (lf 3326235))) (node (node (node (lf 10000375941) (lf 1597575) (lf 10000375941) (lf 10000375941)) (lf 1335331) (lf 141300197744817) (lf 468429893160960036)) (node (node (lf 1695919) (lf 13892943916) (lf 1695919) (lf 1695919)) (lf 96218878664867) (lf 745551) (lf 13503516619794991923246)) (node (node (lf 118209782161559) (lf 1966147) (lf 118209782161559) (lf 118209782161559)) (lf 35737416605713) (lf 46734814781461) (lf 572024230268092478)) (node (lf 720662262378037388) (lf 12550750362) (lf 123160135041180) (lf 3211569))) (node (node (node (lf 1122313) (lf 1966087) (lf 1122313) (lf 1122313)) (lf 1315106069726666756) (lf 1613893) (lf 130857454854310)) (node (node (lf 10805715081) (lf 12214501430) (lf 10805715081) (lf 10805715081)) (lf 59926403964965) (lf 6241787981) (lf 132507192107217)) (node (node (lf 88520954929301) (lf 688207) (lf 88520954929301) (lf 88520954929301)) (lf 16174686353) (lf 118761685827734) (lf 141304291655872)) (node (lf 3468267126628559306774) (lf 35738356244527) (lf 140202833862871) (lf 3227975))) (node (node (node (lf 24740957888517) (lf 10201235480) (lf 24740957888517) (lf 24740957888517)) (lf 12282290339) (lf 98531217785703672605851654) (lf 7449976939)) (node (node (lf 10403111059) (lf 123157785346106) (lf 10403111059) (lf 10403111059)) (lf 130303739125901) (lf 1695823) (lf 1007715)) (node (node (lf 7969822190145161560200) (lf 14362001492) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 34088551858198) (lf 8255168603) (lf 3326221)) (node (lf 53328528793625) (lf 106115691405471) (lf 123710025212113) (lf 3162463)))) (node (node (node (node (lf 1089541) (lf 10470088732) (lf 1089541) (lf 1089541)) (lf 106113677893785) (lf 1581121) (lf 7181475939)) (node (node (lf 385055) (lf 10469802012) (lf 385055) (lf 385055)) (lf 1044931881714614408) (lf 128107668906183) (lf 13429788191944845393964)) (node (node (lf 47830836387863) (lf 1695811) (lf 47830836387863) (lf 47830836387863)) (lf 11879702695) (lf 132505178546321) (lf 68727664902204)) (node (node (lf 1286173) (lf 1015908) (lf 1286173) (lf 1286173)) (lf 12953526425) (lf 68725987057693) (lf 3227941))) (node (node (node (lf 13221666949) (lf 1105999) (lf 13221666949) (lf 13221666949)) (lf 3422871587) (lf 869299194036617376) (lf 61029942616135)) (node (node (lf 5435957261) (lf 11543543852) (lf 5435957261) (lf 5435957261)) (lf 129204227498147) (lf 1695949) (lf 132507192090799)) (node (node (lf 6715326495144419672198) (lf 17046683715) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 132503030849709) (lf 46734747664404) (lf 140203773386943)) (node (lf 990879889489035404) (lf 68723839311931) (lf 53332690034719) (lf 3195197))) (node (node (node (lf 9740205138888510980100) (lf 17046683655) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1417381) (lf 55530236715013) (lf 130857387475110)) (node (node (lf 14027202705) (lf 126456051843126) (lf 14027202705) (lf 14027202705)) (lf 59926672416805) (lf 7315628109) (lf 141303419363505)) (node (node (lf 119307817394327) (lf 15033172047) (lf 119307817394327) (lf 119307817394327)) (lf 3691405331) (lf 119311441666201) (lf 3195139)) (node (lf 14966595743) (lf 35738356211743) (lf 140202699612319) (lf 3195211))) (node (node (node (lf 95117487743109) (lf 126454038577176) (lf 95117487743109) (lf 95117487743109)) (lf 15503646887) (lf 8486430125394151096454) (lf 8255299691)) (node (node (lf 46731190509587) (lf 12483264570) (lf 46731190509587) (lf 46731190509587)) (lf 8707655931444491223180) (lf 909391) (lf 811059)) (node (node (lf 10404224882845128286226) (lf 1966164) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105015642742935) (lf 14967087323) (lf 3260687)) (node (lf 35736342732817) (lf 140200686117047) (lf 123710025113761) (lf 3318163))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3211631) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 53330676293649) (lf 140200551866551) (lf 141302345474209)) (node (node (lf 112710479093893) (lf 100066027552796) (lf 112710479093893) (lf 112710479093893)) (lf 11208532105) (lf 44535120453641) (lf 16040943787)) (node (node (lf 86321931657363) (lf 13893107776) (lf 86321931657363) (lf 86321931657363)) (lf 3288719403) (lf 1712209) (lf 8389615707)) (node (node (lf 102815008792731) (lf 126458199326806) (lf 102815008792731) (lf 102815008792731)) (lf 855785096552431766) (lf 53332555817045) (lf 3277077))) (node (node (node (lf 2483200005) (lf 12482723847) (lf 2483200005) (lf 2483200005)) (lf 106113677861009) (lf 35738289143856) (lf 106993846205060452603936802)) (node (node (lf 1302673) (lf 100067101294636) (lf 1302673) (lf 1302673)) (lf 58827026571307) (lf 7969930299079227113608) (lf 130307833036972)) (node (node (lf 84023517438318590189256710) (lf 14362894422) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 16040452267) (lf 6107603027) (lf 69827243663455)) (node (node (lf 88521223397517) (lf 1966204) (lf 88521223397517) (lf 88521223397517)) (lf 4501284810151336230938) (lf 105181121531399715726917660) (lf 3260711))) (node (node (node (lf 188423) (lf 14362402902) (lf 188423) (lf 188423)) (lf 11476983971) (lf 1153027619828400288) (lf 495453140528414758)) (node (node (lf 5436088337) (lf 102266795671606) (lf 5436088337) (lf 5436088337)) (lf 1053937981860438178) (lf 1925327) (lf 140203773452463)) (node (node (lf 18143619768341) (lf 117661166649416) (lf 18143619768341) (lf 18143619768341)) (lf 11879686289) (lf 51682885648406) (lf 140203706269886)) (node (lf 6375612447) (lf 68723839311917) (lf 69825364418591) (lf 3211583))) (node (node (node (lf 10268844169) (lf 102264782405656) (lf 10268844169) (lf 10268844169)) (lf 30239724199971) (lf 112713432342661) (lf 7047258185)) (node (node (lf 5570207763) (lf 12482797626) (lf 5570207763) (lf 5570207763)) (lf 3984712917445207425036) (lf 14832738501) (lf 141303419314353)) (node (node (lf 119307817394313) (lf 15436734566) (lf 119307817394313) (lf 119307817394313)) (lf 1351829) (lf 123159866572952) (lf 3293443)) (node (lf 14966579351) (lf 69823216705591) (lf 1843297) (lf 3178833)))) (node (node (node (node (lf 1597573) (lf 3342703) (lf 1597573) (lf 1597573)) (lf 88521357631641) (lf 140200551833759) (lf 9445746397716005191888)) (node (node (lf 918828891648401540) (lf 13087506460) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879620745) (lf 57729796874249) (lf 59930565189677)) (node (node (lf 10268876933) (lf 12885721152) (lf 10268876933) (lf 10268876933)) (lf 3154468903) (lf 12396576851988690042896) (lf 8523833403)) (node (node (lf 120409073885339) (lf 15033204832) (lf 120409073885339) (lf 120409073885339)) (lf 12416639129) (lf 51133398294557) (lf 3195163))) (node (node (node (lf 10000343173) (lf 548871) (lf 10000343173) (lf 10000343173)) (lf 8264866511433774596240) (lf 35738154827808) (lf 59930162274341)) (node (node (lf 1433735) (lf 13087637548) (lf 1433735) (lf 1433735)) (lf 10994736874783114616866) (lf 8560262142083443753096) (lf 61030076833839)) (node (node (lf 118207768879251) (lf 1597540) (lf 118207768879251) (lf 118207768879251)) (lf 8781505959783715651750) (lf 6107586579) (lf 69827176546366)) (node (lf 88521223348365) (lf 12752216234) (lf 123160135155916) (lf 3309867))) (node (node (node (lf 1237127) (lf 1106020) (lf 1237127) (lf 1237127)) (lf 55528357404677) (lf 811075) (lf 128108608413863)) (node (node (lf 10805715085) (lf 109963377180726) (lf 10805715085) (lf 10805715085)) (lf 33538393350187) (lf 1053962173398220994) (lf 9372022478413690945710)) (node (node (lf 13745371906056) (lf 16107765832) (lf 13745371906056) (lf 13745371906056)) (lf 132503030833297) (lf 122060287959238) (lf 141303419248833)) (node (lf 4228112407) (lf 11658900734477227884572) (lf 123710025195735) (lf 3195205))) (node (node (node (lf 7379382255801213173892) (lf 109961363914776) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 10847144907794593103878) (lf 1630279) (lf 16175145161)) (node (node (lf 3025491222364862709779) (lf 13893058618) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 130304007577771) (lf 14832738445) (lf 9445818464107209818288)) (node (node (lf 7969822190145161576596) (lf 1695868) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 34638307680279) (lf 8255152219) (lf 3211529)) (node (lf 18144022470681) (lf 96114251522628260181950494) (lf 53332622934048) (lf 3195229)))) (node (node (node (node (lf 1597587) (lf 10200743943) (lf 1597587) (lf 1597587)) (lf 123705863954585) (lf 9371810785588751483038) (lf 9445746397715736690848)) (node (node (lf 385041) (lf 10469670940) (lf 385041) (lf 385041)) (lf 15637880969) (lf 468418346611163144) (lf 59930162339885)) (node (node (lf 30238247673875) (lf 139650862661696) (lf 30238247673875) (lf 30238247673875)) (lf 7449600047) (lf 132505178579089) (lf 68727731888189)) (node (node (lf 981871590655615122) (lf 139653010145376) (lf 981871590655615122) (lf 981871590655615122)) (lf 1581241) (lf 53332555767837) (lf 3178785))) (node (node (node (lf 11074117765) (lf 13422362631) (lf 11074117765) (lf 11074117765)) (lf 2617548835) (lf 141300197744801) (lf 486444291670442020)) (node (node (lf 927837191354318982) (lf 11543412780) (lf 927837191354318982) (lf 927837191354318982)) (lf 102816082665643) (lf 876623) (lf 13503584176538449985582)) (node (node (lf 100615985488019) (lf 1966275) (lf 100615985488019) (lf 100615985488019)) (lf 1369121227842879504) (lf 51132995510293) (lf 141304358887647)) (node (lf 990879889489084564) (lf 104466155389082) (lf 1826911) (lf 3260721))) (node (node (node (lf 40133852209157) (lf 1966215) (lf 40133852209157) (lf 40133852209157)) (lf 11611185315) (lf 55530505183301) (lf 1071984270166769830)) (node (node (lf 11879456905) (lf 117659958689846) (lf 11879456905) (lf 11879456905)) (lf 59927477723179) (lf 7315529805) (lf 132507192107185)) (node (node (lf 84122774184073) (lf 1695828) (lf 84122774184073) (lf 84122774184073)) (lf 132504104607889) (lf 122060220711062) (lf 141303352131776)) (node (lf 10805829787) (lf 35738356244511) (lf 140202833862815) (lf 3260743))) (node (node (node (lf 42334217805837) (lf 117657945423896) (lf 42334217805837) (lf 42334217805837)) (lf 15503515811) (lf 98531217821735768159698950) (lf 7315742819)) (node (node (lf 84672462880915) (lf 12483067962) (lf 84672462880915) (lf 84672462880915)) (lf 130303739076749) (lf 663631) (lf 1007699)) (node (node (lf 1269787) (lf 15033172052) (lf 1269787) (lf 1269787)) (lf 30239925518358) (lf 6376087579) (lf 3162383)) (node (lf 53330676293663) (lf 140200686117051) (lf 141302345490653) (lf 3211615)))) (node (node (node (node (lf 1409359877) (lf 11543085063) (lf 1409359877) (lf 1409359877)) (lf 123705863938201) (lf 35738356260913) (lf 6778806307)) (node (node (lf 647199) (lf 126454307012636) (lf 647199) (lf 647199)) (lf 1044936279761125512) (lf 119310502125705) (lf 132507057873069)) (node (node (lf 47832447000599) (lf 1695939) (lf 47832447000599) (lf 47832447000599)) (lf 12819243183) (lf 132506252353681) (lf 68727664771132)) (node (node (lf 2213753419977885646860) (lf 17046683748) (lf 2213753419977885646860) (lf 2213753419977885646860)) (lf 1531963) (lf 68725718556749) (lf 3309861))) (node (node (node (lf 13221798021) (lf 1695879) (lf 13221798021) (lf 13221798021)) (lf 6644097059) (lf 1153027620231119024) (lf 61029808365639)) (node (node (lf 2214731785) (lf 126455380754476) (lf 2214731785) (lf 2214731785)) (lf 129205167038635) (lf 1679555) (lf 140203907735783)) (node (node (lf 7895918115861830975622) (lf 17047249022) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12953460911) (lf 50583239688212) (lf 140754603065566)) (node (lf 1302559) (lf 33539064438813) (lf 69825498701911) (lf 3244349))) (node (node (node (lf 84122371432581) (lf 17046757502) (lf 84122371432581) (lf 84122371432581)) (lf 11611185285) (lf 55531042086981) (lf 1908841)) (node (node (lf 7674638256168252833928) (lf 16107618358) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 59927477755949) (lf 3984911095072614285324) (lf 132507191877809)) (node (node (lf 119307280507017) (lf 15034081376) (lf 119307280507017) (lf 119307280507017)) (lf 3959840803) (lf 123709622395033) (lf 3227907)) (node (lf 10671579287) (lf 69823350956087) (lf 140202699579551) (lf 3244363))) (node (node (node (lf 95118293082253) (lf 16107372568) (lf 95118293082253) (lf 95118293082253)) (lf 100617059360931) (lf 8486466157489704943750) (lf 7449960491)) (node (node (lf 46731190542357) (lf 139650460008506) (lf 46731190542357) (lf 46731190542357)) (lf 1062946280693907596) (lf 1712335) (lf 679987)) (node (node (lf 10404368998033204142098) (lf 1015892) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 855785096552431766) (lf 14832853147) (lf 3293455)) (node (lf 53330676293661) (lf 140200686117039) (lf 141302345490593) (lf 3342687))))) (node (node (node (node (node (lf 1106053) (lf 3244399) (lf 1106053) (lf 1106053)) (lf 87045020344130017658339344) (lf 140200551866543) (lf 141302345441489)) (node (node (lf 112711552835717) (lf 102265050841116) (lf 112711552835717) (lf 112711552835717)) (lf 15637733541) (lf 57729259986953) (lf 130857723322538)) (node (node (lf 10268876947) (lf 12885590080) (lf 10268876947) (lf 10268876947)) (lf 3288719399) (lf 53331750395977) (lf 8389615675)) (node (node (lf 120407194837147) (lf 16107880534) (lf 120407194837147) (lf 120407194837147)) (lf 104465886920854) (lf 68725987057755) (lf 3211543))) (node (node (node (lf 4630683653) (lf 12483354682) (lf 4630683653) (lf 4630683653)) (lf 123705863905425) (lf 35738289143840) (lf 59930162520133)) (node (node (lf 1433745) (lf 102266124582956) (lf 1433745) (lf 1433745)) (lf 32438613270563) (lf 8560226109437932765320) (lf 131957301805228)) (node (node (lf 84023517546408279781031942) (lf 15033172035) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12819226791) (lf 5704933395) (lf 69827243663423)) (node (node (lf 86322065875085) (lf 17047617662) (lf 86322065875085) (lf 86322065875085)) (lf 4501275802401721630746) (lf 105181121517887267174711324) (lf 3309863))) (node (node (node (lf 319495) (lf 15033171975) (lf 319495) (lf 319495)) (lf 93469629776035) (lf 565315) (lf 468430992672604198)) (node (node (lf 5436219409) (lf 105565330604086) (lf 5436219409) (lf 5436219409)) (lf 1053944579064430763) (lf 1794243) (lf 9372026984762366017742)) (node (node (lf 13745439023113) (lf 123158724870216) (lf 13745439023113) (lf 13745439023113)) (lf 16174686381) (lf 47834259308566) (lf 141304358904033)) (node (lf 2080595991) (lf 68723839311901) (lf 105784551419033653416149022) (lf 3277119))) (node (node (node (lf 110511187435657) (lf 105563317338136) (lf 110511187435657) (lf 110511187435657)) (lf 56628540137507) (lf 112163609419970) (lf 132506789404873)) (node (node (lf 1812127763) (lf 13087752250) (lf 1812127763) (lf 1812127763)) (lf 3984766962290204688396) (lf 15906480325) (lf 9445818464107210014928)) (node (node (lf 119309428072601) (lf 1966159) (lf 119309428072601) (lf 119309428072601)) (lf 12349374612) (lf 1794139) (lf 3326211)) (node (lf 14966841503) (lf 69823216705567) (lf 53332690051105) (lf 3211601)))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (lf 106113677910173) (lf 7084410014100092207262) (lf 8302034753247350751392)) (node (node (lf 918828892453707908) (lf 109961632350236) (lf 918828892453707908) (lf 918828892453707908)) (lf 15637815461) (lf 468418346611163204) (lf 68726792478765)) (node (node (lf 10537312389) (lf 126456722931776) (lf 10537312389) (lf 10537312389)) (lf 4228243499) (lf 12396644407632502292496) (lf 8255266875)) (node (node (lf 102815008776339) (lf 126458870415456) (lf 102815008776339) (lf 102815008776339)) (lf 12953526455) (lf 68725718605853) (lf 3244315))) (node (node (node (lf 11074084997) (lf 1597447) (lf 11074084997) (lf 11074084997)) (lf 8265006124671624773776) (lf 106115691389105) (lf 486445941139456068)) (node (node (lf 1433759) (lf 109962706092076) (lf 1433759) (lf 1433759)) (lf 10994736881380318609451) (lf 647245) (lf 69826438324271)) (node (node (lf 100615985504407) (lf 15435874371) (lf 100615985504407) (lf 100615985504407)) (lf 1450033) (lf 51132995625029) (lf 69827176415294)) (node (lf 121506840682645) (lf 12752216218) (lf 123160135155868) (lf 3326251))) (node (node (node (lf 1368199) (lf 15435874311) (lf 1368199) (lf 1368199)) (lf 1315075282931302404) (lf 1614019) (lf 131407143297191)) (node (node (lf 11879456909) (lf 12214460470) (lf 11879456909) (lf 11879456909)) (lf 59926672416811) (lf 1679437) (lf 132507192107241)) (node (node (lf 17593863946248) (lf 13422788680) (lf 17593863946248) (lf 17593863946248)) (lf 12953460881) (lf 999917878962077846) (lf 141304291786976)) (node (lf 6375596055) (lf 1564735) (lf 140202833862875) (lf 3227973))) (node (node (node (lf 1155085) (lf 10201194520) (lf 1155085) (lf 1155085)) (lf 10847144912193109417990) (lf 56630687899719) (lf 131957033582792)) (node (node (lf 10134659219) (lf 12482936890) (lf 10134659219) (lf 10134659219)) (lf 95119232770189) (lf 15906480269) (lf 9445818464106941382832)) (node (node (lf 7969822186296669536392) (lf 17046683727) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 34638307581975) (lf 6241869851) (lf 3326217)) (node (lf 35736342749213) (lf 106115691405495) (lf 53332622835744) (lf 3244381)))) (node (node (node (node (lf 1597603) (lf 10201653272) (lf 1597603) (lf 1597603)) (lf 123708011454623) (lf 9371810785588483047582) (lf 9445746396616225063072)) (node (node (lf 647185) (lf 117658213859356) (lf 647185) (lf 647185)) (lf 828759099600830600) (lf 468418346611146760) (lf 68726792233005)) (node (node (lf 47830433718291) (lf 13422362691) (lf 47830433718291) (lf 47830433718291)) (lf 4058562945784431853606) (lf 132506252353737) (lf 68726792364093)) (node (node (lf 981886983952629915) (lf 15435874404) (lf 981886983952629915) (lf 981886983952629915)) (lf 12953526425) (lf 68725987057741) (lf 3277089))) (node (node (node (lf 13221601413) (lf 13422878792) (lf 13221601413) (lf 13221601413)) (lf 3422855203) (lf 141300197695649) (lf 486445941139210276)) (node (node (lf 1187857) (lf 117659287601196) (lf 1187857) (lf 1187857)) (lf 129204361732267) (lf 876635) (lf 132507192090855)) (node (node (lf 118209782145171) (lf 1015875) (lf 118209782145171) (lf 118209782145171)) (lf 11879702701) (lf 50583239802948) (lf 141304358887615)) (node (lf 990879889489084556) (lf 35738222026797) (lf 53332690034775) (lf 3326257))) (node (node (node (lf 40133852274697) (lf 1015815) (lf 40133852274697) (lf 40133852274697)) (lf 1351843) (lf 55531042054213) (lf 127558852591782)) (node (node (lf 11879587985) (lf 123157516910646) (lf 11879587985) (lf 11879587985)) (lf 33538393350181) (lf 6241755205) (lf 141303419363561)) (node (node (lf 119307280507029) (lf 14362001487) (lf 119307280507029) (lf 119307280507029)) (lf 3959873587) (lf 123709622509769) (lf 3162371)) (node (lf 10805829783) (lf 69823350956091) (lf 140202699612375) (lf 3342663))) (node (node (node (lf 9887797112474236461060) (lf 123155503644696) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 12282355879) (lf 127008023060679) (lf 7315742763)) (node (node (lf 1220629) (lf 126456320278586) (lf 1220629) (lf 1220629)) (lf 792728653582860428) (lf 647239) (lf 1007667)) (node (node (lf 32437539397651) (lf 819284) (lf 32437539397651) (lf 32437539397651)) (lf 34088551759894) (lf 6107586587) (lf 3211535)) (node (lf 35736342732825) (lf 106115691372719) (lf 141302345490649) (lf 3244383)))) (node (node (node (node (lf 2483101701) (lf 11543830572) (lf 2483101701) (lf 2483101701)) (lf 106113677893777) (lf 35738356260897) (lf 7181492323)) (node (node (lf 647215) (lf 16107405340) (lf 647215) (lf 647215)) (lf 1044936280432230536) (lf 128106595147913) (lf 132507057627309)) (node (node (lf 47832446984211) (lf 688195) (lf 47832446984211) (lf 47832446984211)) (lf 16040468655) (lf 8265082710607389065360) (lf 563017030879117372)) (node (node (lf 3394471143134332141588) (lf 16108011622) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 34638710399027) (lf 51132995575837) (lf 3326245))) (node (node (node (lf 7231862348606289805445) (lf 688135) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3615787041520735256611) (lf 1153027620231119008) (lf 61029808365607)) (node (node (lf 3288473609) (lf 16107536428) (lf 3288473609) (lf 3288473609)) (lf 102816082649251) (lf 1794253) (lf 132507192058031)) (node (node (lf 7896026205551489900678) (lf 13422420040) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 16174686383) (lf 1761367) (lf 140754603065534)) (node (lf 2214846491) (lf 68723570860077) (lf 53332690001951) (lf 3277117))) (node (node (node (lf 9731907717) (lf 85772107743256) (lf 9731907717) (lf 9731907717)) (lf 1351813) (lf 55531042021381) (lf 7047274597)) (node (node (lf 1204243) (lf 12214829110) (lf 1204243) (lf 1204243)) (lf 33538124849165) (lf 14027432133) (lf 141303419347177)) (node (node (lf 88520954912905) (lf 819279) (lf 88520954912905) (lf 88520954912905)) (lf 3959840787) (lf 123159866687688) (lf 3252619)) (node (lf 12819095707) (lf 69823350956079) (lf 8265145767599913156766) (lf 3260747))) (node (node (node (lf 112710479126669) (lf 10201563160) (lf 112710479126669) (lf 112710479126669)) (lf 127005875298467) (lf 1646665) (lf 4501501009324950700074)) (node (node (lf 46730922074117) (lf 12885450816) (lf 46730922074117) (lf 46730922074117)) (lf 1062944631225090188) (lf 1695943) (lf 67076786634802)) (node (node (lf 10404369013426501156891) (lf 17046683732) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 104465954168998) (lf 14967070875) (lf 3326223)) (node (lf 35736342700049) (lf 140200686117023) (lf 141302345474265) (lf 3342691))))) (node (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (lf 87046200935750735069642768) (lf 140200551866527) (lf 123709622460577)) (node (node (lf 112711552966797) (lf 105563585773596) (lf 112711552966797) (lf 112711552966797)) (lf 11879637129) (lf 44535120437257) (lf 1941613)) (node (node (lf 10537312403) (lf 117660629778496) (lf 10537312403) (lf 10537312403)) (lf 4228259887) (lf 53331750395921) (lf 8523833451)) (node (node (lf 102814874558611) (lf 14362312790) (lf 102814874558611) (lf 102814874558611)) (lf 12953526455) (lf 53332555816989) (lf 3227927))) (node (node (node (lf 4630814725) (lf 12885426183) (lf 4630814725) (lf 4630814725)) (lf 123708011454617) (lf 292768064666468384) (lf 59930162520101)) (node (node (lf 1695889) (lf 105564659515436) (lf 1695889) (lf 1695889)) (lf 58826892337187) (lf 8560262138234951729288) (lf 1957999)) (node (node (lf 87421443301523) (lf 15033983072) (lf 87421443301523) (lf 87421443301523)) (lf 16040452263) (lf 6107619411) (lf 69826438225983)) (node (node (lf 121506572230805) (lf 17046683772) (lf 121506572230805) (lf 121506572230805)) (lf 4501284809600976371738) (lf 123709890977949) (lf 3326247))) (node (node (node (lf 581639) (lf 15033491552) (lf 581639) (lf 581639)) (lf 1351717) (lf 581699) (lf 495452590436827174)) (node (node (lf 2951695242168969035784) (lf 12214362166) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 1053944579064422562) (lf 1925315) (lf 8855513644349823500462)) (node (node (lf 18143619768329) (lf 13422592072) (lf 18143619768329) (lf 18143619768329)) (lf 106114751766673) (lf 51682885550102) (lf 141304358904001)) (node (lf 4228112411) (lf 68723570745373) (lf 105785658228184424664121374) (lf 3350935))) (node (node (node (lf 13490069641) (lf 10201096216) (lf 13490069641) (lf 13490069641)) (lf 56628540203047) (lf 109964384813188) (lf 16175145191)) (node (node (lf 3422740499) (lf 109963645616186) (lf 3422740499) (lf 3422740499)) (lf 3984766960640735870988) (lf 13758931085) (lf 9445818464107210014896)) (node (node (lf 6789122479188201341064) (lf 1966287) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1499191) (lf 6376104027) (lf 3350935)) (node (lf 8191210140627843104918) (lf 69823216672815) (lf 53332622934096) (lf 3342673)))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (lf 123705863954589) (lf 9371810785588751548590) (lf 9445746397716005191840)) (node (node (lf 139271) (lf 10469629980) (lf 139271) (lf 139271)) (lf 12416589961) (lf 360328107062231048) (lf 68726792429645)) (node (node (lf 702645114753925252) (lf 16107700288) (lf 702645114753925252) (lf 702645114753925252)) (lf 4228243495) (lf 132506252353741) (lf 8255135803)) (node (node (lf 120409073901723) (lf 16107962464) (lf 120409073901723) (lf 120409073901723)) (lf 106115288719513) (lf 53332555767885) (lf 3277083))) (node (node (node (lf 13221568645) (lf 1105987) (lf 13221568645) (lf 13221568645)) (lf 8265006124671624741008) (lf 106115691389089) (lf 486445941139456036)) (node (node (lf 1695903) (lf 11543371820) (lf 1695903) (lf 1695903)) (lf 10994736881380318601250) (lf 876621) (lf 69826438291503)) (node (node (lf 118208171548823) (lf 15436636262) (lf 118208171548823) (lf 118208171548823)) (lf 35737416622125) (lf 51132995624981) (lf 69826371108926)) (node (lf 121506572181645) (lf 104466155389082) (lf 121510666272924) (lf 3178801))) (node (node (node (lf 1630343) (lf 15436144742) (lf 1630343) (lf 1630343)) (lf 10773348923200854310916) (lf 1630403) (lf 130857454854342)) (node (node (lf 14026940557) (lf 13893025846) (lf 14026940557) (lf 14026940557)) (lf 33538124898341) (lf 5436448837) (lf 141303419363565)) (node (node (lf 17593863929864) (lf 139651399532616) (lf 17593863929864) (lf 17593863929864)) (lf 16174817457) (lf 122060287959190) (lf 141304291786944)) (node (lf 6375858207) (lf 35738356244535) (lf 123710025195679) (lf 3211591))) (node (node (node (lf 24740957921293) (lf 13892780056) (lf 24740957921293) (lf 24740957921293)) (lf 11745419427) (lf 98530627489893313900199942) (lf 1925227)) (node (node (lf 10403094675) (lf 117660227125306) (lf 10403094675) (lf 10403094675)) (lf 130303739125925) (lf 8707854109071898083468) (lf 9445818463007429755056)) (node (node (lf 7969822190145161576584) (lf 17047347326) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 34088551858214) (lf 6376087635) (lf 3178765)) (node (lf 35736342749209) (lf 106115691405487) (lf 53332488618016) (lf 3277149)))) (node (node (node (node (lf 873787397950718084) (lf 10469212167) (lf 873787397950718084) (lf 873787397950718084)) (lf 88521223381137) (lf 9371806279240076607646) (lf 6913040483)) (node (node (lf 253959) (lf 123155772080156) (lf 253959) (lf 253959)) (lf 1044936280432230564) (lf 119310502125765) (lf 13429720636300764741676)) (node (node (lf 30238650343447) (lf 13423370312) (lf 30238650343447) (lf 30238650343447)) (lf 11879702699) (lf 123709085524113) (lf 68727664902236)) (node (node (lf 981886983952621714) (lf 1966180) (lf 981886983952621714) (lf 981886983952621714)) (lf 1515673) (lf 53332555702301) (lf 3178789))) (node (node (node (lf 11074183301) (lf 1695751) (lf 11074183301) (lf 11074183301)) (lf 2886000675) (lf 141300197630113) (lf 1892455)) (node (node (lf 2214731789) (lf 123156845821996) (lf 2214731789) (lf 2214731789)) (lf 102815948431523) (lf 12175328519692063703106) (lf 140203907735787)) (node (node (lf 118209782210711) (lf 1597564) (lf 118209782210711) (lf 118209782210711)) (lf 106114751783085) (lf 50583239802900) (lf 141304358756543)) (node (lf 990878240020267148) (lf 35738222026781) (lf 69825498701915) (lf 3178813))) (node (node (node (lf 9739988966106397196292) (lf 1106044) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 11611185315) (lf 46734143692805) (lf 1071984270166769830)) (node (node (lf 14027071633) (lf 12214632502) (lf 14027071633) (lf 14027071633)) (lf 26941055082509) (lf 7315497029) (lf 141303419363537)) (node (node (lf 88520954929289) (lf 14362992726) (lf 88520954929289) (lf 88520954929289)) (lf 3691405347) (lf 123709622509721) (lf 3187075)) (node (lf 12819112095) (lf 35738356211759) (lf 122610245099679) (lf 3162443))) (node (node (node (lf 86321394720901) (lf 10201366552) (lf 86321394720901) (lf 86321394720901)) (lf 15503581351) (lf 7896134315035445444742) (lf 7449960547)) (node (node (lf 46730922074131) (lf 16107651130) (lf 46730922074131) (lf 46730922074131)) (lf 1062946280693907620) (lf 778319) (lf 811091)) (node (node (lf 50031738724379) (lf 15435874388) (lf 50031738724379) (lf 50031738724379)) (lf 105015777091751) (lf 4501428942933745877018) (lf 3244303)) (node (lf 53328528777241) (lf 106115691372703) (lf 123710025179297) (lf 3277151)))) (node (node (node (node (lf 4630585349) (lf 12214255623) (lf 4630585349) (lf 4630585349)) (lf 123705863938193) (lf 35738356162593) (lf 6913024035)) (node (node (lf 9961593105864873607174) (lf 10469998620) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1044936280432214152) (lf 128107668906121) (lf 131957302051020)) (node (node (lf 47832447049751) (lf 1597524) (lf 47832447049751) (lf 47832447049751)) (lf 11745452199) (lf 8855446076609906966672) (lf 68726725247036)) (node (node (lf 3394471143134332092428) (lf 15436054630) (lf 3394471143134332092428) (lf 3394471143134332092428)) (lf 67624193466427) (lf 68725718556701) (lf 3211559))) (node (node (node (lf 1105927) (lf 1106004) (lf 1105927) (lf 1105927)) (lf 11208532131) (lf 1153027620231053472) (lf 61029808136231)) (node (node (lf 5435957257) (lf 11543740460) (lf 5435957257) (lf 5435957257)) (lf 129205167055019) (lf 1925325) (lf 140203907735727)) (node (node (lf 7896026205551422750854) (lf 13893173320) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 132504104607919) (lf 47834326425623) (lf 140754602934462)) (node (lf 2214846487) (lf 68723570860061) (lf 69825498701855) (lf 3309885))) (node (node (node (lf 10268778629) (lf 94568200896536) (lf 10268778629) (lf 10268778629)) (lf 11611185285) (lf 97926090784102505085681668) (lf 57731273498697)) (node (node (lf 1543675923) (lf 139650191573046) (lf 1543675923) (lf 1543675923)) (lf 59927477723173) (lf 14832771277) (lf 132507057660081)) (node (node (lf 119307280490633) (lf 1695844) (lf 119307280490633) (lf 119307280490633)) (lf 1515685) (lf 123159866687640) (lf 3260675)) (node (lf 14966579355) (lf 69823350956063) (lf 9371954918371161129118) (lf 3293515))) (node (node (node (lf 112711552868493) (lf 139648178307096) (lf 112711552868493) (lf 112711552868493)) (lf 8486322024707295297670) (lf 44535120453701) (lf 16040960235)) (node (node (lf 46731190509573) (lf 13087801408) (lf 46731190509573) (lf 46731190509573)) (lf 1062946280693858444) (lf 1827023) (lf 8523849851)) (node (node (lf 10404369013426501148690) (lf 123159664394326) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 104465954168982) (lf 122060556427418) (lf 3195157)) (node (lf 53328528744465) (lf 105015911309487) (lf 141302345474257) (lf 3178861))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x26a64cb865d1339 0x26ae2a186fb06e1 0x26b608f85bd07b2 0x5a4d7c11b0a89) (w 0x115429a44c7898e 0x239c47988ed1363 0x199c13c829c9367 0x95412e8016936b)) (q (w 0x26e635f873c936f 0x26ee10f820f0165 0xbea4dec7450e7d 0x96417f49bf8752) (w 0x1dcc40787ae9383 0x3044e1c09f0666 0x271e1a286e6938b 0x1c144e4c3b90e31))) (q (q (w 0xc3b387649397 0x146c1a886ec939b 0x27463828718939f 0x1f6a4e9c2230885) (w 0xc25b875b101a 0x28c052840c93ab 0x2766088837093af 0xc3adc75d0eb5)) (q (w 0x1d6440887748ebb 0x10924edc003013e 0xe4c21d49dd83f6 0x278603d82fe93bf) (w 0x10924f1c51b0c21 0x90416349e58402 0xa724f3c2ff05f6 0x2ca4f4c35100c6)))) (q (q (q (w 0x10fa4f5c2150452 0x90c13f49ed8692 0x27c62cc85ea93df 0x1d9e04f87670ef9) (w 0xeb23bec5810e3d 0x203c3b449f38306 0x27d604f80590ee6 0x14844fbc59f0a6d)) (q (w 0x27ee11280b293f3 0x24024fec59f0e35 0x169c26549ff8786 0x7742064a018b52) (w 0x7742bf4a038afe 0x281e13c8654940b 0x4e2504c1f50855 0x17aa505c1db01e2))) (q (q (w 0x283e2c98a0d83f6 0x4ea508c3db0845 0x284e1be838103c2 0x1dd450ac8110fb1) (w 0x1cb250bc09f096e 0x77c0c94a1987c6 0x1e8e40387a29437 0x5ba50ec34f0dd9)) (q (w 0x1ea250fc55b044e 0x5a3d4c78f100e 0x26da510c8e5104a 0x2ca511c917106a) (w 0x18c2512c83f12a6 0x12a2513c6170cba 0x247c00b4a298a2a 0x28ae00f853a923f))))) (q (q (q (q (w 0x21ea516c2591171 0x164c29d4a2f868a 0x229c1a788bc9463 0xd041a2890e9467) (w 0xe4c14a4a339466 0x1e2a51ac34104b2 0x148429c478b9022 0x129c26e8468946f)) (q (w 0xeec47c4a398952 0xd8c0794a3b878e 0xfcc1d649b7936e 0x28fe19d80b2947b) (w 0x290627d84fd0951 0x290e19d82750539 0x2ca522c3f506f5 0x2912523c31b03ae))) (q (q (w 0xfc40594a4584ea 0xbdc27680889493 0x113c2534a4b85ea 0x293e00b8a4d889a) (w 0xe02528c3f90e79 0x96414f4a5384e2 0x1c6a52bc34114ab 0x1c1438d4a598de6)) (q (w 0x2976348871894b7 0x11d42a84a5f8dfe 0x1f4e40387d294c3 0xdfa531c2790535) (w 0xd1414f4a658816 0xf6c3954a6784b2 0x29ae19080b294d3 0xa72536c3cd0759)))) (q (q (q (w 0xadc17b4a6f867a 0x29ce13a80b294e3 0xa7a53ac3ed06fd 0x2ca53bc29d047e) (w 0xdfa53cc3fb07fa 0x75c5354a7b8806 0x74c535c3ad0762 0x29fe2dd872c94fb)) (q (w 0x5a2524c3ef1491 0xadc1d84a818436 0x2a162c8853a9507 0x1cfa543c08705e9) (w 0x101c0594a898ba2 0x19ac4bc4a8b880a 0x26441e188b6951b 0x2a461da88f8951f))) (q (q (w 0x12da549c3ff0755 0x61c0794a958fb2 0x2a6623a8552952f 0x2a4a52bc39314ad) (w 0x10041d64a938566 0x2a4c0598a9b8306 0x2a7e37a871a953b 0xdc2540c55b1501)) (q (w 0xc7414e4aa187c6 0x86c4844aa3864e 0xcf43764aa58432 0x1ec54e4aa78d7e) (w 0x2aae37a872c9553 0x1232556c70b0741 0x150a557c491017e 0x15f42ef4ab18a42)))))) (q (q (q (q (q (w 0x19dc3164ab383be 0x2ec2144ab58ce2 0x1bfc38c4ab7817a 0xeb42be87429573) (w 0x11ec33484769577 0x2afe30b862e957b 0x1d5e3ab87d7096d 0x2b0606a831d0165)) (q (w 0x1102561c5190165 0xcfc0594ac58732 0x19ac3774ac786a6 0x1aec13c86509593) (w 0x2b3619e80b29597 0x193a567c1e90849 0x7940594ad18d6a 0x2b5606a80b295a7))) (q (q (w 0xfac3bc88070f89 0xd345624ad7813e 0x15ec0c94ac58446 0xfb41d64ad981de) (w 0x18bc378871895b7 0x10c022837295bb 0x2b86098838095bf 0xbf24fdc21313f5)) (q (w 0x1bc43174ae38576 0x522573c71d15cb 0x90c1634ae98222 0x21c17f4aeb863e) (w 0x185c130864495db 0x12dc3b087dc95df 0x1f76138837c8ec3 0xdfa578c1570529)))) (q (q (q (w 0x6e2579c1310722 0x3d40dc4af5810e 0x2be61e6837c95ef 0x14ea57dc13106fd) (w 0x115451b4afd88aa 0x18c437b853895ff 0x2c0e2c98afc9603 0x522582c2010291)) (q (w 0x4c42a84b078bca 0x2c2e30b862c9613 0x1092586c5210a69 0x1f6c25b4b0f83ea) (w 0x2c461db8b0e8fb7 0x1952589c1350701 0xdfa58ac26108d6 0x148429b4b17879a))) (q (q (w 0x2c6e37689a49633 0x10aa58ec66b1349 0x9e41be4b1f83f6 0x2c8e18b82c49643) (w 0x2c961aa83cf06dd 0x1902593c1df032d 0x1dd404f4b298c2e 0x2cae17f88c08eeb)) (q (w 0x17ba596c11b0291 0xcdc0594b2f83ee 0x11b43224b31868e 0x2cd608d83709667) (w 0x154a509c2711425 0x11545854b378b66 0x2ce613083809617 0x2cee08b811313b5))))) (q (q (q (q (w 0x193a59ec6f30a6d 0x164429b4b3f88ea 0x187430f89d49683 0x129e03484a69687) (w 0x2caa5a2c4550a71 0xd92595c6870d22 0x344035802d0526 0x53a149cb1d10b6)) (q (w 0x21fc1498b4781ea 0x21fa149c1e900a2 0x2d260f48051168e 0x2d2e05981d706fd) (w 0x2d2e5a582750701 0x126c2a94b4d81a2 0x2d460ec8b4f8a9e 0xdb4214832d1635))) (q (q (w 0x197432086450d4e 0x17e423589a10c2e 0x1544530899b0bf6 0x244c1178555169e) (w 0x46c4c48b5103d2 0x44443f8b4d11be 0x2d4642d80d112de 0xd941108ab3136d)) (q (w 0x2d3c4be80fb1142 0x2d4442d893b12de 0x2d3446f811b1312 0x44443f885b12de) (w 0x2d361e78424936f 0x197432086a71635 0x15444d0846b0c2e 0x15542fc85fb14c2)))) (q (q (q (w 0x2d3c4cd81d9045e 0xe4c46f811b1312 0x4444db8389051e 0x216c035814f029a) (w 0x3440f4805110fe 0x26822fdcb490526 0x124430b846b0caa 0x2cac33184550c5a)) (q (w 0x184144828f129e 0x269c014802d00a2 0x17ec149897d1336 0x2d242fd802d06ca) (w 0x17ee3828a5c8527 0x26de1bf82890709 0xa4a3f0c7e1096d 0x9644604a6180d2))) (q (q (w 0x58445083650782 0x586149815d0416 0xb458dc39306c9 0x244c108806b0056) (w 0x2984068885b02c2 0x29862cc871a82c3 0x8441494b498e0a 0xf3c53688fa8527)) (q (w 0x2d444db88de96a3 0x5841498913084a 0x74c0eb81d503d2 0xac0ae806a82c3) (w 0xe34522429381a2 0x291635d864e936f 0xa725a8c1110a89 0x46c0a54b5380d2))))))) (q (q (q (q (q (q (w 0x2d5e1e6836e96ab 0xa3e6c80d0f99 0x6e23aac80f0eaa 0x2d6654e8aa9042e) (w 0x15025adc6ff0e59 0x19425aec5270b6a 0xa725afc6bb0cca 0x19c14e4b6186f2)) (q (w 0x19425b2c35116c7 0x6ca5b3c2770d7a 0xadc1224b69830e 0x94c15b82f496d7) (w 0x2dbe34182c296db 0x2dc608885b30a9d 0x1c6a5b9c8250165 0x12f42d64b758dfe))) (q (q (w 0x1b0c32845ad8b62 0x13242d545b184ee 0x2dde34889968d87 0x14d25bcc5210a89) (w 0x2df638d8b7b8de6 0x13ec3764b7f88a2 0xe642214b818a02 0x2e1603180da9707)) (q (w 0x15125c3c9330995 0x110a5c4c52108da 0x4c40b74b8b869a 0x102420580b2971b) (w 0x2e461a68a3e971f 0x12825c9c5d30e81 0x1baa5cac44d089e 0x1d242f885d3158e)))) (q (q (q (w 0xfdc1fa80b2972f 0x110c0f08a3e9733 0x137c2504a3f887a 0x4442a14b9b89c6) (w 0x13a433f84ca973b 0xdf25cfc6ed0dde 0x4b45394ba184ea 0x153a539c37f06fa)) (q (w 0x14c43184ba38256 0x1bcc38b4ba58dee 0x2ea60f080f2974f 0x1baa5d5c4750a95) (w 0x36a5d6c6b70d36 0x6642d74baf80ce 0x199435d86ec8b5f 0x239450088849763))) (q (q (w 0x28061f9843e91cb 0x2e7a234c44d08d1 0x292447d4b95972a 0x2e7e1e68b5b10b6) (w 0x6c25d9c69d0dd5 0x16ec4774bb580f6 0x16aa5dbc8f111f6 0xeb25dcc4b90982)) (q (w 0x13a42d54bbb8af6 0x1de64038778977b 0x5aa5dfc3990871 0x1d245004bc18222) (w 0x2f1615d83aa9787 0x2f1e05280a3082d 0x2f263b9880f0f25 0x1eca102c09f040a))))) (q (q (q (q (w 0x16cc2a64bcb900e 0x11fc2a04bcd9086 0x2f2404f4bcf8bce 0x1d1c35d86e69793) (w 0xfcc4f98ac697a3 0x2f4e5d2853493e7 0x2f562e185c1142d 0xeb25ebc07b13cd)) (q (w 0x18c0b34bd98326 0x2f764f98a0097b7 0x29e41a9851b0dd5 0x10e25cbcb970e82) (w 0x13a43754bdf871a 0x1adc39e4be189be 0x1b9c2ff86e897c7 0x2f9603481708bff))) (q (q (w 0xdea5b9c8eb16e5 0x2cc5f3c04b009a 0x2fae098854c97d3 0x2fb6025804d0709) (w 0x2fbe27484eb05f5 0x1e525f8c13706fd 0x200a3d9c7b3100e 0x12dc35887d91022)) (q (w 0x1044056840e8fb3 0xc3ad878c881f 0xd0c059441182f6 0x1e3615b83aa8eb7) (w 0xb1a5f9c2b30755 0x1f1c3fe4bf58d06 0x188e00186230eca 0xce61a583390165)))) (q (q (q (w 0x2d023b2c1870759 0x1a5a3fec591174e 0x12dc3eb880f0ffe 0x1f5e09a837e8d2f) (w 0x18ba3ffc6ff0e2d 0x3545234ba78df2 0x2fde22a848c948f 0x1d0a5fcc5910e2d)) (q (w 0x1a9c3214bfb8b66 0x2ffe15c82f697fb 0x2fe2600c68705ed 0x1a1c5fc4c038dfe) (w 0x1d663ac8002980b 0x285625b8a150fe5 0x9dc1954c078b8a 0x1de63bc809e9813))) (q (q (w 0x150a253c475094d 0x30362908c0b8236 0x190a607cb3d0e35 0x1d1c2204c118c2e) (w 0x12c5054c1387f2 0x2ace27f8ab29417 0xa4a56cc1a715b1 0xc8c5b742938092)) (q (w 0x11e6227847896df 0x11da365c5010d95 0x113c23d4477889e 0x177627f85dc88f7) (w 0x1b222f0c4ff0bc1 0x140436246c98a02 0x119e22684668d8b 0x177a232c44d08c9)))))) (q (q (q (q (q (w 0x13413f45df89fe 0x1b1e28086c684ff 0x4f24f7c31f13dd 0x12c09c413d8096) (w 0x4fe025813e8273 0x147a09dc04b0275 0x13ec28e451f89f6 0x1ae024806a8a3b)) (q (w 0x1d0a560c5011581 0x199c5b34c158806 0x48e021812296cf 0x1432092c0430249) (w 0x11c237450d89e6 0x11c6023847088df 0x15a239c04708e5 0x10402c40578082))) (q (q (w 0x117e222845e80b3 0x17122e3c4f70b8d 0x13dc2e445c589ee 0x1ac627c86b08b93) (w 0x142a230c44508c1 0x13e4359450b89e6 0x9b6022826c8d67 0x482135c04504d5)) (q (w 0x11413441218086 0x290e1c68a4284d3 0x2af2550c3551541 0x197455f4abd889e) (w 0x239647588e4957f 0x27d25b2c66b16c9 0x293451c49f58082 0x29360578a7c9473)))) (q (q (q (w 0x1f6253ec44b1685 0x10c59d47d989f2 0x2d0e5c08b949677 0x28fa539c39114e5) (w 0x1d7c0014a3f8096 0xe3b180028ebf 0x27a3b1c777013d 0x1dec04f47738ee6)) (q (w 0x12de3ef84b6813f 0x1dca3bbc80f0fe1 0x20443bf4773901e 0x1dfe40887b88ef7) (w 0x1faa3dcc8110f95 0x20443ac47cb9022 0x1f7e4088a948eb3 0x1e023e8c80d0fa1))) (q (q (w 0x20343c34781901a 0x1e6640687988f0f 0x1d7a3d0c80d0f41 0x1fe4001475f900e) (w 0x27e3fc809e8007 0x1db225bc7f9096d 0x1f1c3b8476d8f8e 0x1e463e387908ee3)) (q (w 0x1e9a3cec7c70f39 0x1f1c3d647a78f8e 0x1ed63e387b48f5b 0x5a3e0c7c70f81) (w 0x12ec00b444d889a 0x113e22780168977 0x5a262c4c5002d 0x246c00b47c7905a))))) (q (q (q (q (w 0x1fc648b80168fd7 0x5a3fcc8ab002d 0x24ac00b48079276 0x203e4458016901b) (w 0x5a408c92f002d 0x23fc00b482d9246 0x22ae46480169117 0x5a434c869002d)) (q (w 0x249c00b48c9926e 0x5e499801691ff 0x132a009c0130995 0x54265400b8016) (w 0x132e41884ca802b 0x11c2237c44708dd 0x111c2394471888e 0x11be27a846e88e7))) (q (q (w 0x11ca238c4f508e1 0x20ec3f5447389ea 0x11e627e84788fd7 0x11ea23bc4fd08ed) (w 0x1344f7447b89fa 0x113e027844e9063 0x132a3e3c03f0f8d 0x13f455e44cb9076)) (q (w 0x1fc641a87f0922f 0x201a3fcc81d0ff1 0x212c406480790b6 0x203e40c880e901b) (w 0x20b2408c84f1021 0x20fc48f48199086 0x20b6414888a903b 0x21a241fc8211155)))) (q (q (q (w 0x215c4644869902a 0x22ae42388fe9117 0x293200bc853002d 0x1d1c5ee48c98152) (w 0xaec009882c91ff 0xaec0058903056e 0x1a3c127491b9206 0x1d543ae87970fb6)) (q (w 0xadc3f580b2849f 0x4c40e47558566 0xadc15d800b123f 0x644262492392a6) (w 0x24ae2bd83b0924f 0x29240598183075d 0x24ce30d86fc925f 0xeb249bc05d01b5))) (q (q (w 0xbbc01e493b924e 0x146406d49ef85e2 0x100c1d94a4d80ca 0x2af607783ac952b) (w 0x2efa5cacbc50025 0x1d9c3fd4bbf8682 0x159c2e280c117bb 0x1094211871b0386)) (q (w 0x185260bc6ff16b6 0x276a60cc51b0e8a 0x306e4928959108a 0x4fa60ec07b05e9) (w 0x14ea60fc1db01e2 0x16cc39f445788ae 0x2cd460683cd1843 0x30962d985ea9847)))))))) (q (q (q (q (q (q (q (w 0x203a48fc015123d 0x2882613c0150026 0x1fe2614c0150026 0x65a615c013002a) (w 0x30b60dc81b5020e 0x1ac2617c10d0371 0x1fea618c09f1012 0x15cc0bd85c50f22)) (q (w 0x5ec3d482aa9867 0x30d660688ee8f53 0x20b261bc57302f5 0x30e600a80130016) (w 0x30aa61dc5250a6d 0x44c0754c2b8016 0x187c11e40eb8a4a 0x16fc50b4c3d854a))) (q (q (w 0x2c6144c3f8b6e 0x310622a8b009853 0x11c2621c6170c89 0x311e3b18c458fa2) (w 0x14da624c70b14fd 0x313607d8c4b8b26 0x540058013107d 0x7d444b4c4f919e)) (q (w 0x4440a54c518402 0x1c2c1ea8a7e98a7 0x142c3ab87e298ab 0xf741ef876298af) (w 0x10c020814a98b3 0x309e0058c2698b7 0xe1261cc9031871 0x2cc262ec2610222)))) (q (q (q (w 0x317e221843d07ee 0x150a630c1750749 0xf545884c638b66 0x247e005891e98cb) (w 0x13ba633c5b30afd 0xf943964c6988a2 0x148c2c1853687cb 0x31b61e6843898d7)) (q (w 0xd92637c3f7158d 0x1a9c3284c7184be 0x14e422e875898e7 0x1c2c2df83e498eb) (w 0x112422586fc87cb 0x13e427b872898ef 0x31ee072841098f3 0x1cb2104cbc90411))) (q (q (w 0x31ea63ec1c10386 0x159c29b4c7b8ae6 0x7340a44c7f8a46 0x1fcc2e24c8183de) (w 0x7bc1e984249907 0x11242228538990b 0x322663f85c4990f 0x5dc2c58c7f0aed)) (q (w 0x13542d14c8b8a46 0x17142908a370a6e 0x1dcc3bc87e90fee 0x1fbc2d147e998fe) (w 0x135429c45a38ec2 0x135c29d4c8d8a6e 0x13cc27b85ec991f 0xd6c49984609923))))) (q (q (q (q (w 0x1f843ab89cd0f92 0x1344267853a9927 0x10c020814c992b 0x325e2c185ea8083) (w 0x31de63b8355118d 0x21a264cc3090e55 0x168a64dc107021a 0x2bb400a45a3991a)) (q (w 0xedc4ee4c9d84ae 0x32860fe814e993f 0x2882651c1cb0291 0x1dd2652c107021a) (w 0x742653c3e907ce 0x2cec3ba85bf03e2 0x8042154ca9994e 0x32b6088837e9957))) (q (q (w 0x190a657c5150c21 0x259c5c34cb184c2 0x32ce2878610970f 0xbda48fc953123d) (w 0x16cc3964cb5856a 0x2c009888a996f 0xdc265cc96b002a 0xf841b84cbb9676)) (q (w 0x32f6040803c87c3 0x1c343878c8d0fc1 0x7f43b14cbf8de6 0x110c637843c9983) (w 0x27845cc4c6f870e 0x328655b8ca09987 0x25744948849142d 0x206c4548a16998b)))) (q (q (q (w 0x321c50b48af915e 0x2b7c40f4cc798b6 0x1124222853495bf 0x13cc27b85e69993) (w 0x41c08688aa9997 0x7141d14ccd912e 0x33461fc837e999f 0x334e0f881170299)) (q (w 0x265c4c587451335 0x335e0fe842a99ab 0x33664228925142d 0x336e4288931142d) (w 0x337642c8939142d 0x14d266fc6ad0e55 0x12dc4004ce18a46 0x338e1f183a69003))) (q (q (w 0x338a672c3e30e55 0x330c21c4ce786aa 0x33a613e86509987 0x300e4788c0311f5) (w 0x285a675c74b0e8e 0x1d72676c8171112 0x1cea677c7db0c36 0x45c1f04cf18d6e)) (q (w 0x18643164cf386aa 0x33de18487d899eb 0x27f20dec1bd0745 0x1bf267cc705077e) (w 0x33f61ae8cfb8a4a 0x2072499c35b1265 0x109267fc10d020e 0x17aa0dec3d3037a)))))) (q (q (q (q (q (w 0x29e2680c1bf039a 0x340e21e8443068e 0x30d62d985d11869 0x6e2682c5b316b5) (w 0xd1c4f04d0780f6 0x14d4267850a9a13 0x342e10085910bde 0x343644d81071021)) (q (w 0x343e4a2847512fd 0x262428a85550c29 0x3362688c993129e 0x1a9c3944cd992b2) (w 0x34562c8871a9a27 0x2dd268bc3cd0e81 0x167c5ba4d19877a 0x347633b86fc9a37))) (q (q (w 0x347e441810d107d 0x343644d810d1a19 0x1f82690c5890e35 0xe8c33a817b0f22) (w 0xe8c0728d238742 0x18b437b853481cb 0x349e1a484429a4b 0xd2453c86b717ad)) (q (w 0x16ec3944bd78652 0x34ae1ed872c9a53 0x100c5f14d2d8dfe 0x144c5d94be38e8a) (w 0x46c1ba45138696 0xd5c1ac87589767 0x46408a89da9a5f 0x149c29489d4822b)))) (q (q (q (w 0x276e1c583808a4f 0x12aa698c6f50e55 0x75409c4d338a2a 0x34de3e887da9a6b) (w 0x11442514d3988de 0x2b361a88acc9a77 0x222a69ec2430585 0x34f269fc7650f1a)) (q (w 0x7cc2124d3d863e 0x23726a1c3d91a83 0x131a6a2c8c30e0a 0x7dc0a44d4784ba) (w 0x352e1c48a129a93 0x1b2a6a6c21d1715 0xc7637786e5063a 0x46c59a86fb0a85))) (q (q (w 0x354630b88f29a9f 0xa526a9c6f70c81 0x285a6aac051065a 0x2aac1b74d578e12) (w 0x356e29085409ab3 0x1d26abc7071aad 0x11a26aec7730ede 0x3b409c4d5f89c6)) (q (w 0x35862a8854b03c6 0x19626b1cb310875 0xf0c2114d658d76 0x16ec2de8ad69acf) (w 0x35ae37a87169ad3 0x124a6b6c6f10e2d 0x37c0904d6f88da 0x1cd419484128243))))) (q (q (q (q (w 0x35ce0fb89f09ae3 0xbfc17a8681058d 0xa6a6bac25b0102 0x285a6bbc02b006e) (w 0x18b26bcc3dd07be 0x2e646b14d7b9ada 0xdfa6b1c21d041a 0x1bc43164d7d83aa)) (q (w 0x16f42da8a169aff 0x4fe0f1813e9b03 0x350c1eb8203142d 0x10e26c1c4230856) (w 0x1c6a6c2c3cd03d2 0x36262c28d878e06 0x285a6c5cd871b05 0x3f43ac4d8d899e))) (q (q (w 0x46c5c44d8f81ee 0x364e37d85449b23 0x8046cac5910bd5 0x44423585509b2f) (w 0x171a6ccc3730c8a 0x29645a04d9b8fe6 0x194c47a4a598b22 0x1a9c1b982610c7e)) (q (w 0x151c69486fb08d6 0x1a541994d9d8a86 0x1c7c3808703142e 0x367e3b987af0e36) (w 0x3686380868d0e31 0x16142ca87e10666 0x1d9c3b987af1b3e 0x36726cfc3d707b2)))) (q (q (q (w 0x19c2524d9d8236 0x369633586ec9b47 0x15fa6d3c6f51669 0x2ec2f64da9830a) (w 0x79439e4dab817e 0x360a6d6c6bb0e76 0x362a6d7c5850b2a 0x1c6c38f87010d2a)) (q (w 0x1cea6c5cda11b5e 0x1c626d7c5d10e8a 0x7a40a44db19afe 0x10ec6be8ac09b67) (w 0x2e0a560c3f9087a 0x36b45614db58432 0x198c4794ac39762 0x14543764db791ce))) (q (q (w 0x13ac0454db98e96 0x2a626ddc1b30362 0x10fc5db80b303aa 0x209436b85150a32) (w 0x16cc35d86bd11d6 0x23c42c888ec9b7b 0x10fc34389eb0ffe 0x23ec47588250dde)) (q (w 0x2cc0ea85529b7f 0x370647588250196 0x37046e1c3930871 0x1b3c5db89e708ea) (w 0xf346de8dbf0e96 0x1bfc394872b0b66 0x1ad435e86bb11f6 0x230a6dec34f0d4e))))))) (q (q (q (q (q (q (w 0x2efc1c688631b3a 0x2efe53f83cd0872 0x302413b82ef052d 0x10d4106821d0166) (w 0x2edc53f83cd177e 0x16644428b3f11de 0x1a1c47d87ff0dfe 0x209437686e90e8e)) (q (w 0xd3c6dc88f111d6 0x2efc0f485ec886b 0x1cf25dbc6ff0b76 0x23ba5dfc74714f2) (w 0x23ec5db8c09967e 0x10d42818519177e 0x20946de8db911e2 0x300a21ac34f11d6))) (q (q (w 0x110c6a6822114f2 0xe4c4768ceb0876 0x229434883c7110a 0x197447a834f086a) (w 0x196c475882511e6 0x197447a44359b6e 0xd9465288f304e6 0xf14442865b052e)) (q (w 0x20961e188a504b2 0x23ec35386ff14d1 0x3022534cb5f0ca2 0x1cac1ba86a70236) (w 0x23b25afc6ff07b6 0x11ac47789af0a42 0x23ec35d8a45167e 0x23d4534826116be)))) (q (q (q (w 0x230c43188f30cba 0xd144128389072e 0xf0c4528db70cb6 0x2ca21ac43511c2) (w 0x10d447b4825841a 0xe5c1b2443591f2 0x2d7e1a28aec94d3 0x2ede1a78393052d)) (q (w 0x2092601c6b5167d 0x1a6c1634825843a 0x190a604c2ff05ea 0x1d8a675c309060a) (w 0x7545664d9d8f42 0x9e414e817102da 0x7540b64db78722 0x4b40b74db982e2))) (q (q (w 0xe445314dbd8722 0x361e2c68d8694c7 0x36fe22a859f16f9 0x2ec435d8519177d) (w 0x4b41c14bbf8e8e 0xcec5cc80b30707 0x33ba6e0c399069a 0x90c14a4cef8c32)) (q (w 0x371e13c83809b8b 0x37262c385b70bd5 0x372e29c86f70c59 0x373638086890e31) (w 0x373e3a383f90875 0x2ffa6e8cb3d0e2d 0x155c09c4bff8d36 0x20642e885530a96))))) (q (q (q (q (w 0x374e0098015089e 0x375619083250489 0x375e47d83bf1141 0x195e33484750cad) (w 0x309a56ac1d315a9 0x1bfc53048919122 0x1d6e18d875a984f 0x376614b80d30535)) (q (w 0x11e2017c02f08d1 0x9f41c0464b8c96 0x376e2e6873e84fb 0xa7a6eec1db0275) (w 0x1a414f4ddf80ce 0x378e099837e9bc3 0x13ec27e802f0941 0x19fc3654de58972))) (q (q (w 0x2e646f180b29bcf 0x1dd42df872c9bc7 0xfec4dc4de9994e 0x37b61f6843a9bd7) (w 0x1f826f7c3210585 0x209421c47b58f6a 0x37ce35386529be3 0x12946fac4e508d1)) (q (w 0x37e61e18a5e9bef 0x22626fdc3cd0e59 0x1d0a6fec80d020e 0x9744034dff96de) (w 0x164c2f54e0184aa 0x381627286ee9c07 0x381e1ee86af0e55 0x191c704c23704d1)))) (q (q (q (w 0x1a24354867d0f42 0x185c37f8a170ec6 0x2cc0ed8ada9c17 0xdf413a8df1069a) (w 0x35c2706c3ed06fe 0x19441be838103c2 0x3c46ee4d7184f2 0x383e076837e9bbb)) (q (w 0x174708c25b053d 0x10241be4e138686 0x16642f74e1584ea 0x1341c04e1783ee) (w 0x169c2bf4e198096 0x38762cf871c9c37 0x110c21d83fb1049 0x22640868dfc9c3f))) (q (q (w 0x388637f87289bfb 0x154a711c6870dcd 0x7841be4e2583ca 0x1bcc2a04e278702) (w 0x2752714c5bb14fe 0x21f2715c45308b2 0x185c5994e2d94be 0x6da717c65f1667)) (q (w 0x80c2f74e31830e 0x4d42a94e338a12 0x194c36c82969c6b 0x445094e3784f2) (w 0x310e32f8c429427 0x2c0a71cc2730ca1 0xcec4124e3b81f6 0xa7a71ec43b087a)))))) (q (q (q (q (q (w 0xdf271fc34d00ba 0x2ca720c27507fe 0x11da721cb9917e2 0x160457e4477809e) (w 0x38f46a68b989c8b 0x16ec2db8d389c8f 0x154c24c854e9a73 0x392e1f6837c9c93)) (q (w 0x1512726c34d1bbd 0x37bc1d84d539aa6 0x4400384c91276 0x904161493b8322) (w 0x18ba6f7c3ef0762 0x201a727c6170cbe 0x39464b780150026 0x394e3b387fb0b8d))) (q (q (w 0x1ba272ac46d129d 0x46c6a44e57868a 0x5860b0822c9a93 0x5b272cc2bb0761) (w 0x11543184e5b81ea 0x34ca72ec6170cbe 0x2c7284e5f8ab6 0x61c4034e5192de)) (q (w 0x39860dc81b30102 0x11ea23cc04f08f1 0x13c48b447b809e 0x192e026864a922f) (w 0x30aa614c8eb1851 0x42464d4c2b9162 0x300e3328c029937 0x37aa464c0a31191)))) (q (q (q (w 0x37945204deb8e8e 0x2c2e32f8b0a9483 0x30f2075c35901d5 0x1c0c6904c3d86b6) (w 0x2d7e34e8b5e9a43 0x2d226bec40b1af9 0x3c5094de5877e 0x58606881609427)) (q (w 0x33b25a5ce191695 0x259466d4ced911e 0x33764b68cdc99b7 0x352a293c4490a4d) (w 0x246ba4d4b8022 0x391e1c68e469aeb 0x38326f1c00d1bc5 0x13dc69c4e0d871a))) (q (q (w 0x30fe27b8c3e9a73 0x2f52645c70f1915 0x10c08a4bd589ee 0x360627b8d80822b) (w 0x38aa6b4c4f71ad1 0x199c6db4e2b888a 0x2f5e2808bd69b6f 0x367a3f4c4f70fd1)) (q (w 0x1114649441b8836 0x1a8425f86a49927 0x1a962c88b748d43 0x367e27e85010ca5) (w 0x3aa49dc00d1275 0x3c6a540eb81ee 0x34e62238d389a97 0x2f5a731c0fb13ed))))) (q (q (q (q (w 0xe645ed4bd787e6 0x399e0c5857e9ccb 0xaec34d86b50d09 0x1a7434d8cb89cd3) (w 0x31ce1308c729cd7 0x222a5b5c25316d5 0x3052736c25704be 0x2f241034e6f8b66)) (q (w 0x91419084129793 0x1c7a738ce2706fa 0x492739c68f0b2a 0x2da273ac7790f12) (w 0x2c6a73bc1050436 0xef4451825f1a3e 0x2400381991186 0x1dc0dc4e7991ba))) (q (q (w 0x39f634083aa9cf7 0xe4c73fc25d06c9 0x3a0e0c583ac9d03 0x20fa742c2b305e9) (w 0x3a2615b8e87820e 0x13a434d8c4f1256 0x3a2c74482fa9d17 0x3a260868349035e)) (q (w 0xbec17f82411d0d 0x3a1e0868349035e 0x23544688c0511b9 0x13a434d8c4f0b4e) (w 0x41c12b883e980b 0x3a1c6a28c049d17 0xec44614c059d12 0x3a1c1de8a5a9d0f)))) (q (q (q (w 0x228c0d3858111ba 0xc8421f4e87980a 0x16aa591c2c51646 0x13243408683172e) (w 0x1d1c47f8b23097e 0x235c34887fe9647 0x233c46e8b2311be 0x228c0d685811042)) (q (w 0x313a0d6ce87180a 0x1472591c5a70b52 0x2e5e37586e70cd6 0x110a602c6910e39) (w 0xcc0454e878726 0x10b40ee83650362 0x10f41a98a78885b 0x1a4446b4e898886))) (q (q (w 0x3a3e04f88089d1b 0x3a4646b86911145 0x3a4e39683130e51 0x3a463ff82591d21) (w 0x2c6a74ac08105fd 0x3a460d685811d22 0x8345634e9791ba 0x3a663a38e1f1d12)) (q (w 0x351474dc3bd1a29 0xd244f988a31186 0x16aa4f9c821119e 0x1afc3a0857917c2) (w 0x3a763a3843f104a 0x6c403d8e9b1145 0x23445f085ab0af6 0x2f5c4514be191aa))))))))) (q (q (q (q (q (q (q (q (w 0x34545fc83bd0d0e 0xfcc4618d4517c2 0x27cc74e842f14f2 0x3a5c46f87471d32) (w 0x6b441088cf11aa 0x3a1a217c8d111ba 0x27ce21782210e96 0x2f5e46e8e9111bd)) (q (w 0x10b45eb86b71725 0x27cc563834906a6 0x1d2c2d482211646 0x208446781ad085e) (w 0x10b61a7843e835b 0x2354217cd1511a1 0x2c8e1a7843893e7 0x237c46a870b085d))) (q (q (w 0x110c3a588dd077a 0x208474c88a3069e 0x2924591442f919e 0x2084467842f1186) (w 0x11546e5442f8726 0xec25ebc6631727 0xf345ad4be18582 0x2fe274bc5b31d23)) (q (w 0x235437f88d11d1a 0x3a6422188df0e96 0x208446788dd0726 0x10be21783531146) (w 0x3a7641f825506c9 0xca40c48685189d 0x95c17980b3107e 0x21c04081dd05da)))) (q (q (q (w 0x233c0dc81b306ca 0x1a944684e9f9042 0x349c46f874b11aa 0x208446783931d32) (w 0x15fa750c42f11ba 0xe4c21c8dd515a6 0x3a2c41f8bff189e 0xc4043807b020e)) (q (w 0x208446781b50366 0x2b4e21781ad0692 0x694745832105e9 0x2f1c0ee8e9f0166) (w 0x39e41c98e990872 0x20844678ad31d42 0x2b4e2178349035a 0x62c34e869b189d))) (q (q (w 0x292403d81b5137e 0xd240d68821119e 0xd246e18ad3085e 0x3a0474e41ad885e) (w 0x6b40d081870726 0x20844678a6a885f 0x10be0d6842f043a 0x1c2c0d6822113e5)) (q (w 0x233c4108e9911be 0xd940d582f493e7 0x27cc1de88a304b2 0x233c1068ac71186) (w 0x27ca569c1ad1042 0x96445149f3877a 0x1a445fc49f393e6 0x39e646b88a31b87))))) (q (q (q (q (w 0x41c4688d1f0562 0x237456989f306ca 0x66474c88df0e16 0x23544678821104a) (w 0x10bc46181ad0442 0x10be15882f4835b 0x19020d6c3930359 0xfcc1d549f39a72)) (q (w 0x6b60d688da95a7 0x2a0a61dc0f71875 0x12fc3614e818316 0x3a2e1f1836e8d87) (w 0x6cc0db80cb0115 0xca417986849d33 0x77454e84151baa 0x545248a8b0762))) (q (q (w 0x3c740808700f6 0x1bfc53f42f3856e 0x7743ad8b6c9d03 0x1e34179800f1506) (w 0x1d6e1398b6a85e7 0xdba5b5cb710e59 0x14844d74b6d8df2 0x3a7607a8dd096e3)) (q (w 0x36ea74fc10906c9 0x3c00480b30306 0x39040594ea185e6 0x292471e4ea39c4e) (w 0x2c2c4564ea59a9a 0x1c1434389c89d4f 0xa4c6934ea991d6 0x2c6c51a866b0dba)))) (q (q (q (w 0x3a2a755cbb70726 0x199c6cf4e8b86aa 0x3aa475589029d5b 0xb1c16282410486) (w 0x2c64b580b10986 0x2912162c31116d9 0x2fe44a94ea989fa 0x21ba757c6ff1d57)) (q (w 0x153410d89570236 0x13f427d84ff0c1a 0x4343f54eb18222 0x3ace0da81b9030e) (w 0x3acc3048eb106e9 0x1d2c48183c51122 0x130c25c8eaf12b6 0x1c5c2c08ab90982))) (q (q (w 0x3aac4ad4eb18dfe 0x3ac41ed89030e96 0x25bc37f8d9f04c2 0x140427d86ed1d52) (w 0xadc17582f10cce 0x1a1c26184b90d46 0x25ac4b189670162 0x9e46cf4ea9919e)) (q (w 0x258c7548d9f8cce 0x2c2c4a94ea992ce 0x3ac6335893f1d57 0x3ad61ac811306e5) (w 0x1a1c758ceb112cd 0x224275bc95f1d52 0x2fe475986f3189a 0x12e44ad8bbd045e)))))) (q (q (q (q (q (w 0x130405780a70986 0x21bc4a9896b0d0e 0x1ffc2cf88909d73 0x18242fe896f1d66) (w 0x130c25c8eb90e8a 0x254c4b586870982 0x114452084a500d2 0x1974585862d127e)) (q (w 0x185c34384fd09f6 0x2c415b895312be 0x2c61758b8105e2 0x1d2c4b78eaf12b5) (w 0x3adc5c080b10e8e 0x259c4b5868705d6 0xf3421140b19d52 0x12e405886a29483))) (q (q (w 0x1c8420a40b18986 0x3aa61238abe9703 0x2ae41e6874112dd 0xf0c27f85010846) (w 0xcbc19887749d5f 0x12e43514eb38fbe 0xf3c2114eb78986 0x3aee1988a169d73)) (q (w 0xec275ec0df06e5 0x2c2c49f4ebf834a 0x9cc1448963094a 0x61c0d287eb06ca) (w 0x2044a98df50762 0x257c34384fd09f6 0x64c1d844fd84b2 0xbd427e8a4b000e)))) (q (q (q (w 0x96426080af014e 0x3b062c8895289fb 0xee4481874b12b6 0x23ac38287170e32) (w 0x1b741a2868709fa 0x3adc2608e6b0162 0x3aac4b144fd92ce 0x3aae335893f0cce)) (q (w 0xd1428084fb0dda 0x3adc4af868709fa 0x42452544fd92ce 0xd9414a802b00d6) (w 0x19ac05382590712 0xd1427d85010dda 0x30a460a896e9d87 0x12e428087050dfe))) (q (q (w 0x3b1626084c309fe 0x2afc1238389052d 0xd143438ec30dba 0x3b0e756896312be) (w 0xec40c382450fd5 0x2edc48183b91852 0x1b7414c80291496 0x39ac05384c30972)) (q (w 0x91c17a84fd0982 0x2c44b38eb7068a 0x13ec75886ec9d8f 0x3b1c4b383450a02) (w 0x3ab44b18687157e 0x259c75b84fd12be 0x9945ab83aa9d63 0x13543ab8797049a))))) (q (q (q (q (w 0x30a4316871f004e 0x1bd438287030e02 0x130c25c8abf0e32 0x1a1c48c84f10982) (w 0x258c32e86170592 0x3b0c467895f1d5a 0x39ac05884fd1d62 0x2c64b38eb70982)) (q (w 0x17aa27ec4550c69 0x2d5e2dd8a7f1b0a 0x2c6a6c2c53f0c89 0x3ac607a8ead848e) (w 0x164422a8afd144e 0x3b0e12c8b1a9d6f 0x1fac3aa825305ed 0x3b1e41d80af014e))) (q (q (w 0x3b2612d803105fd 0x254a74ac25b1d29 0x256c4b589031d6e 0x258c49f86eb0e96) (w 0x199c335834f12be 0x259c27d85011206 0xd144584eb78162 0x1d44375895f1bf2)) (q (w 0x259c27d85010e42 0x178c75b84190162 0x22c43488eae9d97 0xcb4371834512be) (w 0xee4760871a8dc7 0x14047628c1511d6 0x11545be48eb89fe 0x360a760c5911d5f)))) (q (q (q (w 0x1a3c3818a1719d6 0x13c438f871b1c66 0x373430b8919106e 0x11b42e44ecd9a86) (w 0x80c06286410bda 0x1fcc40187670d66 0x360c3f087df19d6 0x350c76685850b2a)) (q (w 0x246441b84f11b9a 0xe5c1174ecd8c2e 0x3d40c383650366 0x2042c88afd1d8e) (w 0x96417f89531772 0xf144588c291122 0x233c76683c30772 0x257c4b1893f11d6))) (q (q (w 0x130c25c86670cd6 0x2c426080af014e 0x1b8c2f184190cb6 0x1d9a371c96712de) (w 0x3b2c37148eb8406 0xcb452046e39d6e 0x14043a286eb0e82 0x2c44b384fb09fe)) (q (w 0x2ee60f486109483 0x257c1a28a5d1161 0x1fac6e282f69d8f 0x424083810d00d6) (w 0x254a6e2c259014e 0xd946e288911b7e 0x3b1c52e88b104b2 0x19ac1c4895f127e))))))) (q (q (q (q (q (q (w 0x2c426084c30972 0xbf26e2cec512ce 0x1d543f582571d7e 0x2bc0538107021a) (w 0x180c0db40a79076 0xba417686eb0362 0x95c3f581870762 0x1404053836504be)) (q (w 0x29e058896709f6 0x22c461488910712 0x37141e183b9078a 0x3adc26084c30972) (w 0x285a057c6e312b6 0x1364174cc7d0182 0x2dd421286710612 0xf6c508872b1572))) (q (q (w 0x361c520896f0dfe 0x246441b84f1078a 0x13642b382e88c07 0x2dd421286710612) (w 0x2844396872b1572 0x29044b786ff07b6 0xba648c883709e2 0x17143358d6f127d)) (q (w 0x1d8406280bd0fee 0x19c41848cf7142e 0x1d144b7872d0e56 0x13ec280832d0dd6) (w 0x2c448c883709e2 0x1fae4b3895b0cb6 0x7f441dc39710dd 0x246441b84f1142e)))) (q (q (q (w 0x2ecc1034a418852 0x171452080930622 0x1d5c3b087930fee 0x13c4396872b0ce2) (w 0x1baa3c9c4291232 0x29064b78745068a 0x13ec28087eb0f26 0x224405389670162)) (q (w 0x130c26084b91852 0x7bc41d479392b6 0x1d5c3d783328fd7 0x1d144b7872b0ce2) (w 0x1fac214832d0dd6 0x14043c980990122 0x2c448c84f109f6 0x224405382c912ce))) (q (q (w 0x130c26084b91852 0x26c44a940a792b6 0x1e4e335895f127e 0x2d6c52047af8ade) (w 0x2c427d85010f5e 0x1ebe371895b12ce 0x1c5c3d7868f014d 0xba41dc860312be)) (q (w 0x1b8c4ad80af119e 0x3aac4b340a79d6e 0x233c174871512be 0x3adc371895b015e) (w 0x1e4e37987928c07 0xf6c4b787450e81 0x1ebe27f8501079a 0x22c43018793014d))))) (q (q (q (q (w 0x233c17487af0786 0x259c371895b015e 0xf3c64f40a79d6e 0xba612c82f6815f) (w 0x6ca053c0a712d5 0x305461446038b02 0xd2448187510772 0x2fe434888b10e36)) (q (w 0x14044af89530b22 0x130426184ff0972 0x12e64b58ec512b6 0x395a260c1290701) (w 0x29c05884fb0a02 0xf0c6c544c392ce 0xcb448c883709e2 0x240a371c8b112b6))) (q (q (w 0x130c3718793869e 0x1b9437484b9119e 0x13ec0588967014e 0x183225cc96b0a02) (w 0x2dd4215858103d2 0x22c41e184fb09fe 0x25bc481832d068a 0x198424944ff92d6)) (q (w 0x30c6cf896308da 0xf744678a170176 0x31f46b38a111b42 0x2dd4215859b0b12) (w 0x1bfc48c883709e2 0xcb41a288b10786 0x13ec05889670dd2 0x255c49f89530a02)))) (q (q (q (w 0x25bc27f85570ab6 0x12e43a587451206 0x259c05386e50dd2 0x25ac28084fb0162) (w 0x285c2c489528927 0x2ae46d083dd0d2a 0x10ac0fe81ef1ace 0x130c45883c316ea)) (q (w 0x1d2c3a2890312de 0xcb448c883709e2 0x259c05386e50dd2 0x25ac28084fb0162) (w 0x10aa25cc49310de 0x22c419682010786 0x16641e38b748987 0xd14261879289e3))) (q (q (w 0x29c37484b912b6 0x140427d80b112ce 0x29e249886f12d6 0x2ee2058c1110a8d) (w 0x186c11e44938b02 0x130e2dd8ab08973 0xeb227dc2190871 0x168438f44ff9bde)) (q (w 0x43404081b68a03 0x1e4e23685408dc7 0x9323d7c06b0529 0x1902001c0030f36) (w 0x7c4fa479b8902 0x20de3c381248fd7 0x13462f584d10bd9 0x399a41dc46b0921)))))) (q (q (q (q (q (w 0xad4195486f8b4e 0x22c62c287de856b 0x2ca467c0a71375 0x29c52440b3814e) (w 0x24660538a9c9207 0x27aa49fc0a714d5 0x29c4fd4953814e 0x256e0538aa892af)) (q (w 0x2d624afc0a7158d 0x29c5a54963814e 0xce6053833892cf 0x29ca4b5c0a717d1) (w 0x29c5cf496f814e 0x23fe05388fe9377 0x29e24f5c0a7147d 0x29c54549fb814e))) (q (q (w 0x29060538b8e947f 0x2e62523c0a7148d 0x29c00a4a49814e 0x24be053892e802b) (w 0x2e52535c0a71661 0x29c0094a73814e 0x2e053800a8027 0x31ba53cc0a718bd)) (q (w 0x29c64e4a8b814e 0x2aa60538acc953b 0x2092563c0a71a05 0x29c6db4825814e) (w 0x2b0e0538ac2959b 0x391a598c0a71ac5 0x29c7214b4b814e 0x2e3e0538de296b3)))) (q (q (q (w 0x2efa5cac0a71c19 0x29c6e94b99814e 0x2ee60538e3c973f 0x2b525dfc0a71b81) (w 0x29c6f84ad5814e 0xbce05382f297d3 0x3a2262fc0a71985 0x29c70f4c6f814e)) (q (w 0x2e460538b90993b 0x3a8a64fc0a71d41 0x29c7524cc3814e 0x340e4d785c8814f) (w 0xeb26b1c7fb0b91 0xf341bd4d6f9bba 0x2c2c4c64d8b84c2 0x2b045284d9f9316))) (q (q (w 0x2b0623c854a94a3 0x15426dbc6bf0165 0x1fc26e0c04b009e 0x19945224dc5802a) (w 0x1aec33286e49ba7 0x37be3a289a29bc7 0x36ba5d5c5551755 0x142c2f34df18d76)) (q (w 0x2c00a88aa9c1b 0x5440c4e1f8026 0x184a71ec00b0026 0x32c1174e438aaa) (w 0x391e0d981b703aa 0x252a72bc4030709 0x6e2744c9970cc6 0x1347254ea1904a))))) (q (q (q (q (w 0x220a5cac38d172a 0x1b0432c4ea3835a 0x196448b86508d83 0x172e2e58e50922f) (w 0x1ba2752c67119ed 0xe446e34eab9bea 0x3afe2ee87429d6f 0x1d02762c0650165)) (q (w 0x3b1e1e686a70b66 0x3b2e70c8a4112dd 0x3b360598a4117e1 0x36637280d90dcd) (w 0x32e2767caa91369 0x2c5cf4ed18b4e 0x4c00a880c973f 0x85c0594ed38016))) (q (q (w 0x3b5e00988689dab 0x5b276cc3cd0849 0x199c4e34edb8256 0x88c10880b2938f) (w 0x138e27185aa8423 0x1cfa76ec5d50e85 0x9e45df4edf8bb6 0x3b860968a64977f)) (q (w 0x2ca771c5191761 0x5476b4ee58306 0x1f40dc4ed78016 0x124455780569dcf) (w 0x9e412a8e709dd3 0x333c0724e718712 0x3cc5598e3481cb 0x85c4b34ab3826a)))) (q (q (q (w 0x333a0b2c165199f 0x1f643944ccf82b2 0x199c32a47299d26 0x19a42ae4eeb84f2) (w 0x7cc2f54eed94c6 0x11545e98afc9ddf 0x3bce040881c9de3 0x34da77ac3c516e9)) (q (w 0x1c1c3848471099e 0x29fc7148b0d0bce 0x2de44204d378b76 0x248277bc043008e) (w 0x311a77cc4471c52 0x16ec6ad4c4789ea 0x35061ef8d409df7 0x17ac26885830fbd))) (q (q (w 0x9e457c8a7e9dfb 0x1bcc5ce838095f3 0x241c2dd827915f2 0x3bfe3828d14973b) (w 0x130c4bd4f018772 0xf145304f03930e 0x414085882c9e0b 0x3c2619489169e0f)) (q (w 0x276c0ad81311dd9 0x9546a34eed84f2 0x245c19486c91dda 0x4c4094815b1d9e) (w 0x9e44ed837d1c4e 0xeaa364c38b1c32 0x31626a3c3850486 0x1247624eed8f0e)))))))) (q (q (q (q (q (q (q (w 0x10c02385469d8b 0x3c36236888c9e17 0x355a787c4c31169 0x1cbc0f985050d5e) (w 0x38cc2f585e70e5a 0x24842dd85409e23 0x17aa789c4470892 0x3c5e5ad8f15883a)) (q (w 0x3c5a78cc33905fd 0x109278dc6a50b22 0x4244b145e58bca 0x160444988b317ce) (w 0x3c5c1e283c3079a 0xe2c4bd88ed1d02 0x2ca4b1cc550b76 0xc940b380631c4a))) (q (q (w 0x38641bf8381199e 0x17aa62ac1310722 0x1aa461f4ccf966e 0x154a712c72b1c0e) (w 0x3b52740c6f3196e 0x5940b34ed58416 0x18c10b816682cb 0x1cb46c586449e3b)) (q (w 0x362e2a086f30dee 0x315278fcab1120d 0x164c7884c558212 0x24d442a894d113e) (w 0x3c8639784f916b6 0x3c8439686ff133d 0x3c8e2cc897a9e43 0x247441e89511e22)))) (q (q (q (w 0x3c844bb89411126 0x11e462a8b37079a 0xe44364855906fe 0x3c861308e2e9e23) (w 0x592792cf110ab9 0x283c44a41658212 0x3c6c44f4f2792e2 0x258c6134f29941e)) (q (w 0x3c9c794897b1126 0x3c124b1c39102ca 0x1a44b14f278dfe 0x164c77a898692c7) (w 0xe440b28ef5912a 0x258c2dd897100d2 0x20624b1cf251e22 0xd94788c25504ba))) (q (q (w 0x95412e881c9e4b 0x3c9426183651e53 0x4a40aa8f2b8722 0x5564b181110262) (w 0x3a0429a84551215 0xf3462a88870b26 0xdfc48284791202 0x258e36483910ab2)) (q (w 0x3cb61c8806902c9 0x7a47968e03110d 0x1a42dd839102ce 0x312c4434e03920a) (w 0x148470180f50212 0x258c483855d120a 0x974416496382aa 0x3c7c4824e0384aa))))) (q (q (q (q (w 0x44409889070b76 0x9a20aac15512c6 0x33aa4b1c7590f3e 0xcbc5e44f1f8c2e) (w 0x3cb621284230182 0x22aa6dfcdbf1315 0x22aa559cab31cfe 0x2acc0828f2f8216)) (q (w 0x11e42ae839114a6 0x3cc6335898e9567 0x3cce12a825d1155 0xdfc5238f31053d) (w 0x37e44c84f35908e 0x96445b8f379316 0x1a41c881671e6a 0x55436489091566))) (q (q (w 0x9c4798829a9e6b 0x4140858f331156 0xe4455980691e6a 0xa7a559c1550d92) (w 0x15744c7866b1552 0x4a4096815b1e66 0x5544238ab30262 0x16ec78d41558722)) (q (w 0x2ace59b8a0e82b7 0x25f423c8c551142 0x2cde4c981310ab2 0x2ca62acaa91349) (w 0xa5419a8f1b8686 0x200c3594f3184a6 0x5961c881649e6b 0xf1458e8b7f0949)))) (q (q (q (w 0x11ec4b380d7134e 0x1a40b288a10b26 0x244c59b855d12fa 0x5544c983910d92) (w 0x2cdc2ae806902ce 0x5541c886c91226 0x2c7462a829e82cb 0x594094812d1c02)) (q (w 0x2cdc2ae806910b6 0x5541c886c91226 0x42462588a082cb 0x25f4290816501ea) (w 0x244c59b89891326 0x325a0aac1550d92 0x3142f641658b6e 0x2cde2dd85428d93))) (q (q (w 0x5b40b580d112cd 0x2252625c13116ff 0x261c1e28987184e 0x2f3c5864c558332) (w 0xa841224f398a42 0x3cf6085844e9e77 0x154413e8f3f820a 0x9f61c581311896)) (q (w 0x12a268dc3c51a35 0x2c46c54f418a32 0x362e2d98dfa8163 0x37ee330846d0161) (w 0x3d164a38f438b76 0x3d1e094810302d9 0x197423685bb0161 0x3d063358f409e93)))))) (q (q (q (q (q (w 0x2ac42a3846d1281 0x3d36024816c9e97 0x2ca7a7c66b1309 0x1bcc57c4f099e12) (w 0x260257cc5bb0a86 0x3d1c7924f459e8a 0x22527a8c3910212 0x3caa62acf5118aa)) (q (w 0x3d1c0b68f2b8222 0x3ca27a3c3910212 0x98414a82471cba 0x2aa40948e2f1ea3) (w 0x3d4e1c88db902da 0x2cce4ed82611665 0x4b47178aa91ea1 0xe447a981051666))) (q (q (w 0x223450789409667 0x31542dd8f471666 0x2cce32d83911e8a 0x2ac451b81111cb5) (w 0x25dc4a485bb08aa 0xe4459989951306 0x4b44b38dbc9667 0x36f61c88aa906a2)) (q (w 0x396e082812902d9 0x20444068f490fe1 0xa7c53b825d1e22 0xe4472d8b331b7a) (w 0x26747a4894a9667 0x3864599899718aa 0x5541c884791612 0x5b45298f2e9667)))) (q (q (q (w 0x25fc2368b790222 0x2ccc4c68973128a 0x5541c88e5b1612 0x283c4464b3388f2) (w 0x294c79e4c558212 0xe440988c4b1612 0x42c7a78a389e5f 0x11ec1c88e5b1e4a)) (q (w 0x28e412e829e9e7b 0x36f61c8866b1b7a 0x3cf44bc815b1345 0x3cbc23d8dbd131e) (w 0x5541c88e5b1c32 0x2c0c44a4b339666 0x291c0b880f50212 0x250c7888981052a))) (q (q (w 0xdf472d8af912e2 0x9e413e89db0222 0x389c767898f0722 0x113a57cc39104f2) (w 0x281c531825504ba 0x2ccc70c8af90cd2 0x298e1c881551cb6 0x206452981531e49)) (q (w 0x294a0a9c05f0722 0x37ec3f88c551e56 0x23d257cc5bb0722 0x20441388cc31892) (w 0x25bc1e6839115f2 0x25dc6fd894095f3 0x54c2dd839115f2 0x1a4031805f0092))))) (q (q (q (q (w 0x11b422a849082a7 0x25144bf898b0cba 0x1440a9898d12e6 0x298c03484791612) (w 0x259c0b5415382aa 0x5540a981050252 0x54e53180630722 0x9e44b78e271e11)) (q (w 0x124031815304fa 0x54e1c8815514c6 0x37ec4808dbd121d 0x3cbc23d89070b76) (w 0x54c48689091052 0x298e0aa83911cb6 0x11e47a18b09120d 0x243453180691202))) (q (q (w 0x54c484839102aa 0x298c13e8b9c94c7 0x54c484839102aa 0x9f6094880682a7) (w 0xdf2531c1310a9d 0x2cc13a8295148e 0x5c46dc8e01042e 0x4241c8885b1cb6)) (q (w 0x4043bd878495f3 0x73406f80250242 0x15142a085370a6a 0x9f2090c52108da) (w 0x9e466189db1ce2 0x253c090827d9342 0x2be402f806300d2 0x312c4d389890b22)))) (q (q (q (w 0xd9c0a081990212 0xd9257cc39110b6 0x5541c88e5b1c02 0x3d429b4b3382a6) (w 0x3cbc4c485211666 0x264c57c88a10b26 0x54c0aa83911cb6 0x2de407a8bc09667)) (q (w 0x2624290846d0a6e 0x9f42f585b314c6 0x18c0348161129e 0x7ec2c98b3300be) (w 0x5541c88af91142 0x54c489899310b6 0x58624e847882ab 0x54e0a9815512f9))) (q (q (w 0x5561ed83d51185 0x9f646886a511b9 0x127637e87250c85 0x298e45c84551159) (w 0x6c401e857b09c5 0x30c2271c0810372 0x1cbc3838adf09f2 0x34aa56fcd2b1556)) (q (w 0x163c3ef4af98b66 0x1c1c3848d370f9e 0x3bec53f84f508e2 0x194a599c53d1df2) (w 0x9aa5cec6a704c2 0x1f6c39583110f42 0x1bc430c861b16da 0x3bc431884d90b06))))))) (q (q (q (q (q (q (w 0x4025e0c4550c6a 0x8c29287818f02 0x1b22618c5350fb6 0x133c29a46c98182) (w 0x1d7c3c1810098ab 0x36f60eb84149a6f 0x2f026fdc12b152d 0x97c40e4bc1944e)) (q (w 0x10c02283749e13 0x3cae5bd872a9e4b 0x2372475c1f311d5 0x40c6fd4f2f9e4e) (w 0x1a6640086989bf7 0x200655f8a2708b6 0x27ca79ec7850245 0x10a24f9c7070e46))) (q (q (w 0x3d1e1018f458662 0x1cac71286a91002 0x289c22a845b13e6 0x200630b865d0b6e) (w 0x270a4f9c25714e1 0x34c41b74a71818a 0x4a7a4c3050612 0x15327a7c1871cb2)) (q (w 0x42c6384f51825e 0x3d4e0ee819298e3 0x3d5629085250245 0xf6c5ba85e51a55) (w 0x134c34c45e58dfe 0x22fc1dc88a48d33 0x202c28387669eaf 0x18fc283c6b10fb2)))) (q (q (q (w 0x150439785ed0622 0x1c1c384836f135a 0xf6c69586f50de6 0xf142124f598b76) (w 0xec27aec1fb1eb7 0x16aa7a9c3ab1ea6 0x6cc04382ed1256 0xf0421242ed8362)) (q (w 0xcd4742492b83f6 0x2f063318bc09d0b 0xa6c32a80511075 0x2f0622a8bc09077) (w 0x3d7e27c84f70e5d 0x40418880251e55 0x1e143c4877b0ef2 0x1dee7af80df0246))) (q (q (w 0x1cac3c483110ef1 0x1dec29b86f31eaa 0x18fc1b7477b9ebe 0x2ccc77d872f1556) (w 0x17ba599c3db0b76 0x80c2148f2b818a 0x163c3ec872e9eab 0x11b41888ade9ec3)) (q (w 0x26b477d872f0406 0x3c942dd8f591666 0x29c256fc3db1ebe 0xc245384efb860a) (w 0x3bba538c4290bde 0x117469b4eef8b7e 0x1bec1ab85370a6a 0xdbc3bd83709eb3))))) (q (q (q (q (w 0x3d8e1258a268ef7 0xf6c2dd8adf1ab1 0x10a477d85ee95bf 0x3bbc1b7877b03f6) (w 0x2c326acc3db1eaa 0x356277dcadf088a 0x3bbc7aa877b1256 0xf6c7af8f251df6)) (q (w 0x3bee119826a8ef7 0x2ca2778c6631de1 0x1aa433e4b298cba 0xd9412c8e789ecb) (w 0x220c37f83970212 0x2f044cc4e7991ba 0x2f067af8935129a 0xf0c7ab8dfb0ff1))) (q (q (w 0x91c1ed8bc10d4a 0x4241b2825d04aa 0xf0c68a4bc1872e 0x227c4408f678dfe) (w 0x2bf444c4bc19782 0x42444f888d0b22 0x3da612c836501ea 0x3da27b5c2591d3d)) (q (w 0x3db62ac8bc1072e 0x2ccc4c38f671169 0x3dc61cb8f6a9edf 0xd92599cb331dea) (w 0x2ccc7b74f7384b2 0x39e47b6855d08fa 0x9646e188a69667 0xe5c08483651216)))) (q (q (q (w 0x39e648888870dfe 0x3d41b24b339666 0x3cbe79788c49edb 0x346c21283c1117d) (w 0x14da7b7c1fb07b6 0x1bec1cb82591eda 0x3dbc2c981410ef6 0xd9407a8b029edf)) (q (w 0x13c445382591eeb 0x229a7bbc3971216 0x1a9433583c714ce 0x3ddc4808069121e) (w 0x3dbc4888f77872e 0x9f2599cb331e5e 0xd9412c88a30786 0x9f646e83970212))) (q (q (w 0x1bfc13e8f051105 0x222a13ec8c511ba 0x5b412a825d0256 0x3c1644f810906ca) (w 0xf0c1ac8f591171 0x16443528cc90ef6 0x2f041cb80691e0a 0x1dee1ed8f250282)) (q (w 0x2d042c886fb1ab1 0xd9403480f51e0a 0xb241cb82591ed2 0x5047928f5f0ef6) (w 0x1dee29e827d07b6 0xd941e182591169 0x261c1cb81090d4a 0xf6c77c8adf1dea)))))) (q (q (q (q (q (w 0x9f47b7827d0ef6 0x77420a427d9666 0xadc3c683b11baa 0x24447bb8e788ef7) (w 0x22ca13ec15304fa 0x2f061e18b339ee2 0x25ec79388930bca 0x54c13e88d1120a)) (q (w 0x179673e8c4e84fb 0x2ad26acc25d1115 0x3dcc5474e798cc6 0xc2463e8bc89deb) (w 0x3bd450884250182 0x225c39583970212 0x21144ac81411a36 0x28464c886ff07b6))) (q (q (w 0xf1477a8109112d 0x25ca77ac3971322 0x24240a988d51422 0x1f3c238427d84fa) (w 0x42c4034a1196f2 0x27640794ef9820a 0x276606e81871eb2 0xf0c4508f6b1181)) (q (w 0x2952782c397078a 0x2694034866b065a 0x1a444a78d831182 0x3734760870308b6) (w 0x3c1468a8b7d0e3e 0x25f42c8899b072e 0x269c4b6893910b2 0x244c0a988df1326)))) (q (q (q (w 0x3aec6c1415384fa 0x360a13ecd431b42 0x1cb252acd431d66 0x3ace38485b71e2a) (w 0x3c5638485b70e59 0x10a2793c08110d1 0x1caa6aac14f1aaa 0x1aa41354f2f94e2)) (q (w 0x3da629086fc9eb3 0x5ea7b7c45b0a75 0x225a7bbc5230a4a 0x368475d4f799a36) (w 0x1643b687e69d77 0x2fc64a84870a16 0x1db629d85ef029e 0x38327bdc30f0c85))) (q (q (w 0x38363b38c3f0fce 0x1a62712ce2510f1 0xb6c2f6872f0ce2 0x10940b28abf1002) (w 0x200619186ca8d33 0x53c7bec01f0ed9 0x337a7bfc5931462 0x1f8c3ef87730e0e)) (q (w 0x1f827c0c50b0fca 0x1c1c38483cb0f82 0x32644e14f838e16 0x9940924c999f06) (w 0x1e1c3ae814d047a 0x1d8c28389f50596 0x1bdc395830914e2 0x14d407e86fb0de6))))) (q (q (q (q (w 0x3e0425784cf192a 0x5947af8c3b1992 0x17ac2dd85ef1dde 0x3d54100842913ca) (w 0xd5c31086fc8597 0x1e1c3ae8761024a 0x53a310c7bb0f7a 0x18cc299845d13ea)) (q (w 0x1bcc62a8f8294e3 0x10947978c559992 0x8042f78eef1ebe 0x53c2438f809f0b) (w 0x3d5407d8a31192a 0x33247c28eef0bde 0x325610081651ebe 0x3d862c78c3f1ec1))) (q (q (w 0x18bc2df866314e1 0x3d8438386190e5a 0xf2c4e1842a94e3 0xf7c1ea87790f7a) (w 0x3d861008c9107ba 0x4941e5877f0f09 0x2fc062814d0856 0xf7c1ea83db1ec2)) (q (w 0x17ac2dd85ef1876 0x2fc7764f618402 0x3ec0a4814f024a 0x17ac2f785bb1ec2) (w 0xf6c1008c3b1922 0x19842394eed87be 0x8f2247c48f092a 0x14d432086fb04da)))) (q (q (q (w 0x28ae515814e9ec3 0x32627c0c10d002d 0x41c7c04f859ebe 0x53c7be853a9f03) (w 0x3e1e1c48cac9efb 0x2aa414a4f898292 0x95400b4f8b9c4e 0x2adc3f44f8d84ba)) (q (w 0x168e2d18b3c9f1f 0xd5c39583111835 0x50c1b883750dea 0x279a60dc0fd01ee) (w 0x3bbc7974f918646 0x32542c78f829ddf 0x2792797c6ff126a 0x1a3c38b4f938786))) (q (q (w 0x3e5e34487169f2b 0x1bfc0b28f95142e 0x1047764f998b22 0x20dc0a64eed8402) (w 0x1a3c34480bf0fb6 0x20de0b285ef1f32 0x21dc4e3868f1c49 0x1cac7aa86a710f6)) (q (w 0x16445fc868716b6 0x204c43e885f0dfe 0x33bc3114e2590ce 0x1bf411d8a7d0cee) (w 0xf2c46e83551d16 0x14bc1b286210712 0x53407a80fd01ee 0x16fc7c280bd029e)))))))))) (q (q (q (q (q (w 0x1cac53f872d0852 0x164c2c785831e5e 0x22fc64a842504b2 0x804020893512d2) (w 0x1cb427b8eee8c47 0x188c37f859114fb 0x188e71282010082 0x266264acf6710f9)) (q (w 0x29c2165c2cb1de2 0xb6c16589990d32 0x3d1c2148165065e 0x10449a8969084a) (w 0x188c64a82011f26 0xd941798c9a8597 0x9641c4885d0c47 0x217c43088631a36))) (q (q (w 0x434445469990fa 0xd94179810714e3 0x9642c98389113e 0x22fc77688dd11f2) (w 0x363a712c3d507b6 0x121c24584831ec2 0x494285814d160a 0x1dd43c387a10fc6)) (q (w 0xf7c1ed8c590ee6 0x30ec664820107ba 0x196c18e89968907 0x8f413686370c82) (w 0x118423785350df6 0x1ee46c787a30fa6 0x3f409287850f12 0x2fc719814f029a)))) (q (q (q (w 0x19bc33986750906 0xf741ef83db0d2e 0x59461d8cc90d0e 0x8042f784d30a06) (w 0x4942c88836824b 0x56c6648c3b0e4e 0x1a945fc8c791e2e 0x8041ee83df07b6)) (q (w 0x10471285910dfe 0xf541ed86990402 0x222c07a8e7e824b 0x1f740888135160a) (w 0x3c0a0adc38906fe 0x23741c4815b195a 0x49464a8f67063b 0x1d4416583cd07b6))) (q (q (w 0x4d42a7412582a6 0x10e0218e748597 0x49639084190249 0x218a241cf6d0a75) (w 0x346c780885d0c46 0x1c840a98c9510be 0x19d609282470832 0x1a6668f877b1145)) (q (w 0xf340aa8cad0291 0xdfc0888b048f13 0x1e241d680ef0d32 0xf0c1e2836501ea) (w 0x10641e683db16ea 0x91c10085910e42 0x1e267c98a7c8d33 0x19d410080410d32))))) (q (q (w 0x19d62c886ff024a 0x1a3c34ccc310a75 0x3acc43b862b0d12 0x21b45ba87ff1a36) (w 0x1c8420c815310ce 0x5523d1c591024a 0x2d7c62747b98712 0x220c15d818b11b6)) (q (w 0xeac1d683891146 0xf143dc83db079a 0x49412386a50786 0x80402087890cea) (w 0x19d62c886ff0f46 0xf6c1e6831d10f9 0x63b 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,19948899503771746941583364),(5,128657491853445),(9,128657491853459),(10,128657491853475),(11,131952268165252),(23,13691822217),(32,2147688455),(33,212949262803023434589264822288),(43,1188963496839159812),(44,1188989885118226436),(53,900803498022609028),(79,14942214005766452543494),(83,9445602263284059447430),(87,436884901942714397),(88,455617247499208736162250940486),(89,95668115996806),(108,9445818464107210014865),(114,1360493835177742709519972781489244339184042007),(117,382836206641291283),(138,1764762774112797123438590556241924),(144,255043456596755788029824827416),(145,10256777031044749778962),(146,8264713355506573910052),(156,819742003801809042),(157,963857191877664914),(158,963870386419859607),(159,1004420376862843026),(169,139653010686105),(170,837769594772398143),(173,64986773391261235809886233),(176,128108541304969),(178,572010485097603104),(214,106115087179830),(222,4501298320950218342431),(258,1582186419313723367543556622385158),(260,1947304459941199242945950717706246),(264,869290396399902854),(295,1393944955634238029669111417706056277599240196),(308,1324087980348203042),(309,1324114368627269666),(310,1324114369164197927),(318,1393928619421926439186030227597522399534620678),(319,1035927981531652258),(329,109961968525449),(346,71939757092565777353384102),(354,499953988624900143),(357,999917878961954963),(372,129754184655018),(374,554653661265233978482213732500),(377,102815948365981),(398,5608382223736610758719),(412,1085464828586475654),(449,7010591510957521100953),(496,265742617940320278),(498,69825498406943),(519,1144019871287689398),(520,1825580282690812405835944039596036),(525,20771155021009460529056559064525438982),(534,1153054008711561376),(535,6494042138999314997388),(538,102261628313658),(550,887298196832829572),(551,109412279795844),(555,414377899861377029),(559,11953868503918762827780),(560,11953940561512800755716),(562,13691846853),(563,13423386756),(564,13691822212),(567,179226167279687),(568,179227241021511),(569,179227241136199),(571,14362935495),(572,15436677319),(573,15436792007),(577,828752497564360772),(583,12027664489611946131464),(585,9445746397715198877729),(590,314468205850267247214774861862),(595,70126220906306276448305305),(603,14942340130748496445506),(604,3726467505962992566307),(605,923326993851793540),(608,828762947891437715),(609,572010484829167638),(610,986377388634980484),(611,1058434982672908420),(613,128657491853447),(616,53332622811168),(625,554649429692801414305321910405),(632,572025878662717469),(637,7121298997547969519769),(638,3984965149813551734820),(639,8633945524040033935514),(640,563009332217085981),(643,151102985252886795056965713345359145844742),(645,1513254010118275088),(646,1513262256791060496),(649,9445818464105129156753),(654,1008921229187940496),(655,1080987069898653840),(659,262469585527588075253608267780),(721,168800493023393800637966816430639993290772),(726,15034196124),(727,121510666272797),(728,140203303690415),(738,12913153249393756520478),(739,12913288357932669026334),(740,12913288357382577635358),(741,76775423635187974798934142),(750,1008928926708973726),(751,1144037465621479582),(752,1144036915530088606),(754,71636898511421706104913974),(765,563005482785529901),(767,72846562344937564032180400),(769,720662262378037341),(784,28957361657591567390765403237045735581196860047364),(785,6899911041017571418136),(805,128106528039079),(811,1071983719337238694),(826,8264713370900542169153),(843,269902968788186869195566759980),(844,144295011522056772753195773999782199263256),(848,16108069036),(850,572025878663045180),(856,1648378493627318318),(857,1648386740300103726),(864,1148547113099509926),(865,15772418269),(866,1144046262788374758),(867,1080995317913796782),(868,53332622581777),(869,1144045712696983726),(881,990887036314665093),(916,314473646127153998485709750338),(938,463041867043928677747883294852),(939,14352044320389790793794),(940,14499438098204019703812),(941,127006143783075),(942,14647012050793696116740),(943,14794586003383372529668),(944,14794766178158820032578),(945,14610172612439680614406),(946,104466155282579),(947,15089787958356128956422),(950,29319845709387882234544132),(952,3350797),(953,14351918195407746891782),(954,14462598659850004201478),(955,3187039),(956,14794640053176776130566),(957,76773873937526454549250211),(958,121504424362044),(959,3219773),(960,14646840908510499323908),(963,3252503),(965,3219739),(966,104466155413667),(968,3350811),(969,463922444504809545),(972,3252517),(973,33249297426094276479590409),(974,3350821),(976,3252519),(979,3350823),(980,17614096474918247351157474233877225490),(982,3350827),(983,495231632795855984555747049604),(985,2498849),(986,11252991316006586122306),(992,3350845),(995,89070240825351),(997,3219805),(998,3252549),(1000,3252551),(1003,968378385838825619),(1004,33551602663466231138893870),(1005,14610298737421724516418),(1006,104465954168995),(1007,14499618272979467206722),(1008,15053020595190753755202),(1012,20604981281222445425494349635869868038),(1013,23576710124405548151603209),(1016,900808995714924616),(1020,774708206148550700),(1022,563009333559468052),(1023,69827377856604),(1024,1144045712696983723),(1027,1144003375592931454),(1030,89070240825444),(1031,729668911339962396),(1032,1035916984536039526),(1036,963859390498111574),(1038,89070240825428),(1042,869290396399935622),(1046,864780198695960640),(1048,126456052408487),(1053,574474000483648699218224816196),(1055,819744202422255670),(1076,729666712316706840),(1079,1013431976647418013),(1093,89070240825468),(1096,1053962173263609884),(1109,1008895386771816544),(1111,425883413369146834369548369936),(1112,973058653721318497155226894402),(1124,12550676639),(1127,1013405584475791494),(1138,8634089657920746111004),(1141,123616244075262640916799494),(1151,77077913200373681049804934),(1153,869299743993495686),(1163,130857387606182),(1164,6899906537417474179206),(1165,65893984305373307922112576),(1167,128657491853396),(1169,8043699253277296517204),(1171,8080516166485946712196),(1173,436884902143959069),(1175,58337570662409229239976070),(1177,549494685379813411),(1179,7674638256168252833925),(1181,120409074008211),(1183,842261651340263558),(1193,1013416030708703366),(1195,1013405584475758726),(1197,6899906537417474154630),(1199,1085473624947933318),(1201,163424407381511107640194809860),(1203,828762947555868816),(1205,7010591510958057963664),(1207,855784544783171718),(1236,16108011625),(1237,423386197889835030),(1238,436896996973273119),(1239,391858252256043033),(1240,454914145604223049),(1241,900822186230169658),(1242,8892371076209278582920),(1243,106115154436246),(1244,1153061708514181295),(1245,76773910849008106535108666),(1246,1148550411231936702),(1247,71333670855769177309012108),(1248,129754184654988),(1249,23575861470594266571079686),(1250,23575861470594266772520966),(1251,9445818464107210006701),(1252,563017030878896187),(1253,68726725025851),(1254,15089733908562725355524),(1255,9445818464106941522065),(1256,68726724984891),(1257,9445602261634255102097),(1258,2150158270771006118228631549427716),(1259,864796144299327633),(1260,17083051196274600340791471863894474814215151616006),(1261,100616455266454),(1262,436884902144081949),(1263,140750441922736),(1264,8707655931444088512657),(1265,77380144799411771899379857),(1266,436884902144081945),(1267,71335257271255916770336908),(1268,8892375579807764914321),(1269,9445602261633181343888),(1270,9445818439365110898848),(1271,71636086715060426458071173),(1272,563003286043754525),(1273,1062952328209211555),(1274,23576710020813959689478148),(1275,562996688168656916),(1276,562997787881611284),(1277,1148524020670529670),(1278,563017029335351325),(1279,7379562389336584855597),(1280,9445881489759692783776),(1281,549711876443326347088902930606),(1282,999920078253711519),(1283,127558852591799),(1284,292766964349378585),(1285,100065961246871),(1286,436900847075991581),(1287,436900846606229533),(1288,14462706768784740909078),(1289,963871487609299096),(1290,12950091770787864870978),(1291,2150158270771006118235229424582662),(1292,572024229194063927),(1293,1004422574141300882),(1294,9445818464106941382849),(1295,68009493813736415738118280),(1296,837758600931737658),(1297,109962236936264),(1298,95668115996756),(1299,56631627382820),(1300,72846340934460285912662152),(1301,3394583733124747919365),(1302,11073781804),(1303,97318390136856),(1304,436895897662758932),(1305,11878793260),(1306,106114483273864),(1307,47834460618772),(1308,8560262138234951237764),(1309,102258675392541),(1310,140200686084250),(1311,1148522920890466438),(1312,1148522920622030982),(1313,1044941228704391304),(1314,1148550411701772486),(1315,105015240040582),(1316,869299743725060230),(1317,53199119402195294268555396),(1318,72845197015620544632070284),(1319,574469467638996418572978274436),(1320,9445881489759491514502),(1321,101167352012950),(1322,144295842289536806560234485352461299458054),(1323,127556302250120),(1324,563003285440004116),(1325,68725651243067),(1326,563017030409093165),(1327,572025878931275821),(1328,563017030140657693),(1329,900814489178906668),(1330,1148519072331456662),(1331,1085495065894559880),(1332,11007107220),(1333,869292046472691846),(1334,12550619199),(1335,8892375579808369000584),(1336,729669461297217660),(1337,8043699254927503499411),(1338,869297544769233046),(1339,1044936280432205960),(1340,77378373727311667429376134),(1341,1148520721666203798),(1342,2576168106353193395960759936352262),(1343,572024229395619902),(1344,68009493651589786521206920),(1345,102815948365978),(1346,563003285440069652),(1347,7563957798874499023005),(1348,1153061707440644286),(1349,9445818439364641030278),(1350,15638011988),(1351,1008900880973963325),(1352,837737704774410285),(1353,102816619552941),(1354,1148520721598988442),(1355,842259452048605331),(1356,1040453574143320214),(1357,102816619421853),(1358,71335257415371104779002013),(1359,68725651243059),(1360,69822948237334),(1361,1076487866639835272),(1362,725165861937872960),(1363,9445881516150992011439),(1364,132503030710406),(1365,69825297104947),(1366,4685752250888431747114),(1367,468414498119122961),(1368,51682885672982),(1369,64987068390532783247204381),(1370,499958389490360388),(1371,35738288791561),(1372,69827377856572),(1373,1148548761561579707),(1374,104466155217043),(1375,59380540940324),(1376,1035949974583173320),(1377,633902378027486218912896761990),(1378,1153027620230865041),(1379,77380661164109753815924870),(1380,9445818463005819084976),(1381,1148550411701772471),(1382,596756922371453720033125007494),(1383,88515048620092),(1384,1085496718383702214),(1385,140200686084266),(1386,797232802361991302),(1387,2555776747748960717202868393869318),(1388,121506639339669),(1389,106115422937242),(1390,4612172464368527048740),(1391,450648561273711394740486283319),(1392,968375087236694169),(1393,8707921651519288803468),(1394,554002134774620196),(1395,37782916828106975730958372),(1396,83015275585556),(1397,128655344099495),(1398,8707786537483153735837),(1399,752158319288557638),(1400,55617081703874596701413527),(1401,118210252169369),(1402,8117490725474308169876),(1403,990879889488969749),(1404,1004372544079798327),(1405,968378385838825625),(1406,454914145604149268),(1407,454911396825079828),(1408,3837377677627759034388),(1409,3726679198787327729684),(1410,436884899660742676),(1411,3579096243393221804052),(1412,972895730301067417),(1413,486445391383535689),(1414,50583374045252),(1415,292768064666312729),(1416,292768064599203865),(1417,968375087236694163),(1418,127558851551271),(1419,101167351906367),(1420,50583374045204),(1421,12953354388),(1422,139653614739582),(1423,436884902009765917),(1424,127006345199799),(1425,1085473625820561568),(1426,35738087776294),(1427,1004422576154566802),(1428,60480052568134),(1429,628926738744198852734629027941),(1430,391843406298685460),(1431,436899746758762521),(1432,633883637574137179581516587142),(1433,86321931124780),(1434,391847256133091353),(1435,572010484829143062),(1436,101167351906343),(1437,1582191373794443236556237485244420),(1438,67626139820052),(1439,1071984270166909129),(1440,563003285440184340),(1441,5192893615759615162255549444726960),(1442,454910297112125460),(1443,81915763957768),(1444,563003283762274333),(1445,1153027619761135750),(1446,292766965087789088),(1447,999917328266346633),(1448,83018967040070),(1449,8560194574893215695001),(1450,391843405828882440),(1451,477900472245684997228256264279),(1452,64986884076261718455615622),(1453,69827377741886),(1454,53332421566534),(1455,1085480221749313693),(1456,70124745022647597744185480),(1457,8560194574893215694993),(1458,1085478023464272017),(1459,16175128751),(1460,8117409653533988520083),(1461,7969961783589587107863),(1462,54429986775078),(1463,131403183644834),(1464,391859901523484697),(1465,837765198806908986),(1466,69827377725500),(1467,131949784834093),(1468,47834460635158),(1469,67626139820100),(1470,563000536661000252),(1471,7969822202789545296020),(1472,7084410011900531949695),(1473,1153027619291398297),(1474,7674638256168789745804),(1475,131957100593356),(1476,463918596079820822),(1477,1153027619828269201),(1478,65289927187904618030112904),(1479,7121271975400315183248),(1480,106114751643782),(1481,3984965149813551734804),(1482,106115422937245),(1483,633898146676459633912927617168),(1484,77077913371518165686026374),(1485,8560284664479895593158),(1486,1044962120431427623),(1487,631420150498008126055739801686),(1488,104465954169007),(1489,999917878961709203),(1490,3837377677628765667349),(1491,486445941139071012),(1492,860274950338150547),(1493,1040455223880638665),(1494,77380661380310575825158317),(1495,7674750854956036792460),(1496,77380661380308376802107568),(1497,391847256132993049),(1498,6383294111765882896529),(1499,1085495066498482340),(1500,9445602264933326889094),(1501,121510733267131),(1502,130307162087642),(1503,8523265057399088816262),(1504,5792966758612901306429),(1505,9408852893623452565664),(1506,129205368479917),(1507,1144019321196298385),(1508,1947304454500553425822304321011718),(1509,3285297),(1510,7969885235041178214486),(1511,29319919527919614859747397),(1512,77077913394053208803385520),(1513,31435797966661147397750805),(1514,2576128491667288936085706539925510),(1515,486444290798067732),(1516,8043636202881506574482),(1517,6789122479188201341073),(1518,12949965645805820968966),(1519,869299193969508512),(1520,129205166956698),(1521,9408924974309784903863),(1522,7969898764533436194964),(1523,104465954168967),(1524,58337681387912967446831238),(1525,8191327264457341984921),(1526,12752183431),(1527,995408229403304106),(1528,968378385838825631),(1529,104466155430061),(1530,1076462577201275042),(1531,3837377677628564643910),(1532,563017030879158357),(1533,140203706007647),(1534,1076417492459208742),(1535,8892389086209070366883),(1536,792728653582860397),(1537,1085496718316462281),(1538,4612235513113438814253),(1539,2150173131189928875084353894891550),(1540,596743320480203008157689331852),(1541,423386199232012313),(1542,423386199433338905),(1543,563000536660934676),(1544,495453140528439334),(1545,77077913200372033326022816),(1546,1148548761762881719),(1547,21104029971996478267050501359605760006),(1548,77077913344507014825640081),(1549,304914104202915739300284366051757556670480),(1550,6494033130150792765585),(1551,117659959255191),(1552,140754602672223),(1553,77380660686673759569330201),(1554,122602056810528),(1555,572025878662840349),(1556,1053962173263855674),(1557,1053962173263740972),(1558,66498963696978244198965388),(1559,990879889488969861),(1561,29017724939451167515303954),(1562,631417430340982836227918454809),(1563,10404391516031340994578),(1564,1053962173263904832),(1565,50583239335955),(1566,3800295016303744548899),(1567,2576128492272046993798200480104454),(1568,3837377677628094578708),(1569,463926291855884326),(1570,218259903807559),(1571,30830265051100522454581254),(1572,572010484828979259),(1573,7969961814929762885780),(1574,436895898602283033),(1575,1053962173263822902),(1576,1008892082800304153),(1577,83014805782536),(1578,21104009756437450383846517622801006620),(1579,262470492148165809933201719312),(1580,119688341966159519812812806),(1581,1677885447),(1582,104465885880343),(1583,39216140836325772330354567397378334854),(1584,36874451373274903599095827),(1585,122601385639958),(1586,571992890763616281),(1587,120960977158239),(1588,8707854109071897624645),(1589,53332421550100),(1590,869295894964731967),(1591,77380661380287484470231174),(1592,101166680842373),(1593,127558851878951),(1594,7971237063815741353522026153918470),(1595,100063745957947),(1596,8523825231),(1597,1926992330709070757955680631570436),(1598,69827175915551),(1599,52232909922324),(1600,427877700808679444),(1601,14462679751585358856222),(1602,292766965087592473),(1603,5704802324),(1604,105784551419031454325391380),(1605,409874299294556180),(1606,46734747738132),(1607,490942942623146004),(1608,6510207008),(1609,1360489751789420792851608668341622488193613828),(1611,436900847009046560),(1612,11602051998697078295961837719392227704519365099526),(1613,89070979162136),(1614,77380661164109754017226886),(1615,56523702268096275570393232),(1616,292768062317428753),(1617,283744370790965268),(1618,837758601670074426),(1619,118479416146543790589607942),(1620,35808206343969747867618013822442468038230304407556),(1621,436884902009765913),(1622,104465954168855),(1623,77380144799411771899715744),(1624,752161617890566242),(1625,77380144799411771899748512),(1626,8707921645472109142180),(1627,122604070322238),(1628,128657491853436),(1629,12961311751457960217348546242151579652),(1630,59243748473242993550229637),(1631,123314971882583162079371284),(1632,980472087565787576298069237766),(1633,6899911046515263668358),(1634,32040223973968166032490512),(1635,17614096571487847502423012084151386128),(1636,6174711875),(1637,6510313551),(1638,1008895386972848156),(1639,7932991746891208949792),(1640,1148524020201087126),(1641,436879402505281544),(1642,141295700705376),(1643,292766964349345809),(1644,554629177676250378731163729936),(1645,72539460291987127899766800),(1646,628911625031406149845175746576),(1647,572024230066503727),(1648,50583642480708),(1649,38387896044061079367925786),(1650,572024230267805751),(1651,4686022466316049661978),(1652,1071984270166646947),(1653,468430992672432175),(1654,386269332112014665571836854288),(1655,2048768509300306193827614299308036),(1656,1153061708514549982),(1657,32439284260889),(1658,486447590608248900),(1659,33551602663466231138893873),(1660,68725181472797),(1661,549493036313624595),(1662,549493036313698323),(1663,89070979162196),(1664,53332488216599),(1665,7099155350883293563325179190558745),(1666,122604070346814),(1667,8117346603139205333137),(1668,8707732492637753811089),(1669,6815199141156370048997045548818448),(1670,1035916984737120284),(1671,8523404677778193956936),(1672,5192925804920682521529201118068808),(1673,131400163344478),(1674,563017030140862524),(1675,1153061708313116735),(1676,572025878327287853),(1677,572025877857574941),(1678,549500184615862322),(1679,6715344507893325414428),(1680,68725584339004),(1681,11145165497776068276387617025959889626595806380050),(1682,3984965149814021595204),(1683,9445818439364708245664),(1684,572024230268117079),(1685,572024229194113079),(1686,572025878461554743),(1687,14499438109751106387972),(1688,69826370846771),(1689,72846340934460285912645768),(1690,819743653069250706),(1691,163418362088262686699541282820),(1692,38387305919409498479984711),(1693,7969930299079226622021),(1694,128654404575399),(1695,7010605016258240872572),(1696,572010483352567839),(1697,436884902009823263),(1698,102266796204086),(1699,855786745819848854),(1700,3579060193705750372372),(1701,117660026429592),(1702,1153027619828244625),(1703,423386197889835033),(1704,102261494407226),(1705,4058752127208035762198),(1706,455612110929358772513148182548),(1707,2576170576490284032236265043787782),(1708,90720582123644),(1709,51682885673030),(1710,1582216129874555527191914881269764),(1711,14832672900),(1712,7969961822626277163157),(1713,15053110669932885622814),(1714,1148550411634393254),(1715,562985691710357549),(1716,1967628966458137380985054450286598),(1717,68726725247027),(1718,68726725304412),(1719,963874786412527767),(1720,77682044239927205229428919),(1721,563003286043729945),(1722,6862981524623493144709),(1723,1044936279761002629),(1724,21103644591356310488466182758950109190),(1725,4612172464368527310916),(1726,1148519072331473055),(1727,554002134774620228),(1728,2150175607069896720337866078683142),(1729,144295842289536806560234485352461299482630),(1730,31435871780660140518457367),(1731,68725584134173),(1732,68725987041340),(1733,122608365330554),(1734,17614096561584326929975633642000613382),(1735,118780098020886115820675078),(1736,3800421139085892444185),(1737,47833453846550),(1738,563003286044188704),(1739,4612122919273994133529),(1740,534855080571475257047529177126),(1741,14462814860124271362078),(1742,10883930309550351187974),(1743,8486511139602995781705),(1744,68726657876013),(1745,8560226109437932765329),(1746,9445818464105330712752),(1747,553990587083579417),(1748,999920078253449373),(1749,53332622319625),(1750,1153061708514517151),(1751,1148550412104376535),(1752,4612172464368527114300),(1753,88512363937812),(1754,1153027619291373721),(1755,9408924976504311513222),(1756,7969822189595405746312),(1757,51989713908682455394680964),(1758,9371810785588483047585),(1759,67704458016829959542636573),(1760,14497276039),(1761,4612235513113774563373),(1762,70730204146716229030150216),(1763,127005942538390),(1764,572010485097168925),(1765,3984965149813551693844),(1766,68726658211900),(1767,9408924951217289224368),(1768,563009333223923732),(1769,1148550411634417862),(1770,105015105847459),(1771,9371783744745506840637),(1772,1044936279761125521),(1773,1153061707440677054),(1774,117658147291287),(1775,8560194574893215678609),(1776,8560194574893215678617),(1777,77380661380311127124738249),(1778,68725986779165),(1779,1144045712898310318),(1780,7951019038277249810684646955024390),(1781,140203907358895),(1782,9445602263284059660464),(1783,141304358772860),(1784,1148550411634614487),(1785,1044962120431878255),(1786,15906414724),(1787,71637415038276216533614724),(1788,572025878931316781),(1789,968376734759198867),(1790,89070441889820),(1791,9408839381174296338594),(1792,139649050886270),(1793,105564190425152),(1794,77380144830929271703249072),(1795,572024229798092847),(1796,1324087980348235815),(1797,95044101595972145788285188496060886309383980860964870),(1798,1416241615949024671113285869504796097314422790),(1799,855785096552292499),(1800,8560118009301302313093),(1801,1044936280230731909),(1802,140200082071727),(1803,563003285104205849),(1804,12349530247),(1805,1013431976647172250),(1806,4612235516961259749405),(1807,1053965472738410592),(1808,69827377872990),(1809,9445818464106941120621),(1811,101167352037535),(1812,572010484829044798),(1813,2150185509078721673959301611405318),(1814,5608382211089743847448),(1815,463926292795432998),(1816,8117409651884117090444),(1817,436899746289295377),(1818,999917328065290387),(1819,636374026533646933285081112740),(1820,130857454854307),(1821,3726679198787327729689),(1822,1053962173935091798),(1823,8560158546095391252613),(1824,102816686727343),(1825,77379554490086765215948960),(1826,995351048690933780),(1827,554663635604186041877978603668),(1828,1049460773398061206),(1829,869297544769233062),(1830,8560194579841554874513),(1831,486445391383437348),(1832,1144042962843959422),(1833,2555821323262962247516906628186118),(1834,9371846778646071795783),(1835,1148520721598955670),(1836,129205167038618),(1837,7969822202789545271432),(1838,463926292661215268),(1839,72846340934452039239540872),(1840,5152276789468475225108085965226110),(1841,562996688168656921),(1842,7121163872514973270161),(1843,999920078253678749),(1844,1085496718316232877),(1845,1085497816955330684),(1846,95118829961340),(1847,1148548759414038623),(1848,9371986426523974820003),(1849,563005485268705340),(1851,8302025727902194278547),(1852,499958389288804420),(1853,8117288054694178070661),(1854,130307900031163),(1856,7932991746893222142014),(1857,120409275457693),(1858,842269349196890252),(1859,140750441808032),(1860,16107765865),(1861,69822948237350),(1862,819723858973474861),(1863,13540261456164526620678),(1864,105011884302430),(1865,69827176415279),(1866,1062946280693801093),(1867,122608365330557),(1868,66498447125092136012382340),(1869,4612235510913945788461),(1870,671105071203450965),(1871,101166076895385),(1872,66498041305729713254269062),(1873,106115086336028),(1874,33551713343930673396203569),(1875,60452637147138206204600364),(1876,90716957892709),(1877,72846562326909969503748228),(1878,12953223205),(1879,4612140932572992053308),(1880,12952313877),(1882,30239120105491),(1883,127005875183766),(1884,292766965087789104),(1885,1393919089521770069653368938732461388959301638),(1886,247725469846380563),(1887,77077802659537873295360158),(1888,4612140935321771122748),(1889,12953428116),(1890,905319193217540233),(1891,1153061699789250623),(1892,1062946280693735557),(1893,1148519072331407504),(1894,77076953929147253422948486),(1895,72846303856306408943321222),(1896,8634089657921954881660),(1897,128657491853412),(1898,783714856385847430),(1899,1053962173263577112),(1900,105007723020320),(1901,65289927187888124550340744),(1902,1148548761561784510),(1903,1153061706769350815),(1904,1148519072331456665),(1905,77380661380308376332140689),(1906,6899865996224600604806),(1907,8117490718327281189009),(1908,79792941346134117385961476),(1909,132506654916791),(1912,454914145604149284),(1913,6383303118964600709204),(1914,1008890435613499453),(1915,14361993223),(1916,1144003376062832766),(1917,1324114368627269669),(1918,973052910991620419142946406432),(1919,563003285440004155),(1920,563003285440045115),(1922,9371635109465061597245),(1923,864780199165861952),(1924,779213456117219412),(1925,6308945927),(1926,7379400247656378327068),(1927,64683877601354501627150358),(1928,117658818330710),(1929,117656267792451),(1930,69825498669118),(1932,72846488274197104777330822),(1933,797232803167322246),(1934,6789108968389319229585),(1935,468430992873758767),(1936,752157769398411337),(1937,53332555759645),(1938,4161200135),(1939,52292019150561307880693784),(1940,11074158676),(1941,436899744678412305),(1942,15952318138319020976254182420990066694),(1944,55616971023409604486824070),(1945,123156376469600),(1946,1765480330611736622),(1947,1008876141962338349),(1948,3579091739247999885385),(1949,91270472294443),(1950,14462634679850527547410),(1951,109412279853205),(1952,8892303531561723240584),(1953,55617339782617703767531593),(1954,292768063659704337),(1955,436884902143959057),(1956,571991241227903023),(1957,900776556631875606),(1958,7969822186296669536391),(1959,8043699253277296402579),(1960,8191327264457341788313),(1961,981887534513750162),(1962,436899745752399889),(1963,837764093053476908),(1964,88860733714628352164552738),(1965,562985691710226461),(1966,563003284097843229),(1967,8523472958),(1969,463926291520135173),(1970,38387896264766051968630826),(1972,549493036448129074),(1973,101166680875161),(1974,12349374485),(1975,454914145604182036),(1976,11611119769),(1977,12349448340),(1978,55616638689246013152632861),(1979,10404346509172259651611),(1980,67705601854596109759586369),(1981,4058752127208773902383),(1982,3579082728196762968084),(1983,3579051173862111911956),(1984,131952268255381),(1985,2576173065970851905684681366274076),(1986,1416266112789692107478940545067975988010418182),(1987,12752183319),(1988,855784536662024212),(1989,72844569857850535171915910),(1990,16107479186),(1991,1382776886524102890858316006011237223251386374),(1992,591806674035683027318484590732),(1994,563017030409355341),(1995,563017030812082268)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2292738,get4 s2292738 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2292738 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc723c4c38911b9 0x106439081530cea 0x1e8e538889e863b 0x1c8420c815310f9) (w 0x2cf453e47b98cea 0x1cb42df8f848fa7 0x1f4c2c9858f1f06 0x804214814f156e)) (q (w 0x29f462a85ee8fa7 0x18f433b87d8906f 0xf2c1aa8e8b0dfa 0x326455b814d0c42) (w 0x1cb439585bf0612 0x20dc2c7852f1f06 0xd941c4878915be 0x3d407d80f701fa))) (q (q (w 0x10a40b282d50fa6 0x91c49a8969084a 0xc743dc82010082 0x162092c1250cea) (w 0x391c079431d8ed2 0x31cc3954621830e 0x7f43ba463d9d16 0x346c3ee8ccc8ceb)) (q (w 0x23541c483651322 0x1ee612c83cd07b6 0x2c643478671180d 0x22aa3e9cc7f0ffe) (w 0x16040dc86210102 0x7bc0fe8c1b0fa6 0x2d6c492895903d2 0x23544c586ff0e56)))) (q (q (q (w 0xbcc66683650712 0x21d468d87b91ef2 0x106445b825902a6 0x263a3e9c1250e42) (w 0x1a1c4f08aed172e 0x29c6272803c906f 0x39f41178e1f00ba 0xbfc17a81830752)) (q (w 0x22ac04086e30372 0x1ffc2c08e670c42 0x1f4c214832d106e 0x3de412c82f3199a) (w 0x2d6c2d987511a36 0x1ee437f872b0d4e 0x1c8420c88b702a6 0xc244e14621824a))) (q (q (w 0x108c21280c10fa7 0x188447883b9190a 0x21144ac86ff0e56 0x22dc0a988750f72) (w 0x264409287210832 0x49479b4621824a 0x4a41bf41258c42 0x90c26281928c43)) (q (w 0xdf41d683ab025a 0xd94084810b06fe 0x1fe23dcc62117ce 0x20de12c825504ba) (w 0x5fe2ba852502fd 0x15d601580391a65 0x34f453ec4c917b1 0x2e5e1238f6c95bf))))) (q (q (q (q (w 0x27f25ecc5210f25 0x3dac45c49fd878a 0x2abc7054be79132 0x11b42e085c30d1e) (w 0x222444a84551616 0x91c74f4c1b9132 0x30c64c08455144e 0x22b2514c66b1451)) (q (w 0x251c4468df91ed6 0x31ce198842698ab 0x276e4ed8f211331 0x276a391c7230c81) (w 0x148423685450222 0x155c58449db930e 0x1a451489a2992b 0x18dc23d894d0ab6))) (q (q (w 0xf040fc8c729933 0x382e64c812498e7 0x312c64a8a531e7d 0x222a64ac5570262) (w 0x1a1c55f4e2584aa 0x37e47b588ba9ceb 0x1bfc4ca89fd1136 0x24e04982069cff)) (q (w 0x2c259ccb391885 0x5c2058c6f10e46 0x4bc0b7472380c6 0xa7c18c8aa912ae) (w 0x19ac034855b0536 0x3ace23d8a28825f 0x27f44518f6b1105 0x5c2776c6ff1bf2)))) (q (q (q (w 0x11ea777c21b0212 0x1a4514816d0262 0x11dc7754f038ab6 0x9c414b4f178aae) (w 0x2aa46ef80b29e43 0x6040794ddf8cd6 0x9d414b41338266 0x3cbe3358aa91bbe)) (q (w 0x2c79bc5a90371 0x4c45c489869e7f 0x41c68f4b898222 0x169c2d48f4e9ec3) (w 0x3de603d893e9ecf 0x6ca7c1ce831971 0x6d27c2c1871ece 0x3e661598f93919e))) (q (q (w 0x3e6e222844b0c59 0x9aa7cec8c70fbd 0x20400b4f9f846e 0x3e860d981b9030e) (w 0x1e8e44f81070f45 0x2532660c1ef1981 0x70c5e44fa3967e 0x3e961d481b09793)) (q (w 0x3d3e71880871e9d 0x24fa7d3c3110fb1 0x2c6e24fa9843e 0x7bc33a4dc58026) (w 0x1f7c3cf826a8ceb 0x18b467a861b16da 0xdd458a85449f57 0x2ce258ac5210236)))))) (q (q (q (q (q (w 0x3e5259cc46d16a2 0x233c79f4b518b36 0x3eb600288ce9f2b 0x97c0408ae30015) (w 0x3d9c38b80170d0e 0x2b8e2c085a70b52 0x5c00280811f29 0x2f147c087651526)) (q (w 0x23dc46d82f31d06 0x2a4e1e683d507b6 0x2b8a7cac2f31f41 0x16a457a4ae385e6) (w 0x2f143d18f8315eb 0x5a7d0c89f05e6 0x1bcc2d14faf8206 0x3ec638387090b47))) (q (q (w 0x217c1c482590c45 0x188441b462390ba 0x188c7d9c3910f72 0x3d5c1c48f6a9f6b) (w 0x3ede7da8863110a 0x2f9a7dcc0691ddd 0x3dc44424be7872e 0x37f27ddc3b91eae)) (q (w 0x9641c483650fba 0x52441b8f6c9f7b 0xdfc1d6811101e2 0x20479b4fbf8712) (w 0x7f46bc4fc1989e 0x297c4cb4fc38856 0x227454988bd0786 0x2712549c1251a36)))) (q (q (q (w 0x10942e183091d76 0x1bfc5ad872b0846 0x27165ba85890b36 0x32543078af911b5) (w 0x16044e289850aae 0x1c8420c874f16ea 0x2a4c498896510a2 0x27f444e821b072e)) (q (w 0x22f23a7c1250dfe 0x1d3c1e1836504b2 0xe5c4fe889d0212 0xc2460b474f8dfe) (w 0x4942f189c50846 0x320a4e2c6ff0e56 0x162429987df1902 0x2be65a887170c5a))) (q (q (w 0xacc15d84cb119d 0x2cb260bc2f715da 0x185c3168af90a66 0x1bfc38b86a90cba) (w 0x5c1598fac965b 0x1a7c2768e3105ea 0x16245968cf70cde 0xcb460b86870e2e)) (q (w 0x7a41c4842911b6 0x3e047ca8b5106ca 0xbcc5718e67132e 0xee445e88f704b2) (w 0x1cac2d989c50786 0x21ec68d889d16b6 0x4942f18a930e9e 0x24c44b288510dfe))))) (q (q (q (q (w 0x42c082888a8e9f 0x9641cb875b06ca 0x156c7dc475b917e 0x1d3e3a789a29527) (w 0x2b8e0fa80fb0291 0x2ca7d6cd2f06e1 0xa527dcc04b026e 0xe5474f4fc580c6)) (q (w 0x39961118e649d3f 0x3d0272dc38b1cb5 0x11c6234f4180ce 0x18861c58620988f) (w 0x129a637c74718dd 0xe4476544a78ab2 0x3cc60078f309d97 0x38da3dcc38b0f71))) (q (q (w 0xbcc7304e378cce 0x330e70c8cc29cc3 0x3252225c44b19dd 0x156c78b4c958716) (w 0x3c5e1e28fba99df 0x3bf27c5ce191f15 0x13e42834efd9922 0x3ec637f8fb08a0f)) (q (w 0x3aea13ec3c304f9 0x332c7064ebb8786 0x129e33484a69c1b 0x13f278bc3c31e2d) (w 0x1a451c44fd8cc6 0x3aee1978eba9473 0x109421180c11791 0x15de29185769793)))) (q (q (q (w 0x7240e28aab06e1 0x31f437a83709f77 0x20dc1b24fc7837e 0x3f2e09a8a969f93) (w 0x11e2683c8cf1a0d 0x34c459a4fcd8aaa 0x3f3e1c4837e9a63 0x1faa6e3c3891b8d)) (q (w 0x52c6e58b9303fa 0xe2459047eb8292 0x6e4040883e9fa3 0x27f47da88629fa7) (w 0x271434883cd07aa 0x219c43688130e32 0x188c4314fd58dfe 0x3f541e283b90786))) (q (q (w 0x19127eac87d10ee 0x382a023c047008a 0x276e0928c9513b6 0x276a705c25d1c49) (w 0x15d451c49db93fa 0x15d6781855b0cd6 0x2534330846d0161 0x325423d89870aea)) (q (w 0x2f62058c6370dfe 0x203251cc8951836 0x95459c85811cee 0xd94290812104ba) (w 0x198451c81091862 0x11ec77b857518aa 0x18dc7038c79192a 0x1d3c05889db024a))))))) (q (q (q (q (q (q (w 0x1902090cfd5024a 0x2f2439383d51aa2 0x28e46188bd908da 0x31e47038c551dee) (w 0x251a51cc1250bc6 0x28e459cc6610cba 0x3c5c64a847b0aea 0x1d3c05889db0c6e)) (q (w 0x4867ea8121024a 0x14424884551331 0x11b43308b8902ce 0x86c5498987129a) (w 0x48444f8c950212 0x4947ea80b113b6 0x41440840b18e9e 0x9546ec8cc28243))) (q (q (w 0x203c33382791ce2 0x15d608481050216 0x9e456680631985 0x15d470c89db99de) (w 0x113a51cc4190e42 0x17c7388a070252 0x199c6778dc7159a 0x1c842ba81251c32)) (q (w 0x3a0c76b45758832 0x381c7044acd978a 0x2a5c4c3a11c5e 0x30c62d38c1b8b52) (w 0x1a45798b211d65 0x11326a8c55b0722 0x2d840b74e098076 0x2aa44ab80b300c6)))) (q (q (q (w 0x255e1c8840107fe 0x46c6988b9d06e9 0x2e766c98b3496c3 0x2dae3858b6b1541) (w 0x3a0c7c18e6b15d9 0x38961e188a29b27 0x2ca5cec11b1739 0x1f8c2864eb3939e)) (q (w 0x3e9460e4f038ee6 0x1a343f04fa580f6 0x159c7524fd78d2a 0x3a9655c8b7509b2) (w 0x3f662a98a0b0afd 0x270a7edc6810761 0x1caa7eec3df07ba 0x17940aa4fdf8d52))) (q (q (w 0x353a2f2c3cd07b6 0x18fc1ba4d4f8b76 0x3f8e2cd86969fc3 0xdc413382651675) (w 0xe2c7164fe586de 0x297c4bd4e2d8162 0x3fa67e8899e9fcf 0xf6c1e68e2d1bf2)) (q (w 0x38b452f88dc9c5b 0x188a716c3db1fce 0xf54431887d1a36 0x3ecc7e888f48c47) (w 0xf34311838b0162 0x3c22311c3db07aa 0x22cc31087b904ae 0xf34311887111da))))) (q (q (q (q (w 0x3f4a311ce2d07aa 0x86c0848e7705e6 0x228c68d8f099106 0x2184468815511ba) (w 0x188e1ed8e2d0c46 0x23741c580b11fd1 0xf6c1e6887d12f6 0xf541e68fb69c5b)) (q (w 0x3ece71683c50786 0x21840aa8f091145 0x38b41e183c51f66 0x1ca2311c3db0c46) (w 0x1ca663c87df1906 0xe2c0588a391329 0x346c3a788d710ee 0x188c4cc897511e6))) (q (q (w 0x299a311c3db07aa 0x4944384c8380d2 0x38b6390841902a6 0xf0c2d48acd10bd) (w 0x160468d8b7510ba 0xf341ea886310fa 0x2b36716862310e2 0x3ed251cca391cfd)) (q (w 0x3c2637f8df913fa 0x11545868af3130d 0x16041e68f09129a 0x35445668e2d0c46) (w 0x1d3c5668e2d079a 0x2c47e88e7e9aa3 0x3c261ed83cd0716 0x2b346a883d511f2)))) (q (q (q (w 0x354478489989aa3 0x2f146274acd959a 0xf0c2d385a91146 0xf3468d8b751106) (w 0x35460aa858107b6 0x188c1ed8acd11ba 0xf147da4acd9c5a 0x16041e68df916ea)) (q (w 0x25ec4ba8e2d0c46 0x2b3446883d511da 0x14434462387b6 0x255c7e84acd801a) (w 0x215c4cf866719de 0xd9c1c580b11a36 0x2d9c20949578e9e 0x267c6e38fd1025a))) (q (q (w 0x10641c580b11a36 0x255c3a783670e42 0x28e24abcfd51c5a 0x4244ed4a398716) (w 0x28e442b889f133e 0xe2c058838b0e9e 0x255c7ea83671c5a 0xccc3d9820693b7)) (q (w 0x109418480c118fa 0x39fa103c72b0846 0x37ca2bac38b0aea 0x9e4333872b08ee) (w 0x267c3858c951526 0x2c42ba88f9113e 0x1d3c1b38e2d0716 0x15d61848bc88163)))))) (q (q (q (q (q (w 0x3f5431189db0161 0xb6472e40b192ae 0x4446e347b39616 0x217c12c8b5e92af) (w 0xb147d549db8786 0x2c3438a8b0b0c5a 0xb1622a86630b82 0x1c5417f89d91e4d)) (q (w 0x326c43388130d0e 0x1f6251cc85d05e6 0x1624677c7290132 0xb1451c87171616) (w 0x219c3318455156a 0x2d443958b5b10da 0x96443d83450dfe 0x3b5c2c08e669473))) (q (q (w 0x1ba4343869b0e2e 0x28e443585150cd6 0x217c2d986a7068a 0x276c5ad872b10c6) (w 0x178c4e283b90786 0x346c42e86ff10f6 0x21f4409886710da 0x10a2436ce2d10c2)) (q (w 0x33dc3ec87950126 0x3d7c2e085c30ec2 0x1e562c48ce08127 0x24e395809319dd) (w 0x24c66487151f35 0x2d6c22a8ab50f2a 0x24e37f872b16a2 0x1fc40408c310371)))) (q (q (q (w 0x4241798f851cd2 0x239c45689490436 0xe5c77649c5911a 0x188c058886d11ba) (w 0x2e8c53b8d5893b7 0x156c3358069025e 0x215c3d9894d1932 0x1bf2097c397065a)) (q (w 0x171422e85211a5e 0x1ac425a8619156a 0x178c39685b3025e 0x1a4c316412f926a) (w 0x28e63788d5708b6 0x202451c812f0e55 0x1de404f87750fee 0x108c212832f03da))) (q (q (w 0x3d7c79283c118e6 0x270a097cd1b126a 0x10940fc81ed1e92 0x28e67af8f250846) (w 0x42c082877b1115 0x23e41cb825906ca 0x4bc45f8a39076e 0x4be39084191a36)) (q (w 0x397c326825d1d55 0xe5c514829d053e 0x25342ad851500d2 0x108c1968d1b133e) (w 0x267a618c3c10c9b 0xedc1e288f90eb6 0x19743318c310c9a 0x108a097c12f0cb6))))) (q (q (q (q (w 0x3d7c5ad872b0aea 0x15d62f186ff1e4a 0xe5c7968f6b117d 0x227c42a89691f8e) (w 0x19362f18575084a 0x1e5438a8cc90d31 0x1a6622a8b0b1cba 0xa6a3adc39718a9)) (q (w 0x289c1308247072e 0x397c23584510c8a 0x156c33580691452 0x185c35486990eb6) (w 0x220234cc6ff16a2 0x19ac1cb8a9314ce 0x24c4e286a980d2 0x178c7af872b0d32))) (q (q (w 0xee41e186ff0e9e 0xf0c35440938c9a 0x24c32e8663138a 0x19343a783c30772) (w 0x39dc2c089d88127 0xd9412e82551116 0xed447c83970212 0x1a6644f8855126a)) (q (w 0x227c34c8f71117d 0x1d3c097864d0126 0x188c058886d1c5a 0x346c4cc409393b6) (w 0xe5c549412f8126 0x15d41e18be68c9b 0x235c097899910ee 0x188c71680b10126)))) (q (q (q (w 0x25ec52f89748127 0x38bc1ad82688163 0x271a097ce071712 0x2d466145759c6e) (w 0x4bc3b3826111da 0x15d44bb8e071c5e 0x20f44a8894108ee 0x1a9c4b8825911a2)) (q (w 0x1ba2097c7a70e56 0x4ba2bac5150cd6 0x16343f08b5b0b86 0x2dd4343868f0d12) (w 0x1bfc48e89510e32 0x4be4b883c512f2 0x16361cb866b1905 0x28e44688c95025d))) (q (q (w 0x22cc4bc83970b1a 0x25ec1e280b1078a 0x21c43118e2d12ea 0x24c058412f8126) (w 0x188c71685e3040e 0x24c4bd86ff025e 0x224c438897b1782 0x1f7a058c093025e)) (q (w 0x381c3f4412f9056 0xee4396899f1902 0x4942f183d50e16 0xf0c548420798b6) (w 0x83c0d846239eae 0x1aa61908f928d33 0x14040825f1e31 0xacc68387548eb7)))))))) (q (q (q (q (q (q (q (w 0x6dc7bc81b290db 0x61c3ad888a938b 0x215c3d189c50306 0x1c5429d49d985e6) (w 0x198c4edc4551726 0x20341a285750fe2 0x38c47bc8f849453 0x305a51cc00d020e)) (q (w 0xd1407a81b31cce 0x1a9c51c88371452 0x29b45ad872b0b66 0xbcc16481250dc6) (w 0x132c3aa4a298dfe 0xd1417b89e10576 0x61c3ad883716be 0x2764514818b0306))) (q (q (w 0x1d6a4ecc2c90e9e 0x1a6608680810d32 0x222c15d808105f9 0xbf61798cb91cda) (w 0x38f42ba82c50fe1 0x34ac39585530d4e 0x313c6a881e503c2 0x132c1c483ad0eaa)) (q (w 0x27840d782bb06ca 0xd145a882ff05ee 0x169c179844f101a 0x31e42c08cc90b52) (w 0x3d9c16488370dfe 0x1a660928699024a 0x1a640d4834505fd 0x16a47b382fd106e)))) (q (q (q (w 0x1d3c09289d90b4e 0xbc47cc46998592 0x276674183af0996 0x32e42d3818b1389) (w 0x28a617988570f46 0x20445ce811b1fc1 0xc942a986591c7a 0x113c0a080b30272)) (q (w 0x196626586a7079a 0x270a548c2f10761 0x32041848a93817a 0x7a407a8429029e) (w 0x1cac54881b5036e 0x27643e383cd16b6 0xb2409286e31472 0x160437f8c7905e6))) (q (q (w 0x19624ecc6870ffe 0x34ac39583ab0b66 0x1ec4ad8c4f0bca 0x2c265818305e2) (w 0x17960c382f30316 0x36c0338bd70fe1 0x1d5446780f50a36 0x179417a82b310da)) (q (w 0x3b4c2658339106e 0x62c0c181870016 0x1bfc3ff858113b2 0x1a1c34d869d1452) (w 0x1d3c09282f30d32 0x2a0c40745e58592 0x76c0ee8d468cb3 0x95c4f983390ef6))))) (q (q (q (q (w 0x22520edc80f001e 0x223423c82c50aa6 0x1a9c2ff85750cce 0x220c5ad872b0afe) (w 0xe241e685cf03c2 0xd941d680b31122 0x147648079010a 0xbfc37f8889111e)) (q (w 0x96417b82bb0566 0x3d472242c5868a 0x377c1b2857f111a 0x10545ad83890b66) (w 0x224405183ad079a 0x3412c87210112 0x1a665d483ac8bff 0x1ba4446865b13b5))) (q (q (w 0xf3439586a70aea 0x2cc34c80f5075a 0x342ff850f00fe 0x49420c82c50cb2) (w 0xbfc37f889916a2 0x96417b82bb0566 0x63c44842c5868a 0x1403c80850166)) (q (w 0x2cc03f8890810b 0x76c006818d0322 0xacc15d82c5010a 0x9641a282ff05ee) (w 0x227c3a787210832 0x319c5ad41db8bca 0x16041d683cd058b 0x1a7444886870ffe)))) (q (q (q (w 0xddc12245ff8d36 0x95c3c683650ef6 0xdde407810f056e 0x226c3358b0b1119) (w 0xeac1928b670532 0x1a1c1788029010a 0x22440c780050672 0x2252178c69b0d3a)) (q (w 0x19ac44d8b151532 0x27bc0f48465165a 0x2cc28d805d126e 0x1cac17882f50566) (w 0x220c50583db1a56 0x4942f183650712 0x1bfc4448899111e 0xce412f857d0d0e))) (q (q (w 0x1c840c88377000a 0x17fc0c781410832 0xbc634d869d1122 0x19661ed8fbf1105) (w 0x10a434ccc810fa5 0x7a432c8b5b0e56 0x2cc05a851b126e 0xc417a82b30752)) (q (w 0x97c19c82f101ea 0x6440c78377000a 0x1a6c34e88910bfe 0x223c40b86ff03b6) (w 0x50416485e5113e 0x1d3c09287210832 0xaf42d48f9283b7 0x3c74183af002a)))))) (q (q (q (q (q (w 0x16a404542f197c2 0x36f420a81b30146 0xe241d683b10642 0x2c3445a437786ca) (w 0x15d47e5858114c6 0x87c1a884150366 0x6ca1d7c0a50146 0x22c2d485e5927e)) (q (w 0xf3439586a7075e 0xddc41b800d075a 0x15fc00a43af8e42 0x22d42358b9c8bff) (w 0x2e4a32cc555094a 0x22b429d86630e2a 0x2d523bdc8b914c6 0x155445a865900a2))) (q (q (w 0x2aa420088a28fa7 0x1dec2ba866b0fa6 0x17fc28784e70c1a 0x2d6c39585b30d4e) (w 0x3c5f083ad079a 0x41c0d581af0ff2 0x49420c83af01ea 0xf0c0ed874f0dfe)) (q (w 0x24fc00687f8875f 0x16a410f8c2b17c2 0x256e0db81b10b4e 0x6d42d385a91855) (w 0x1cac3538575148e 0x3c5f082f1079a 0x3d4083877b0ff2 0x1bfc09283af12b6)))) (q (q (q (w 0xebe1e181db0e9e 0x145433586591a65 0x1e545868c068cb3 0xd4014865914c6) (w 0x6c433781bb0b02 0x36f416184150366 0x228c1e683211a56 0xd941c483ad0762)) (q (w 0xebc004810d04ba 0x4942f187210832 0x2d444548c790e9e 0x1bfc0ed83c31172) (w 0x1fe4007893e875f 0x87c1e1895b020e 0x4340db495b824a 0x1a8c27681b512b6))) (q (q (w 0x1a1c3ff85811fb6 0x267a1d7c1db075e 0x1ba44a686671cba 0x3341d886830aea) (w 0x3360458cb90a36 0x3342d4807d0bc9 0x24ec12388570e9e 0x4941bb82551116)) (q (w 0x1a8a066c4190e42 0x26621bbcfdb09da 0x17fa2f2c377019a 0x17fe5f08f831b16) (w 0x1ab41ba811b0e51 0x1ab639586af0622 0x1ab44adcca10fd1 0xc84059840111ba))))) (q (q (q (q (w 0x1cb46408c7f0762 0x133403e83ad079a 0x1e8c0d78fb10bfe 0x4942f185e501ea) (w 0x215c42a893512d2 0x28522f2c1db075e 0x34ac644852308b6 0x3ec458c85370a76)) (q (w 0x25322ffc1250bc6 0xb6c16a857509fa 0xc4439549d9865a 0xdd469786750dea) (w 0x2764214814306e2 0x16040dd866f0bfe 0x2dbc0d980b30586 0xec449f83db0642))) (q (q (w 0x1dc1b28789075a 0x2400c810d0066 0x1d3c09283770bca 0x266442a893512d2) (w 0x76c1d788bf10ae 0x17fe7d481b08bcb 0x32e41d885a70d51 0xc047c746a990ae)) (q (w 0x6d40f488cf029e 0x1cb464086a90b52 0x3ec45f082f1079a 0x17942ff80f50f46) (w 0x25a449a885510ae 0xbc609285e3075e 0x19747038bd515f1 0x1a1c67488bb0c2e)))) (q (q (q (w 0x1a9c4f186850dba 0xf345ad872b0b66 0x2d405283ab082a 0x10643fc808b0582) (w 0x31e409285e30e42 0x1bfc5a888a91036 0x3a9c3ec408b8cde 0x1cac45185890cb2)) (q (w 0x1a1c1e683ff0ffe 0x1ae415f86850756 0xd401480b30602 0x19bc045800500ee) (w 0x2d4445481251856 0x22e37f83c31172 0xeac19282550489 0x1fe464f83af857a))) (q (q (w 0x68c045807d0106 0x61c0c1818b0352 0x3aa4358408b8786 0x233c40183011baa) (w 0x16042c481b90fbe 0x1a9c34286870ffe 0xb041d583cd0e56 0x1bfc5a88c79001e)) (q (w 0x2aa449b45e58cde 0xafc46780b30a36 0x196600281250756 0x2cb2354c54f1169) (w 0x2d9c34288bb0d0e 0x7a446783ff1146 0xea40028c790bc6 0xf3439586a716b6))))))) (q (q (q (q (q (q (w 0x22e42f287f90cb2 0xf0c0c381251152 0x276637f81830116 0x160438b86870d09) (w 0x1cac35389d90372 0x1fe432c83cd0752 0x61c0c181250bca 0xf0c45c88a90dfe)) (q (w 0xebc46745e58116 0x1aa21d7c125001e 0x1bac2288609161a 0x2cb4343871509de) (w 0x34ac39585b30cb3 0x228c505832307b6 0x2d9c1c483ab1176 0x50412e8aa906ca))) (q (q (w 0x22a437f8c790bc6 0x49428783c31172 0x22ea354c00503d2 0x282c2d98b670cb2) (w 0xca45ad872b1146 0x1aa41e68a4707fe 0xebc3fc8005119e 0x16a428781b903d2)) (q (w 0x50404585e51856 0x60c0c581250bc6 0x22a437f8c79030e 0x3cba045c3c31172) (w 0x37d43e943af8712 0x16cc353860d0aea 0x228c1ed8d2b0e56 0x20dc554866b075e)))) (q (q (q (w 0x1dec3fc8515001e 0x3d40868ad90342 0x49437f83c30116 0x3e0a045c1870306) (w 0xaf41608c9f00fa 0x375420a43ff8756 0x233c1ff81b88bcb 0xaf41608f830b52)) (q (w 0xffe42b85e50756 0x2c2c14c866b1299 0xeac4cf8687064a 0x1ae415f8b670d0a) (w 0x20c01480b31972 0xa642b8aa900ee 0xf22f2c51b126d 0x18b44a6845100c2))) (q (q (w 0x1a1c30b865d1616 0xafc5b38685133e 0x32e42f280b30d72 0x215c55481b90b52) (w 0xb5455f899e857f 0x233c2148b6705b6 0x222c01482bf03d2 0x1e241c483db07fe)) (q (w 0x494390841906ca 0xafe70588570e9e 0x9c41be83a90489 0x1a4c5eb43ff8712) (w 0x1fa403386ad129a 0x215405a851b01b6 0x178c49a89691f62 0x7f47a245e598fe))))) (q (q (q (q (w 0x179405983010fd2 0x23741ed8d2b1902 0x6840d28fb107fe 0x382c15f80f50f46) (w 0x266442b88bf1552 0x22c4b4893510aa 0xbc40c58183030e 0x76c3a781250bc6)) (q (w 0x227c1e188808117 0x2392045c1db0116 0xd143718e950d36 0x26cc34d857483b7) (w 0xafe1a2858111ca 0x15fc46782b51851 0x1bec13082bf0366 0x3cc088837106ea))) (q (q (w 0x1a9c0ed8a21001a 0x103c5ad872b0b66 0xd941c481551186 0x329412c834516be) (w 0x1d3c09287210832 0xee437f808b0c46 0xe240aa82c483b7 0x19ac03542b586ca)) (q (w 0xe241388295052e 0x1c5429b42bf8012 0x31e41b887eb0df6 0xb165ad8c810dfe) (w 0x2cc158826f0655 0x1ab4162811103ce 0x1cac2d98c810d4e 0x554461840f16b6)))) (q (q (q (w 0x5040da807b057e 0x4942f187210832 0x23cc5a888e3086a 0x159400786ff0772) (w 0x2ffc00a82b501ea 0x95c3a78b5f068a 0x10bc46741e78c46 0xad40f381ab058b)) (q (w 0x2d7c5ff88e5002a 0x76c0078257068a 0xee4311874f024a 0x1a6c65a41db8116) (w 0x6240c080b31852 0x20403d8a21001a 0x1bf411a800283cf 0x3eac225852d0c5e))) (q (q (w 0x7a45108b2d0032 0x30a42c481b90312 0x1a1c34d87ff11ca 0x79c60482ff0602) (w 0x230c5ad872b01d6 0x32941b2838902aa 0x31e416481250bc6 0x2d4447184351046)) (q (w 0x5cc37f83b911e6 0x9645af834503b6 0x79e04586230e9e 0xac415ac26f0489) (w 0x9640dc807b0166 0x146c5d742f1801e 0xac45c98b7311ce 0x69417f82f50d0e)))))) (q (q (q (q (q (w 0x540c282f101ea 0x9645af834517fe 0xffc0d182c487ff 0x79c0078bff11ca) (w 0x10d40ed8259068a 0x1d3c09283b911e6 0x3ca0edc08b0c46 0x204550888b0222)) (q (w 0x1e8c1b281b10f12 0x3a2c188895a83cf 0x1ec64082bf11ba 0x169c0d981b501ea) (w 0x5040f38bff1972 0x1cac42a81250bc6 0x23e438583d50e5a 0x9645af834503b6))) (q (q (w 0x79e04586230e9e 0xcac1508c33074d 0x103c59a82610226 0xd547458aa119e6) (w 0x1c2c39087890712 0x9bc6aa42bf91f2 0xafc1b280f50f46 0xd140f381e9119e)) (q (w 0x4942f1841904b2 0x1cb442b86230e9e 0x1c2c1ea872b0d4e 0x79e04581db11f2) (w 0x222c03d81810165 0xd9415f8d751812 0xb161a288570f46 0x1e2410386dd1ae1)))) (q (q (q (w 0xd5405a89e311ba 0xa8415883a70166 0x3d40d282ff05ea 0x5cc2d9885705e2) (w 0x2ffc65c81850b4e 0x1cb439586a7058a 0x178c47c83d50e16 0x76c1a28419024a)) (q (w 0x22c311874f16be 0xafc1b2418583ce 0xd140c281a1119e 0x1d3c09285e30832) (w 0x1a9c39688570c46 0x23e438583d50e56 0x9640f3808b03b6 0x227a0c2c08b0c46))) (q (q (w 0x22c0c288850772 0x6163c4837e8117 0xf341ed81db91ba 0x1cac34c872c83cf) (w 0x115422e831c840f 0x1c2429c8c8d0eae 0x2adc10386f30e0e 0x53c02081e70852)) (q (w 0x44407d8c8703ea 0xf044cc896915c6 0xdf2045c08b078a 0x1fa439642078712) (w 0xafe7af8c871f62 0x2b8c212811103cd 0x79e04581f51a36 0x1d945e28e6d1b25))))) (q (q (q (q (w 0x3f72162c89f117e 0x10ac0a780bd0082 0x1bfc63c42f18116 0x79c3a782c505e2) (w 0x22c215832d079a 0xffe2258630863b 0x25a2207cfa1117d 0x3b922bacc790dfe)) (q (w 0xeb415988831042 0x9641b282f70712 0x19661c48fc88bcb 0x179444088a30eca) (w 0x2d41628ab90d0e 0xc7419689c301ea 0x1d3c045842b0082 0xf741ef83db079a))) (q (q (w 0x220a162c1e70aea 0x17941b289e10712 0x22e218ec259068a 0x37f2342c8af1b9a) (w 0xc7407a8cc71b9a 0x1a1c342834513e6 0x2dd455c85890b36 0xb140f481fd081e)) (q (w 0xf343a7808b024a 0x15d41ee83df07b6 0xcc466242c583ce 0x3312207cda10856) (w 0x16242cd840f03fa 0x22c5ba8da11bf2 0xb1616283dd07be 0x103e1b287651c15)))) (q (q (q (w 0x1e2420787dd0f45 0x79c162889f11ba 0xbda0f3c3db079a 0x20dc01f8e9510da) (w 0xb1619689c3115e 0xb14342cdf91989 0x3d40d98183030e 0xc243388cc719da)) (q (w 0x16042c4859b0d0e 0x1bfc5ba8ab90e56 0x108c0608575024a 0x10940f781f503d2) (w 0xbf2162c08b03ce 0x28a47c284c90d36 0x9641798b5f0f46 0xddc06642fd913e))) (q (q (w 0x97470581870bfe 0x50c7d6878906ca 0xafc33a80f501fa 0x266417e88bf065e) (w 0x15d43a781250bc6 0x7bc0f484230182 0x227c49a885710aa 0x79c21281f5058a)) (q (w 0x289c47a40cd8116 0x1bf44e682351fa2 0x23cc6e6844b0fc2 0x3dc07e85330a5e) (w 0x238c41183cd0aea 0x2dd42cd85890dfe 0xf5447c81550116 0x37344794155819a))))))))) (q (q (q (q (q (q (q (q (w 0x55417881fd142e 0x208c1ee83df0aea 0x2dd42cd858911c6 0x3341ea88f90116) (w 0x368475d8fc282ab 0x16242cd815507be 0x208c47188f916ea 0x3342ba808b07aa)) (q (w 0xccc41587b482ab 0xc2433886851386 0x2ae439585890b36 0x3042ba86ff16ea) (w 0x55421281ef0846 0x30dc1d141e78116 0x3f43ae878b06b6 0xafc660867501ee))) (q (q (w 0x1c2c395872d0612 0x178c42a88f9126a 0x3040668575024a 0x10940f781f50846) (w 0x22e0f3808b02aa 0x1a5c388844b0df9 0x22d45b78dae819b 0x55646088b7117a)) (q (w 0x227444d8df11129 0xa620f3c8a1112e 0x60c0598049009a 0x196c0aa82b303ce) (w 0x191c12382510c5a 0x1bc41d683ab047a 0x123c23780cd0e32 0x1f3c05a85330a5e)))) (q (q (q (w 0x2734118879d0fbe 0x8f2066c08f0fc2 0x1c7c37886970c56 0x36540668b7d0e36) (w 0xdb408d83570b92 0x27341f586b3055a 0x1f0c3f988030f5a 0xe6c1e687df0fc2)) (q (w 0x23e04780fd01ee 0x1bf41b585e51171 0x1c6c34386730a5e 0xf346e687010e32) (w 0xc8c05940cd81ea 0x1d140c1873d0756 0x24c44448939075a 0x166c047882f124a))) (q (q (w 0x2d406683cd0b22 0x1c7c26b808e846b 0x33411a8b7d1992 0x3140a68d21016a) (w 0x22c215832d017a 0x10ac02089c2811f 0x3ef446b408f811e 0x8d63a28a88819b)) (q (w 0x230445b88bd116a 0x37341c48f9c84a3 0x94412c80cd06ca 0x22e2156c3330f62) (w 0x348415640cd819a 0x116c5be42ad81ea 0x33415682bf8b36 0x3354544898a819b))))) (q (q (q (q (w 0x332156c9811336 0x22c2158ab11b2a 0x2441ec81cb039e 0x1d82047c3cd011e) (w 0x2df4664870109ae 0x246690871b0e3e 0x348454f823d13a9 0x104549814e819b)) (q (w 0x23c651808f0856 0x8f62d98c0c811f 0xb1638185890aed 0x34846e682bf142d) (w 0xbc6183842a857f 0x2443e2408f811e 0x1bcc73142fd87d6 0x23e047837793fa))) (q (q (w 0x336c60682351241 0x33642e38cdd1d76 0x1fec04585910b36 0x3aea1efc3310ece) (w 0x2df4664871f09ae 0x1046908da107be 0x1f0a1efc3cd07b2 0x4be1f58ad7025e)) (q (w 0x9241b2838911ad 0xeac15082e7048e 0x1d5c3ae876f00ea 0x8d449842e78fb6) (w 0x8d649289391242 0x1cf2173c71105cd 0x2ddc4c583eb8e8a 0x1c64348899b0d22)))) (q (q (q (w 0x1d741188b6f05ce 0xb241d582350fb6 0x3d407b80fd1b42 0x5242cd85911a42) (w 0xb9e348899a846b 0x72c0e78ab10469 0xf342cd812f012e 0x8d66d08d210736)) (q (w 0x9b435984890f35 0x1e9440487cd08c2 0x12dc3ed801b019a 0x11140a681491876) (w 0x4bc5be80970396 0x1a5434882d9059a 0x8d438d871f0de2 0xf7c1cd8d211b42))) (q (q (w 0x10ac047808b0662 0x8ec1b9408f85e2 0x33634a871e812f 0x111c3ef859b0121) (w 0x171c5bc87f30fee 0x1fcc22387de825f 0x303408d85c716f2 0x23a11ac08b07b2)) (q (w 0x1a0c69e408f86ee 0xb8401080748477 0x21c617402185ca 0x394440380758b52) (w 0x1e3415d8e830eca 0x9b64c988c11142 0x2cc663807d15ed 0x2e7c00784cd0b52)))))) (q (q (q (q (q (w 0x1d0c191868316de 0x166c06642e18ba2 0x24844208a1685e3 0xeac0c182e086ef) (w 0x33741bb8e83075a 0x36841788cd919da 0x22c1b383d71a42 0x7bc0fa81e9079a)) (q (w 0xb24047820103fa 0x1dc45bb802085c3 0x321c6908da10fc2 0x16a403e81b901ea) (w 0x3c00a80b3099a 0x1d14191868316de 0xb242e88a890e86 0x60c74183ab0542))) (q (q (w 0x1b0c73d4377875a 0xf7e1618ccd1156 0x1dc401086911315 0x34846d082f10fc2) (w 0xeac1508377124a 0x17cc0dc4377879a 0x1cf4244c10d00ee 0x2064059848f982a)) (q (w 0x2b5c6a3830116de 0x21044bf8ddd17da 0x1d940c1837711a6 0xeb4164839b0282) (w 0x22721bbc3cd0756 0x22542bbca890e8a 0x22c1bb85e598a2 0x7f40f781f503d2)))) (q (q (q (w 0xb84047841f0402 0xb9c01042e1879a 0xbc4173c7e10ee2 0xb8449c8d211b42) (w 0xf3404583ab0542 0x23c20f81fd03ea 0x1dc4746802085c3 0x368469088c70fc2)) (q (w 0x1224263402185e2 0x2dbc1618c150e7a 0x845f68d470166 0x37741d582c903d2) (w 0x60c3b281410a7a 0x351c1ef4021875a 0x8442388d50166 0xb240f487650306))) (q (q (w 0x14f41d68ddd0756 0x2f8c44e40218282 0x31444418d470586 0x8040fe81f50042) (w 0xeb46ee83ab0592 0xb9a010c1410a7a 0x7d404580211272 0xbc46d08d2103fa)) (q (w 0xb9e1c48a7a8043 0x2b5c180830d0041 0x34846d082f1046a 0x22c170853d1dee) (w 0x7f40f7839b079a 0x86047841f0402 0x3e0211ac08b04a1 0x43440c8a890e8a))))) (q (q (q (q (w 0x2e7c2d480870372 0x211415f82ac85c3 0xaec3c682e1124a 0x60c3b28e830756) (w 0x7bc11a85e5075a 0x7a40fa820103fa 0x3bdc72942358116 0x348411a853d181a)) (q (w 0xf34045836707ae 0x23c10081fd03de 0x43479f42358042 0x3a0c3b287c700f6) (w 0x21143c682bb1232 0xfc40d8817103e 0x347c57a42ad8756 0x3cda186c8d5173e))) (q (q (w 0xdde40c8e3d021a 0x3e0400b8c1b1f29 0x1ec1bb8a890e8a 0xaec1868bed1232) (w 0xeb40c1878d0756 0x27821bbce830eca 0x97c5de84e301a6 0x333445580d38372)) (q (w 0x2fb448c807b06ee 0x9443c682bb061a 0xeb474187650306 0x22c2f2830d8756) (w 0xdde0f481f50402 0x2cc11d848f0ff1 0x228c5f68e571a8e 0x60c3b283ab116e)))) (q (q (q (w 0x3f0441f43df875a 0xb9c244c8d51a3e 0x1d941ef878d0576 0x286a247c3ab1d06) (w 0x220a2f2cc151576 0x14f46ee848f05ce 0xab456b830106ee 0x7bc1cd8141046a)) (q (w 0x80401083ad03fa 0x22c04781e903ea 0x841d5826d079a 0x23c0f481f50402) (w 0x22b2010c3cd0116 0x363c2aa814f00a6 0x1d8c3ba860d0eba 0x16a405980b50a22))) (q (q (w 0x2dbc615800f0462 0x17443a183230d06 0x10454788a9116a 0x97c02e84e2811f) (w 0x211c66688ab0166 0x1e3415d82b305c2 0xf0c1e280eb011e 0x3a0c1b381730756)) (q (w 0x23e1d681830eca 0x327c3ae80b50ec5 0x3f46ff8231057a 0x16cc075814901ea) (w 0xf0c40d88a91562 0x46c1d681730756 0x25c38186fc846b 0x1fdc3ae8d2f0b8e))))))) (q (q (q (q (q (q (w 0x25e3bc87630eea 0x2d40598af50995 0x111c07a80fd012e 0x3ac77b85450292) (w 0x3a0c0b9808b1562 0x148429e83ad0306 0x8d415982bb0236 0x10741eb83d9011e)) (q (w 0x9b61e680210756 0x22ac059808101a5 0xacc1368847199a 0x107404782350f1a) (w 0xf641eb83ab078a 0xeb40c187651d06 0x233a047c3cd0042 0x1d0c1918b6f001e))) (q (q (w 0x34e54788b50ba2 0x174454486090a99 0x233c002804f1032 0x34453889e0846b) (w 0x387c1178ad504be 0x8d4136c8471156 0x34c3c682bb0566 0x1d9474183ab0832)) (q (w 0xeb40d181a10306 0x3c15e80b281a7 0x87c55885b31bfe 0x34c0c183ab151e) (w 0x8d61e183ad1416 0x20dc156cb5f002d 0x3a0c46780050996 0xacc15d878d0eca)))) (q (q (q (w 0x34c08d82350756 0x5041b383c31416 0x841e683ad011e 0x1e3415d82b304da) (w 0x68c069811b046a 0x1d940c1808f0342 0xeac1e184191d06 0x841d683671416)) (q (w 0x2242047c141079a 0xf4446818f08c6 0x3d402880550166 0x25c0a4814d016a) (w 0x97c0428ab101d6 0x22c40780050032 0xf641eb8173083a 0x14843c688171112))) (q (q (w 0xacc2bb88950236 0x220444b83ab0576 0x23c1e683ad0786 0x532069c021078a) (w 0x171c3ca8097003e 0x2d43bc87f71562 0x3406e818d0166 0x2254290811b01a6)) (q (w 0x220444b82b30aee 0xf640478889102e 0xf1420e808b07ae 0x841d583ad0786) (w 0x233c1ef408f879a 0x14f46ee8e57063e 0xeb44518bed04a2 0x233c24440978756))))) (q (q (q (q (w 0x233c18640d39042 0x377417341a197da 0x34c0d0853d0347 0x25c3c682bb0566) (w 0xf0c1e2808b0282 0x1d9474183ab075a 0x97c1c48364812f 0x23543c68ccd1156)) (q (w 0xf143b28097116e 0x15dc0d140978786 0x23c04b8883112e 0x841d683c50282) (w 0x233c03a408f879a 0x3a0c3b288071ca2 0x22843c682bb0566 0x23c42d89931182))) (q (q (w 0xf141e6808b0756 0x365a03ac0210786 0xc8c3a1808f8b66 0x28ac3ac40978756) (w 0x1dd40d1cd8f01d6 0x3c11880b3016a 0x8d6454881b0b22 0x8d45b78bfb1b29)) (q (w 0x10741eb83d9012e 0x5cc1d580750786 0xf3401083ad0306 0x2dbc0478c14812f) (w 0x90c103408f8756 0xf0c04b88a3011e 0xf3401083ab00ea 0x2bb426580b2811f)))) (q (q (q (w 0x1b3c36c883713c2 0x3a0c3a1873f0ea6 0xaec1d681830eca 0x25e2d983ab0566) (w 0xf0c20e84191b2a 0xf3404780750bc6 0x1a743ad408f8042 0x8d65748a7a840f)) (q (w 0x94607a8d1f06c2 0x1d4c36786d905fd 0x36542d987430e7e 0x1064407825f010a) (w 0x1e341d685e3083a 0xf0c44082b30576 0x9b61e683ab078a 0x142c277847d08cd))) (q (q (w 0x1d0c39f87530d9e 0x36542f785b30a06 0x1fc05a87670fce 0x64453980b3099a) (w 0x9b4003800d031a 0xeb42c8841d0832 0x1d42f185ad102e 0xf0c04788810566)) (q (w 0xf3401083ab078a 0xbfa0c8c3d907ae 0xc72042c25f010a 0x1b64042880f01de) (w 0x305439f87530d9e 0x6444418d950b66 0x22043c682bb0566 0xf1420e8419011e)))))) (q (q (q (q (q (w 0xeb403a85e30786 0x1d61e680210756 0x201c72882071349 0xaec74187650306) (w 0x1d446088a10f1a 0xf3404583ad0756 0x8601083c3078a 0x233c05985a91dcd)) (q (w 0x1d615e82c1002a 0x2592042c57d1435 0x356c4aa8a890e8a 0x22c4b684f509ee) (w 0x25641008c90811f 0x841e6808f0323 0x23e09a8fce8043 0x279a136caa9175d))) (q (q (w 0x2cc627807b0d3a 0x208435f86b70672 0xb9e01088f685c3 0x1d1417383cf11b5) (w 0x26f2173c3cd1512 0x23bc47b8c0d0b66 0xb9c01083cd1186 0x3aec66b8a16861b)) (q (w 0x174c170431d9b42 0x1d1439f873d1bb6 0x166c46d831d1146 0x1c6c63b88cd1106) (w 0xf4c1e78cf91a42 0xc341dc870507a2 0x841e682e71dee 0x3143808d8c85c3)))) (q (q (q (w 0x32ac690871b16fa 0xb9e10085910bde 0x17245828d8f0fe5 0x190c2b2836d04ca) (w 0x23cc04386171852 0x1afc35b88f513ce 0x1b3c36c86a70d76 0x22c29e873f0e86)) (q (w 0xf644718823079a 0xc3644286230b66 0x11ac02884a311cd 0x26bc0a6845108fe) (w 0x23bc290811b161a 0xdde28181410abe 0xddc18687530e7d 0x16cc17383c5086a))) (q (q (w 0x8042c885ef1b2e 0x230c47883d707b2 0x106441188e911c6 0xb9e1708021079a) (w 0xb9c1e78f0111a9 0x174c6db42e185c2 0xb9e3a2873f0e7a 0xd9c56b80b511ee)) (q (w 0xb841e6808b17da 0xc3601088e91046 0x2a241efc74511ed 0x72c0e78ab111de) (w 0x239a231c021079a 0x11b403e81e904da 0x23d4614842b110a 0x1aec35b8a091ab6))))) (q (q (q (q (w 0x28c28d88ef0b66 0x2a2439f873d1bb6 0x2fb447b874505ce 0x279c34e8c288913) (w 0x376c03d834b0d6e 0x23dc3a282e70e7a 0x12241e28623110a 0x118c1868301060e)) (q (w 0xb841e68bed0042 0x164404582fc861b 0xbf40e78d9485fb 0xbf61008cab060e) (w 0x2b5c08880bf0299 0x190c130830f070a 0x1aec47a88f30c2e 0x1cfc3a187530d4e))) (q (q (w 0x17bc6cb85b3039e 0x8042c882fd086a 0x208c474830d11e2 0x841e6808b0832) (w 0x158217ec2e106ce 0x2262186cc190cd6 0xc3410f8889057e 0x1d1419686ef016a)) (q (w 0x356c4aa430d8a36 0x1f4136430f89ea 0x2ac2231c0a31c7a 0x2fb423184899f0e) (w 0x2252231c1e90a36 0x30642b084630912 0xc3c186842b03d2 0x1c6c38c85810d0e)))) (q (q (q (w 0x16cc35b8ef719f2 0x2a2439f873d1bb6 0x2fb40a0874505ce 0x1962186c7050772) (w 0x1f747e78f81026a 0x24c444e8ebb0712 0x166c02089651a42 0x1c141dc8cf90e36)) (q (w 0x3e041b24463861a 0x22f41c487dd04b2 0x24c444e8ebb091f 0x1c6c2cd8d2112ca) (w 0xee42318ef719f2 0xee4215830d0e0a 0x1c647eb848e88c7 0x24c444e87671a42))) (q (q (w 0x1c141dc896510a2 0x118c0fe81f5061a 0x9646668364861b 0x22dc231c3890fba) (w 0x249467c8845063a 0x1c6c2c8859b12b2 0xc3438283b91a42 0xb8417e83d107a6)) (q (w 0x2f45a342e1879a 0xe2412c89c306ca 0x23044b688590856 0xafc4cd42fd8116) (w 0x166c18e82fd03fa 0x25b442c8d210e36 0x23ec38283b91272 0xf4c1e788df0116)))))))) (q (q (q (q (w 0x22c17088fb07a2 0x16a44f140218042 0x9b42b042e1919e 0x11ba17ec07d1832) (w 0xc363238643090a 0xc7608d8c211561 0xc3a242c1c11945 0x15f42ee430f89ee)) (q (w 0x2a244c3448f83be 0x844cc44e39bde 0x142c2458b9289df 0x1f8c34585c90bda) (w 0x1dcc50b89c30fee 0x53c63580bd0ef2 0x122e100808b0856 0x13bc245858f1edd))) (q (q (w 0xf641eb80211322 0x138c01088dd190e 0x102245c3cd0042 0x267a277c8450402) (w 0xb0c25c8b6704ca 0x1d7469782310492 0x266419887630eea 0x24d47058b5f117e)) (q (w 0x1dd227bc4bf0542 0x22fc2d983311dfa 0x19bc35b82bb0e86 0x10ac1d584f71972) (w 0x24d444f8e830eca 0xf344c8820109ef 0x13bc1ec83d70042 0x3ec07b80fd0322)))) (q (q (q (w 0x237427781910916 0x23e41e6802109c6 0x122e01089a30042 0x264410083cd1f11) (w 0xe2420745778042 0x15dc07a80fb113e 0x8447c8021079a 0x15de2c9819c881f)) (q (w 0x84271840f0915 0x37bc544440f879a 0x844c383cd1322 0x270c3d989988917) (w 0x2d41d7842b129a 0x4d47dc899f1c16 0x3f441c48e15026e 0x25a442b88551f9e))) (w 0x5ad9346 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,19948899503771746941583364),(5,128657491853445),(9,128657491853459),(10,128657491853475),(11,131952268165252),(16,562996687028084761),(20,328068426967886505710340511812590603378773),(23,13691822217),(32,2147688455),(33,212949262803023434589264822288),(35,57181517660167),(43,1188963496839159812),(44,1188989885118226436),(53,900803498022609028),(58,4564081959202345858818721358971014),(66,122606016749714),(69,69824693149721),(71,118210252169363),(72,14794851747651721478204),(73,69824693149720),(75,5172569104104225754988162512052268),(79,14942214005766452543494),(83,9445602263284059447430),(87,436884901942714397),(88,8523358232),(89,95668115996806),(102,563000536124063789),(105,2609493478583466466719043906155341350848348188),(108,9445818464107210014865),(114,1360493835177742709519972781489244339184042007),(117,382836206641291283),(138,1764762774112797123438590556241924),(144,8486231941168667590758),(145,10256777031044749778962),(146,123153825833025),(151,1405117106305108017856379320096604209853743126),(153,824246153520513171),(156,819742003801809042),(157,963857191877664914),(158,963870386419859607),(159,1004420376862843026),(169,139653010686105),(170,51990119759554678488743980),(173,64986773391261235809886233),(176,128108541304969),(178,572010485097603104),(191,10404346509174138716187),(194,855784544581681206),(200,123150604443673),(208,23295191437441773230401162487329693396242388058140),(209,65300191485087284193911801186936365062),(214,106115087179830),(222,4501298320950218342431),(237,104463671984182),(243,5755951660631964958748),(258,1582186419313723367543556622385158),(259,8892253976569975120005),(260,1947304459941199242945950717706246),(264,869290396399902854),(282,77075920911479116157624340),(285,131403183644839),(286,1004350551364132889),(295,1393944955634238029669111417706056277599240196),(296,5172477487472862172011042930130969),(308,1324087980348203042),(309,1324114368627269666),(310,596749970494485033661232152710),(318,170157302175528129783450955514526300479494),(319,1035927981531652258),(329,109961968525449),(342,61963831567378658576449668),(346,96218677280931),(351,20771236167982662500072394989102039046),(354,563001636575420442),(357,999917878961954963),(368,5192893613644031812848207485083782),(371,9408924968809877602438),(372,129754184655018),(374,554653661265233978482213732500),(376,562996687833366573),(377,102815948365981),(382,23295369891048376538639184580161730063542055477382),(390,98531513046213137300504585),(391,14361993295),(398,77380661150545622713425945),(412,1085464828586475654),(443,37222724778174328943101237123086549017),(449,7010591510957521100953),(471,8892235967669426438278),(495,1157565307067777082),(496,265742617940320278),(498,69825498406943),(501,1148550412104376510),(511,17282012691426659095524608977703845892),(519,631375415076904915870855675929),(520,1825580282690812405835944039596036),(525,20771155021009460529056559064525438982),(534,1153054008711561376),(535,6494042138999314997388),(538,102261628313658),(549,250093812170447533423001124868),(550,887298196832829572),(551,109412279795844),(555,414377899861377029),(559,11953868503918762827780),(560,11953940561512800755716),(561,8264997129568004079644),(562,13691846853),(563,13423386756),(564,13691822212),(567,179226167279687),(568,179227241021511),(569,179227241136199),(571,14362935495),(572,15436677319),(573,15436792007),(577,828752497564360772),(578,34636696854548),(580,855784540823281749),(581,77072563162651063682064409),(583,123160269340827),(585,9445746397715198877729),(590,314468205850267247214774861862),(595,1040449724913057945),(603,14942340130748496445506),(604,3726467505962992566307),(605,923326993851793540),(608,828762947891437715),(609,572010484829167638),(610,986377388634980484),(611,1058434982672908420),(613,128657491853447),(616,53332622811168),(625,1148541612789301334),(631,123149664591879),(632,572025878662717469),(635,859447451207346283368050641116984682024585902676347159279030061023236),(637,7121298997547969519769),(638,486444290798067748),(639,8633945524040033935514),(640,563009332217085981),(643,18445188629502782599727253331441336326),(645,1513254010118275088),(646,1513262256791060496),(649,9445818464105129156753),(654,1008921229187940496),(655,1080987069898653840),(659,262469585527588075253608267780),(698,1040463),(699,29319587342380859885043732),(710,132504641446041),(721,20605528933519751054439306446489485332),(726,347123741115854900574758866438738688606238),(727,121510666272797),(728,140203303690415),(738,12913153249393756520478),(739,12913288357932669026334),(740,12913288357382577635358),(741,76775423635187974798934142),(750,1008928926708973726),(751,1144037465621479582),(752,1144036915530088606),(754,631421358132416032390180462738),(765,563005482785529901),(769,720662262378037341),(784,104465886814355),(785,102266124640317),(798,70126220505434772992385079),(805,128106528039079),(806,123708548292761),(811,1071983719337238694),(826,118477608307068424572575750),(843,269902968788186869195566759980),(848,16108069036),(850,572025878663045180),(856,1648378493627318318),(857,1648386740300103726),(864,1148547113099509926),(865,15772418269),(866,1144046262788374758),(867,1080995317913796782),(868,53332622581777),(869,1144045712696983726),(881,990887036314665093),(913,7969822190145161560209),(916,21103969149531304465220683371974770718),(935,131949918855233),(938,463041867043928677747883294852),(939,14352044320389790793794),(940,14499438098204019703812),(941,8892393588158423605381),(942,14647012050793696116740),(943,14794586003383372529668),(944,14794766178158820032578),(945,14610172612439680614406),(946,104466155282579),(947,15089787958356128956422),(950,29319845709387882234544132),(953,14351918195407746891782),(954,14462598659850004201478),(955,3187039),(956,14794640053176776130566),(957,60452637223689501580558356),(958,121504424362044),(959,3219773),(960,14646840908510499323908),(963,3252503),(964,12416155702),(965,3219739),(966,104466155413667),(968,3350811),(969,463922444504809545),(970,68725584339012),(972,3252517),(976,3252519),(977,89070442086428),(979,3350823),(980,17614096474918247351157474233877225490),(983,495231632795855984555747049604),(988,855786745819857049),(992,3350845),(997,3219805),(998,3252549),(1000,3252551),(1003,968378385838825619),(1004,33551602663466231138893870),(1005,14610298737421724516418),(1006,104465954168995),(1007,14499618272979467206722),(1008,15053020595190753755202),(1016,900808995714924616),(1020,774708206148550700),(1022,563009333559468052),(1023,69827377856604),(1024,1144045712696983723),(1027,1144003375592931454),(1030,89070240825444),(1031,729668911339962396),(1032,1035916984536039526),(1036,963859390498111574),(1038,89070240825428),(1042,869290396399935622),(1046,864780198695960640),(1048,126456052408487),(1051,11074158636),(1053,574474000483648699218224816196),(1055,819744202422255670),(1076,729666712316706840),(1079,1013431976647418013),(1093,89070240825468),(1109,1008895386771816544),(1112,973058653721318497155226894402),(1124,12550676639),(1127,1013405584475791494),(1138,8634089657920746111004),(1141,123616244075262640916799494),(1151,77077913200373681049804934),(1153,869299743993495686),(1163,130857387606182),(1165,65893984305373307922112576),(1167,128657491853396),(1169,8043699253277296517204),(1171,8080516166485946712196),(1173,436884902143959069),(1175,58337570662409229239976070),(1177,549494685379813411),(1179,7674638256168252833925),(1181,120409074008211),(1183,842261651340263558),(1193,1013416030708703366),(1195,15503646743),(1199,1085473624947933318),(1201,163424407381511107640194809860),(1203,828762947555868816),(1205,7010591510958057963664),(1207,855784544783171718),(1236,16108011625),(1237,423386197889835030),(1238,436896996973273119),(1239,391858252256043033),(1240,454914145604223049),(1242,8892371076209278582920),(1243,106115154436246),(1244,1153061708514181295),(1245,76773910849008106535108666),(1247,71333670855769177309012108),(1248,129754184654988),(1249,23575861470594266571079686),(1250,66497819940297229514997894),(1251,9445818464107210006701),(1252,563017030878896187),(1253,68726725025851),(1254,15089733908562725355524),(1255,9445818464106941522065),(1256,68726724984891),(1257,9445602261634255102097),(1258,2150158270771006118228631549427716),(1259,864796144299327633),(1262,436884902144081949),(1263,140750441922736),(1264,8707655931444088512657),(1265,77380144799411771899379857),(1266,436884902144081945),(1267,71335257271255916770336908),(1268,8892375579807764914321),(1269,9445602261633181343888),(1270,9445818439365110898848),(1271,71636086715060426458071173),(1272,563003286043754525),(1273,1062952328209211555),(1274,23576710020813959689478148),(1275,562996688168656916),(1276,562997787881611284),(1277,1148524020670529670),(1278,563017029335392285),(1279,7379562389336584855597),(1280,9445881489759692783776),(1281,549711876443326347088902930606),(1282,999920078253711519),(1283,127558852591799),(1285,100065961246871),(1286,436900847075991581),(1287,436900846606229533),(1288,14462706768784740909078),(1289,963871487609299096),(1291,2150158270771006118235229424582662),(1292,572024229194063927),(1294,9445818464106941382849),(1295,68009493813736415738118280),(1296,837758600931737658),(1297,109962236936264),(1298,95668115996756),(1299,56631627382820),(1302,11073781804),(1303,97318390136856),(1304,436895897662758932),(1305,11878793260),(1306,106114483273864),(1307,47834460618772),(1308,68010194762983571891372179),(1309,102258675392541),(1310,140200686084250),(1311,1148522920890466438),(1312,1148522920622030982),(1313,1044941228704391304),(1314,1148550411701772486),(1315,105015240040582),(1316,869299743725060230),(1317,53199119402195294268555396),(1318,72845197015620544632070284),(1319,574469467638996418572978274436),(1320,9445881489759491514502),(1321,101167352012950),(1322,144295842289536806560234485352461299458054),(1323,127556302250120),(1324,563003285440004116),(1325,68725651243067),(1326,563017030409093165),(1327,572025878931275821),(1328,563017030140657693),(1329,900814489178906668),(1330,1148519072331456662),(1331,1085495065894559880),(1332,11007107220),(1333,869292046472691846),(1334,12550619199),(1335,8892375579808369000584),(1338,869297544769233046),(1339,1044936280432205960),(1340,77378373727311667429376134),(1341,1148520721666203798),(1342,8670825501387631329426),(1343,572024229395619902),(1344,68009493651589786521206920),(1346,563003285440069652),(1347,7563957798874499023005),(1348,1153061707440644286),(1349,9445818439364641030278),(1350,15638011988),(1351,1008900880973963325),(1354,1148520721598988442),(1355,842259452048605331),(1356,1040453574143320214),(1357,102816619421853),(1358,71335257415371104779002013),(1359,68725651243059),(1360,69822948237334),(1361,1076487866639835272),(1362,725165861937872960),(1363,9445881516150992011439),(1364,132503030710406),(1365,69825297104947),(1366,4685752250888431747114),(1367,468414498119122961),(1368,51682885672982),(1369,64987068390532783247204381),(1370,499958389490360388),(1371,35738288791561),(1372,69827377856572),(1374,104466155217043),(1375,59380540940324),(1376,1035949974583173320),(1377,633902378027486218912896761990),(1378,1153027620230865041),(1379,77380661164109753815924870),(1380,9445818463005819084976),(1381,1148550411701772471),(1382,89070643503128),(1383,88515048620092),(1384,1085496718383702214),(1385,140200686084266),(1386,797232802361991302),(1387,2555776747748960717202868393869318),(1388,121506639339669),(1389,106115422937242),(1390,4612172464368527048740),(1391,470473738556961657087776227474),(1392,968375087236694169),(1393,382841704400756758),(1394,554002134774620196),(1395,37782916828106975730958372),(1396,83015275585556),(1397,128655344099495),(1398,8707786537483153735837),(1399,752158319288557638),(1400,55617081703874596701413527),(1401,118210252169369),(1405,968378385838825625),(1406,454914145604149268),(1407,454911396825079828),(1408,3837377677627759034388),(1409,3726679198787327729684),(1411,3579096243393221804052),(1412,972895730301067417),(1413,486445391383535689),(1414,50583374045252),(1415,292768064666312729),(1416,292768064599203865),(1417,968375087236694163),(1418,70126220325270446932418585),(1419,101167351906367),(1420,50583374045204),(1421,12953354388),(1422,139653614739582),(1423,436884902009765917),(1424,127006345199799),(1425,1085473625820561568),(1426,35738087776294),(1427,1004422576154566802),(1428,60480052568134),(1429,628926738744198852734629027941),(1431,436899746758762521),(1432,633883637574137179581516587142),(1433,86321931124780),(1434,391847256133091353),(1435,572010484829143062),(1436,13422633063),(1437,1582191373794443236556237485244420),(1438,67626139820052),(1439,1071984270166909129),(1440,563003285440184340),(1441,5192893615759615162255549444726960),(1442,454910297112125460),(1443,81915763957768),(1444,563003283762274333),(1445,1153027619761135750),(1446,292766965087789088),(1447,999917328266346633),(1448,563017030409297997),(1449,8560194574893215695001),(1451,477900472245684997228256264279),(1452,64986884076261718455615622),(1453,69827377741886),(1454,53332421566534),(1455,1085480221749313693),(1456,574474000999981850562608422937),(1457,8560194574893215694993),(1458,1085478023464272017),(1459,16175128751),(1460,8117409653533988520083),(1461,7969961783585560551479),(1462,54429986775078),(1463,131403183644834),(1464,391859901523484697),(1465,837765198806908986),(1466,69827377725500),(1467,131949784834093),(1468,47834460635158),(1469,67626139820100),(1470,563000536661000252),(1471,7969822202789545296020),(1472,7084410011900531949695),(1473,1153027619291398297),(1474,7674638256168789745804),(1475,131957100593356),(1477,1153027619828269201),(1478,65289927187904618030112904),(1479,7121271975400315183248),(1480,106114751643782),(1481,3984965149813551734804),(1482,106115422937245),(1483,12348334101),(1484,77077913371518165686026374),(1485,8560284664479895593158),(1486,391851654649405465),(1487,631420150498008126055739801686),(1488,104465954169007),(1489,999917878961709203),(1490,3837377677628765667349),(1491,486445941139071012),(1493,1040455223880638665),(1494,77380661380310575825158317),(1496,77380661380308376802107568),(1497,391847256132993049),(1498,6383294111765882896529),(1499,1085495066498482340),(1500,9445602264933326889094),(1501,121510733267131),(1502,130307162087642),(1503,8523265057399088816262),(1505,9408852893623452565664),(1506,129205368479917),(1507,1144019321196298385),(1508,15952662971469630844290526728861974534),(1509,3285297),(1510,7969885235041178214486),(1511,29319919527919614859747397),(1512,77077913394053208803385520),(1513,31435797966661147397750805),(1515,486444290798067732),(1516,463922444504834121),(1517,6789122479188201341073),(1518,12949965645805820968966),(1519,869299193969508512),(1522,7969898764533436194964),(1523,84119350771740),(1524,58337681387912967446831238),(1525,8191327264457341984921),(1527,995408229403304106),(1528,968378385838825631),(1529,104466155430061),(1530,1076462577201275042),(1531,3837377677628564643910),(1532,563017030879158357),(1533,140203706007647),(1534,1076417492459208742),(1535,8892389086209070366883),(1536,792728653582860397),(1537,1085496718316462281),(1538,4612235513113438814253),(1540,596743320480203008157689331852),(1541,423386199232012313),(1542,423386199433338905),(1543,563000536660934676),(1544,495453140528439334),(1545,77077913200372033326022816),(1548,77077913344507014825640081),(1550,6494033130150792765585),(1551,117659959255191),(1553,77380660686673759569330201),(1554,122602056810528),(1555,572025878662840349),(1556,1053962173263855674),(1558,66498963696978244198965388),(1562,631417430340982836227918454809),(1564,1053962173263904832),(1565,50583239335955),(1566,3800295016303744548899),(1567,2576128492272046993798200480104454),(1568,3837377677628094578708),(1569,463926291855884326),(1570,218259903807559),(1571,3763460089245669244944),(1572,572010484828979259),(1573,7969961814929762885780),(1574,436895898602283033),(1576,1008892082800304153),(1577,83014805782536),(1579,262470492148165809933201719312),(1580,119688341966159519812812806),(1581,1677885447),(1582,104465885880343),(1583,39216140836325772330354567397378334854),(1584,36874451373274903599095827),(1585,122601385639958),(1586,571992890763616281),(1588,8707854109071897624645),(1589,53332421550100),(1590,869295894964731967),(1591,9408924951217289035910),(1592,101166680842373),(1594,7971237063815741353522026153918470),(1595,100063745957947),(1597,1926992330709070757955680631570436),(1598,69827175915551),(1602,292766965087592473),(1603,5704802324),(1604,105784551419031454325391380),(1605,409874299294556180),(1606,46734747738132),(1607,490942942623146004),(1608,6510207008),(1609,1360489751789420792851608668341622488193613828),(1611,436900847009046560),(1613,89070979162136),(1614,77380661164109754017226886),(1615,56523702268096275570393232),(1618,837758601670074426),(1619,118479416146543790589607942),(1620,35808206343969747867618013822442468038230304407556),(1621,436884902009765913),(1622,104465954168855),(1623,77380144799411771899715744),(1624,752161617890566242),(1625,77380144799411771899748512),(1627,122604070322238),(1628,128657491853436),(1629,12961311751457960217348546242151579652),(1630,59243748473242993550229637),(1631,123314971882583162079371284),(1633,842274297670320272),(1634,32040223973968166032490512),(1635,17614096571487847502423012084151386128),(1636,6174711875),(1637,6510313551),(1638,1008895386972848156),(1639,7932991746891208949792),(1640,1148524020201087126),(1641,436879402505281544),(1645,72539460291987127899766800),(1647,572024230066503727),(1649,38387896044061079367925786),(1650,572024230267805751),(1651,4686022466316049661978),(1653,468430992672432175),(1656,1153061708514549982),(1657,32439284260889),(1658,486447590608248900),(1660,68725181472797),(1661,549493036313624595),(1662,549493036313698323),(1663,89070979162196),(1664,53332488216599),(1665,7099155350883293563325179190558745),(1666,122604070346814),(1668,8707732492637753811089),(1669,6815199141156370048997045548818448),(1670,1035916984737120284),(1671,8523404677778193956936),(1672,5192925804920682521529201118068808),(1673,131400163344478),(1674,563017030140862524),(1675,1153061708313116735),(1676,572025878327287853),(1678,549500184615862322),(1680,68725584339004),(1681,11145165497776068276387617025959889626595806380050),(1682,3984965149814021595204),(1683,9445818439364708245664),(1684,572024230268117079),(1685,572024229194113079),(1686,572025878461554743),(1687,14499438109751106387972),(1688,4685968438514153873433),(1690,819743653069250706),(1691,163418362088262686699541282820),(1692,38387305919409498479984711),(1693,7969930299079226622021),(1694,128654404575399),(1695,7010605016258240872572),(1696,572010483352567839),(1697,436884902009823263),(1698,102266796204086),(1700,3579060193705750372372),(1701,117660026429592),(1702,1153027619828244625),(1703,4685909891718998056985),(1705,4058752127208035762198),(1707,2576170576490284032236265043787782),(1709,51682885673030),(1710,1582216129874555527191914881269764),(1711,14832672900),(1712,7969961822626277163157),(1713,15053110669932885622814),(1714,1148550411634393254),(1715,562985691710357549),(1716,1967628966458137380985054450286598),(1717,68726725247027),(1718,68726725304412),(1719,963874786412527767),(1721,563003286043729945),(1723,1044936279761002629),(1724,21103644591356310488466182758950109190),(1725,4612172464368527310916),(1726,1148519072331473055),(1727,554002134774620228),(1728,2150175607069896720337866078683142),(1729,144295842289536806560234485352461299482630),(1730,31435871780660140518457367),(1731,68725584134173),(1732,68725987041340),(1735,118780098020886115820675078),(1736,3800421139085892444185),(1737,4888640127849314436847046701064316),(1738,563003286044188704),(1739,4612122919273994133529),(1740,534855080571475257047529177126),(1741,14462814860124271362078),(1742,10883930309550351187974),(1743,8486511139602995781705),(1744,68726657876013),(1745,8560226109437932765329),(1746,9445818464105330712752),(1747,553990587083579417),(1748,999920078253449373),(1749,53332622319625),(1750,1153061708514517151),(1751,1148550412104376535),(1752,4612172464368527114300),(1753,88512363937812),(1754,1153027619291373721),(1756,7969822189595405746312),(1757,51989713908682455394680964),(1759,67704458016829959542636573),(1760,14497276039),(1761,4612235513113774563373),(1762,1053962173263970376),(1763,15503646870),(1764,572010485097168925),(1765,3984965149813551693844),(1766,68726658211900),(1767,9408924951217289224368),(1768,563009333223923732),(1769,1148550411634417862),(1770,105015105847459),(1771,9371783744745506840637),(1772,1044936279761125521),(1773,1153061707440677054),(1774,117658147291287),(1775,72845197051657038970732678),(1776,8560194574893215678617),(1777,77380661380311127124738249),(1778,68725986779165),(1779,1144045712898310318),(1780,7951019038277249810684646955024390),(1781,140203907358895),(1782,9445602263284059660464),(1783,141304358772860),(1784,1148550411634614487),(1786,15906414724),(1787,71637415038276216533614724),(1788,572025878931316781),(1789,968376734759198867),(1790,89070441889820),(1791,9408839381174296338594),(1792,139649050886270),(1793,105564190425152),(1794,77380144830929271703249072),(1795,572024229798092847),(1796,887299847174111366),(1797,11074158716),(1798,172881056634402425068398018199786461724678),(1799,855785096552292499),(1800,8560118009301302313093),(1801,1044936280230731909),(1802,140200082071727),(1803,563003285104205849),(1804,12349530247),(1805,1013431976647172250),(1806,4612235516961259749405),(1807,1053965472738410592),(1808,69827377872990),(1809,9445818464106941120621),(1810,6715389530690023825462),(1811,101167352037535),(1812,572010484829044798),(1813,2150185509078721673959301611405318),(1815,463926292795432998),(1817,436899746289295377),(1818,999917328065290387),(1820,130857454854307),(1821,3726679198787327729689),(1823,8560158546095391252613),(1824,102816686727343),(1825,77379554490086765215948960),(1827,554663635604186041877978603668),(1828,1049460773398061206),(1829,869297544769233062),(1830,8560194579841554874513),(1831,486445391383437348),(1832,1144042962843959422),(1834,9371846778646071795783),(1836,129205167038618),(1837,972878135094829192),(1838,463926292661215268),(1840,628940037776913478527738871934),(1842,869278850789572753),(1843,999920078253678749),(1845,1085497816955330684),(1847,1148548759414038623),(1848,9371986426523974820003),(1849,563005485268705340),(1850,130299040931876),(1852,499958389288804420),(1854,130307900031163),(1856,7932991746893222142014),(1857,120409275457693),(1858,842269349196890252),(1859,140750441808032),(1860,16107765865),(1861,69822948237350),(1863,13540261456164526620678),(1864,105011884302430),(1865,69827176415279),(1866,1062946280693801093),(1867,122608365330557),(1868,66498447125092136012382340),(1869,4612235510913945788461),(1870,671105071203450965),(1871,106113879220377),(1872,66498041305729713254269062),(1873,106115086336028),(1874,314474553005986150742831366193),(1876,90716957892709),(1878,12953223205),(1879,4612140932572992053308),(1880,12952313877),(1881,633898146676441620062160535686),(1882,30239120105491),(1883,127005875183766),(1884,292766965087789104),(1885,20771013044145257318815120054573842438),(1886,247725469846380563),(1887,77077802659537873295360158),(1888,4612140935321771122748),(1889,12953428116),(1890,905319193217540233),(1891,1153061699789250623),(1892,1062946280693735557),(1893,140200014717072),(1894,77076953929147253422948486),(1895,72846303856306408943321222),(1896,8634089657921954881660),(1898,783714856385847430),(1900,105007723020320),(1901,65289927187888124550340744),(1902,1148548761561784510),(1903,1153061706769350815),(1904,1148519072331456665),(1905,77380661380308376332140689),(1908,79792941346134117385961476),(1909,132506654916791),(1911,8302007711854417354888),(1912,454914145604149284),(1913,6383303118964600709204),(1914,1008890435613499453),(1915,14361993223),(1916,1144003376062832766),(1917,1324114368627269669),(1919,563003285440004155),(1920,563003285440045115),(1921,237708971168674583382570696710),(1922,9371635109465061597245),(1923,864780199165861952),(1925,6308945927),(1926,7379400247656378327068),(1927,64683877601354501627150358),(1928,117658818330710),(1929,117656267792451),(1930,69825498669118),(1931,837753651719577661),(1933,797232803167322246),(1934,6789108968389319229585),(1935,468430992873758767),(1936,8560118013149794566307),(1937,53332555759645),(1938,4161200135),(1940,11074158676),(1941,436899744678412305),(1942,15952318138319020976254182420990066694),(1943,72845197051661986773057670),(1944,6789181033131055235208),(1945,123156376469600),(1946,1765480330611736622),(1947,8301958159064376705164),(1948,3579091739247999885385),(1949,91270472294443),(1950,14462634679850527547410),(1952,1085486270942593169),(1953,55617339782617703767531593),(1955,436884902143959057),(1957,900776556631875606),(1958,7969822186296669536391),(1959,66498963701488990584733843),(1960,8191327264457341788313),(1961,981887534513750162),(1962,436899745752399889),(1964,88860733714628352164552738),(1965,562985691710226461),(1966,563003284097843229),(1968,6715344512291573252124),(1969,463926291520135173),(1970,38387896264766051968630826),(1971,8302030231502895423635),(1972,549493036448129074),(1974,12349374485),(1976,11611119769),(1977,12349448340),(1978,55616638689246013152632861),(1979,10404346509172259651611),(1981,4058752127208773902383),(1982,3579082728196762968084),(1983,3579051173862111911956),(1984,131952268255381),(1985,8633995065286209020028),(1987,12752183319),(1988,855784536662024212),(1989,8892159406475895406728),(1990,16107479186),(1992,591806674035683027318484590732),(1994,72543666586538431497871508),(1995,563017030812082268),(1997,59380608049219),(1999,1324114368627302439),(2000,68009087958339149519355932),(2001,8781695141207318954056),(2002,3874403277071281158368234816307345),(2003,33551602663466231138893863),(2006,118779397026608461018873860),(2007,8855166824842150453380),(2012,968374536876777616),(2013,571991241227755547),(2014,855784546124988444),(2018,6789194543930004414609),(2021,7932942225441276723347),(2022,1035951623917723847),(2024,15503704247),(2027,123315045777652445849600045),(2028,67103500542410880582074520),(2031,572024230066839614),(2033,20771398479259623451688947986171707436),(2034,2089281327771814240621441486815236),(2036,104465886576742)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2292738 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbfc17a869b15d5 0xbdc3678edc8be7 0x222c5ff82431972 0x17ce2f98081010e) (w 0x23744c383cd0b59 0xf3c24582010042 0x103e20783d107a6 0x122e44f85a91321)) (q (w 0x227a2d6c5230a6d 0x3ac27b45ff95c6 0xf340cc83ad02e6 0xf641eb896910aa) (w 0x8446e83cf11f2 0x52407e85ff0402 0xc746f789910402 0x237408d83cd1346))) (q (q (w 0x16a417e44f78042 0x1cf46ed86b71972 0x37bc051821f0a36 0x268c42b853d05ce) (w 0xf34088818485fb 0x25322ffc3670042 0x1aec254899f08da 0x1cfc3a186d50dae)) (q (w 0x5342d9846b00a2 0x8042ff8ab116f2 0x50417e89910abe 0x268c27b853d079a) (w 0x3e1c2a142fd8042 0x17fe6f7873f0b66 0x227c2ff8c4d1321 0x13dc29083cd05fa)))) (q (q (q (w 0x30444cf42fd8042 0x103a27bc6a70d76 0x2f44fa42fd85fa 0x53c00f8538881f) (w 0x8c43798d8f0eb2 0xb243458b6f0cfa 0x285c3bf86190796 0x17ac05a85830eea)) (q (w 0x5cc05980eb09a2 0xeac1d682a10646 0xf3c1eb83d911f2 0x215c42a841d079a) (w 0x1a9c010893512d2 0x9843c4837c8bff 0x1aec4cf865d09ee 0x13de01088dd079a))) (q (q (w 0x176c4cc85ff1346 0x1cfc39e89910b66 0x261c17e83cd1512 0x267a2ffc1990042) (w 0x196c32e86631f46 0x19bc6c982c28c8f 0x8bc05a80a5142e 0x1e8c44580290372)) (q (w 0x66449a896910aa 0x2aa47058e831332 0x92c317402990ae 0x1dd430c868b0eb2) (w 0x22fc05980b5142e 0x215411882b7057a 0xa449a896910ae 0x17ac2c085830c8e))))) (q (q (q (q (w 0x17444c8875309a2 0x26640a087430b66 0x3ac0c187650756 0x23741e683ad02e6) (w 0x267c54c894c8053 0x11740a78a2700a6 0x8c43ac8d8f0496 0x1edc1e582c916de)) (q (w 0x2cc05a87730eea 0x3ac01487330646 0xeb40b981831416 0xf5c1ec88f90756) (w 0x10640a088dd079e 0x215c42a841d079a 0x26640cc893512d2 0x8417e89870bfe))) (q (q (w 0x841e6815a8053 0xf343a185d11322 0x56e0148021130e 0x3e841b0823b06f9) (w 0x215c46785a90372 0x1a0c7c183230332 0x8bc27b8752845f 0xc8c7c180b300fa)) (q (w 0x10641d58a9b0d06 0x844cc8857079a 0x4cc2f9422f86ce 0x2cc1b0835f070a) (w 0x279c03d8ecd1f72 0x1b3c36c86bf0d6e 0x8bc3118def0ea6 0x10642ff802902b6)))) (q (q (q (w 0x261c42b82fd079a 0x2fc5ee40298042 0x31ac50785ef0b92 0x841e684e282b7) (w 0xf640ad814e86bf 0x25a442a808b07ae 0x56e2c980fb0042 0x26440ad8f8911b9)) (q (w 0xa444f80fb06be 0x8417e841d079a 0x3e0c0418f368053 0xc8c341888b119e) (w 0x3d43a1818300ea 0xeac1d687651d06 0x303447c81490b66 0x215c1e683cf0236))) (q (q (w 0x37740c240838042 0x3fa20adc8dd075a 0xe7c1ce86fd0c2e 0x23740ad818591f2) (w 0xf340a089990106 0x84290853d083a 0x44408d81da8107 0xf34041889f15c6)) (q (w 0x36444a640838042 0x1b5436b899f0952 0x1cfc3a187530d76 0x5342d9846b00a2) (w 0x148408d8c0d135e 0x56e29e81410abe 0x177439f822f0e85 0x6141e68e831536)))))) (q (q (q (q (q (w 0x227c4cc815b11ba 0x10640418991189a 0x8417e841d079a 0xa601485210a7a) (w 0xa40458021134d 0xbc46908eba8043 0x2e7a041c4230053 0x169c170815b8d6e)) (q (w 0x32ca0c2c8cf13c6 0xcbc66d41db8b52 0x8be69082f11b42 0x30a217ec02113c9) (w 0x1adc0ed88e50afe 0xd7e2e8873b110a 0xca40ee89d716e5 0x1d146d7835f1512))) (q (q (w 0x23c421281e911ee 0x8420c88ef05fa 0xe1616687a886bf 0x5ec7bb856d0a6d) (w 0x1d9c3c58cbf0746 0x50c18281fd0cea 0x33cc21284230226 0xd54010837106de)) (q (w 0x76c70d8cb8873f 0x1adc20688cf03ba 0x174442b873b0652 0x12cc1c244e39512) (w 0x1c64089830b046e 0xe841cf84231a42 0xdc41b78cf30746 0x841aa8c771e4a)))) (q (q (q (w 0xc145ee430b8e0a 0x30341ba84f50b8e 0x14f477b811b173a 0x32bc2b0860e870b) (w 0x13de33589ce873f 0x1f62d4807d1859 0x1f22b6c3891c31 0x363c63a407d897a)) (q (w 0x7f401489c28be7 0x84212842303de 0x1966201837c8bff 0x19ce0c38f671471) (w 0x1092342c0b500b1 0x101c0ad46998042 0x1d144378a891b5e 0x1c620adc5d10a7a))) (q (q (w 0x185c30e871b1fc6 0x17fa354cd210de2 0x174472146ad99d6 0x3f6235cc7450a2a) (w 0x1c3c2d145d58baa 0x3f342a745a38e1a 0x1cce0fa86988daf 0x1dbe2a98e4908f1)) (q (w 0xb9a36bc6d70aa5 0x146456442e79482 0x1e2607d89f88ee3 0x2df23cdc2fd1319) (w 0x223422a84250926 0x2cc0c2851b1132 0x11e42a9804b03c2 0x1afc2e887450a7a))))) (q (q (q (q (w 0x124c56786b88927 0x56c1708a3e8927 0x124c44f84e310ae 0x17446d78a890d7e) (w 0x108a0adc4190e8a 0x124e30b865d0d5a 0x24944ac88451316 0x1ab617e879b0042)) (q (w 0x1a641ba81470921 0x23544c5866308aa 0x1ccc0ad41478042 0x51a0adc0211be2) (w 0x19442358d0f04c2 0x1ab433386bb148a 0xbf429e815b1322 0x265c78f85fe828f))) (q (q (w 0x24c44288965133a 0x51c4d480210846 0x16047c08f9482b7 0x11541af8b7d05e6) (w 0x265c4a588bd0616 0x7a4399889d11b6 0x7f40f78423045e 0x56c5d58021084a)) (q (w 0x268c2e881470a7a 0xbf40a3898f028e 0x160452d88e4828f 0x1ccc34c81e913c6) (w 0x1afc2e88cf11f72 0x1d1454484031b5e 0x51c2e88df10dae 0x8be010849282b7)))) (q (q (q (w 0x1f8c239850d0919 0x7f43ed87570fa2 0x2df42cd84251b9a 0x8422a86631a42) (w 0x343c6e9430b85fa 0x8bc4c6830b128a 0x24944ac88451316 0x56e29e815b05fa)) (q (w 0x11c4988965045d 0x252a1afc65d0c2e 0x2eac49889650616 0x17444cb835f133a) (w 0x263a249c15b0a7a 0x56e0ad849305fa 0x87c1708ed10c21 0x154c0888ae3113e))) (q (q (w 0x185c32e864108d6 0x267c35386bf0a36 0x37c46d782e719e2 0x124e42b87450ba2) (w 0x51c24982fd1321 0x56c4d1815b1332 0x2cc51f89b8828f 0x150c62e864282b7)) (q (w 0x1cfc39e85b30d4e 0x1d1456189428a1b 0x26144c1830b0602 0x24844c0822f057e) (w 0x108c19681471086 0x199c75946ad8042 0x23643a286bb1b5a 0xafc117830111b6))))))) (q (q (q (q (q (q (w 0xe1446b8821118e 0x3bdc2118d210d5a 0x1a640f781fd061e 0x51c17e80210116) (w 0x16046d9839e8603 0x50460685b31632 0x5321c2c11b0e8a 0x23e433a8a3f0d0a)) (q (w 0x36441aa82670ed6 0x8459a83751f5a 0x215c49a896910aa 0x318c39d46858236) (w 0x3f4342899f0d76 0x237408d831d070a 0xc764c387450a42 0x51c18083859346))) (q (q (w 0xdd418284228603 0x1a640f781fd057e 0x235408d89911316 0x25fc4928959108a) (w 0x51c18082fd0042 0x1a1c4e888ee8603 0xfac4a18de30806 0xb9c35d830b0a36)) (q (w 0x25fc42183010e8a 0x2104117898305fa 0x26140a3892112aa 0xfae0a389871302) (w 0xc0439f85b30911 0xb9a244c74507d6 0x1bb428d8515106a 0x17fc5ec8ceb0cb6)))) (q (q (q (w 0x1aa41cf85b30e72 0x321c58c80290b02 0x1a640f781e90282 0xcb40a38ef7061e) (w 0xc043a280210846 0x1fdc2c080908bff 0x34842d985c7073e 0x50c2ff84888d0b)) (q (w 0xc3c3a286851562 0x51c17e81e903de 0x266434c81410116 0x3064173448987d6) (w 0x26546e9884b0ac2 0x11ac58c85810912 0x1a145588d5b0286 0xc0404581410e8a))) (q (q (w 0x1a640f781e905fa 0x51c1f58999061e 0x1f6a244c2fd1316 0x323457f822f188a) (w 0x2ac46ad8143088e 0x3bdc6908dcd0d0a 0x1a640f481ef061e 0xbf4290808b0282)) (q (w 0xe7c39c84f68bff 0xb9c399889f119e 0x17fc0a08857129a 0x185c2868409028e) (w 0x2bfc18087450a42 0x122432e8b190b02 0x8cc51344f787d6 0x1f7c359845b0c86))))) (q (q (q (q (w 0x24cc405870d0e1e 0x46408a87670eea 0x45630b865d0a42 0x33c41cf82e11da1) (w 0x46642b88cf0e8a 0x50c08a8ceb0841 0xb9c05a811918c6 0x24d442b88f9113e)) (q (w 0x17fc010808b0282 0x10240a38ef7061e 0x197430b850d0806 0x3ec18087450a42) (w 0x12241f584f701fa 0x14844ab8c62822b 0x267c3a286bb0e76 0x51c3a285ff022a))) (q (q (w 0x45624483eb0602 0x263435d8279122d 0x25644228991045e 0x51c2448115124a) (w 0x356a08ac2fd0602 0x1f443f984710b8e 0x2bfc64387db0fbe 0x2ac208cc521191a)) (q (w 0x373408c8143025e 0x1a640f7830f1a42 0x268c17e808b06be 0x51c1f58115132e) (w 0x4be2b18ac0822b 0x8434c81ef0105 0x45449c896d10b2 0x300c2e540838116)))) (q (q (q (w 0x2624185894f1756 0x2d7c6908dcd0232 0x1a6446081ef04b2 0x228417e89930106) (w 0x216411789a10e66 0x4544cd893912da 0xdd446f41198116 0xd9421183050712)) (q (w 0x3d40a18259057e 0x46446081ef03fa 0x844cd80830d32 0x22c49c896d10b2) (w 0x45404589a7022a 0x20e0458115134a 0x45602e825b0079 0xacc0c18f1b1d29))) (q (q (w 0x1d941d583ad0976 0x125c2a9411985e6 0xf0c3fc41478a9e 0x140078857045f) (w 0xf0c45a425b801a 0xc8c3a142e1930e 0x1e8a173c4050756 0xf0c41b422f845e)) (q (w 0x389446e42fd9c16 0x6dc06581b28603 0xc3e36182c28617 0xcca1afc5911ef9) (w 0x3eb418283eb8f62 0x377c45e442186ea 0xeb415e81830913 0x101c24444f78756)))))) (q (q (q (q (q (w 0xf0c3bd84f7080a 0x122607a808304b6 0x154c3a186490dad 0x1a8463444f78ba2) (w 0x13dc4c3831d146e 0x282c05985111bb2 0x540c181a7034a 0xeb412182c1057a)) (q (w 0x96c0a083ab1d06 0xc76041848901ea 0x174436b8df11345 0xc742038139070a) (w 0x43411781410912 0x20c17e819906c2 0x1fe41e1888a845f 0x174460682e0863b))) (q (q (w 0xeaa1c2c0830b66 0x51c45a44899bfe 0x16a42288465161a 0x1740dc803d0b02) (w 0x101c51f813900ee 0xb9c46783c30912 0x2c340a3898689ef 0x16042d4845108ca)) (q (w 0x1dc02e81b9007a 0x12242038a3f0272 0xb9c467831d09ee 0x1d227bc2fd04b6) (w 0x912286c3ab1d06 0x21bc36b807504e6 0x1d42d3830a8a23 0xdd413082450752)))) (q (q (q (w 0x143428882e10236 0x13dc64f80a30272 0x840a082fd045e 0xc041c282e7119e) (w 0x55203ac08304b6 0x14f439d8def0786 0xec4203813d16de 0x41c0c3876501e6)) (q (w 0xc041c280750022 0x20c2f1808b0282 0x4ec2e8848880eb 0x100c54d87650fba) (w 0x50403a838914f6 0x5566ef869e80eb 0xd0c57f89e10fe2 0xbcc25d8755173e))) (q (q (w 0x3e02117c2bb0566 0xaec11784cb16be 0xeb41d58e830306 0x37f408680f504b2) (w 0xe1633982f30332 0x8bc27bc3431839 0x8be17984c50166 0x13414a83451f01)) (q (w 0x1014203822f0092 0xd840868dfd070a 0x19cc179819901ea 0x369c38b422f84b2) (w 0x16042d48cb9173e 0x1ec4f081b90d0e 0x8405988cf0686 0x1415684ca86c3))))) (q (q (q (q (w 0xacc15d80d306c2 0xeb41d58e830306 0x19cc17985e30332 0x34e03a822f04b2) (w 0x2cc46783431f49 0x16a42d384ca855b 0x132c2e68e6686c3 0xea41b081b7010e)) (q (w 0x174436b41b78576 0x3f455b8058870b 0x1dac33a8149029a 0xdd41ab82670be6) (w 0x148408d8b351b22 0x8440883851032 0x132c1488a868a1b 0x3ac28686c10caa))) (q (q (w 0x6dc1d881730316 0x134027884b1042 0x1401f8839105e 0x10142038139055a) (w 0x504117836501a6 0x1d412c867305e6 0x4ec29e81a081a7 0x29ec70a84031536)) (q (w 0x19cc06983670712 0x22c0a080750592 0x18ba03ac5e30332 0x160c22582d505b6) (w 0x134445f89990c8e 0x16cc2ee8d970bd6 0xc742448b6f0032 0x20c1d58a8f0402)))) (q (q (q (w 0xc778850a81a7 0x17bc0d180fd0fca 0x16441af88a91172 0x3ac10080830786) (w 0x19a435d8e388277 0x13f44d1899f129a 0x266416a82db157e 0x2d409d81a1917e)) (q (w 0xaf400a80b3099a 0x3ac06982310582 0x3a0c1d681730306 0x13bc12d87650756) (w 0x80401084290322 0x34e03a8083151e 0xb842a781470ac5 0x16446cb8b0d0b66))) (q (q (w 0x11440418a8f0282 0x1be430d8cba8277 0xb5416d832f0c66 0x4ec49a88bf1332) (w 0x1dc02e803d08a2 0x4e418e8019021a 0x10a40c8814105fa 0x2a3c10080210602)) (q (w 0x391a00cc0b50106 0x61c07983b1061e 0x10640a08019020e 0x342c37d836e8033) (w 0xc3f283051de2 0x3f46c784211676 0xd7c45488b91876 0x10a404183c30b22)))))))) (q (q (q (q (q (q (q (w 0x8c40d082010042 0x101c51f80b50032 0x13bc12d80d3080a 0x8418084290322) (w 0x1d40418a8f0402 0x106404b8d968033 0x139408c405d8592 0x1de0598081022a)) (q (w 0x211c66688ab1c3e 0x3a0c3b282f30332 0xaec15983ad0306 0x1dc65c40978756) (w 0x17442b8d3f0f46 0x60c15982bb012e 0x6641d683ab1d06 0x8041af405d85e6))) (q (q (w 0x194203bc0f5199a 0x98404bc6bb0cce 0x1bd47f2836f131a 0x374438b869f01fa) (w 0xea4185858109d2 0x278460e86870d02 0x211c05980b50686 0x34e2038405124a)) (q (w 0x13c08cc5531085 0x131422881148277 0x3cc3798bbd0a6a 0x1a1c1d48bf90616) (w 0x2cc03d89e1183a 0x1084088811b0276 0x16cc196835f01fa 0x365c2148f551992)))) (q (q (q (w 0x1dc06982010b22 0x66401084ef0322 0x101412c82f30592 0x6647b040d3880e) (w 0x1d5c3f18d0a8323 0x1c0429a845b08aa 0x2ef42b287170de6 0x1a1c1d481910616)) (q (w 0x2d41a189e1183a 0x233446b85910166 0x34c46a8821118e 0x101c202825905e6) (w 0xc145d985c881a7 0x17ac2b283330132 0x27142148581177a 0x30745e587770752))) (q (q (w 0x1edc05a834313c2 0x1e8c05982010f7a 0x215c46e89910796 0x174202840701a6) (w 0x20c010808b04b2 0xb2403a839b0332 0xd9200cc01905e6 0xe2417e87dd04a2)) (q (w 0x100c3b283670332 0x2a3c02ec2010106 0x17423140d38106 0x6406984030332) (w 0xc5d3401980ea 0xf7c39f405d86ae 0x1d604183b9186a 0x30a447286bf1405))))) (q (q (q (q (w 0x1d145af8cf10e76 0x96420c88f70332 0xee44618075186a 0x2bbc14c40758106) (w 0x11d424c849b11ea 0x153c2a9856308d6 0x3f4210811111e6 0x16cc196835f06ee)) (q (w 0x365c2148f550bde 0x1d447882010b22 0xb24010814104b2 0x230c21a88e31046) (w 0x138a03ac0830772 0x2cd44c389a31bde 0x23e446e83550042 0x64311841900ea))) (q (q (w 0x1c341d340d38106 0x1e2c3ef823702f6 0x3f43fa87f30eba 0x163c2c1814f0b92) (w 0x22c7aa8ab70d92 0x64610080210852 0x25a467982c91385 0xd541b7830510aa)) (q (w 0x10a4089819111f2 0x33cc59a836f06e2 0xd5406989910402 0x24d442a88f911ba) (w 0x664010807512d2 0x1d604180190c46 0x44479880510295 0x32941388a531c4e)))) (q (q (q (w 0x9641c4836501ea 0x6403a86230772 0x1a7c4f340d38106 0xae403e807b0686) (w 0x9147138ecd0926 0x233c3d182711a96 0xe244cc8e1506ca 0x188c0cc814104b2)) (q (w 0x215c041801900ea 0x2ba4529407d81a6 0xe241b280f50f46 0x1f44c8820104b2) (w 0x20c03a86230332 0x34ba00cc01901a6 0x1bec3e78539003e 0xc145b6836f061a))) (q (q (w 0x22240f389c30612 0x45c08d888f102e 0x22c0a78149156e 0x8421485e30786) (w 0xe1203ac083078a 0x46c44a807d9be2 0x2adc1f540d38222 0xdd40a68fad060a)) (q (w 0x205c444889d01a6 0x8403a80fd0852 0x1d604183c50786 0x34e44e80d31105) (w 0x7c32d805d1131 0x14dc29c82990e2a 0x98437d835900a2 0x34c1ba83710296)))))) (q (q (q (q (q (w 0x205c444889d068a 0x8444082591106 0x17604183c50786 0x22740f386671629) (w 0xdd433a82671136 0x17407e81431f5a 0x2224010808b00ea 0xf14441888f102e)) (q (w 0x2bba02ec5e30106 0x392444d82990cba 0x11ac2b18b4f1532 0x46c44a85530a9e) (w 0x3f421088990222 0xcb41af8f550b66 0x225c21485911b2e 0x220c12c805d18a2))) (q (q (w 0x205c44480210282 0x20c1e283c31102 0x185c5fe85e480bb 0x226c07882610cba) (w 0x3f447de8a7b06fa 0x100c1d684030712 0xf141e1888100ba 0x1f44c3405d8106)) (q (w 0x1744d181110236 0x237444f8ae30032 0x264203ac01900ba 0x3ec0fa80751efe) (w 0x1d600c805d113e 0x3ec03a83890469 0x6402e889f03ea 0xf141dc888480bb)))) (q (q (q (w 0x23e41db889e80eb 0x20c00c805d00ea 0x1762ec8da88033 0x1f64f3807b0165) (w 0x16a472884151789 0x6c4730818b0306 0x2040868e85119e 0x216c339880704be)) (q (w 0x126c65e40d385e6 0x154c2b18807092e 0x46c4c4854f152e 0x96407e84210222) (w 0x24e442c807706be 0x80421482f30332 0x16cc01085911eaa 0x230406989931b2e))) (q (q (w 0x50420c80830786 0x86045801911be 0x1de0868107100d 0x1dc069c3891ee5) (w 0xf0c46082f30042 0x269c04580190106 0x269a010c08b0032 0x20c01088a1078a)) (q (w 0x269a010c08b0032 0x22c01088fb0772 0xec200cc0190106 0x25d2010c4050586) (w 0x1fe2041c97b0d22 0x9e46b2408b8fba 0x64634d800a8287 0x2840c28b0f1125))))) (q (q (q (q (w 0xf342028407144a 0x642e88a891b5e 0x106c4f241858a7a 0xf0c100842b0662) (w 0x11b43308d528343 0x11dc1308d6512ee 0x202c23e83730d66 0x1dd43b3840f1a5e)) (q (w 0xcc419783d90036 0x10ac2128149029a 0x247441e89510e42 0x644b8811b12f2) (w 0x1bcc631839e8347 0x20c38f87190b02 0x46c6d081a303d2 0xf0c0a0818512e2))) (q (q (w 0x25cc468897b1166 0x17520c2c01912f2 0x1ae448f84790b4e 0x109444981e903b6) (w 0x17446f88cf11622 0xd541e78b3512e2 0x5044bc818511da 0x23444bd88b30786)) (q (w 0x23440d0801912e6 0x22cc48e883d12a2 0x1c620c2c01912f6 0x68e47687050106) (w 0x1cf41be823b0755 0xe240d181b78806 0x644bd88b30786 0x1d144bc4185830a)))) (q (q (q (w 0x25440d0897303b7 0x64459891d107a 0x76e00c81da83cf 0x185c62184810c59) (w 0x19844ba8083029a 0x3ca413083af1282 0x1f5c1be811112ee 0x28c2018a7b1fa2)) (q (w 0x68c1c48e151d9a 0x644bd83c30ada 0x3d044b540838402 0x2b5c6b481bb1e96) (w 0x1a5445841a3879a 0x321438c871b0eea 0x11ec08881a30e0a 0xf347e8837f12ee))) (q (q (w 0x10ac198832f13ca 0x38546d089710abe 0x1d4c10083890106 0x79c46881db12e6) (w 0x22cc4bd83c3030a 0x5044a8883d123a 0x20e39080190832 0x6161eb832f1acd)) (q (w 0x68e22384490a89 0x1aca0ddc7651e65 0xdf20edc4f91d1e 0x198432241e7870e) (w 0x8440a9422f88da 0x8fc1be4235844a 0xc0c16689c2846f 0x1c641d081bd0846))))))) (q (q (q (q (q (q (w 0xef42fd42518e0a 0xab6348871e8523 0x1c6c38288a511e6 0x37346d088b88583) (w 0x229c1de88e0859b 0x22ea170c6231222 0x3d3217ec8b9144e 0x1a4456e43018096)) (q (w 0x1d940c380208607 0x111c3fb8d028043 0x31450b877915ae 0x134c3798701039e) (w 0x1c6c6b985ef1922 0x1046f28d870e3e 0x16645ba8cab060e 0x2b2a020c201078a))) (q (q (w 0x47c623430d8cce 0x59a187c5430a82 0x1a8a093c127020a 0x352218ec4bd0992) (w 0x2d94520433381f6 0xf04215437786fa 0x1f6a1efc1fb0797 0x2fca1f5c71f0b2a)) (q (w 0x98479d440f87de 0x106e1aa836f0742 0x108a210c5bb0a8d 0x1bfc5ad872b1d4a) (w 0x111e67f8892886b 0x3e5a224c59f181d 0xf1c38f44638e02 0x354c76385468913)))) (q (q (q (w 0x115a249c11b173a 0x7fc0a6445781fa 0x1c1437e449780aa 0x132e2cd85348933) (w 0x3392266c59f0e2d 0xf8c5b544d18e16 0x5440768d3489c7 0xdbc0e5812289df)) (q (w 0x88c481412386e6 0x2bca0e5c4430876 0x4ac2a8450d87f2 0xd427384688a23) (w 0x139e2be8b26806b 0x36841788d210fb5 0x1a4334829a8b97 0x17666b6862e8bab))) (q (q (w 0x124e330846d0925 0x20422f2c38d0fb9 0x21e22fdc25f04ae 0x6443c45ff872e) (w 0x191e084862392ee 0xc140608d9d1f3d 0x10941b783a1037a 0xee41e783551d72)) (q (w 0x258442683058e0a 0xd9408588108c93 0x4a478e8eca8ce7 0x3f1476546758722) (w 0x2042342c39104e2 0x19d412a869984ba 0x22ea356c3650212 0x1047ae46b9855a))))) (q (q (q (q (w 0xf3419684268083 0xf1433987dd0d0a 0x24344cf838b03f6 0x1b0608283648ce7) (w 0x2652339c38b0ce6 0x166433982590d72 0x19ce4cf890d078a 0x226c084838b0d59)) (q (w 0x268448686230ce6 0x19cc09289768ce7 0x24a339c90d0bc6 0x24344bb80938032) (w 0x3d044ce46ad9342 0xf145be46b988f6 0x252444d84550b3e 0x3b2c03186b91dde))) (q (q (w 0xe2c3568673131a 0x267c4ca801910f2 0x36c235cc977121a 0x1be61e186d78d22) (w 0x167c44d8f711176 0x252433184550a6a 0x260c29086b90ab6 0x6443c8673131a)) (q (w 0x24344cf899512ee 0x1ae409883848d73 0x1ab44bb801910f2 0xe164868673131a) (w 0x5bc03284791611 0x2bec52482230262 0x1961c2884f070e 0x11e44cf8d050aa5)))) (q (q (q (w 0xf3409880650ab2 0x14344d0838715f6 0x11244bb4065870a 0x19ce11b86988a1b) (w 0x96445d83bd14bd 0x26841f688f5132a 0x1ab64cf838507f2 0x19c097874b0cd9)) (q (w 0x2d2c1388297052a 0x1941c3889b1a1a 0xfdc5c886ad1492 0x143235cc84f070a) (w 0x23d44cf850d877e 0x1c3607a838507da 0xf343868cb70d71 0x26841f688f50e0a))) (q (q (w 0x1ae61c2899f07f2 0xd92386ccf91135 0xe141c386ad0d72 0x1ae658d83848d5b) (w 0x12f4097815505fd 0x29f40c980850586 0x1f743eb8adb0756 0x2fc45c884390452)) (q (w 0x23d2097c37f1f72 0x434018812f0a1a 0x204435c80f51a1a 0x19442787dd04ea) (w 0x1ab43eb81e7133e 0xd92032c385070e 0x5561c283871a1a 0x1ab43eb867300c9)))))) (q (q (q (q (q (w 0x22ea032c385070e 0x143612c89950d22 0x96445d46738e32 0x19ce3828673077a) (w 0x5560aa8cf912ed 0x352c4bb8e9f0e19 0x1941c2867302aa 0x26dc108816682ab)) (q (w 0xe1c094810500d2 0x10f41fb8b908ce7 0x5544cf46ad8886 0x23d41c38e4a82ab) (w 0x1ee235cc38502aa 0xdfc6ee81290d32 0xe1c56d86b904e2 0x55447a83ed00ca))) (q (q (w 0xd3c4ce4065870a 0xe1622e875c82ab 0x2cba34cc1550871 0x1d2c4ce46b98b26) (w 0x10ea387c98d0e1b 0x20c451a433f867e 0x3b0c085815d1496 0x576111821904b2)) (q (w 0x22ec4cf86910911 0x263419d859302ba 0x86411382111136 0x25dc34c8065109e) (w 0x8ae386822a82bb 0x3a6a386c0ad014a 0x267c47a87338e0a 0x1c341108765131a)))) (q (q (q (w 0x97412a88bb1022 0x5744bb869904b2 0x267c34887fc8eab 0x1a643868221131a) (w 0xd9407a815d12ee 0x10bc686470d8eaa 0x22ec11581990356 0x2b43aa83650e1a)) (q (w 0x10ec0ae8699014a 0x1c3622e876c8457 0x263407d85930a76 0x8ac41289531136) (w 0x25dc34c81e9109e 0x5760aa815d10f2 0x1d5c2e483e719bd 0x11843e487770ee6))) (q (q (w 0x2fc08b801f099e 0x2cf42f586b9090e 0x53c0a48a3118d6 0x2652115c59301f6) (w 0x370c45d415d82ba 0x25dc43c89951ee2 0x482230c99f0dfe 0x23d476189f30216)) (q (w 0x1a1c34883bf1176 0x21e44ca8bf90e36 0x25dc2c8815d0862 0x118444d899f0dfe) (w 0x1186637899c8243 0x10cc42781211342 0x2682090c70f02ba 0x1c1437f88f507e6))))) (q (q (q (q (w 0x35344f581668d33 0x42474f84430516 0x1ae609088790432 0x213c4818cf911e9) (w 0x89c0aa84428e1f 0x23d41df8d148eab 0x1d544c681550396 0x48434c86b91136)) (q (w 0x213c43c899f12ee 0x18a429d412182ba 0x2d944ce415597f2 0x11541b7894904c2) (w 0x1c3c29b853b0df6 0x19446c815d079a 0x1ae609080fb0b3e 0x1c3e39584631f4d))) (q (q (w 0x19c39b876f0539 0xff44fd8b911a9a 0x444130870f1342 0x11541b8836f1292) (w 0x260c37d852308b6 0x213c58c85370a76 0x1c3e34c83cd125a 0x213c1fd882508c1)) (q (w 0x1bf4697880288c3 0x118c31283110d62 0x11844d087ff0e56 0x1a641e6892d109a) (w 0x118629a870f01fa 0x23d43488a97106d 0xdbc0888355174e 0x91c5d2846106ea)))) (q (q (q (w 0xf3438780f506ca 0x48435c889b02ba 0x2682230c06511b2 0x1fcc1f985c51556) (w 0xd5c1aa85f311ea 0xdbc08b81130236 0xf34496884d06ea 0x1cac188826a8e1f)) (q (w 0x23d43cf83f31342 0xd5c1ac83550be6 0x1a641e6892d109a 0x17ce2c885890e1e) (w 0x275422e80fd0a71 0xdc430d86190226 0x24b442685f30dfa 0x166c34c83cd12c2))) (q (q (w 0x1d2c69345f38b12 0x372c34888bb133a 0x8842f9852f0a5a 0x5742308591131a) (w 0x226c090806511b2 0x1d2c22141218d72 0x3b0c45d44618442 0x2fe40aa869101ea)) (q (w 0xd3c230898d0b22 0x1ae444d81211352 0x267c4bb815d0d32 0x167c1df8b748243) (w 0x486090899482ab 0x2a220aec59f1809 0x522230c3f30e92 0x1ffa0f5c11703d6))))))))) (q (q (q (q (q (q (q (q (w 0x5d4075452f8d0e 0x1a660c58a3c8be7 0x16542f781ff0ecd 0x16dc2df85070fb2) (w 0x286235cc6b11016 0xb406d470f8e16 0x1c0c2c28716805b 0x4861c981208e6f)) (q (w 0x236447a8649133d 0x1926090890d00ca 0x360a3aac5910e3d 0x1c043818b7d08b6) (w 0x26544bb85911a2a 0x23644b0892d109a 0x1dde090890d00ca 0x21e4760858d1291))) (q (q (w 0x24344ca89770032 0x350c014477b8242 0x1ddc3bd88bb12ee 0x23644b0892d109a) (w 0xa6090890d00ca 0x21e42028ed505d9 0x643b281871342 0xd944bb85fb024a)) (q (w 0xf0c44d88bb0c8e 0x24344278029078a 0xa62f186490242 0x243401480190bfd) (w 0xdc2014c9770242 0xa44ce4065879a 0x3d428683648053 0x21e41cb8c0f0e3e)))) (q (q (q (w 0xf144bb80190b3e 0x2432092c121121a 0x13f2176c1210c46 0x252445d850d8d22) (w 0x91c3268f71132a 0x49444d8029131a 0x191c534897705da 0x49444d8121121a)) (q (w 0x26c2014c99f05da 0x2b1476541218a42 0x379c3b841258e8e 0x1464052866b0dda) (w 0x17ee1a78dce85db 0x10f422183531205 0x2094481833e8bff 0x179219fc5ff043a))) (q (q (w 0xd1c48145e587da 0x2e32311c443087a 0xe6414f46478ab2 0x5644db464980d2) (w 0x15640b8464d8422 0x1dde10c839900d2 0xeaa3bdc0631d95 0xca4365479b87da)) (q (w 0x1ea604283ac8f3b 0x2dbc1d547ad8022 0x1eb639e873f0f5a 0x2082163c015058d) (w 0x1d2c429456d8ada 0x4241cb83008f63 0x1ece05480a1045a 0x16cc58c854d1085))))) (q (q (q (q (w 0x4244078a0f0b26 0x20b43d9816901ea 0x22ac02780490096 0x3c0068005103a) (w 0x2c645e685ea82d3 0x203c2c9804f0096 0xc040f4821901ea 0x12c0b4839502de)) (q (w 0x1440e88ab0092 0x5220b4c00f001a 0x2c1a180c11703e2 0x215a3d9cc0d0236) (w 0x2a40508a250b22 0x1400688ab0156 0x1d1c42947b5801e 0x3460685bb100e))) (q (q (w 0x20a42b6800f000a 0x1eec1e447b78032 0x1d744e68fd70f77 0xd5c1aa8a9f0e2e) (w 0x20bc41c803f0dea 0x215c3db8c230ada 0x642da80f701fa 0x16ec40383331632)) (q (w 0x14006856d181a 0x1400688ab001e 0x3c0b48acd0f6a 0x1ed66f2880e82d3) (w 0x2ac05481691449 0x7fc2f741698142 0x5a46e088428f6f 0x2afc013862c82d3)))) (q (q (q (w 0x1f0e51a87f88f7b 0x157e0b4853d0abd 0x3e323e2c34f10a5 0x1f1414a829d0cd6) (w 0x134024800d0726 0x3445582011052 0x1f160078acd000a 0x1f163e2856302d1)) (q (w 0x215c6ca85b30275 0x20743e2855f0096 0x3c002800d1156 0x4241ca81668abf) (w 0x1f1610c80490096 0x14dc29a80251a6d 0xfc37d835706b2 0x96a3e3c56d105e))) (q (q (w 0x1e0c048825b9ee2 0x50441c80df0202 0x14006800f101e 0x96c607409190ae) (w 0x34007880f0122 0x24642b8591000a 0x40629d845d1095 0x203c2af825b16f9)) (q (w 0x215c40e882d0b22 0x3c002800d1156 0x24401281008f07 0x5043e383710f06) (w 0x215c40e85910abe 0x1400688ab105a 0x333a048c56d001e 0x2c345be8843083a)))))) (q (q (q (q (q (w 0x20742c8804f0096 0x3c002800d1156 0x157c12d880e8203 0x3c0068005105a) (w 0x285c20f8f2a84b7 0x1c7c38084d71b06 0x40412d8d151a42 0x20b404883d707b2)) (q (w 0x15b44178839007e 0x22ac40e88570b22 0x1f140078005001a 0x34002855f101e) (w 0xf1c3e14091801e 0x164c02680490e36 0x1440e80911156 0x164c5bd800f001a))) (q (q (w 0x1440e88ab0122 0x40642b800f001a 0x20b45868ab31085 0x164c027804b0202) (w 0x1440e88ab0122 0x462080c00f001a 0x466027804b0a42 0x3d412dc39702cd)) (q (w 0x283c2d981190a6e 0x124025882d045a 0x6642af80a90142 0x207445580910b26) (w 0x466007800d000a 0x196c3178691106d 0x16d425280f90896 0x117409d88351632)))) (q (q (q (w 0x140c26785b308aa 0x215c2f785eb1096 0x59c1b281e9048e 0x12441c803f0096) (w 0x20740488593009e 0x157c1ca810108a2 0x1400688ab0232 0x2c0c425403f801e)) (q (w 0x2c644218559106a 0x157c0b4803f01ea 0x22ac40e80910b26 0xfe0078005001a) (w 0x287c07a8aff1069 0x12c113839502ce 0x215a048c03f0092 0x24442541018f12))) (q (q (w 0x194a048c101102a 0x145425241018d6a 0x213a08cc04f0092 0x46441a8d910202) (w 0x1362b6804f009a 0x1eea080c4551095 0x19ac41a41198eba 0x214c228804d0202)) (q (w 0x2b342c08361161a 0x14006880f0f8a 0x13601f8091001e 0x14f401f839f10a5) (w 0x3c5668c0d0b66 0x13411087b10ada 0x3c048880f0f8a 0x13601f8005001a))))) (q (q (q (q (w 0x3c0258c9b1501 0x34ea048c8150092 0x167c4298b7d0a2a 0x156c048880f078a) (w 0x1240078005001a 0x24600c8815009e 0xf142cf810116f9 0x24601f8091106a)) (q (w 0x203c64d821b04b5 0xfc024804b0122 0x1344168019102a 0x215c007800d000a) (w 0x24667c8856809b 0x155c113839502dd 0x215a024c0490096 0x13c0258e8113ee))) (q (q (w 0x4041e687a88203 0x118442d80fb0276 0x340cc809116e6 0x2ac05480a10096) (w 0x1344218049159a 0x10f2024c00f007e 0x1d2c21640918726 0x174409d410190a6)) (q (w 0x14025800d100e 0x4020b4c843001e 0xd9c05580a9082e 0x242080c7210ada) (w 0x215c2d985f51376 0x4041cd813b1b82 0x203c11081690e42 0x12c00688290092)))) (q (q (q (w 0xfc050800f000a 0x215a002c04d1086 0x174442d83db16b6 0x20542ab854d0b66) (w 0x13442180050032 0xfc2b6804f0096 0x28405580a9144a 0x362c485ac800b)) (q (w 0xa2007c3f30e79 0x18dc23c403f936a 0x12e31b866c8093 0x11ea026c6370d95) (w 0x1aec014404f8c6e 0x28631b89a88123 0xa2054c6370d89 0x195401440ab8c9e))) (q (q (w 0x4ee32880288203 0x9fa0b4c6530051 0x18dc363425b8c6e 0xd8631b883084ff) (w 0xa21cfc6650051 0x199c014441d8cd2 0x9e613c8028883f 0xa2216c6b50051)) (q (w 0x11d401444618d7a 0x9ce139802888eb 0xa213bc2770051 0x2ec40144479940e) (w 0x157e2d8802888f7 0xa22b6cb670051 0x36b401445b197a2 0x193e60180288beb))))))) (q (q (q (q (q (q (w 0xa2328cb3f0051 0x2e6401446539586 0x195e32b80288cab 0xa2332ca990051) (w 0x3adc0144667922e 0x129e25380288cd3 0xa2336cde30051 0x271c01446b59d9e)) (q (w 0x1af677180288d77 0xa2362c6371b3d 0x39c401446c7977e 0x58631b81608d97) (w 0xa23c1ceeb0051 0x2c8401447a99076 0x1eee7e880288f63 0xa23e1cdc70051))) (q (q (w 0x2d8401447c59c72 0x1f2656880288f8f 0xa231ec63d0051 0x18dc3b741438286) (w 0xbf631b82fc8edf 0xa204bc0970051 0x1754014430d861a 0x4be31b812e8053)) (q (w 0xbb22eac6371001 0x18dc3ce42ed8c6e 0x1e7659e871c8c6f 0x1f4e35f83fb0e81) (w 0x368a398c5b30e61 0x20723f2c66b0a32 0x31f42f547e98032 0x3a8c46247eb8b7e)))) (q (q (q (w 0x144a98bc28ff3 0x20262cc871e9003 0x3a82405c59f0e3d 0x143c682b31f02) (w 0x2ef45c384ed0d42 0xfcc73e8ad30d32 0x21ec1ca83648d33 0x1bcc6e88c4d01ea)) (q (w 0x227435082ef17f2 0x1a1c4c785910d32 0xbbe4d18ad312f2 0x1a8417582b31001) (w 0xbae4878ad305de 0x2ca177c0051721 0x1448140b3800a 0x2006002893e8d33))) (q (q (w 0xce2408c00512bd 0x144b74339800a 0x207e00288fe902b 0x28fa410c00513f5) (w 0x145204823800a 0x20ae0028a469053 0x24ba417c0051491 0x1425d4831800a)) (q (w 0x131e00284c68977 0x131241ac005149d 0x1422644c5800a 0x20e60028a6a889b) (w 0x29e241dc005124d 0x145454841800a 0x211e0028aa89087 0x2092425c005158d))))) (q (q (q (q (w 0x143294825800a 0x21360028b308ca7 0x2d62427c0051695 0x1432a4853800a) (w 0x215e0028bb88cab 0x2fa242dc00515a9 0x1462f486d800a 0x21e60028c6e90df)) (q (w 0x29a447c0051939 0x1452840a7800a 0x1ad600286b49123 0x3b32108c0050421) (w 0x14363489b800a 0x22ae0028f2e8d8f 0xeba457c0051bbd 0x1413643af800a))) (q (q (w 0x1f6002807c84db 0x72a0adc00502b5 0x1470441cb800a 0xdde00283769163) (w 0x8d245dc0051da9 0x140974235800a 0x19ce0028672825f 0xcfa2ffc0050bfd)) (q (w 0x14311433f800a 0x1936002864c8c47 0x23da002c0050d59 0x232421c42eb85d6) (w 0x1a82356c6990166 0xbcc7a946a18592 0x2e12463c011056e 0xaf415a48cd869a)))) (q (q (q (w 0x75406a80b2856b 0x268a15ec43d0632 0x46c550431996ee 0x236609680b2919f) (w 0xbba471c3910f61 0x239621c83ad0306 0xe64218838305dd 0xa24636836e91d3)) (q (w 0xd4c417428984c2 0xe3e1c7843d0886 0x1102092c3f90249 0x18c41748f5905e) (w 0xfd410848ff8f62 0xe641a7838f0876 0x196c32e85b0871f 0x243634c83ac9207))) (q (q (w 0xfc1c0805118a5 0x20a4206491784f2 0x3640f288230636 0x36639e873b0dce) (w 0x216a18dc21102dd 0xfb456d843d0676 0x24ec20b440d9bda 0x248620f81689233)) (q (w 0x11ac35382610c7e 0xf6c5ce8d3106ea 0x24439d49278236 0x144623a8510925b) (w 0x2d4a497c0910e79 0xc4c35949338732 0x2d9441787b0927f 0x207a4a4c279071a)))))) (q (q (q (q (q (w 0x1a423b481f904a 0x50e1c881430d6a 0x25ca4a9ca5f1315 0x1a4408488971016) (w 0xdfa4aac991116e 0x255e1c58e65105e 0x23c24aac98b12aa 0x26444aa83bd14ea)) (q (w 0x3a7a4aac38b116e 0x256e4aa81291e66 0xf1c4b9815d1315 0x22dc4c8895b112e) (w 0x258656f879a92bf 0x23c44c983ed0cb2 0x256c4af87050dfe 0x26444aa8129025a))) (q (q (w 0x132475f49558716 0xa7a4adcd3d0476 0x2cc799895f80c6 0x1d4c36a86d90d7e) (w 0x2a54247873f0e86 0x2bcc094812d12b6 0x23c42018a7b0cb2 0xe2c4c8870502a6)) (q (w 0x29744c5448f92aa 0x255448488b70786 0x392247c48f1322 0x2a8455c8d2105e2) (w 0xd541de83e302aa 0x254c4c946d98dfe 0x254e45b8991078e 0x264c4aaca5f116d)))) (q (q (q (w 0x6ca4adc98b1322 0x23c40c384ff0d86 0x424799895b077a 0x254c44b8aa51d3e) (w 0x22dc4c881530832 0xfcc0dd8e9e82a7 0x2a3c47888971212 0x22dc4c883bd078e)) (q (w 0x168406641bb82a6 0x254e38f89908d87 0x20824adc34f0395 0x25ae43c843b0446) (w 0xdbc44b83cd0ec9 0x25c4b982610b3e 0xd941238f33157e 0x1bd41cb898f1322))) (q (q (w 0x1c644c8870511e2 0x123c46a899112a6 0x1c8a0a9c1bb02a6 0xd5424c448f8446) (w 0x262c34881528933 0x25120a9c8b71322 0x6ec4a9472395fa 0x25cc08488970b3e)) (q (w 0x264445b869102a6 0x43c58d41539316 0x25a0ddc0090022 0x25544c8409784e6) (w 0x9cc20f8bb692a7 0x207c3d6495584aa 0xd923d6c7471bd6 0xe4c55f881f848e))))) (q (q (q (q (w 0x264445b898b0d22 0x1ffc32a899292df 0x117422d844b0b12 0x18d431780dd128a) (w 0x2c6c1238f3309fa 0x1a444b98959108a 0x25bc4c888b71316 0x1ffa4acc98f069e)) (q (w 0x264c41281870c06 0xf1c4788655112e 0x264445b8691077a 0x25bc4c7856d069e) (w 0x262c4ac8663128a 0x194a301cb1b1e66 0x180c38c46538e8e 0x251432989930dfe))) (q (q (w 0xd3c2b689590cc6 0x22dc4c58691131e 0x1e72301c96f1322 0x2eda329c3c70b3e) (w 0x1a44329465584c2 0x264c41288788f3b 0x225c666895304de 0x3d44b9898f0f3a)) (q (w 0x22dc1de83930c06 0x1b144a249539322 0x263c4b98bb70cd6 0x262c4c888b70d22) (w 0x262c34889531d52 0x20c2362c8b71322 0x39345db824304de 0x33344a282470cd6)))) (q (q (q (w 0x194c5c9862f112e 0x1a4432e861711e2 0x22dc1c9898b0d8a 0x3d44b9898f1322) (w 0x1e744c5426f8c06 0x264445b8955199a 0x180c07a8973131e 0x644b9426f84de)) (q (w 0x21d413789090c07 0x19ac6f0415382a6 0x1b160948a7a84df 0x25cc44b8dbf1289) (w 0x26447b88ef50b1a 0x263c301887502a6 0xc2c40081b28c07 0x20c67b881528f3b))) (q (q (w 0x10be41281ab085d 0x208446a8e8b1325 0x91403d826104e2 0x3334217843905ea) (w 0xe4c12c8ec30332 0x54c30189090682 0x14ec38a8dca916f 0x106c1d3841108ba)) (q (w 0x294c46a83550226 0x52c00681bf0222 0xa5c028865b029e 0x22dc1508243146a) (w 0x262c2178439079a 0x3d466689730462 0x211412c8ec30726 0x24240cc8341124a)))))))) (q (q (q (q (q (q (w 0x20c443a81530c06 0x3b0a028c9910e0a 0x23c41798153199a 0x180c484819900a2) (w 0x12f434f405182a6 0x3bc21d81930dba 0x1ffc4c98a3d07e6 0xbfc17a86870576)) (q (w 0x3b0c06880cb14ae 0x14444b89730b3e 0x103c35680a31322 0x54c1a0839304b2) (w 0x1c8a208c6031212 0x10e41f9874d115e 0x1ab405184110886 0x25cc207898b0b3e))) (q (q (w 0x964761839301ea 0x14444b83411322 0x1046301890902a6 0x14444b81551321) (w 0x25cc4c9841111e2 0x1c8e1a089de8837 0x180c48487471042 0x25aa418c41b02a6)) (q (w 0x3022422c7470682 0x212c0dd88758196 0x1440a98341108a 0x180c48487470822) (w 0xe4c41880a50836 0x1af2028c6031212 0x142208c7711cea 0x1464c7815304b2)))) (q (q (q (w 0x26da01fc8ff007d 0x54e108827515e2 0xcd61a183350165 0xe5420dc74712d5) (w 0x20e41f7843a8c07 0x1af6311820d104a 0x3ae2418c39518e1 0x1c9c2f548458772)) (q (w 0x18f61f1863c9097 0x36021f5cdcd07d5 0x225e2f785eb018a 0x13e627a84f90c81) (w 0x332a45bc34f1265 0x198c5fb48d58b22 0x40623a810091e3 0x142110c22100a1))) (q (q (w 0x17f402847498e92 0x1d2e3a580508bfb 0x14210fc21f00a1 0x1d14028421b8436) (w 0x16a62d480508e8b 0x142287c50f00a1 0x173402845d18ba2 0x173e2e780508b9b)) (q (w 0x1422e9c5d300a1 0x145402845f18be2 0x145e28b80508a2b 0x142302c60500a1) (w 0x146c02845f98bf2 0x181e30380508a37 0x142300c60100a1 0x1554028455b8ab6))))) (q (q (q (q (w 0x155e2ab80508aab 0x142304c60900a1 0x89c02845f78bee 0x169e2d38050844f) (w 0x14210ac21500a1 0x83c02842138426 0x8a61148050841f 0x142112c22500a1)) (q (w 0x182c02846158c2a 0x183e30780508c17 0x142308c61100a1 0x184c028460d8c1a) (w 0x17762f185dc80a3 0x147a2efc5e30bbd 0x178c28e451f8bc6 0x184e2f187528a3b))) (q (q (w 0x8b22d5c5e30b55 0x178c2b1422d8bc6 0x15762f1855c8ac7 0x1d323a8c5e30ea1) (w 0x29411a45e38bc6 0x1d363a387d2846b 0x2332002c38d0009 0x156428842238446)) (q (w 0x123e1cc848e8a23 0x9b23a9c66b116d 0xfcc3d6426d8146 0xfe1cc803e8f5b) (w 0x258a0a9c39902a5 0x1c142d14045808a 0x8ae0fb822a8b47 0x1bb23e9c3b904a1)))) (q (q (q (w 0x22de059881108c2 0x23c2080c2730201 0x2242466c4f509e6 0x145437748ff870e) (w 0x9740858b1a9213 0x24ce2ba896c924b 0x13e632e861709f1 0x2516376828702d1)) (q (w 0x15d44b6874512c9 0x25a446a89508aeb 0x12822bac57511ab 0x25424a9c4750aaa) (w 0x211a466c95d119a 0x24cc2ba847b0bea 0x14522bac8cd127a 0x24f22bac57511aa))) (q (q (w 0x13d4279857511e2 0x13ce4b2895d12a2 0x20bc17780670529 0x95413887dd1c4e) (w 0x8a402844f58712 0x13e427945758a2e 0x27404d8095198a 0x25625984b1095a)) (q (w 0x203204dc2150165 0x304c068829f04ba 0x226c047834d132e 0x79c13883931c2a) (w 0x27632d865d1302 0x268c256c3930bf5 0x14ec26b87de8963 0x1f3c7b6800d1ba2)))))) (q (q (q (w 0x38fc025847d08de 0x23c32280171f1a 0x261430b84631136 0x12c42c88cc9132e) (w 0x98413883931c2a 0x254256809d03ce 0x1a4476188a2813b 0x164c52c871f01ea)) (q (w 0x12b60d6888311ae 0x1e34077802b107d 0xf1c4518ec3146a 0x28f45698361095a) (w 0x6b44418cf91186 0x10ea04ec09d11ba 0x2752256c747069e 0x17bc30f80dd099e))) (q (q (w 0x7a4321866f098e 0x1d0c21c86a704fe 0x941b2825d0502 0x14d42d985b501ea) (w 0x3bdc55881a31682 0x9c408882610142 0xe4c6688e1503ce 0x254290853d0b22)) (q (w 0x236c1fc809d11b6 0x2741c984ac813b 0x35141df871a813b 0xfcc0d688831186) (w 0x2762c8809d07f2 0x68e2e885570a95 0x6b642f8019114d 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,19948899503771746941583364),(2,140750441865376),(5,128657491853445),(6,68725584338964),(7,1153061708312879291),(9,128657491853459),(10,128657491853475),(11,131952268165252),(12,5704785945),(16,77077654918926805148868755),(20,7416419871233148133478),(22,62870636617056572025176197),(23,13691822217),(26,1613965),(31,8892199938873212739686),(32,563003284097572889),(33,212949262803023434589264822288),(34,19949268479188367631859716),(35,57181517660167),(36,13423403111),(37,131957033336935),(38,1144045712696524903),(39,14362927207),(40,9445732883617782431840),(43,1188963496839159812),(44,1188989885118226436),(46,1148538865956675741),(50,105007051849750),(53,900803498022609028),(58,837755300987019325),(59,1144003376331268222),(62,584378427566128470182600097949),(65,140199275798553),(66,122606016749714),(69,57430765657767310521303084),(71,118210252169363),(72,140203907735654),(73,8523522113),(74,79),(75,140203907113062),(77,869290396399829088),(78,77076142006651646554841142),(79,14942214005766452543494),(80,16106987623),(83,1153027620029792413),(84,1144046262788374631),(85,130857454583910),(87,436884901942714397),(88,8523358232),(89,11678236816),(102,563000536124063789),(105,12282339476),(108,77380661380312226972106944),(114,1360493835177742709519972781489244339184042007),(117,382836206641291283),(128,1044953324540158054),(138,7231902881003271716997),(140,10967429190486405499030962800263479300),(144,454914145738465353),(145,84023517550922875531362322),(146,1148550409084133529),(147,6789122482486937542792),(151,2397592838402263118313767516814256214142713959),(153,824246153520513171),(156,819742003801809042),(157,130857454321766),(158,963870386419859607),(159,1004420376862843026),(161,77077913294947074067079270),(163,999917328266731670),(169,7121267467951726141593),(170,572025877857525789),(173,9445881516147971702928),(174,37783433323421442475663389),(176,128106460422247),(178,572010485097603104),(180,1071984267951915110),(191,10404346509174138716187),(194,562985691240587309),(200,8892398116500149739653),(208,2535541384400568912233950777384966),(209,1148536115768270944),(214,864785696656367660),(219,9445881486460956631212),(221,869284898976006296),(222,4501298320950218342431),(229,9445602263284059603097),(237,38085258972452033805811718),(243,106115624263846),(245,247715023881969684),(258,1582186419313723367543556622385158),(259,8892253976569975120005),(260,1947304459941199242945950717706246),(263,88521357631584),(264,106114550341785),(265,88521357598816),(266,106113677910112),(269,88521223381088),(271,88521223315552),(272,106113677893728),(273,936854835633987724),(274,88520954880096),(275,106113677860960),(276,106113677795424),(277,16617317553994381932070272602103554054),(278,7084274890716363227233),(279,463924643527991334),(282,139648782508177),(283,855785096552423587),(285,131403183644839),(286,1004350551364132889),(295,1393944955634238029669111417706056277599240196),(296,2535494338749919557567571338330118),(301,819750800901554279),(308,1324087980348203042),(309,1324114368627269666),(310,8892267502762154139788),(311,8892235968219987607705),(313,11208515686),(315,11745419366),(316,12282290278),(318,170157302175528129783450955514526300479494),(324,58337164802508911337201714),(328,68726255214637),(329,109961968525449),(342,563005484933021741),(346,102816082591907),(350,77378373754333815217905815),(351,20771236167982662500072394989102039046),(352,837764097080262716),(354,563001636575420442),(355,8634058123377506631851),(357,999917878961954963),(358,94566389473340),(368,105565599924285),(371,140202632241327),(372,129754184655018),(373,1148549862280134714),(374,77380624486803734560645223),(375,12953460894),(376,562996687833366573),(377,102815948365981),(382,774675765320319012),(384,436879402505281556),(385,4612154448317998538788),(386,37782695350064707480772614),(389,990878240020267153),(390,140203907276902),(391,252568180981081323446043262992),(396,16107020333),(397,65289115531160426537730184),(398,15906594988),(409,3579060210200169652249),(410,11879686302),(412,132503030833310),(415,9445818439364909662365),(431,4612122914322634711060),(432,100067035111527),(443,9408924955615335735462),(449,7010591510957521100953),(450,982954919705794484847643869190),(455,1153054008711504025),(463,132506789159014),(471,1085478023397146782),(485,292760367078309917),(495,436884901204434973),(496,265742617940320278),(498,69825498406943),(501,8032143720700606641748360450031676),(511,17282012691426659095524608977703845892),(518,1153027620029792439),(519,106115422871725),(520,633902378027351097178099327012),(525,9408924951217289167001),(526,15638012006),(527,16175145062),(528,572010484829044758),(534,132507192090726),(535,477898054283531959258146119829),(538,38388006918186353922916412),(547,89070441758748),(548,562996686692261908),(549,250093812170447533423001124868),(550,108312768168068),(551,109412279795844),(555,414377899861417989),(559,11953868503918762827780),(560,132507191599206),(561,68726658211932),(562,13691846853),(563,13423386756),(564,13691822212),(567,179226167279687),(568,179227241021511),(569,179227241136199),(570,118210990497894),(571,14362935495),(572,127556637876326),(573,77380661380295731948421222),(577,828752497564360772),(578,34636696854548),(580,563009333223596061),(581,995408225913012252),(583,972883632652976273),(585,77380660758732454326886425),(587,436889297707253777),(588,563003834994483255),(590,314468205850267247214774861862),(595,968384433957838950),(603,14942340130748496445506),(604,3726467505962992566307),(605,112710814679172),(608,828762947891437715),(609,572010484829167638),(610,120407396073604),(611,129203489095812),(613,562996688169050180),(614,563017030879059997),(616,69826370822199),(625,972895725535322167),(627,122608030015634),(631,100066363891861),(632,572025878662717469),(634,110513872101539),(635,779216205030596753),(637,7121298997547969519769),(638,486444290798067748),(639,8633945524040033935514),(640,563009332217085981),(643,18445188629502782599727253331441336326),(645,1513254010118275088),(646,4612140928723895820324),(647,132505178579040),(648,968384431072108646),(649,9445818464105129156753),(650,132505178546272),(651,114912455172192),(653,132505178087520),(654,941364485729419361),(655,1080978823225409633),(659,262469585527588075253608267780),(663,130300651741276),(682,119311441666144),(683,119311441272928),(685,119310501748832),(686,119311374549089),(687,140203303231590),(689,119310434631777),(694,16174669926),(698,77379443782593027605930080),(699,29319587342380859885043732),(710,132504641446041),(721,304562267020172108314779549716),(723,121510732996704),(724,121509793472608),(725,121510666272865),(726,50583642480660),(727,121510666272797),(728,77077913394053206253109350),(738,12913153249393756520478),(739,12913288357932669026334),(740,12913288357382577635358),(741,119688268210715569393467437),(742,140202699612256),(743,122610244640864),(744,140202699579488),(745,140202699120736),(746,1144045712696500327),(748,4612172464368527310884),(750,1004422578033639521),(751,1144036915529629793),(752,1144036915530088606),(753,141304291786849),(754,106115422937251),(760,122610379268192),(761,3136212235147154759699),(762,1153061708513927270),(763,122610110439520),(764,122609573568608),(766,141302077005920),(767,9445818439364909662368),(768,121510061940832),(769,1148550409084076185),(770,141301808504928),(771,119311038685280),(772,141301808111712),(773,9445732885817342951520),(774,8191345279406278180960),(775,9445732885817342558304),(776,9445732885816805687392),(777,141303351869537),(778,9445723876418527690848),(784,104465886814355),(785,9445602263284059578528),(795,1144045712696664167),(798,8559861274430962884663),(803,64987179224166896868991112),(804,8560194579841018003609),(805,128106528039079),(806,977387234293719193),(807,1085496717242605670),(808,1071984269093052518),(809,4612172453919408234516),(810,1085495066498465831),(811,1071974922304405606),(812,1148520721666203814),(818,999917328266346598),(819,130856246362214),(820,100615582826598),(822,77380661380311125581176934),(825,905329640255725715),(826,9408663722645611774099),(834,9408663733091710558361),(843,269902968788186869195566759980),(844,106115691405456),(848,16108068909),(850,572025878663045180),(852,309516143314038320874230612012),(854,7121285486749087547536),(856,1648378493627318318),(857,1648386740300103726),(858,8892159406475358306406),(860,1416267479735343668222032581798070109390184454),(861,9445818464107209531494),(862,9445602263284059578525),(864,101166076862611),(865,562992288645881885),(866,9408681751889541537939),(867,869295345275969638),(868,53332622581777),(869,9371810782839770996838),(875,4612154448318535532589),(876,314474552046647356575489384493),(881,990887036314665093),(892,4612154448318535573549),(902,250093207781356223753292554260),(903,69825297080375),(913,140750441922733),(916,21103969149531304465220683371974770718),(920,1004372544080166974),(921,563003285439995949),(923,68726725288027),(930,141304358903904),(932,141304358510688),(933,141303418986592),(934,1148550411030372527),(935,131949918855233),(936,141304291393633),(937,1085478024068251801),(938,563009333559468092),(939,14352044320389790793794),(940,14499438098204019703812),(941,8892393588158423605381),(942,14647012050793696116740),(943,14794586003383372529668),(944,14794766178158820032578),(945,14610172612439680614406),(946,104466155282579),(947,15089787958356128956422),(950,29319845709387882234544132),(951,1049460773397643367),(952,9445818463005349118097),(953,14351918195407746891782),(954,14462598659850004201478),(955,7933005281333618090132),(956,14794640053176776130566),(957,140200014717065),(958,121504424362044),(959,3219773),(960,14646840908510499323908),(961,132504440201318),(963,3252503),(964,562997787881611289),(965,3219739),(966,104466155413667),(968,3350811),(969,463922444504809545),(970,68725584339012),(972,3252517),(973,106115422937258),(974,990894732896059540),(976,3252519),(977,89070442086428),(979,3350823),(980,574459794941176400487140368452),(982,1148550409084166316),(983,495231632795855984555747049604),(984,104465954168934),(985,29319882611912367979831316),(986,48967251736141600708632635),(987,436899746758729745),(988,855786745819857049),(989,12752183398),(990,3984965150914137309189),(992,3350845),(993,12282151014),(994,130857454297190),(995,574464024742419781414476505113),(996,1085496718383431782),(997,3219805),(998,3252549),(1000,3252551),(1001,309508586273183539191775100934),(1003,968378385838825619),(1004,33551602663466231138893870),(1005,14610298737421724516418),(1006,104465954168995),(1007,14499618272979467206722),(1008,15053020595190753755202),(1010,1085478024404041873),(1012,729663412841750553),(1013,572024229395660831),(1016,900808995714924616),(1020,100059853537308),(1022,563009333559468052),(1023,69827377856604),(1024,102815142985872),(1027,1144003375592931454),(1028,563009333559263261),(1029,563009332753956893),(1030,89070240825444),(1031,729668911339962396),(1032,132504104607902),(1034,104465886814352),(1036,963859390498111574),(1038,89070240825428),(1039,12349243429),(1040,140200686117008),(1041,140200551866512),(1042,106114550341789),(1044,140200551833744),(1045,12819243169),(1046,864780198695960640),(1047,106115691372688),(1048,106114483167365),(1050,70125667436400930001584260),(1051,11074158636),(1052,106114751766686),(1053,986391133604241540),(1055,819744202422255670),(1056,9445602261634725028000),(1057,1153054008711504032),(1058,562985691509088304),(1059,16174686366),(1061,4685972947613352714272),(1062,77378373727311667429384349),(1063,140750441865373),(1065,7932969247590541803664),(1067,1153027620231119005),(1069,97318457319579),(1076,729666712316706840),(1078,7121298997547969659037),(1079,4787126566934298380170235278000285),(1082,4888521281373823042827791006703761),(1084,1148550409084141728),(1093,89070240825468),(1095,9445881489759491457181),(1096,1153061705292906679),(1099,17614238565688953697295518918458474502),(1101,9408807852679108083856),(1109,8892235968220457369758),(1111,8892235968219853389982),(1112,108312969625746),(1115,633898146454972587193329123430),(1117,95668317429913),(1123,119859318202531),(1124,12550676639),(1127,572004985391734809),(1132,824254399589310608),(1137,104465886814310),(1138,7121298999197773856925),(1140,9482495749231985606809),(1141,123616244075262640916799494),(1146,77378373727311667630702736),(1151,140754602696887),(1153,77077913394031764634935397),(1156,77380144848956864083656800),(1158,106115422699664),(1163,72844569857856028568395796),(1164,628939735693073067554356052115),(1165,65893984305373307922112576),(1167,128657491853396),(1168,1085498365368909926),(1169,8043699253277296517204),(1170,12953264261),(1171,8891902648513798266905),(1173,436884902143959069),(1174,1153061708514443366),(1175,1153061708514181222),(1179,7674638256168252833925),(1181,120409074008211),(1183,1648386740300103743),(1186,633898146676441610717922140262),(1188,1085478024068391014),(1193,70125630574459423805980768),(1194,132504104493158),(1195,869295343665332372),(1197,9445818439364909662361),(1199,8560118009300698472593),(1200,3914975527243735186352128511934610),(1203,828762947555868816),(1237,423386197889835030),(1238,436896996973273119),(1243,106115154436246),(1247,71333670855769177309012108),(1248,129754184654988),(1249,23575861470594266571079686),(1252,563017030878896187),(1253,68726725025851),(1254,15089733908562725355524),(1256,68726724984891),(1257,9445602261634255102097),(1258,2150158270771006118228631549427716),(1262,436884902144081949),(1266,436884902144081945),(1267,71335257271255916770336908),(1268,8892375579807764914321),(1270,9445818439365110898848),(1271,71636086715060426458071173),(1272,563003286043754525),(1273,1062952328209211555),(1274,23576710020813959689478148),(1275,562996688168656916),(1276,562997787881611284),(1278,563017029335392285),(1279,7379562389336584855597),(1280,9445881489759692783776),(1282,999920078253711519),(1285,100065961246871),(1286,436900847075991581),(1287,436900846606229533),(1288,14462706768784740909078),(1289,963871487609299096),(1291,2150158270771006118235229424582662),(1294,9445818464106941382849),(1296,837758600931737658),(1297,109962236936264),(1299,56631627382820),(1302,11073781804),(1303,97318390136856),(1304,436895897662758932),(1305,11878793260),(1306,106114483273864),(1307,47834460618772),(1309,102258675392541),(1310,140200686084250),(1313,1044941228704391304),(1318,72845197015620544632070284),(1321,101167352012950),(1322,144295842289536806560234485352461299458054),(1323,127556302250120),(1324,563003285440004116),(1326,563017030409093165),(1327,572025878931275821),(1328,563017030140657693),(1329,900814489178906668),(1330,1148519072331456662),(1331,1085495065894559880),(1332,11007107220),(1334,12550619199),(1335,8892375579808369000584),(1338,869297544769233046),(1339,1044936280432205960),(1341,1148520721666203798),(1342,8670825501387631329426),(1343,572024229395619902),(1346,563003285440069652),(1350,15638011988),(1358,71335257415371104779002013),(1360,69822948237334),(1361,1076487866639835272),(1363,9445881516150992011439),(1365,69825297104947),(1366,4685752250888431747114),(1367,468414498119122961),(1368,51682885672982),(1370,499958389490360388),(1372,69827377856572),(1374,104466155217043),(1375,59380540940324),(1378,1153027620230865041),(1380,9445818463005819084976),(1388,121506639339669),(1389,106115422937242),(1390,4612172464368527048740),(1392,968375087236694169),(1394,554002134774620196),(1395,37782916828106975730958372),(1397,128655344099495),(1398,8707786537483153735837),(1401,118210252169369),(1406,454914145604149268),(1408,3837377677627759034388),(1409,3726679198787327729684),(1413,486445391383535689),(1414,50583374045252),(1415,292768064666312729),(1416,292768064599203865),(1417,968375087236694163),(1419,101167351906367),(1420,50583374045204),(1421,12953354388),(1422,139653614739582),(1423,436884902009765917),(1425,1085473625820561568),(1426,35738087776294),(1428,60480052568134),(1429,628926738744198852734629027941),(1433,86321931124780),(1434,391847256133091353),(1435,572010484829143062),(1436,13422633063),(1437,1582191373794443236556237485244420),(1438,67626139820052),(1440,563003285440184340),(1441,5192893615759615162255549444726960),(1442,454910297112125460),(1443,81915763957768),(1444,563003283762274333),(1446,292766965087789088),(1447,999917328266346633),(1448,563017030409297997),(1451,477900472245684997228256264279),(1453,69827377741886),(1454,53332421566534),(1455,1085480221749313693),(1457,8560194574893215694993),(1458,1085478023464272017),(1460,8117409653533988520083),(1464,391859901523484697),(1466,69827377725500),(1467,131949784834093),(1468,47834460635158),(1469,67626139820100),(1470,563000536661000252),(1471,7969822202789545296020),(1472,7084410011900531949695),(1473,1153027619291398297),(1474,7674638256168789745804),(1477,1153027619828269201),(1479,7121271975400315183248),(1481,3984965149813551734804),(1482,106115422937245),(1483,12348334101),(1485,8560284664479895593158),(1486,391851654649405465),(1488,104465954169007),(1489,999917878961709203),(1490,3837377677628765667349),(1494,77380661380310575825158317),(1498,6383294111765882896529),(1499,1085495066498482340),(1501,121510733267131),(1506,129205368479917),(1507,1144019321196298385),(1508,15952662971469630844290526728861974534),(1511,29319919527919614859747397),(1513,31435797966661147397750805),(1515,486444290798067732),(1516,463922444504834121),(1517,6789122479188201341073),(1519,869299193969508512),(1522,7969898764533436194964),(1523,84119350771740),(1525,8191327264457341984921),(1527,995408229403304106),(1528,968378385838825631),(1529,104466155430061),(1530,1076462577201275042),(1532,563017030879158357),(1533,140203706007647),(1535,8892389086209070366883),(1536,792728653582860397),(1538,4612235513113438814253),(1541,423386199232012313),(1542,423386199433338905),(1543,563000536660934676),(1544,495453140528439334),(1551,117659959255191),(1554,122602056810528),(1555,572025878662840349),(1556,1053962173263855674),(1564,1053962173263904832),(1565,50583239335955),(1566,3800295016303744548899),(1567,2576128492272046993798200480104454),(1568,3837377677628094578708),(1569,463926291855884326),(1571,3763460089245669244944),(1572,572010484828979259),(1573,7969961814929762885780),(1579,262470492148165809933201719312),(1580,119688341966159519812812806),(1581,1677885447),(1584,36874451373274903599095827),(1586,571992890763616281),(1589,53332421550100),(1592,101166680842373),(1597,1926992330709070757955680631570436),(1598,69827175915551),(1604,105784551419031454325391380),(1605,409874299294556180),(1607,490942942623146004),(1609,1360489751789420792851608668341622488193613828),(1611,436900847009046560),(1619,118479416146543790589607942),(1620,35808206343969747867618013822442468038230304407556),(1621,436884902009765913),(1622,104465954168855),(1624,752161617890566242),(1628,128657491853436),(1633,842274297670320272),(1635,17614096571487847502423012084151386128),(1636,6174711875),(1640,1148524020201087126),(1641,436879402505281544),(1649,38387896044061079367925786),(1651,4686022466316049661978),(1657,32439284260889),(1658,486447590608248900),(1660,68725181472797),(1661,549493036313624595),(1662,549493036313698323),(1663,89070979162196),(1664,53332488216599),(1668,8707732492637753811089),(1672,5192925804920682521529201118068808),(1673,131400163344478),(1674,563017030140862524),(1675,1153061708313116735),(1676,572025878327287853),(1678,549500184615862322),(1680,68725584339004),(1681,11145165497776068276387617025959889626595806380050),(1682,3984965149814021595204),(1683,9445818439364708245664),(1684,572024230268117079),(1685,572024229194113079),(1686,572025878461554743),(1687,14499438109751106387972),(1692,38387305919409498479984711),(1694,128654404575399),(1696,572010483352567839),(1697,436884902009823263),(1700,3579060193705750372372),(1701,117660026429592),(1702,1153027619828244625),(1703,4685909891718998056985),(1705,4058752127208035762198),(1707,2576170576490284032236265043787782),(1709,51682885673030),(1710,1582216129874555527191914881269764),(1711,14832672900),(1712,7969961822626277163157),(1713,15053110669932885622814),(1715,562985691710357549),(1717,68726725247027),(1719,963874786412527767),(1721,563003286043729945),(1723,1044936279761002629),(1724,21103644591356310488466182758950109190),(1725,4612172464368527310916),(1726,1148519072331473055),(1727,554002134774620228),(1728,2150175607069896720337866078683142),(1730,31435871780660140518457367),(1731,68725584134173),(1732,68725987041340),(1735,118780098020886115820675078),(1738,563003286044188704),(1740,534855080571475257047529177126),(1741,14462814860124271362078),(1744,68726657876013),(1746,9445818464105330712752),(1749,53332622319625),(1754,1153027619291373721),(1756,7969822189595405746312),(1757,51989713908682455394680964),(1761,4612235513113774563373),(1762,1053962173263970376),(1764,572010485097168925),(1765,3984965149813551693844),(1766,68726658211900),(1767,9408924951217289224368),(1768,563009333223923732),(1770,105015105847459),(1771,9371783744745506840637),(1774,117658147291287),(1778,68725986779165),(1780,7951019038277249810684646955024390),(1786,15906414724),(1787,71637415038276216533614724),(1788,572025878931316781),(1789,968376734759198867),(1790,89070441889820),(1792,139649050886270),(1793,105564190425152),(1794,77380144830929271703249072),(1795,572024229798092847),(1797,11074158716),(1798,172881056634402425068398018199786461724678),(1799,855785096552292499),(1800,8560118009301302313093),(1801,1044936280230731909),(1802,140200082071727),(1803,563003285104205849),(1806,4612235516961259749405),(1808,69827377872990),(1809,9445818464106941120621),(1811,101167352037535),(1812,572010484829044798),(1813,2150185509078721673959301611405318),(1815,463926292795432998),(1817,436899746289295377),(1818,999917328065290387),(1821,3726679198787327729689),(1824,102816686727343),(1828,1049460773398061206),(1829,869297544769233062),(1830,8560194579841554874513),(1831,486445391383437348),(1834,9371846778646071795783),(1836,129205167038618),(1837,972878135094829192),(1838,463926292661215268),(1842,869278850789572753),(1845,1085497816955330684),(1847,1148548759414038623),(1849,563005485268705340),(1850,130299040931876),(1852,499958389288804420),(1858,842269349196890252),(1859,140750441808032),(1860,16107765865),(1861,69822948237350),(1864,105011884302430),(1865,69827176415279),(1866,1062946280693801093),(1867,122608365330557),(1868,66498447125092136012382340),(1870,671105071203450965),(1871,106113879220377),(1876,90716957892709),(1878,12953223205),(1879,4612140932572992053308),(1880,12952313877),(1882,30239120105491),(1884,292766965087789104),(1885,20771013044145257318815120054573842438),(1886,247725469846380563),(1888,4612140935321771122748),(1889,12953428116),(1890,905319193217540233),(1892,1062946280693735557),(1893,140200014717072),(1900,105007723020320),(1901,65289927187888124550340744),(1902,1148548761561784510),(1903,1153061706769350815),(1904,1148519072331456665),(1908,79792941346134117385961476),(1912,454914145604149284),(1913,6383303118964600709204),(1916,1144003376062832766),(1917,1324114368627269669),(1919,563003285440004155),(1920,563003285440045115),(1921,237708971168674583382570696710),(1922,9371635109465061597245),(1923,864780199165861952),(1925,6308945927),(1926,7379400247656378327068),(1927,64683877601354501627150358),(1928,117658818330710),(1929,117656267792451),(1930,69825498669118),(1931,837753651719577661),(1934,6789108968389319229585),(1936,8560118013149794566307),(1937,53332555759645),(1938,4161200135),(1940,11074158676),(1942,15952318138319020976254182420990066694),(1946,1765480330611736622),(1948,3579091739247999885385),(1950,14462634679850527547410),(1953,55617339782617703767531593),(1955,436884902143959057),(1957,900776556631875606),(1959,66498963701488990584733843),(1960,8191327264457341788313),(1964,88860733714628352164552738),(1965,562985691710226461),(1966,563003284097843229),(1969,463926291520135173),(1970,38387896264766051968630826),(1972,549493036448129074),(1974,12349374485),(1976,11611119769),(1978,55616638689246013152632861),(1979,10404346509172259651611),(1981,4058752127208773902383),(1983,3579051173862111911956),(1984,131952268255381),(1989,8892159406475895406728),(1990,16107479186),(1992,591806674035683027318484590732),(1997,59380608049219),(2006,118779397026608461018873860),(2007,8855166824842150453380),(2013,571991241227755547),(2021,7932942225441276723347),(2027,123315045777652445849600045),(2031,572024230066839614),(2034,2089281327771814240621441486815236)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2292738 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6bc163805d00f9 0xbfc57682b10572 0x95c058887f05ee 0x434083886905e6) (w 0x6451781090032 0x272c431405d8212 0x434083886905e6 0x17434381090032)) (q (w 0x4240d6801910fa 0x1e847ac87de80bb 0xc4464487f50fe6 0x3a2c59a84d10e1e) (w 0xf8c3ff859b19e6 0x242a03ec09506aa 0x9c001427f8cba 0x185c55f8dcb19fa))) (q (q (w 0x209c04b827f84fe 0x2384382823111fa 0x9fa163c90b05e6 0x9fe11888fd104e) (w 0x1b2c4628bf900f9 0x242c163891304fe 0x2ffc5af8c390aca 0x8c447e8a33121e)) (q (w 0x2384488870504ae 0x43441680f505e6 0x17443281ad020e 0x1ecc2d1407d8212) (w 0x2c6429c86250dfa 0x231404a83550a42 0x3d4483890b1a96 0x238447e88650332)))) (q (q (q (w 0x41c086882d05e6 0x1f402e8109035a 0x15fc2eb80b284ff 0x69403d81af0562) (w 0x2ffc54e82ff05ee 0x20b412b8a33121e 0x9fc3438107021a 0x17408481ad00fa)) (q (w 0x1f619c82fe80bb 0x21020cbc1970369 0x10dc217427f909a 0x12f42748196858f) (w 0x1ec17a82b90d3e 0x21bc21c83f7105e 0x8a4417419785e6 0x10be04a89f48573))) (q (q (w 0x93a21bc0951675 0x2543b1424f812a 0x12c604a87da895b 0x27a259c0950ee5) (w 0x2543ba409f812a 0x13e604a877889e7 0x1f822d1c0950ecd 0x2543ef45d7812a)) (q (w 0x187e04a87608bf7 0x12da312c0950ead 0x25466344b7812a 0x1a5e04a86968d97) (w 0x285a3abc0951925 0x2546534761812a 0x1d9e04a8c588ec7 0x8223b9c0951951))))) (q (q (q (q (w 0x2546914209812a 0x149e04a85268eeb 0x3572072c09501c9 0x2546f44779812a) (w 0x1f7e04a8e2a8fb7 0x23aa102c0950409 0x25422547e1812a 0x1fd604a8d568897)) (q (w 0x10a426c0951e59 0x25413e4043812a 0x21be04a8a5484fb 0x3aea461c0951385) (w 0x2545e448cd812a 0x23ae04a8d7891ab 0xffa478c0951fc9 0x25478143ff812a))) (q (q (w 0xafe04a82be9267 0x3f5a49ec09513a9 0x2540d04951812a 0x1aa604a86a88343) (w 0x1f4a128c09504a1 0x25462b47d3812a 0x172e04a85ca92b3 0x8aa182c0950609)) (q (w 0x25435c422b812a 0x1b6604a86d88d73 0x82204ac09507d5 0x174c68b40bb8176) (w 0x1d1419683390846 0x117c3e684b08413 0x8a410a88b687d7 0x15f42ef48b78e96)))) (q (q (q (w 0x1e760c5879c92bb 0x1ac24b1c6710d2d 0x61c77946b1900a 0x259617981b30372) (w 0x74c10381910eb5 0x25947a7881d0dc6 0x23b41798cff0f3a 0x24141e283b91126)) (q (w 0x2f1441582f48323 0x216a0e9c91f1246 0x2ca3adc82b17e6 0x139415989ef01a2) (w 0x74c3ad82ff05ea 0x97c37180810306 0x1e744b28f4f103a 0x1a620e9c2f319fe))) (q (q (w 0x1b8e311843b0452 0x1ce43adc8470dd9 0x1cd4374479d8ba6 0x19c14c47358dde) (w 0x25962e8873e8533 0x23b2484c66b1211 0x208441189051396 0x1d14368851b0e82)) (q (w 0x25ae19080b292d3 0x211421280c10fa5 0x247a3e9c355079e 0x17e45d686eb0d3a) (w 0x2cc35f874d0b9a 0x17e61a4874b042a 0x211634e869b123d 0x20843a585f913d9)))))) (q (q (q (q (q (w 0x8842d386108bf3 0xefc382871c92db 0x25f450088ed12df 0x160434383490ffe) (w 0x224c3a5861112f6 0x1baa4b6c22912da 0x181c47a49738a36 0x379444946078a36)) (q (w 0x25de28d805091eb 0x2afa4bfc5150951 0x19ac37349838d22 0x36d447a88ec9317) (w 0x270247ac3990396 0x2636411807b0672 0x22cc4c7c3c312f5 0x25ec6b583709323))) (q (q (w 0x16044c8898d0d0e 0xc2e41183cd0616 0x25e24c6c9e50b4d 0x23b407981110616) (w 0x2cd44b8430b8772 0x119438b81470dea 0xbfc01e868709d2 0xc2c40e813904be)) (q (w 0x87c06885eb0b66 0x10540d881e91056 0x23441e680a300f6 0x74c2c082f310e2) (w 0x22cc20c83b10566 0x4e61dc88ed0786 0x7840d880f31de5 0xacc09c80b31002)))) (q (q (q (w 0xf0c45982f30762 0xbd209cc3b911da 0x6a440e825f066a 0x4e41d481dd030e) (w 0x22cc47682f303a6 0x4e64bd83c30772 0x51e47683b912f5 0x51c1798cff01a5)) (q (w 0x1ec10b81b08617 0x504058897d1046 0x51c1798cff0272 0xc2e4c881478616) (w 0x4e40d381d31321 0x4e44c78b328273 0x51c3b241398616 0x4e44c641a7830e))) (q (q (w 0x1d8209cc3cd0806 0x1cac63e86710612 0x247421284230182 0x1c6c26c86ff107a) (w 0x30637f89051572 0x61c40e825f09ed 0x82442289728613 0x224c1e289791eba)) (q (w 0xfcc1d489050612 0x15f44bd88c7079a 0xc2628989788413 0x15f410483ab1246) (w 0x1f6422807c8413 0xacc059807f12f2 0x77c1d582bb123e 0x96403fc3ad0afa))))) (q (q (q (q (w 0x74c0c9430b8e72 0x10fa20acad901de 0x234221fc8390452 0x25f437f80d31a56) (w 0x2fcc059843f120a 0x177c4bd84150b66 0x25e220ac1df0afa 0x96419a82f7108a)) (q (w 0x15f40ef84150752 0x824411807e83bf 0x1fe0ef830b04b2 0x1fc51e8e9712f9) (w 0x85411480b283bf 0x25ec0ef87228413 0xea60f283ac83bf 0x74c05880411125))) (q (q (w 0x24144be85df0af2 0x27940a38892882b 0x2ed221fc3cd0082 0xce437544d999fe) (w 0x13647ae889289ef 0xeb415b83cd1046 0xea448284150762 0x224a1d4c07f03be)) (q (w 0x10fc43888bb1eb6 0xec41d682b3079a 0x241403f83a903d2 0x25f20efc97b03be) (w 0x25ec53683a996b6 0x208a20ac5b300fe 0x17341d6891f0612 0x39640ef84150616)))) (q (q (q (w 0x4e4438407f80fe 0x101c12c8f7100fa 0x1ec0e983f3120a 0xd841d8407d9046) (w 0x18441b2829515b2 0x21c428d839700c6 0x10940f481f503f6 0x1f444983c504b2)) (q (w 0xfcc2018339120a 0x24b41e684071046 0x1cfc4bc897b00fe 0xf1455c407d80fe) (w 0x2c3a03fc68712f6 0xbcc40e4139878a 0x1c5c0d386871d2a 0x1bfc0e9858116ea))) (q (q (w 0x34c07a819a834f 0x1b41d688d102e6 0x4e417f83cd07b6 0x224c1e281f500fe) (w 0x2c412c8345034e 0x1b64bd807d12fa 0x25e203fc1d31125 0xe4c35e406d80da)) (q (w 0x1a620b9c06d120a 0x1c8c31182ff0196 0x1a1c0d3c39304b2 0x1b448289790692) (w 0x1b8c2cc87fe83bf 0x5cc44981df0726 0x24144bd89790692 0x1b603e897d00da))))))) (q (q (q (q (q (q (w 0x3b0c33582930885 0x6445db8a350726 0x16047458ab904c2 0x96403688ed0ffe) (w 0xee43e9407d868a 0x24144b685f882e7 0x20f42e6896902e6 0x77e422806d11da)) (q (w 0x16040c88393111d 0x379438b87191126 0xd1403688ed0e0a 0x1f603e897d03be) (w 0x3020c8c38704fd 0x64448283b907aa 0x30603688ed1126 0x6ec41783f510e9))) (q (q (w 0x9641c788430e46 0xefc55c41df868a 0x30603688ed0182 0x23fc13fc9c91209) (w 0x23b438280c112fa 0x2344422856500da 0x132434f407d80fa 0x1f44bc40c1897a)) (q (w 0xd144bc407d92f6 0xbee7c882fa8527 0x21c44983bf0e31 0x25ec382807d05f6) (w 0xbee25f806d11da 0xbec37584e11381 0xa4e4bc807d0526 0x2220ebc1d712d5)))) (q (q (q (w 0x349c01880cb0356 0x9641c98ec305fe 0x32c0eb42fb8692 0x25e2184c2ff05ee) (w 0x9fc149807d05f6 0x1b4476897b0e0a 0xc241c98d2680fb 0xd2412c807d0d0e)) (q (w 0x5cc482427f8e46 0x1b4476883d04fe 0xa5213fc8d112f2 0x25f476580631962) (w 0x25d405886a70c2e 0x19841a288710dd6 0x3b2c058897c8527 0x183a17dc8710a36))) (q (q (w 0x2cc2b08d7d03c6 0xf3470a889b06fe 0x5046328b1112fa 0x1b4476838905f6) (w 0xd1456441e38a36 0x2b41218bf485f7 0xebc17b86e7052e 0xe244bc83450cd6)) (q (w 0x1f4343806d04b2 0x9c43d7430b84fe 0xe2412c8cff00f6 0x2c440768b16882b) (w 0x21c420a8893021e 0x14740f144158712 0xa4c44980cf09c2 0x160420a81411ee2))))) (q (q (q (q (w 0x23b41dc87050e36 0xe24185894100da 0xd1417f80d31d92 0x1a1c12c827f12f2) (w 0xd1414b407d80fa 0x9641c48279083e 0x1184048841283c7 0x1f40f1827e8527)) (q (w 0xe7c06c407d92f2 0x1f4482430b8122 0x6440ef897880fb 0x25ec036827f00fa) (w 0x10f41fe82ee80db 0x1f61ca8219111e 0x10ec21e821505dd 0x64213fc3870323))) (q (q (w 0x5dc49e41918726 0x8a4002417582ea 0x8a42214177905e 0x10561fe882105de) (w 0x10ec21e88c905dd 0x38bc4ba443f8726 0x106e1a7841a89b3 0x1512270c39712f2)) (q (w 0x1bcc38187df023a 0x1a4431687191b9a 0x11b432e86170786 0x21c4270890512f6) (w 0x20f426c82650926 0x25d4468806d1166 0x136649380b0823b 0x2e746a987271e95)))) (q (q (q (w 0x11b423e865d0236 0x297c1de88ec8a27 0x21c428ec97b0396 0x24141c9834f0a26) (w 0x234408e897d09b2 0x25d44bc806d1166 0x210c15c827e823b 0xf1c52f427f92f2)) (q (w 0xe1c7a1827e8573 0x37e44bd427f823a 0x9fc289c90509b3 0x9fe4ba806d1166) (w 0xe840e482a903b5 0xc4437d86f30746 0xed47a58545016a 0x4441e688290c82))) (q (q (w 0x19641c0837d11da 0x185c41e8e2f04c2 0x25f4236847d0cba 0x25d403688b30712) (w 0x8ba0e4c11d04fe 0x24141fc81e704c2 0x47413f897d0392 0x373a08ec9750c2e)) (q (w 0x4de66881371022 0x1c641e3884f1125 0x1b445986ff0d22 0x4dc4be897b12ea) (w 0x4de08e897112f2 0x7262d98a0d0ba1 0x25f438281b711d9 0xf0c3488df90e32)))))) (q (q (q (q (q (w 0x22cc09b890512f6 0x4de1c4897500da 0x22cc6fc808312f9 0x114c13e81a2836f) (w 0x61438c862d0e06 0x25f44bd83c30d22 0x20f448e81410162 0x25c403688b30c2e)) (q (w 0x234423e8049023a 0x9fe4ba865d026e 0x9fc43881b712f5 0x23c20dbc97500da) (w 0xef44e8427f816a 0x13bc2fb85528743 0xe8e22183651ac2 0x25c41c9834f0092))) (q (q (w 0x24144bc847d023a 0x1a447278247036e 0x22cc4ba813712f6 0x35841b244ef80da) (w 0x393c12384ef0ac6 0x1b4459897b0d22 0x4dc1c9804912ea 0x241423e811d12e2)) (q (w 0xd3c47a4137836e 0x6dc482813712f6 0x17441d444ef92f2 0x160416043a98b66) (w 0x23b41de83a90c1e 0x89c22083cd1166 0x25ec0e584ef0aae 0x24141a78393026e)))) (q (q (q (w 0x1b408e8971036e 0xf0c156411d92f2 0x6de3358aa6826f 0xa7c05982470821) (w 0xe5c0348847036e 0x25044ba89790cd6 0x4a453241b7823a 0x29dc14e8f2904b6)) (q (w 0xe5c33580ad04de 0xf2c44942ad80d2 0x3ca409381e90416 0xcb403483971166) (w 0x1b92105c34f120a 0x1914353846b1bee 0x3b8412d80090c86 0xab4105829b04c2))) (q (q (w 0x1b4335839700d2 0x25d432e861712f2 0x6dc056811d1282 0x2a8c339825a836f) (w 0x192453b86ed1e52 0x19ac034834f0ea6 0x25f40588905072a 0x4744a08979036e)) (q (w 0xd3c28e41b78282 0x1b445980b1120a 0xe5c4bc814112ea 0x82c270897c8417) (w 0x2afc35f8e228537 0x29dc14e824704b6 0xab6034866b04de 0xab436f86db01b1))))) (q (q (q (q (w 0xe5c105897d0536 0x25040db89750cd6 0x25f206cc979023a 0x146406c820b1d96) (w 0x4744a08979036e 0x6de417843a81b3 0x144c1c48979069e 0x25f44ba806d1166)) (q (w 0x1b426c88b28417 0xd44176429b92ea 0x19fc31b8190855b 0xa6c48486ed120a) (w 0x25044be866b0a2a 0x23b2176c979023a 0x13c41de8893014e 0x22cc1c9897b14be))) (q (q (w 0xbb44be897500da 0x24140d0897a8753 0x20f448e82ed0752 0x82c468806d1166) (w 0x25e408e8941055a 0x24120d0c0d910e2 0x25f40d0834f0536 0x20c48241a192f2)) (q (w 0x21c44bc806d069e 0x20a105c1a101b2 0x68406c887100da 0x1464410843a81b3) (w 0x68408e894112f2 0x36448283930416 0x190c12386548343 0x1a1c353829b957e)))) (q (q (q (w 0x185c0d086ef0dda 0x250433589750cba 0x24141058979023a 0x185c14d40d981b2) (w 0x26c028411d8cba 0x14542e885750e9a 0x224c19f88ec8137 0x22ca0d0c3c7077a)) (q (w 0xef4382897514ba 0x1b445987ad11da 0x682105c97b12f2 0x22cc4bc897b0726) (w 0x82c4be8a5f00da 0x25ec4ba806d1166 0x82e6fc89748343 0x211c6fa810b1b71))) (q (q (w 0x14542ad86ed0956 0x1a8a14dc39700d2 0xab6253864f09ca 0xab449685f50bb9) (w 0x21c4185831d0536 0x196c33180831282 0x82c4be809112ea 0x22cc4bd81a1120a)) (q (w 0xa6e4bc80d900da 0x1014423895f0165 0x91c49785f511da 0xe5c38c8add0e0a) (w 0x25f41e18691083e 0x1b445989790416 0x684482897b0536 0x21c206cc0d912ea)))))))) (q (q (q (q (q (q (q (w 0x82c4be80d90106 0x22cc4bd81a1120a 0x1734496406d80da 0x36634c83aa8107) (w 0x2ca04dc5550135 0x4cc05941a1843e 0x40e09481031e3a 0x4ce082812912ad)) (q (w 0x3cd214dcb0d1311 0x92449e42ad8bf6 0x149407f8ba505db 0xc2e29a853b0a46) (w 0x228407a859f0a75 0xc764be8f711d86 0x1a445c98eb10c69 0x198c22a831d1182))) (q (q (w 0x230218ec97d1336 0x167c4508f710dae 0xc744898f0516fa 0x25f44cd866308aa) (w 0x162c2ce85d6863b 0x8c07c8535139a 0x18d467a86f70c36 0x11543168b930753)) (q (w 0xc744d343cb8cc6 0x10462cf89a6863b 0x1a2c17644a792fa 0x16344d242ed8d26) (w 0x3fc17684d99182 0x14ec2918525174a 0x24e442c84a70a6a 0x269a253c99b12fa)))) (q (q (q (w 0x266c7b888c10d22 0x138425388a089c3 0x18b41d48dca894f 0x266c4be893910b2) (w 0xea618e894f094e 0x266c1cb881f0c69 0x129c1d488a10212 0x1ad21d4c31d129e)) (q (w 0xa6a253c2791c4e 0xa6e2ad85590b22 0x36e2277c27714dd 0xa747008847020a) (w 0x196c03483970052 0x144e4cd89a50cba 0x36e40b882350165 0x13bc28982731df2))) (q (q (w 0x196c4cd865d134a 0x269a289c39700d2 0x25f41d485130536 0x202214dc31d129e) (w 0x156c4d383a9878e 0x16aa28ec58d1182 0x380427581e11232 0xd3c0d981b10872)) (q (w 0x22ec084839706ca 0x244c78287548acb 0x269c0b38c1f0aca 0x147445081091176) (w 0x26942c684a709de 0xe5c32d865d0c52 0xa6c034897d1336 0xc744a785590ab6))))) (q (q (q (q (w 0x2fe440f8ae48a3b 0xe5c08484e1134e 0x1762270c97d1336 0x1a4426c4565903e) (w 0x164c4cd83970aca 0x269c4be84e11142 0x22842c98b1901ea 0x15644c4851d09c2)) (q (w 0xc744a7897d0ab6 0x8c4292893c89b3 0x3d477c85ad0a6e 0x230228ec93910b2) (w 0x8d4348822d1d86 0x14746dc81710aca 0x22842c989a708c6 0x116c034839709c2))) (q (q (w 0x25f44cd829b08ba 0xc744a784d90a26 0x19ac28a84aa846b 0x136411a89a509c3) (w 0x253c034829b08a2 0x164c2444235863a 0xc4455a81da8537 0x38bc3208aaf039a)) (q (w 0x185c22a8bd916f2 0x1d2c693431d88da 0x23044d282210913 0x2e4c29d86910b22) (w 0x143446044d98cc6 0x3d41b28ec3048e 0x244c1c989a709b2 0x136611a887f0032)))) (q (q (q (w 0x104607d84110a75 0x21fc20884d91141 0x1d2c68844d9846a 0x16042c88221134a) (w 0x112a286c53b146e 0x1a4431986f70996 0xd9476182471182 0x143407a80fd01ee)) (q (w 0xe4c42c89a70f2a 0x8d443f80191226 0x132c20888a08997 0x104611a887f09b2) (w 0x3932265c74b1349 0x96420786ad0cd6 0x1a444608a33134a 0x167c67c8dd111f6))) (q (q (w 0x64489839301f6 0x9ca26cc23510fe 0x19ac5db807706c2 0x269412c82f71d86) (w 0x1a1c34888c11466 0x44c225450d9226 0x1c141aa83710dfa 0x10e429688fb079a)) (q (w 0xb1c0068dd105e6 0xd0476180f500ee 0x116c1c9885904b2 0x253c26c88a108ba) (w 0x21fc00c891308aa 0x90c1d842c7846a 0x145c06d8295034a 0x164426541a580ce)))))) (q (q (q (q (q (w 0xe4c1b280f51ba2 0x8d443f80191226 0x1a0c328813c8997 0x13fc1d880f307e2) (w 0x243209ec1870eca 0x144e177834d0306 0xd8c55f841d0279 0x23ec26582471c02)) (q (w 0x143416388c10742 0x6448984d91142 0x237c2088455129e 0x4f64d3823510fe) (w 0x1452163c3a11181 0x47435386ed0ffa 0x6448989a5069e 0x23ea08ec23510fe))) (q (q (w 0x22840d389091bca 0x14344608a33134a 0x69e48986870d22 0x69c55f8b970239) (w 0x644898393163a 0x4f44d3823510fe 0x4762088455129e 0xe4c221856d1049)) (q (w 0x136445041a7869e 0x21fc00c8913034e 0x253c4d2811d046a 0x104422a813d134e) (w 0x181a08ec97d1336 0x5744be413d8e96 0x214a0d3c8c11336 0x69a208c82f1742)))) (q (q (q (w 0x4744d2874b03be 0x23ec6eb8de50e0a 0xd920d3c9131142 0x3804403812f0062) (w 0x9d453a8ddd01e2 0x8d456d85e506fa 0x4741c483ed0f62 0x69e48989a7034e)) (q (w 0x269c12c82911181 0x69c5ca88fb1336 0xb1a0efc913023a 0x2cac5fc874b032e) (w 0x10c421982950192 0x284c3ee82710822 0x77c1b28077020e 0x269c4cd88fb0e0a))) (q (q (w 0x69c4be884f172a 0x4741c482351226 0x1dc00c897c80ef 0x185203bc23510fe) (w 0x47628a821b0ab6 0xbfa0d3c289053d 0x392a0efc34700f2 0x52a11ac38d04f2)) (q (w 0x30fa05dc1490176 0xdbc05a86710622 0xf3434c8b5b0e56 0x5de3a581768513) (w 0x16443488a3316ad 0xb1e37f841917f2 0xd3c0bb874b0875 0x16ec3644177871a))))) (q (q (q (q (w 0x1d2c11384408997 0x11c43e886b089b3 0x1cbc37987070a82 0x179a286c5bb14fe) (w 0x2e42f640c38186 0x13543ec40b9816e 0x196c2868dab092a 0x984353846b02d2)) (q (w 0x150431f85070bce 0x2aac1b783110de6 0x1cbc38389ab023e 0x1c24792853d1e26) (w 0x9aa286c5bb14fe 0x135424a80570002 0xc3c3fa87690f4a 0x179c28684b3013e))) (q (q (w 0x18fc0b485070cb6 0x1504130831108d6 0x1c2438386a706de 0x1cbc555811f0de6) (w 0x3c9478989ab14fe 0x66a785bb0a7a 0x219202bc65d1331 0x34a208fc393072e)) (q (w 0x1272135c6f10c76 0x9ac2a0449d9b0a 0xdca286c5bb0dee 0xdac2a1449d893a) (w 0x16942f5436b8df6 0x30e06185ea8a3b 0x148429a8bcf061d 0x1604297430f8186)))) (q (q (q (w 0x15d619d82108a5f 0xf6c48783cd087d 0x23dc39085e30002 0x13ea2cec00107c6) (w 0x302c43e44fb872a 0xeb40c1881109f6 0x1bcc48888f9113e 0xf342dd8d291c42)) (q (w 0x16b600083e307b6 0x241448585910241 0x48600083db1222 0x164443e45dd8726) (w 0x3d2c2b645f7981a 0x2d5c2fb88710236 0x2c8c1a78219104a 0x1c9423e83cd0b76))) (q (q (w 0x484000859d0b5a 0xb1c449459d8bba 0x17742ce889f1132 0x7a44f841218242) (w 0x25ec03685e31646 0xf342dd8721120a 0xb1e090800107b6 0x16ec16385931e71)) (q (w 0x1bf2090c5dd0242 0x179c13584cf0fea 0x356c18785350186 0xf9c1f485210b26) (w 0xdac785853d1e26 0x1272163c5bb0002 0x311c28686390c7e 0x16ec1b583e707d2))))))) (q (q (q (q (q (q (w 0x1ffc02b8644861f 0x142c25784d30a0e 0x15045ae836d0dee 0x3c4c090830f0842) (w 0x12cc3f185e70a7a 0x16ec78583e70186 0x25ea02bc00107d2 0xb1c2dd80571c42)) (q (w 0xb8a02bc2c71e46 0x19c438c83c91df6 0x1dfc2fd87a70cf6 0x18fc23887cf0faa) (w 0x1f4425842c786e6 0x1bf4135867708e2 0x16542c282c70a7e 0xc3c06180b90996))) (q (q (w 0x4841f383e307b6 0x14f478986ff00ae 0x16ec710800106d6 0xeb40c188108173) (w 0x241403684fb0bc6 0x1082090c89311da 0x484438811b0172 0xf6c1e6872112f6)) (q (w 0x48602b800107c6 0x21f43b28e0b1d3d 0x2e448888f9113e 0xf6c02b83cd1ab6) (w 0x484606800107c6 0xe6459140018b76 0x2e628a86e480af 0x2f92090c1410161)))) (q (q (q (w 0x7942f0426b8ab6 0xb1e25e850f0c22 0x1582171c5150c29 0xc3e308860f0a2a) (w 0xdae11282130165 0x108613c839115c1 0x1c2c39586a70ccd 0x238c1e683f9134a)) (q (w 0x9e411a88f70842 0x288201fc6c7007e 0x1bdc2a244218f6a 0x201a24ec46d045e) (w 0x12be40c87f11e86 0xe442368cad16f1 0xfe42f144b3807e 0x12f632683910872))) (q (q (w 0x12f41a68ecb0bc5 0x132c1a7826e8997 0x108444544cb8722 0x2e1401881331d3e) (w 0x9c41bc86e102ce 0xfb40318295053e 0xe441a78057105e 0x1572210c4bd0c9a)) (q (w 0x132c210834d0822 0x12cc4c244118722 0x155c21889791296 0x1086208855b0e96) (w 0x3ebc4bc89f91139 0x3d401889a3130a 0xa54138837902ce 0x10e44178063170a))))) (q (q (q (q (w 0x155c3a586050842 0x104632683910822 0x18c210c82f0871 0x23a40a982950863) (w 0x23640b544b38722 0x12f61088391091e 0x5bc03182870841 0x9d410883910822)) (q (w 0xde421c42878966 0xe4409682ef0422 0xa1e2598275050e 0xa1c002857502a5) (w 0x269462488f682a7 0x1a42ad816e850f 0x12ce37886428823 0x23604684eb058d))) (q (q (w 0xa0c031882f06f5 0x59a141c1530722 0xb1e1c889b70422 0x25e218dc9b70635) (w 0x25c44be8f4302ee 0xe440948b1319a2 0x234111437b807e 0x1d2c417884f0a36)) (q (w 0x25f47a1822709b2 0x2b840258971024a 0xfc1c8881d04a6 0x2360a98285051a) (w 0x5c4417813d1709 0x25c47a1822709b2 0xb1c092813112fa 0x23401b80330096)))) (q (q (q (w 0xfc1c8894106f6 0x2a340a98285051a 0x4f61c8831a811b 0xbbc111c3f70705) (w 0x54c1c8823f14ee 0x15743f28978847f 0x24dc1bc8ac50c0a 0xbbc059804f053a)) (q (w 0xb1c25e812d0262 0xe4401d80370066 0x290c1088153007e 0x4cc40e428d811a) (w 0x236046823f051a 0x4ce163836302a5 0xde413a82110871 0xe440a982810266))) (q (q (w 0x1fc433580168267 0xfb41438984847f 0x156c21c83cd07f2 0xbbc14e803f0096) (w 0x193409983910446 0x1d4c2ae8176850f 0x8fa143c133050e 0x234123880d1cba)) (q (w 0x4cc11182ef053a 0xdc09e8129007e 0xa1c1c8822702e2 0x9540a9423f82a6) (w 0xe3c025423f847e 0x88c177829d007e 0xcaa146c1330722 0x250a163c2110866)))))) (q (q (q (q (q (w 0x395218dc9811882 0x3d418d8b790986 0xa3436a82c702e2 0xfc123804b024a) (w 0x88c177829d0cb6 0x4f408881330722 0x904046823f050e 0x130c4c2428d82a6)) (q (w 0x54421c83f9134a 0x8fc143813d0222 0xa74146866b011a 0x4cc1c8822305de) (w 0x11a428f84a282a3 0x385419580a9097e 0x54425e848f07ea 0x24120828d0cd6))) (q (q (w 0x88c177829d02a6 0xfc02781330722 0x227a054c23f050e 0x17bc0a8c5930b22) (w 0xa7402584a30a06 0x13c099822305de 0x22c4046823f007e 0x54c09e81290152)) (q (w 0xe440b8821903d2 0x974257404b850e 0x54c0258753024a 0x4f40948133007e) (w 0xa1c1c880a9047e 0x14845a0888a807f 0xfc07a80371032 0x4f4094823f0152)))) (q (q (q (w 0x2b840468153050e 0x10c201fc3910266 0xa2c1c8828302ae 0x384201fc153007e) (w 0x2c44a7404b80be 0x504046c0631d96 0xd92054c03f1202 0x9c47c541258722)) (q (w 0xe44092810b0fe2 0x3b2a054ca230152 0x252a099c68506a2 0x309471a40a98152) (w 0x894446855d0b26 0x4140b3867503d2 0x4a402483911cb6 0x2c44a78ecb1282))) (q (q (w 0x2a401f89010282 0xfc4808141011a 0x2a603180b2811b 0xfc48381211311) (w 0x54e7c58984827b 0xddc3f2804f04f1 0x261409e83911d96 0x211c788829e82af)) (q (w 0x18c0518391130a 0x29dc1a889848447 0x4f476580630722 0x59c2ae8224847f) (w 0x20640948e5b020a 0x4f476580630722 0x90400382228483 0x55c09e8ecb047e))))) (q (q (q (q (w 0x45603c811482af 0x25c45858691130d 0x19ac4a1841f1302 0x4ca0abc157130a) (w 0x42c08a413384a6 0x23bc6f28224822b 0x4a4362810502ce 0x261c03181151032)) (q (w 0xe447b88ecb112a 0x55c45a813d0266 0x1c2344115930a 0xa0439a89848267) (w 0x1394094837f050a 0xe4409e813309ba 0x22ac4c24133822a 0x4a4532813308ce))) (q (q (w 0x45409e8391000e 0x4ce28d80da800f 0x113401c88b10249 0x54a003c115000e) (w 0x1c260877b1162 0x1e08a813d0722 0x1dec4c28f111f15 0xe44003801104e2)) (q (w 0x42478e4007827a 0x29ec78b88f8822b 0xe440a080b100ee 0x1e8c06941258262) (w 0xedc1dc83b5117e 0xe440988a53024a 0xf1c7e58886824b 0xd9445382e11c06)))) (q (q (q (w 0x4944888f0701a6 0xe440988a53007e 0x257453d8194824b 0x3cc71a81dd0afa) (w 0x312c2ab81310206 0x3b0448841038722 0x155c2ac89011216 0xfc7838c4b120a)) (q (w 0x4941c8813114a6 0x11ac322413d800e 0x55e579800682a7 0x656031822502dd) (w 0x88e0f2804917d5 0x6544b380b30822 0x155c570827504f2 0x55c00381310722))) (q (q (w 0x9e411180b2832b 0x1a40318ae104ea 0x1c098839102de 0x494212416f82ae) (w 0x55c0f483cd027a 0x3b620b7c00702de 0x72403b4125824a 0x1c04981310aa6)) (q (w 0x7260ca8593027a 0x4f4003812502ad 0x7a40858166824b 0x4c41c8805f024a) (w 0x4544144125800e 0x13140e485df101e 0xe445298125103a 0x4c42a981e5032a))))))))) (q (q (q (q (q (q (q (q (w 0x40a08ac157000e 0xe445898275020a 0x40e003811502ae 0x156408180490cd1) (w 0x1e003813102de 0xc72081c65d1821 0xec45741158cbe 0x156c4bf403b8fca)) (q (w 0x17ec6cd412580d2 0x4f61c58b7e8263 0x4920abc34504dd 0xbbc5b141258cd6) (w 0x5be1c683f7105e 0x10cc0cac51904d9 0x82422041c9905e 0x1fac10242238e96))) (q (q (w 0x1c240b28e930186 0x50c45e41658b6e 0x22e408a80070a7a 0x230477080071036) (w 0x229c04981ad0716 0xebc45e4115915a 0x6405888c11dc2 0x50e0d6838b114e)) (q (w 0x1644102c2e10581 0x230445f84030ab6 0x1a404986211cb6 0x229c0d68143106e) (w 0x40208ac8b3022a 0xc441344101883a 0x11ea0a1c6410c8a 0x304413c423f8e8a)))) (q (q (q (w 0x1d2c484424184c2 0x9e420e816e84a7 0x393432e8a2c82df 0x196c417838702de) (w 0x22443a388bc84db 0x22ca142c1150507 0x554452428793ee 0x6641be8bf112c2)) (q (w 0x22fc45982851182 0x14841434285822a 0x3d44598285116a 0x22a142c8bf06ca) (w 0xd941428881021a 0x85610a88108117 0xd92142c2bd0875 0x22e04582879c1e))) (q (q (w 0x452146c8110885 0x1d2c45e42bd800a 0x22b215ec115057a 0xfdc45983af15fa) (w 0xd9407a88b9022a 0x22cc45e88bf0b22 0x22fa15ec2bd0116 0x87444088b302aa)) (q (w 0x23041f688a5105e 0x22c15e811507f2 0x10f410a843a8117 0x45445e82158e96) (w 0x22f43a5828c857b 0xaf41fa83f70412 0x5dc45e428d822a 0x5bc08a42bd822a))))) (q (q (q (q (w 0xb1e762864682df 0xd4252826102a5 0x19c3358b650c2e 0x1464516826d0392) (w 0x20bc045816f117a 0x312445a4153822a 0x23041f688a5079a 0xb1a0b7c11507f2)) (q (w 0xd4c45e426d8422 0x4540a9882f0886 0x10c357866482a7 0x164c0a48c3b0222) (w 0x7a410e888101f6 0x1cb41f285b302a6 0xf3445983670e56 0x2294385882f016a))) (q (q (w 0x14f41fc88c107da 0xa340b7826d10be 0x10e08a83f507ee 0x10c3eb88370115) (w 0x27459b88c08293 0xd9c08887bb117e 0x1484021828d022a 0xdfc4598149116a)) (q (w 0x3d0c13c40438086 0x15420a4c043115a 0xfc13c85630092 0x10c1c08149116a) (w 0x4d47874043822a 0x44404588b3106e 0xa0c46040438086 0x10e15e81150086)))) (q (q (q (w 0x10a045c59b191d 0x22e2021c115071a 0x1ecc58c41158d12 0x228c456846f0a2a) (w 0x7412641498086 0x52422a8e5d092a 0x140c321864104ca 0x1f4437386ef0d4e)) (q (w 0x5040d6834f0f32 0x7630b80431146 0x22d412383930745 0x1242498e5d150a) (w 0x7433588ad14c6 0x6b41a789030e8e 0x7602188a30282 0x1a5c00e841f0b61))) (q (q (w 0x5040d68687069e 0x22f404588a90962 0x98c745401d9182 0x7dc0ff83c90fb6) (w 0x1174292876d127a 0x2a145a085911a2a 0x1efc2fd80191036 0x228c00e86ff096e)) (q (w 0x22c45486970086 0x22041108442803b 0x298c29d859f0726 0x28cc00e874b04a6) (w 0x6b400c8687117a 0x7608a800d0282 0x167c4538e9f1101 0x2c0429d8173048e)))))) (q (q (q (q (q (w 0x206c4568a630cc6 0x22d20a4c0431146 0x229c04d86fd0a42 0x1454336861702e6) (w 0xd5445e87451036 0x1a1c0a480431146 0x21e20a4c01d10be 0x14e20a9c227072a)) (q (w 0x1bec1ab8359070a 0x171c55888b482df 0xdc41e683d912ca 0x98e46080431146) (w 0x24bc45a86171ed1 0x3c72136c74512ca 0x9b44118109072e 0x27f444082630222))) (q (q (w 0x5244528153114e 0x22f43a2801d10be 0x1a5c0b7861f0fee 0x2304006808b0962) (w 0x206c45480431146 0x5243888b3c8293 0x99404886568293 0x48c02188a304c2)) (q (w 0x22d43c388ad0eba 0x115422e86fb0a4a 0x2d0458c84b10d2e 0x206c006808b150a) (w 0x7402188a31152 0x5242c888c1117a 0x1d2c11384428293 0x22f45318a8502a7)))) (q (q (q (w 0x229c42f83991466 0x98e0a4801d0162 0x2d0413085250245 0x98c12987530002) (w 0x22f442f86871466 0x206c258816f0f0e 0x22c34b80b1114e 0x10c451800d1152)) (q (w 0x33ea00ec149003a 0x45400e414986b2 0x745eb88b8803b 0x26e3a2809b115a) (w 0x167c307821b1101 0x6b42ab8dd10b02 0x1d1400e85d10136 0x220408e8a628137))) (q (q (w 0x37442c0859f146e 0x22d43a2801d035a 0x1d145c141158136 0xc3a08ec115069e) (w 0x217c58c8581047a 0x1d1402188a3023a 0x302a08ec09b116a 0x89c3a6885f0b66)) (q (w 0x148408a811d0412 0x10c451809b116a 0x22042cf87fe8137 0xd3c74341158442) (w 0x230400e81150e96 0x24c45341158136 0x26e04d88c1022a 0x456177828b024d))))) (q (q (q (q (w 0x743fe809b1179 0x28cc30188bc803b 0x7407d885f0832 0x47667c88a48137) (w 0x1dbc5d181630539 0xeac2b685df06c2 0x1a64356818d00ae 0x22d40958e6501e6)) (q (w 0x1d2c41b80011276 0x230408e81cb1636 0x228c07d885f0136 0xe4c00e80f50086) (w 0x26e20c8a33117a 0x206c1aa83570231 0x46602188a31152 0x47637f82890ec9))) (q (q (w 0x1c3c13285b71279 0x4744528e8b0c7a 0x1ffc34786890232 0x1ddc42f80fd0e36) (w 0x22d477888ad0cd6 0x164446086ff0002 0x22a440d874b0e8e 0x7407a80431146)) (q (w 0x46606e88810832 0x185c17e85310df9 0x20941aa87050ada 0x46419f8443114a) (w 0x22041b28247106e 0x228c45e8a330136 0x106400e80f50086 0x229204dc8b90726)))) (q (q (q (w 0x289c10d830516d2 0x206c2c085330b22 0x46607a80431146 0x22ec2d5826b14c5) (w 0x22d42028e99161a 0x24ec6fd8765097e 0x4641028021030e 0x20dc12a825d1182)) (q (w 0xd9445c80b1048e 0x229c00c80f51102 0x1722010c1ad072e 0x350c0fd83d7112e) (w 0x24c4ee8a0f163e 0x138208cc61f0fee 0x298c03481190ab6 0x2df438084d708a2))) (q (q (w 0x27f445e8d870e3e 0x6b401083c50b3e 0x22a440d809b114e 0x7600e80431146) (w 0x175a010c3591d79 0x10e23187170d1e 0x1d743ef80530921 0x3ad41b7847306ae)) (q (w 0x12c418886af0fa2 0x30fc1f385b70e56 0x22ca029c6630002 0x16fc0e8401d803a) (w 0x347204dc1171f76 0x7445f41178cf2 0x3160628958803b 0x2a8208cca331315))))))) (q (q (q (q (q (q (w 0xfa404d411d81ca 0x1c2c31e409b83e2 0x48e3c28122824f 0x14d20b1c20f0341) (w 0xc2a0b7c5230b16 0x1a2c33184551992 0x1a4449a418d8d26 0xb7c16c842a8343)) (q (w 0x185c331862d0c62 0x7461898f7a835b 0x14d429285231279 0x13cc0e8842283e3) (w 0x81610181f3008e 0x25ec131c5830a69 0x8142fd87590a56 0x1a2c34981a1035a))) (q (q (w 0x92416c82df0d22 0x11c318862d0496 0x23aa0d0c6170cc6 0x1acc2d284271c66) (w 0x175c40187ef0fc2 0x1de20d6c5fb0c3e 0x8164d6842b0406 0x14a408b80e70a89)) (q (w 0xb941248205008a 0x6b4345867b157e 0x114c22a8445008e 0xc445ae81a108b2) (w 0x38bc30b846d0c82 0x7343c941ad8cc6 0x14a404f82058a8a 0x11c0a180450f4a)))) (q (q (q (w 0x27e23686410622 0x34bc136c529022d 0x26b443784f30eb2 0xc445ae8047013e) (w 0x1472141c46d0c82 0x175c6c087ef0fc2 0x8cc55f868b0c3e 0x11c0d683310506)) (q (w 0x11642298455088a 0x19041888b5d0342 0x198c717861708da 0xb6c16a8abe835b) (w 0x16944258e288513 0x200c3f787e10d66 0xa2e2fd861f0bae 0x26b41b68f4709e5))) (q (q (w 0x151c2948759008a 0x1d72146c46d0f26 0x10a43f6836904da 0x9a471982030b4a) (w 0x9b6188879f09e6 0x38cc08b8359013d 0x1f2c3ac85a50a52 0xa2414685bd04da)) (q (w 0x2afc1248459035a 0x38bc188828b0d16 0x114c236864116ba 0x11c0d0844508aa) (w 0x50a04fc6630c2e 0x2afc04a82490f42 0x27c348827d0786 0x38bc3208b5d0622))))) (q (q (q (q (w 0x185c331804708da 0x2560d08453088a 0xf0c39b82cd0559 0x27e16486911bf2) (w 0x6b60f9820309e5 0xf642f6847f0285 0x159c2f6426d839e 0xa3671985090517)) (q (w 0xab640287670d65 0x11fc37e82391885 0x17ac2f6856b0ad2 0x198c30b85b904da) (w 0x310c11c8142857b 0x17b42b4847f0dfa 0x1c9c39283db0bd6 0xab43d082bd03b6))) (q (q (w 0xa3425a8617008e 0xa2421241438cc6 0x76e0d081430852 0x114c04f845512f5) (w 0x179a04fc1a1088a 0x9a2146c5710ad6 0x179a11cc2391a5e 0x358a156c56f0ad2)) (q (w 0x17bc2f381f30fc2 0x17ec38087070b4a 0x25ea146c7cb051a 0x19f455f82cf1b42) (w 0xab42fd82bd8d16 0x190c22c82390dfa 0x27c320847f051a 0x111422a8453012a)))) (q (q (q (w 0x198c30b80470342 0xaf630b82bc855b 0x12b2145c28b0bdd 0x175c14581f30406) (w 0xab43d087a7057a 0x11542228047051a 0x190423f809508a6 0x198c0d08617013e)) (q (w 0x9f4124826883e7 0x80e34883c315ba 0x10ac6a1833109e5 0x9b4279428d835a) (w 0xa2416e8429018e 0x2afc1248269051a 0x16943f7861f0d16 0x6b42f7828b0406))) (q (q (w 0x11fc24081f30f3e 0x11c04f86410c86 0x115422286170cc6 0x359a04fc1a108a6) (w 0x27c197861703a2 0x34bc79e40c78cc6 0x99c1ba836f01ce 0x31c43e800711ba)) (q (w 0x26422c8445008e 0x185c0e884290402 0x68404a809f065e 0x11fc32040958cc6) (w 0x27e1ef80948133 0x76c2f687270b91 0x310c717864308fe 0x1fec04a81fb0342)))))) (q (q (q (q (q (w 0x27c198832f0b46 0x31e30b8663008e 0x45c07180e90335 0x17242f6847f0c82) (w 0x9a43ae828307b6 0x1a2c55f824905ae 0x1fec1e084530ec2 0x7ec06382390b46)) (q (w 0x12b43d084f3012a 0x116404f832f0662 0x198c02381a1088a 0x50c04c40c78c2e) (w 0x26633186170516 0x38407181170bf5 0x9a4022819b0f3e 0x24fa022c24905ae))) (q (q (w 0x2afc34585fb1006 0x11fc6218641008a 0x350c0e781c70bda 0x185c04c80c71a82) (w 0x68422c8453088a 0x2541e081fb0cc6 0x254495809f065e 0x1a2c34985fa808b)) (q (w 0x11c049831c812b 0x81449940998c2e 0x123473c86930a4e 0x198c02386410c5a) (w 0x924022846d0c2e 0x198c30b86410622 0x198c5578e2f08da 0x27e7b18a2708da)))) (q (q (q (w 0x254a063c49f00d5 0x3832070c515073e 0x72071c0c31d26 0x166c22540e78692) (w 0x210400e40e981ee 0x3a4c06184f2822f 0x50e41187428187 0x66e1aa83e31559)) (q (w 0x61413e85950199 0x21ba066c3c31b12 0x1d5434a868d1b12 0xdac02841a18786) (w 0x14543a2860a835b 0x10ac1ec88cc838f 0x175a0e8c3c3084a 0x168c6c389510a02))) (q (q (w 0xcc41e18da1109a 0x6fc4d541db9ace 0x122c65c41bf8386 0x12ec26285aa8387) (w 0x80e53b825a83e7 0x25c20d3c1a7052d 0x21da102c8730032 0x4c22742398032)) (q (w 0x142134c0150016 0x169c0e1426d8af2 0x46c6c78a108387 0xe846c4811c84fb) (w 0xef41f183550e0a 0x4742ca8d18823b 0x1aac151867c823b 0x6b628a81ac8507))))) (q (q (q (q (w 0x63e0c782b50165 0x3ae41aa833104a1 0x381c1ee843484a3 0x2dec5a842898dfe) (w 0xe7c328428d88b6 0xab62368b288547 0xaf62558555009d 0xb1e28a839f116d)) (q (w 0x2192166c4150321 0x1d2416642d58162 0xb5e2d187e6859b 0x720c9c83b0325) (w 0x89c1ca82d98912 0x1fe03f801c85bb 0x7217ec0071189 0x208430942f585ea))) (q (q (w 0x3b0a189c7430e76 0xacc00e431b820a 0xcae7c683648567 0x385446d81a11345) (w 0x24c4d28f71003a 0x214410c88bb121e 0x1a446bd433f9262 0x3dc400e89a30b22)) (q (w 0x1a4744894b08aa 0xcfe4bc833f02e2 0xd946dd80f11f19 0x18c02f816b1ee2) (w 0x265c19f821b02e2 0x23540e78130867f 0x208c3b2832a8693 0xc1408888f71e3a)))) (q (q (q (w 0x36841a487930a86 0x26940c28d2105e2 0x24c442883c30e9e 0x3dc400e81410332) (w 0x148410d826b1296 0xcfc4bc8557130a 0xda61d088f686b3 0x236c4d286750655)) (q (w 0x268c4bc83590e9e 0x19d452f89a48657 0xf0c1b28f8d132e 0xd664d18f71003a) (w 0xcac1ac80cd11b5 0x21447b8801d1346 0xfcc1b4432b9262 0xef447b43598bc6))) (q (q (w 0x17f44d28b6914be 0x13ec6da8359059a 0x3e344cb8b77022a 0xcfc7b88e9f003a) (w 0x268c195890f0432 0x25e208ac3970212 0xcfe43d832b8032 0xda64878359822a)) (q (w 0xda2195c32b121d 0xba400e43698726 0x3bfc5fc83bd0d0e 0xc4c47b83230e0a) (w 0x25e46ca85b305ce 0x2094110821d0676 0x268c0f48359121e 0xc4e1f988e485d3)))))))) (q (q (q (q (q (q (w 0xb3421c87331465 0x243c18988f71346 0x45443d89790032 0x3422191c36905d2) (w 0x1a1c18c801d04b2 0x1c14191882117f2 0xb344d1831311ee 0x6448782e906d2)) (q (w 0xba608a887b12f2 0xc4e4d18b770741 0x984724806b1469 0x2cd474581a7130a) (w 0x2f1c0f081e506aa 0x37540cb841711b6 0x3e04083810d079a 0x28cc76182590872))) (q (q (w 0x21ec47b8313003a 0x10644d28369022a 0xbcc7c0419785d2 0x6944a541a79d86) (w 0x3d47c0836317ae 0x144c21c8699132e 0x745bb897906d2 0x268c1108197034e)) (q (w 0xd945b48f8c834b 0x2ddc38b8581034a 0x8840cb81a7003a 0x26944d186ff06d2) (w 0x96460041a585d2 0x75c189801d17f2 0x353447b81971056 0x6942f180a710ae)))) (q (q (q (w 0xda44bc89a30dfe 0x21ec19582e9134a 0x33e44bc40a7822a 0x456053889d1346) (w 0x23da0cbc09312f1 0xe4c1664115822a 0xf3413f8698834b 0x7864f9801c834f)) (q (w 0x2b6c018812f1bb9 0xa1c0878a751c82 0x194a097c3ed06ca 0x25e45bb827f81f6) (w 0x29c44e8259003a 0x43c3b78d7685d3 0x2af41b08a0b010a 0x11740d383ab075a))) (q (q (w 0x261429b853b0df6 0x236c4bc859f1632 0xba41b2812f01ea 0x29c44e89310726) (w 0x4544cb89a30282 0x27cc00b40858656 0x74519831b1062 0x454343841916ee)) (q (w 0xec41a1818e825f 0x5c15b88c713e6 0x9646388365020a 0x720c7c115072e) (w 0x21ec343818f16ee 0x202c4bc41a7810a 0x29c44e83c7034e 0x4144638016834f))))) (q (q (q (q (w 0x31c40c783650182 0xe5c0d3801d04b2 0x268c042887b022a 0x63c14d801c810b) (w 0xe6c053889d05d6 0x25e44d1812f0832 0xd3434c40c1822a 0x69e1cb81cb087e)) (q (w 0x4540d380c10bc5 0xb343ff89a48183 0x4bc4bc859f0182 0x268c1cb80a7113a) (w 0x4be07a84488183 0x196c135855f06d5 0x2ddc27e8add1296 0xf141238259003a))) (q (q (w 0x25e44d180a7113a 0x26940828997010a 0x3044878397032e 0x65e1cb810506ca) (w 0xdac00b810b04d5 0x1074014855f04e6 0x5e7c68397010a 0xf142cf8eaf132d)) (q (w 0x29c44e80c1121e 0x1ec2014c9791346 0x65c00b410b8806 0x24c4d280291296) (w 0x5e060890f12f2 0x1d5400e8687031d 0x42c46d80170342 0xf144bc8093134a)))) (q (q (q (w 0x24c442880c1121e 0xe5c04280a7113a 0xcfc00bc9a3022a 0x3ec3868a848053) (w 0x16640fb899712f2 0x22744d1801710f6 0x118c39440c1814e 0x2cf41668997134a)) (q (w 0x7ac4fc808b001a 0x3ec2cf8dd10726 0x243c11a88db12f2 0x21ec4d180c10052) (w 0x227408a8085002e 0x2a1200bc931014e 0x2a12014c59117a6 0x1592014c029172e))) (q (q (w 0xe8415740859d3a 0xd1c00e408b85a2 0x30612c801c814f 0x72085c3450039) (w 0x95c00e411584be 0x65e34e801c831f 0x720d3c69b0039 0xbfc00e41cb937e)) (q (w 0x8d617b801c83d7 0x72043c0870039 0x279c00e425785f2 0x97e16482c284b3) (w 0x72139c3410039 0x20400e429b856e 0xabe16486a28103 0x7215bc2bb0039)))))) (q (q (w 0xd2c00e42bb866e 0xac6158801c8587 0x7203cc0790039 0x28d400e407b80f6) (w 0xba6533801c859b 0x72175ca570039 0xce400e42f7978a 0xbfe5f7801c85f3)) (q (w 0x72189c8390039 0x349c00e43199236 0xcae1648d3c8647 0x7219bce130039) (w 0x33997fe 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,69825498636343),(1,19948899503771746941583364),(2,140750441865376),(3,12282175574),(5,128657491853445),(6,68725584338964),(7,1153061708312879291),(9,128657491853459),(10,128657491853475),(11,240),(12,5704785945),(14,1409068),(16,30239120072723),(20,55615199856721262518378564),(22,62870636617056572025176197),(23,13691822217),(26,1613965),(29,596747854763728338805941477509),(31,12953510041),(32,563003284097572889),(33,123315045836205289259089986),(34,3800484196077745479725),(35,57181517660167),(36,13423403111),(37,8560118009301302452357),(38,1144045712696524903),(39,14362927207),(40,9445732883617782431840),(41,11602029736067659326807038243826720089420366741510),(43,1085473625820364953),(44,1188989885118226436),(46,864777450117832748),(50,105007051849750),(53,900803498022609028),(54,2097236),(58,837755300987019325),(59,2080894),(60,79724056453164),(61,86321394720812),(62,1153061705292685465),(63,990894727996211228),(64,86321126219820),(65,9445881516150118727776),(66,55615199874737310563795029),(67,112710479093804),(69,737850046256866534952769200162),(70,900820541056540744),(71,118210252169363),(72,140203907735654),(73,8523522113),(74,14499631789826468495405),(75,140203907113062),(76,31435871794170939535073345),(77,572010482681241625),(78,77076142006651646554841142),(79,31133566489232894897692717),(80,16106987623),(83,106114751537196),(84,95668116070537),(85,130857454583910),(87,436884901942714397),(88,8523358232),(89,11678236816),(92,77380144857966264442232928),(93,1947269792179342745701316231856134),(96,1351724),(97,970583378695953354829416611846),(98,32039854998554296940249137),(99,8597160103040338960516),(102,37782510828580774588293126),(105,12282339476),(108,106115422830736),(112,8892299027961961300064),(113,172883715272948066174305816511253284372486),(114,166075907614465590813080528909874447482903),(115,132504104607788),(116,20771236202649517957442891528949252100),(117,382836206641291283),(128,118210990202982),(129,60480052568102),(133,16174686252),(138,11074052140),(139,9445602261634724921388),(140,77380144857966262360735788),(142,314474552489315167300430962716),(143,12415664152),(144,10268696641),(145,118477903409939807010488338),(146,1085478024403689568),(147,1044904939383906359),(151,671105069659684893),(152,311992929976338370547667189790),(153,72844274606351017906864224),(155,563005484933062701),(156,562985691710201881),(157,130857454321766),(158,972878135094853780),(159,1004420376862843026),(161,1148548761762881680),(163,57732591167197856127262781),(164,549493036313665555),(168,85768417288277),(169,8892199939422968553568),(170,572025877857525789),(171,8892235968219786281113),(173,9445881516147971702928),(174,37783433323421442475663389),(176,128106460422247),(177,95668317429856),(178,2576106207840035049013672077885446),(180,1071984267951915110),(183,50033483874333),(185,562985691509088262),(186,2150123604822501335320604474130436),(187,132504104656992),(191,10404346509174138716187),(194,562985691240587309),(198,269901457335741924980748951558),(199,11074297900),(200,140750441922656),(201,56523259523718309246812292),(202,1085478021853487244),(203,132507057627180),(205,571990141984759850),(208,309514329408714489326117167110),(209,1148536115768270944),(210,17114341472),(211,132507057872940),(214,633898146086073738915277381728),(219,9445602261634725052560),(221,869284898976006296),(222,4501298320950218342431),(223,391847256132952095),(225,8634071608333704101916),(227,77077913330996215943864416),(228,77682376146213093271593100),(229,71333670855769176100929580),(232,2535524052635556007102787602350086),(233,990894733969825876),(235,105014837387408),(237,20771134708888993592325073727645745158),(239,8707732492637753712773),(240,1062952328209129516),(241,132503433486438),(243,106115624263846),(245,1062946280089681964),(248,2150163224646783453100124716187652),(249,995384587889705057),(257,574459795531526292528644030567),(258,117657945423937),(259,8892253976569975120005),(260,106114550341728),(261,572025877790466093),(263,88521357631584),(264,106114550341785),(265,88521357598816),(266,1085473625820561504),(269,88521223381088),(271,88521223315552),(272,106113677893728),(273,72844901930778955745706080),(274,88520954880096),(275,106113677860960),(276,106113677795424),(277,2028481146727829771642927361236998),(278,7084274890716363227233),(279,463924643527991334),(282,1062946280492531756),(283,855785096552423587),(284,83569595293761),(285,131403183644839),(286,1004350551364132889),(287,77077913267935373115048032),(288,824250548412547173),(295,170159296342070068353503555246717845684228),(296,309504657153580320005781037062),(297,8892393603553935360096),(299,8707655929794820931628),(300,71335257271255916770066476),(301,819750800901554279),(303,1053937981793255469),(305,436899197338927172),(308,128657491853511),(309,7416419867933875011680),(310,77379406902623926412902496),(311,8892235968219987607705),(313,12953460780),(315,11745419366),(316,12282290278),(318,16949421726364764853336067889973862406),(319,4612172453919408234521),(321,36876222476907902646214701),(322,9445602264933326971031),(323,855785096552415379),(324,4686035980963893706799),(325,53332421509152),(326,563005484933226573),(328,68726255214637),(329,72846599040244785240850534),(332,8560194570494498078865),(333,102815814148140),(337,1085498366510047334),(342,495452590638293065),(343,130307833036845),(344,96218744381484),(345,102816082649132),(346,102816082591907),(347,129205167022124),(348,572025878931152925),(349,106114751782956),(350,574467049787523849988632010848),(351,2535551290036503357078804080230406),(352,837764097080262716),(353,132503030603820),(354,563001636575420442),(355,8892235973166782791776),(357,999917878961954963),(358,106114013265964),(362,105563317854232),(363,1517738365204692998),(364,8892199939421894344748),(366,1085473623336812588),(368,105565599924285),(369,77380144776890473952575584),(371,140202632241327),(372,1085495065894256684),(373,127556301946924),(374,2211032737889233837254991509766148),(375,12953460894),(376,562996687833366573),(377,102815948365981),(378,792727003912568876),(379,129205368479788),(380,132503030710316),(381,9445818463005819084973),(382,864775246866546742),(383,995408229403279404),(384,436879402505281556),(385,4612154448317998538788),(386,4612145421327467470854),(388,8707723487088370548897),(389,144297005587174289043343684023242564280326),(390,140203907276902),(391,633898146086091760459672911968),(393,106114751643692),(396,65893984305373307787018284),(397,106114483167379),(398,311992325771710000214114377734),(401,9445818439364708139052),(405,128654337433645),(409,3579060210200169652249),(410,11879686302),(411,1044936278351585324),(412,8892389086208466378796),(420,11510507464160597909575886460931847674859303927814),(431,4612122914322634711060),(432,100067035111527),(437,95668317397088),(463,132506789159014),(464,68726724976685),(468,563009333559140381),(471,1085478023397146782),(485,32644723754743981976821766),(496,265742617940320278),(501,262470492258837264976979705860),(511,2109620689871344523598971118075908),(518,1153027620029792439),(519,106115422871725),(520,7416419867933875028064),(525,1148550409084141721),(526,15638012006),(527,16175145062),(528,7121271975400449507472),(534,132507192090726),(535,2656538328690782707716),(539,163424709612943488351884935172),(543,140750441922747),(547,89070441758748),(549,30529029805961730265759748),(550,108312768168068),(551,109412279795844),(555,414377899861417989),(559,11953868503918762827780),(560,132507191599206),(561,68726658211932),(562,13691846853),(567,179226167279687),(568,179227241021511),(569,179227241136199),(570,118210990497894),(571,14362935495),(572,127556637876326),(577,828752497564360772),(578,34636696854548),(587,436889297707253777),(588,563003834994483255),(590,463918595274227734),(595,1085468677548081254),(598,1783450743219552262),(600,1783483732595408962),(601,554003234286264358),(603,1824016129241743426),(604,3726467505962992566307),(611,129203489095812),(614,563017030879059997),(616,69826370822199),(620,72844901930778955745534048),(624,8892303531561588949088),(625,972895725535322167),(627,122608030015634),(631,8892375579808368754790),(632,572025878662717469),(633,1765436344710070278),(634,110513872101539),(635,77380144857966262831390878),(636,1805968741356404742),(638,486444290798067748),(639,8633945524040033935514),(645,1513254010118275088),(647,132505178579040),(648,968384431072108646),(650,132505178546272),(651,114912455172192),(653,132505178087520),(663,130306959990909),(682,119311441666144),(683,119311441272928),(685,119310501748832),(689,119310434631777),(694,16174669926),(699,29319587342380859885043732),(710,132504641446041),(723,121510732996704),(724,121509793472608),(725,121510666272865),(727,121510666272797),(728,77077913394053206253109350),(738,12913153249393756520478),(740,12913288357382577635358),(741,14610384303065060048941),(742,140202699612256),(743,122610244640864),(744,140202699579488),(745,140202699120736),(746,1144045712696500327),(747,1837526928123854914),(748,4612172464368527310884),(751,1144036915529629793),(753,141304291786849),(754,106115422937251),(760,122610379268192),(761,3136212235147154759699),(762,1153061708513927270),(765,1769972933713297474),(767,9445818439364909662368),(768,121510061940832),(772,141301808111712),(773,9445732885817342951520),(774,8191345279406278180960),(775,9445732885817342558304),(776,9445732885816805687392),(778,9445723876418527690848),(783,1806001730732261442),(784,104465886814355),(785,9445602263284059578528),(786,1751958535203815490),(798,8559861274430962884663),(805,128106528039079),(812,1148520721666203814),(818,999917328266346598),(834,9408663733091710558361),(844,106115691405456),(848,16108068909),(850,572025878663045180),(852,37782732338139442660737068),(854,7121285486749087547536),(860,172884213834880818874759836638673818034182),(861,9445818464107209531494),(864,101166076862611),(865,562992288645881885),(869,2150158272886626212480041504374800),(876,38388006841625159854907437),(892,4612154448318535573549),(903,69825297080375),(913,140750441922733),(920,1004372544080166974),(921,563003285439995949),(923,68726725288027),(930,141304358903904),(932,141304358510688),(933,141303418986592),(936,141304291393633),(938,563009333559468092),(939,166075409153982029772783138995967258312708),(941,9445818464106941382814),(942,14647012050793696116740),(943,14794586003383372529668),(944,262470491963644309505084358662),(945,14462819345579271913478),(946,104466155282579),(951,1049460773397643367),(952,9445818463005349118097),(953,4371118938472626196593694367759398139850702852),(954,1360493835177702119940755692829691473914200082),(958,121504424362044),(960,14646840908510499323908),(961,132504440201318),(964,562997787881611289),(965,3219739),(966,104466155413667),(968,3350811),(970,68725584339012),(973,106115422937258),(974,633902378027490734609299660896),(977,89070442086428),(980,574459794941176400487140368452),(983,495231632795855984555747049604),(984,104465954168934),(987,436899746758729745),(988,855786745819857049),(989,12752183398),(990,3984965150914137309189),(992,3350845),(993,12282151014),(994,130857454297190),(995,574464024742419781414476505113),(996,1085496718383431782),(998,3252549),(1000,3252551),(1003,968378385838825619),(1006,104465954168995),(1010,1085478024404041873),(1012,729663412841750553),(1013,572024229395660831),(1016,900808995714924616),(1020,100059853537308),(1022,563009333559468052),(1023,69827377856604),(1024,102815142985872),(1028,563009333559263261),(1030,89070240825444),(1031,729668911339962396),(1032,132504104607902),(1034,104465886814352),(1038,89070240825428),(1040,140200686117008),(1041,140200551866512),(1045,12819243169),(1046,864780198695960640),(1047,106115691372688),(1048,106114483167365),(1050,70125667436400930001584260),(1055,819744202422255670),(1058,1085497816955330644),(1059,16174686366),(1065,7932969247590541803664),(1069,97318457319579),(1076,729666712316706840),(1078,7121298997547969659037),(1079,17614238560733868625210678562731171846),(1093,89070240825468),(1109,8892235968220457369758),(1111,8892235968219853389982),(1121,1807988108997664309254),(1123,119859318202531),(1124,12550676639),(1126,2535524052635556007099489067450374),(1127,572004985391734809),(1137,104465886814310),(1156,9445818463005349118048),(1158,106115422699664),(1163,72844569857856028568395796),(1168,1085498365368909926),(1170,12953264261),(1173,436884902143959069),(1174,1153061708514443366),(1175,1153061708514181222),(1181,120409074008211),(1182,262470491963644302907209203716),(1183,1648386740300103743),(1186,633898146676441610717922140262),(1188,1085478024068391014),(1194,132504104493158),(1196,32039854998554296940249104),(1197,9445818439364909662361),(1201,33551713334923474141462572),(1203,828762947555868816),(1207,563009333223710749),(1211,77380144785897670455730272),(1217,563006585048506404),(1237,423386197889835030),(1253,68726725025851),(1257,9445602261634255102097),(1266,436884902144081945),(1268,8892375579807764914321),(1279,7379562389336584855597),(1282,999920078253711519),(1285,100065961246871),(1287,436900846606229533),(1294,9445818464106941382849),(1299,56631627382820),(1304,436895897662758932),(1305,11878793260),(1309,102258675392541),(1318,72845197015620544632070284),(1324,563003285440004116),(1327,572025878931275821),(1328,563017030140657693),(1332,11007107220),(1338,869297544769233046),(1339,1044936280432205960),(1341,1148520721666203798),(1342,8670825501387631329426),(1346,563003285440069652),(1360,69822948237334),(1368,51682885672982),(1372,69827377856572),(1375,59380540940324),(1389,106115422937242),(1390,4612172464368527048740),(1395,37782916828106975730958372),(1397,128655344099495),(1401,118210252169369),(1406,454914145604149268),(1408,3837377677627759034388),(1409,3726679198787327729684),(1413,486445391383535689),(1414,50583374045252),(1417,968375087236694163),(1420,50583374045204),(1421,12953354388),(1423,436884902009765917),(1426,35738087776294),(1428,60480052568134),(1433,86321931124780),(1434,391847256133091353),(1436,13422633063),(1438,67626139820052),(1440,563003285440184340),(1441,5192893615759615162255549444726960),(1442,454910297112125460),(1443,81915763957768),(1444,563003283762274333),(1446,292766965087789088),(1447,999917328266346633),(1448,563017030409297997),(1458,1085478023464272017),(1464,391859901523484697),(1467,131949784834093),(1468,47834460635158),(1472,7084410011900531949695),(1473,1153027619291398297),(1477,1153027619828269201),(1479,7121271975400315183248),(1485,8560284664479895593158),(1489,999917878961709203),(1490,3837377677628765667349),(1499,1085495066498482340),(1501,121510733267131),(1515,486444290798067732),(1516,463922444504834121),(1517,6789122479188201341073),(1519,869299193969508512),(1523,84119350771740),(1528,968378385838825631),(1532,563017030879158357),(1533,140203706007647),(1538,4612235513113438814253),(1542,423386199433338905),(1543,563000536660934676),(1555,572025878662840349),(1556,1053962173263855674),(1564,1053962173263904832),(1565,50583239335955),(1566,3800295016303744548899),(1567,2576128492272046993798200480104454),(1568,3837377677628094578708),(1581,1677885447),(1584,36874451373274903599095827),(1589,53332421550100),(1592,101166680842373),(1597,1926992330709070757955680631570436),(1605,409874299294556180),(1611,436900847009046560),(1621,436884902009765913),(1633,842274297670320272),(1636,6174711875),(1641,436879402505281544),(1649,38387896044061079367925786),(1651,4686022466316049661978),(1657,32439284260889),(1658,486447590608248900),(1660,68725181472797),(1662,549493036313698323),(1664,53332488216599),(1673,131400163344478),(1676,572025878327287853),(1680,68725584339004),(1682,3984965149814021595204),(1686,572025878461554743),(1692,38387305919409498479984711),(1700,3579060193705750372372),(1701,117660026429592),(1709,51682885673030),(1711,14832672900),(1719,963874786412527767),(1721,563003286043729945),(1725,4612172464368527310916),(1727,554002134774620228),(1731,68725584134173),(1732,68725987041340),(1735,118780098020886115820675078),(1740,534855080571475257047529177126),(1744,68726657876013),(1746,9445818464105330712752),(1756,7969822189595405746312),(1761,4612235513113774563373),(1762,1053962173263970376),(1764,572010485097168925),(1766,68726658211900),(1768,563009333223923732),(1774,117658147291287),(1778,68725986779165),(1786,15906414724),(1790,89070441889820),(1793,105564190425152),(1794,77380144830929271703249072),(1797,11074158716),(1803,563003285104205849),(1806,4612235516961259749405),(1811,101167352037535),(1815,463926292795432998),(1821,3726679198787327729689),(1824,102816686727343),(1829,869297544769233062),(1830,8560194579841554874513),(1836,129205167038618),(1837,972878135094829192),(1838,463926292661215268),(1842,869278850789572753),(1845,1085497816955330684),(1847,1148548759414038623),(1849,563005485268705340),(1850,130299040931876),(1858,842269349196890252),(1861,69822948237350),(1864,105011884302430),(1876,90716957892709),(1878,12953223205),(1879,4612140932572992053308),(1882,30239120105491),(1888,4612140935321771122748),(1889,12953428116),(1892,1062946280693735557),(1893,140200014717072),(1901,65289927187888124550340744),(1902,1148548761561784510),(1903,1153061706769350815),(1904,1148519072331456665),(1908,79792941346134117385961476),(1912,454914145604149284),(1920,563003285440045115),(1926,7379400247656378327068),(1930,69825498669118),(1931,837753651719577661),(1936,8560118013149794566307),(1940,11074158676),(1960,8191327264457341788313),(1970,38387896264766051968630826),(1974,12349374485),(1978,55616638689246013152632861),(1979,10404346509172259651611),(1983,3579051173862111911956),(1997,59380608049219),(2006,118779397026608461018873860),(2031,572024230066839614)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2292738 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13fa19dc2c91275 0x1e3400e433f8592 0xd0e735801c8683 0x721a2cec90039) (w 0xbcc00e43479d86 0xd2e2c6801c85e7 0x7211dc2c90475 0x396400e4207840e)) (q (w 0xd8e742801c86b3 0xb82069c0d30039 0xb2416042e18592 0xb26207801c8583) (w 0x721b4c6230039 0x1c8c00e436d8d76 0xcd619a801c86eb 0x721bbc8c70039))) (q (q (w 0x31c400e43799062 0xc26184801c86f7 0x720f1c1e30039 0x77c00e4147828e) (w 0xbee17d801c83bf 0x721c0c8450039 0x74c00e438389ee 0x55e0ab801c83a7)) (q (w 0x72025c04b0039 0x174443401d8636 0x8e4485405d99f2 0x2c3f488688473) (w 0x3f4580431b8026 0x8e44ba40fd88ba 0x234400c88608473 0x3e429b4385918a)))) (q (q (q (w 0x34041f040f98a4a 0xbe40e5438f86aa 0xd6417b81a90306 0x19740f180168353) (w 0xe601c8d5e86b3 0x37d218dc0150635 0x28c3b887e50076 0x80e101829c8077)) (q (w 0xa7643580191281 0xe6e43e801912f5 0x17fa0aec3c702b9 0x230a1d1c6990452) (w 0xc1c0a7848500aa 0xd3c1c6891680ab 0x5960b2893c860f 0x39c21d86dd066d))) (q (q (w 0x3240638550866f 0xa5414b80ed02c2 0x7ac1a28361101e 0x374444a8687046a) (w 0xd1c0dd80f51632 0xe4c2c882730182 0x22840d283670282 0x1a4444c40c7913e)) (q (w 0x6ee32e808482c3 0x164406381611132 0xe4c45081a5113e 0x22840d2889f013a) (w 0x228420d889c813b 0x27604e885d0726 0xa467e845d02c9 0xac410882d90b22))))) (q (q (q (q (w 0x63c0f08235110a 0xd1c082880f0462 0x1a24347837901ce 0x226432e86170d22) (w 0x106444488170282 0x1a1c44f809d0dfe 0x5ec37d83a6818f 0x1fac5a083cd0792)) (q (w 0xb6421c859114b2 0x3407386ff0832 0xd540bd8ce282cb 0x220c2c887eb110a) (w 0x32c4b38215075a 0x3b407781650612 0xa84018810f01ba 0x39c37f823503d6))) (q (q (w 0x1e3c06080f5001a 0x3425b861f0f7e 0x227c04e888901ea 0x1a44344868f068e) (w 0x22640638687113e 0xe747ef40c7913a 0x14b42c486fd0eae 0x1c6438b8b5108ba)) (q (w 0x185c67e8b0b0c5a 0x1bfc40b88990cba 0x3be063889f013a 0x1bfc5fc82151139) (w 0x596063889f013a 0x3be077888507da 0x91c44688af1139 0x2afc58583ef07e2)))) (q (q (q (w 0xef4442889902ca 0x27406386ff0e32 0xd5c37e4165913e 0x5243de852d0006) (w 0x197430b8abf0c5a 0x220c3ff81651132 0x1bfc444881701de 0x276063889f013a)) (q (w 0x31e1e487c10bad 0x78204ec3930139 0x41444e880f0216 0x3041cb836506f6) (w 0x221c00c885d01df 0x64a0b2c687013a 0x18841a0837b1dc2 0x64e201838b075a))) (q (q (w 0xf3c44a8af31105 0x1bf43ba8521079a 0x6442e8889037a 0x22620d2c09d110e) (w 0x222440b893d0d12 0x22620dec5890b36 0x289c44c421188ba 0x6f410885390046)) (q (w 0x33f40d286fb06b6 0x59444285890b36 0x58444486a90e22 0x3abc1a5888c82cb) (w 0x21740b08899113a 0x59404e88870032 0x1d434380ee82c3 0x6442e81610786)))))) (q (q (q (q (q (w 0x2272077c09d110e 0x22842c085d1038e 0x21742ab80930e3e 0x27444380ef0032) (w 0x444032834082c3 0xe5c1bd8411101e 0x17441738ba306d6 0x155c37a86ff1142)) (q (w 0x174469688a080cb 0x8c400141658b66 0x2afc3de880f0292 0x2e8c050837b0c2e) (w 0x5941cb8be70696 0x22140b083c300ca 0x205c00388831396 0x155c29e80ef1112))) (q (q (w 0x274443801910ba 0x2234585889880cb 0x4c2032c0ef00ca 0x34840e6859b0e02) (w 0x2f645bc871f0e32 0x3bc444888d1e1a 0x28604e88870126 0x12cc55886a71cdd)) (q (w 0x196453d82610222 0x3bc4e58719110a 0x27444380931142 0x4c432e88988263) (w 0x4840c988a08263 0xe2c09883c300ea 0x274443801910ba 0xa03ac065112a)))) (q (q (q (w 0x1c4c37e814906ae 0x185c55f80850f7a 0x222440b88990cba 0x1d444180ef0a42) (w 0x221c1e18065112a 0x6442e8397013a 0x227203ac09d110e 0x13c03a80a1024a)) (q (w 0x6442e8065112a 0x212032c09d110e 0x226432e8075872e 0x6442e80650b22) (w 0x227c077809d110e 0x276085890880cb 0x2262050c5b5192d 0x91c44f85911de2))) (q (q (w 0xe34446829702ee 0x19420f82791292 0x18f2077c89d069e 0x19437f889d083e) (w 0x1a6410a4121913e 0x4c63a586ed0a36 0x118439583cd0445 0x22120b0c6ff0d4e)) (q (w 0x107c0b081310242 0x220c44f834f00ca 0x4861c9889d01de 0x15b40f580c90d59) (w 0x226434880c105d2 0xd3c032841f113e 0x3261c98687113a 0x1c3c18886710d71))))) (q (q (q (q (w 0x3244428e8b09a2 0x222440b812117f2 0x220c44f86ff00ca 0x18f4442412181de) (w 0x227420f8bf90192 0x3bc441889f0dfe 0x21741cc815300ca 0x32644e834f0242)) (q (w 0x1c144108bf90a35 0x1bb43438885125e 0x2443a385b1001e 0x227c1a780c91142) (w 0x3e032889d083e 0x107c13c89e91d95 0x304360880e8193 0x220c0d0810b0096))) (q (q (w 0x222440b80970192 0x227c032889d083e 0x221c00c885d072e 0x146c3ce40ef801e) (w 0x24b42fa892f02b6 0x220c3a28305110a 0x24c45080c901de 0x107c44f8817072e)) (q (w 0x6442e8065113a 0x20d2007c00f110e 0x107403481010a22 0x3e007889280cb) (w 0x3682064c6870469 0x1f343f685a50786 0x3be26a845f07d6 0x4863a583a30429)))) (q (q (q (w 0x192098c221001d 0x10bc0a540658ab2 0x56e18b80b282a7 0x12e20b0c21b001d) (w 0x20c03b416584ca 0x4e40f681da8107 0x64e1e28185084a 0x2c620d2c515047d)) (q (w 0x54607a810902a2 0x3d40848b03001d 0x6360c683ca837b 0xf3c12841c78b26) (w 0x361c36188cc839b 0x64e0c983d90856 0x92c37883eb0c59 0x4dc18187190b42))) (q (q (w 0x76e6c38da10d22 0x338a029c50900a5 0x1e2c2fd817b0cf6 0x8461aa85c50fe6) (w 0x33210dc11506c5 0x23444bd883d123a 0x59c2a4813e819b 0x1242a9413f82e2)) (q (w 0x70e0cc81c282e3 0x4c18d844f0249 0x2e0a110c0150016 0x3ec6454223844e) (w 0x1864345862e844f 0x116c22e8756847f 0xb440cd425188aa 0x242c04989748337))))))) (q (q (q (q (q (q (w 0xb9e12582ec85a3 0x24f2176cd1300ed 0x1bb2152c2a50552 0x173c50243038a2a) (w 0xc461cd8910860b 0xb341398aeb05e9 0x70e0e1800e862f 0x5a216bc2d70a15)) (q (w 0x256a0b4c461064a 0x14643744341872a 0xd8e0dc800e86b7 0x1d74154835d18c1) (w 0xbd2154c4ad0ec2 0x1d2c11142f584e6 0x1a944ba4223869e 0x77a1aec2d102ee))) (q (q (w 0x90c4068115066e 0x21b41d58a7d0656 0x2941c381e70fae 0x28e1f683530146) (w 0x12418341df85a2 0x3d42a78a0b0a96 0x158c00781b50372 0x140c28c80cf1c2e)) (q (w 0x4447d640cf8282 0x1abc22b854d09e6 0x107c4a385630092 0x1cac35386e90cd6) (w 0x24a41c9886d079a 0x29405a81411092 0x2fe434382d106a6 0x33c37f85910fd6)))) (q (q (q (w 0x21b41e6872d0b66 0x24a4115800f0726 0x2944c086ff1092 0x152a067c2d106a6) (w 0x41c024856309ce 0x78c21c81c9036a 0xe34002807b068e 0x23cc1de83bf001e)) (q (w 0x50406788d703be 0x33e16883531302 0x1f400783bb1691 0x41476d407d80ee) (w 0x7262e880768373 0x14540d282ed0dd1 0x77e3a28076834b 0xbdc37485d50469))) (q (q (w 0xcb433580c103c6 0x7d409c842b079a 0x160438a81d3001e 0x16a40d4831a85db) (w 0x1c6a0d4c1d30b4e 0x3c1e2871905da 0x145405881410352 0x1b43a280770dfe)) (q (w 0x34a176c01712f6 0x250402a82f781ea 0x10ac1ed88d105da 0x1d1403b883d0272) (w 0x7d44bd83c500da 0x5c0a081a9001e 0x1b43a280770162 0x160403f4055802e))))) (q (q (q (q (w 0x1a1c38c8717078a 0x1dc4bd86ff00aa 0x15600b806d0e8a 0x7f40f788c30845) (w 0x247441e84250512 0x2c447683b907aa 0x1c84036875100aa 0x25ea02ac41912f6)) (q (w 0x53a02ac0550416 0x39cc3b080bd05ee 0x23446558dcd1b12 0x20f41e983cf07a2) (w 0x1dc3a28201123a 0xee44ba806d00aa 0x1dc3a283b913ca 0x81a03fc06d00aa))) (q (q (w 0xeb440e85ab0306 0xbcc0e987651776 0x15ec1c081ca8163 0x2794161807b028e) (w 0x74c05883cd1046 0x104007807f11da 0x1b402a80770e8a 0xba203fc97b002e)) (q (w 0x1b02058c017083e 0x25c00b40bd8182 0x2c402f80bd103a 0x21c41cb805500ee) (w 0xe5c05e409780fe 0x1a1471383348163 0x2f61c8818f04e2 0x55c130822f1281)))) (q (q (q (w 0x207402f8115052a 0x185c1c88007017a 0x4fc3a140bd8216 0x95c0408031045a) (w 0x25c40d18edd0702 0x2b419383251c5e 0xd8412d8941014a 0xa540ab864b04c2)) (q (w 0x207402f81150096 0x50a025c0170216 0x23b202fc0b30bb6 0x1d1436e80af03c2) (w 0x15403b800f00da 0x42c0c7829f11a2 0x1b40578744814b 0x2be02a807711da))) (q (q (w 0x1dc052806300bd 0x208c76f405f80aa 0xa5c03186d50166 0x1a9c3218261052a) (w 0x1dc0c7810b00be 0x984122405f80aa 0xad402f40a59c5e 0x2bc14d80a512e2)) (q (w 0x55c4a08b33001e 0x234430b804b031e 0x15403b80b1017a 0xe5c20c80170cba) (w 0x25d403f8871012e 0x1dc3a2806c8097 0x3ba02fc01700aa 0x4dc6c481db004e)))))) (q (q (q (q (q (w 0xf0c34886f915ba 0x197402f804512f6 0xc344ba804b123a 0x9e00b805500ee) (w 0x1dc03680cd0e89 0x9c00b804b00aa 0x3ec0fb819e804f 0x1562878e048097)) (q (w 0xe1c0f3828506fd 0x67c038817480bf 0x173403b407f833a 0x2965fd8076812f) (w 0x2412057c163001d 0x24c01340b1804e 0x2f61a887708127 0x13ba066c82b0611))) (q (q (w 0xd3c12940ef883e 0x4fe1c3840c8273 0x129a0a1c0c105e9 0x1bfc39541478712) (w 0x5d61c3828682c7 0x6b20c7c52304c5 0x1874141419d8ab6 0x68e22283ea833f)) (q (w 0x2512025c5930095 0x166c14641a9883e 0x6fe0e081be835b 0x1ef20e0c3c51011) (w 0x22c15541cb8c2e 0xee1a8803a8117 0x7c205dcc5b0175 0xe7c0d241d39992)))) (q (q (q (w 0x30e3f580c2834b 0x1da0edc74700ed 0x24403b41ef8806 0x7c635b80768123) (w 0x1da0fac6bf00ed 0xfcc03b41fd87f2 0x81e20580768403 0x1da105c40900ed)) (q (w 0xff403b422d87f6 0x94e2038076845f 0x1da12bc40500ed 0x174c03b425b8e92) (w 0xa0e3a0807684c7 0x1da142c73d00ed 0x1cec03b42878e7e 0x1de3a180768513))) (q (q (w 0x177a026c7210099 0x1c8420b428d8e42 0xa7e3908412852b 0x178a155c7210ea1) (w 0x61c00742ed8e42 0x6260c4800e830f 0x3a0c0c181001d 0x62c00741838306)) (q (w 0x21e043800e8317 0x3a084c109001d 0x8640074107820e 0x85e10b800e8433) (w 0x3a10ec21d001d 0x43400741ab8356 0x206040800e821b 0x3a0d7c1af001d))))) (q (q (q (q (w 0x834007407b80f6 0xbce2d3800e841b 0x3a17ac5a9001d 0x83c007421f843e) (w 0x6ce0d9800e841f 0x3a0dac1b5001d 0x664044400f8362 0x43e0cc810e8113)) (q (w 0x20020cccb651985 0x7d405941b1843e 0x1a9c1568090860f 0xc264238b42855b) (w 0x2aa186c8471b49 0x1543f24325883e 0xaf219bc8470cd6 0x211c19b806700aa))) (q (q (w 0xaf633585150166 0xcde10f82f30c21 0x2ca1a8c20f0165 0x241a1bdc8150416) (w 0xe06235847516e2 0x20b20a2c1450921 0xa621c5c10d020e 0xd8412980b3066a)) (q (w 0xa661d883ad0642 0x2cc10f851701b5 0x20b403080810436 0x61c0c5833506ee) (w 0x2e0404b40db8306 0x86e179857f060a 0x21c17a81b10369 0xec4190821b0632)))) (q (q (q (w 0x20b206dc0db075a 0x62c1d841b1830e 0xa120dac29b06ee 0xe7c05c421b83de) (w 0xc162ac804e8173 0x1cb2190c0911241 0xcd638583a718f6 0x13cc3b0809519e9)) (q (w 0x1cc22984da86ef 0x12a2039c6930b2e 0x23ca017c4a1005e 0xe764cc89290db2) (w 0xa2218dc31b1871 0x7943ad439f83be 0x107c14482850be2 0x9ac01c84e08747))) (q (q (w 0x287201cc55b00d2 0xed633585150e96 0x8b6117822d0165 0x3021dbc1310885) (w 0x82416c43b9855e 0x57c13685ae8797 0xee417483650212 0x19fc36786cd09d2)) (q (w 0x24420afc36b0da2 0xba6049826d8ffe 0xc9c1e7c3b9052d 0x19fc36684e902be) (w 0x40c048415f8da6 0x40e35389110ffe 0x5cc14e829910c5 0xf1440980911d5e)))))))) (q (q (q (q (q (q (q (w 0x40c1cd80190126 0xbcc03683850472 0xc9c1e5831b0af6 0x57c1dc83cf04c2) (w 0x1b3427486870b02 0x40e369867f0d9e 0xe6c0afc3c50e3d 0x7bc4b788e08533)) (q (w 0xa6448887ff050e 0x160418d857905e6 0x19fc36784e90d0e 0x1ffc0dd80908533) (w 0x1604488890b00da 0x37420ddc6cf0d0e 0x253217bc58105ee 0xd0c2bc819d1616))) (q (q (w 0x7d404882f71332 0x1b3c343806d0126 0x5dc0dd81030532 0x13a433f82af0206) (w 0xb5400c826c8207 0x1a1c2c0815e8377 0x219407d8dd082bf 0xbcc036831102be)) (q (w 0x13a434385810636 0x40c1cb867f0d9e 0xc8a081c1030726 0x16bc30084c9055e) (w 0xe4c1a783b70dda 0x57e3a5810309d2 0x26644a680fb17ad 0x107c0af426d90fa)))) (q (q (q (w 0xa660ef83a282bf 0xa2217bc0910745 0x115469243278392 0x25344cc897b0cc6) (w 0x1604692806c8773 0x115403643cf8d0e 0xa221e7c1df079e 0x40c6e282898af2)) (q (w 0xf461e781df09d2 0x1c740e283bd02f1 0x1d7c38182c50f1e 0x16cc2a180df127a) (w 0x20cc48a8249073e 0x77c19389430a42 0x27fa012c45b004a 0x9455f8ae702be))) (q (q (w 0x2c3458c86870772 0xc9c4a185811282 0x19bc1e781df0206 0xf4426485af034e) (w 0x2ce417b402589d2 0xe7a012c1df004a 0x260414c8bd90b66 0x25d44a381df064e)) (q (w 0xc6a012c103004a 0x1bb425080e70ab6 0x2c22682690a2a 0xabc33580150026) (w 0x2e01281df09d2 0xc42009c66b0049 0xa0c12982e10e3e 0x14540ef830d04c6))))) (q (q (q (q (w 0x1a1c2c0804f024a 0x69c0ef83a3004a 0x8b41318282802b 0x1bb400a83531022) (w 0x14540ef800b0026 0xc9c0ef8289004a 0x261a005c10303be 0xed2009c0fb1632)) (q (w 0x16041dc40158206 0x1a1c2c087ff0d0e 0x14bc00540258016 0x5600a802481bf) (w 0x54012c0931221 0x261a00ac00b01be 0x253422a8b0d064e 0x542c081df0172))) (q (q (w 0xb9c5d2415f92f6 0x14d429d85230a4a 0x25341dc866308aa 0x24c488874b0172) (w 0x215400a858102be 0x25320afc97b126a 0x24440e1818d0272 0x57c048842d0126)) (q (w 0x215400a858112f6 0x4e4488415f926a 0x1b920bcc0150126 0x5e40ef85150cd6) (w 0x2e6c0174179802a 0x1554009887c838b 0x19ac0e240138ab6 0x1a9c594846b0026)))) (q (q (q (w 0x57c2c081c302f2 0x72402840138a2a 0xc44049816103be 0x71402781391222) (w 0x14540af80150cd6 0x4c25f84c90b5e 0x156c09c83108027 0x3c82009c0150026)) (q (w 0xacc1d5415f84aa 0x2440ed828482f3 0x137c01681ea8387 0x235a016c07909d2) (w 0x7aa03cc84902e6 0x5435041c58d0e 0x1ce282807284d3 0x4ac4c385b51561))) (q (q (w 0x2844c342838222 0x59c0b681e90ab2 0xd5c0b240a18506 0x284437893d05a6) (w 0x374082869308ba 0x30455f8a27047e 0x24d442a82471c16 0x25ec32e839700d2)) (q (w 0x59608483648143 0x1e3c0bf41678782 0xcc427c85770a6e 0x2d3421583d907ae) (w 0x25ec0fd8593084a 0x5b642a80f50212 0x5660ac821712cd 0x5b446e8151000d)))))) (q (q (q (q (q (w 0xb9c5eb415192f6 0x162c58085390a4a 0x26640c684550cc6 0x24d442a826f129a) (w 0x382c4bd810901ea 0x155c4c3416d820a 0x160429c860f0a42 0x24d442a818d08aa)) (q (w 0x84c0ce894d1332 0x5b4423833d04c6 0x25ec08480f503be 0x155c1318f5082ff) (w 0x5440bf80168427 0xe5c0828e0b02ce 0xd3c0b641058126 0x268c0828911072e))) (q (q (w 0x54611681c2820b 0xeb2071c7eb01c5 0x42411c416d8306 0x5e612b817882ff) (w 0xd920b6c25302d9 0x3041cb8be7025e 0x266401384190472 0xf40168464825f)) (q (w 0x61c406811500b6 0x85c0078363149a 0x5b417c80b300f6 0x4bc1e2817f036a) (w 0x266403c88f302f2 0x265c20c82d10472 0x10645f38238807b 0x23cc0f787b880b7)))) (q (q (q (w 0x266402d80c119f2 0x8e401e82d1004e 0x8ec1be403d8832 0x1e6105837c80b7) (w 0x44409589ab1301 0x61c1d680f3079a 0xd2412e8255101a 0xbc46908da106ca)) (q (w 0x6840e688f3030a 0xf449488490786 0xb441cb814102fe 0xdea08ac0270832) (w 0x4f4103815917b6 0x2032097c39706fe 0xd9409ec25d04aa 0x45446b812f0252))) (q (q (w 0x5fc1cb899905a2 0x45620c82390832 0x265a0acc1ef06fd 0x4f424e8947115e) (w 0x444094812d04c2 0x56400388e306fa 0xe5c1688e4103de 0x1d82096c4190472)) (q (w 0x1c040fc81ed05e2 0x1c6c0c981850e06 0x5fe0d0859f0782 0x24a4424812d11ae) (w 0x26640138115007a 0x9c4cc859f0582 0x9e01e81150782 0x9c4858177132d))))) (q (q (q (q (w 0x4561148b8a807b 0x8b434c839d12e9 0x235c013890b022a 0x9c4858191007a) (w 0x10f415d8208807b 0x13b4044412d8876 0xd1c0a180cd0062 0x4c411481d70182)) (q (w 0x265a018c0271216 0xf409680310646 0x258a018c0271216 0x25d43fe8a8509ae) (w 0x3c54060836501ea 0xf649483e309a2 0x8ac044c21d0165 0x212416489751192))) (q (q (w 0xda4013890b1252 0x242c000803d11e6 0x6da096c031004e 0x45c106821d0626) (w 0x4fc4798de5022f 0x9c485812d11ae 0x7f402f412d8062 0x37941d688f280bf)) (q (w 0xaec189885b041a 0x9c485843b087a 0x379410e84428263 0x80411688f3014e) (w 0x9c485812d0262 0x1a5407240a78062 0x37941d08d8906e2 0x23cc1de870506aa)))) (q (q (q (w 0x242c49483cd0402 0x20445bb40e5804e 0x4b66f283a1041a 0x23cc464815b01b1) (w 0x10ec21e80d5025a 0x17c46b80e501ab 0x29c01880271216 0x9c06a890a80bf)) (q (w 0x87206ac0a70062 0x1bfc018800514c2 0x20bc05383bd00be 0x354013890b11ae) (w 0x14278811c800b 0x17c05380311252 0x8742ff8996800b 0x14479869909e2))) (q (q (w 0xc4053805f01aa 0xf2002c0271216 0x37944cb81db023a 0x14013890b1252) (w 0xf63a589968063 0x9c48580050062 0x242c01e80048063 0x60c059405f804e)) (q (w 0x16ac06740a7921a 0x243419f8433097e 0x242c19d8187075a 0x4f41768975004e) (w 0x25d400086a509e2 0x3560ed8996819f 0xd1c013890b019e 0x242c01888f3000a))))))) (q (q (q (q (q (q (w 0x25d2067c05f004e 0x3d46fe8d490456 0x33c494884901b3 0x3641b240cf80be) (w 0x17c4948849019e 0x99c3578314819f 0x7fc33286cb0ec6 0x52c0a789470222)) (q (w 0x7c22b809b0b66 0x17ec49e81db0186 0x1a345bb82d31302 0x303c58c84d705b6) (w 0x3459e8c3b1ba2 0x43c0da8591150a 0x21241b280f512ea 0xc447981411252))) (q (q (w 0x1402f80271216 0x33c11880090022 0x242c27880d48013 0x954004400d804e) (w 0x8741b14009819e 0x131c42985ab0066 0x3774078818b097e 0x29d456d832b063e)) (q (w 0x1ccc479879b1c96 0x9c485800d12ea 0x504013890b068e 0x95400488d7000a) (w 0x37f41e3835c801b 0x3412a800911ae 0x46060800505da 0xdfc11b80ed1019)))) (q (q (q (w 0x3401b801103fa 0x2446b80271216 0x9c06a890a801b 0x28c4294011800a) (w 0x2c6447989810592 0x9c48583c7077e 0xbb41ae836501ea 0x164400488d7000a)) (q (w 0x7e006801112ea 0x1082018c6dd02bd 0xc40f581ab00f6 0x1e6a018c36501ce) (w 0xef44798e4b0486 0xd7400f8dfd0062 0x3400882ed06ca 0x235c00280271216))) (q (q (w 0x242c002803d0012 0x16dc0714005804e 0x12004c6ff0b0a 0x16013890b0726) (w 0xe541ba807d09b1 0x21dc0ed834111e6 0x9c485834f000a 0x344e9822c801b)) (q (w 0x21dc0ed8395069e 0x36013890b000a 0x10f4221822f1021 0x460ed83950432) (w 0x23ca00fc4f10019 0x1ffc1df868703c2 0xde400e880d14c2 0x1443b8599003e))))) (q (q (q (q (w 0x242c1a7800d0dfe 0x3464479401f804e 0x3cc4ba81870b22 0x2f9c1b2813d0256) (w 0x44c0801f0212 0x21dc1ca803f11ae 0x34013890b000a 0x23cc67c8974801b)) (q (w 0x21dc1ca800d0242 0x7e013890b000a 0x7c018c34f076d 0x21dc1ca800d0e96) (w 0x265c013890b000a 0x9cc5ef40059332 0xb414d81f2801b 0x62c0c385ab05fe))) (q (q (w 0x3e03d8363001e 0x182a00fc2630339 0x94c059402781be 0x1c14063402d8652) (w 0x1c5c231845b0e06 0x5b405940339af6 0x1e5c126403782f2 0x33d4011861b0c4a)) (q (w 0x198c5eb86350c5a 0x7c41c1403d88aa 0x25c17a80150442 0x1454028861504c6) (w 0xcc38f401583be 0x17e2ad82e28067 0xc9a00fc0ad003d 0x35fc602407d83e2)))) (q (q (q (w 0xeca051c69108aa 0x16e10d81ef00b6 0x182a061c2070165 0x2e0058343012e) (w 0x584084839704d5 0x1740da88e0818f 0xd4430840cf8716 0x7d461c8097066e)) (q (w 0x29a206ac1a7032e 0x166c01e40d98212 0x11543318d250f2a 0x8cc1b7838481cb) (w 0xc37d80d3079a 0x14d4067828707fe 0x7243ca8c3b08ae 0x1a3c38a8b0d120e))) (q (q (w 0x219447e882701ca 0x115433180c101b2 0x3dc29c40038162 0x33cc1d28f7702f6) (w 0x17406940f186aa 0x238438280f1118a 0x1e3c150807b006e 0x1a3c30f823503d6)) (q (w 0x3943ca86870d12 0x219447e84550006 0xe05880c101b2 0x27437680df01a9) (w 0xc480866b0a2a 0xe002890f1466 0xc02ec1df002d 0x17ec11981228007)))))) (q (q (q (q (q (w 0x1bec07f8ba5049e 0x5bc07c86890d1e 0xbf407285350a76 0x2c3447e88270282) (w 0x356331859f08aa 0x35443280fb0a75 0x241a078c59f08aa 0x25c58c860b0aaa)) (q (w 0x65c4328c3901f6 0x2741a580df034e 0x243c07889010a2a 0x2c4001859f000a) (w 0x9e4190400380ba 0x37e22a8482812f 0x240203cc27500f1 0x197433180910606))) (q (q (w 0x244207bc1df0cb6 0x98401040038006 0x166c20f844b0f52 0x2f5c3ca8b0b0c5a) (w 0x91c12583971a4a 0x198c22a84fd121e 0x860028691104e 0x8601080c71201)) (q (w 0x1540f882af1211 0x7c270830d108e 0x1a4487866b0a2a 0x167c0c689010ab6) (w 0x23f441380050042 0x231405889110006 0xab413c89208043 0x11dc331890f063a)))) (q (q (q (w 0x14f400288271202 0x7c70188aa80ab 0x156c034890f1cb6 0x84003839100aa) (w 0x28a010c0b100ba 0xa1a051c59f078e 0xb60e48327005a 0x3494316824b01d1)) (q (w 0x1a443ca84fd17ae 0x2444063c4550cc6 0xbcc18440e9904e 0x1454028860b041e) (w 0x7242aa890f0cd6 0x30e40f886e480a3 0xc17982f504d2 0x87c183830c81f3))) (q (q (w 0x8f407c830f041e 0x241c487866b0a2a 0x2c4074890100a2 0xc0108865118a) (w 0x1c0c49e4051800a 0x118c38b845d0492 0x1a4461d8d250bb2 0x17402840e9835a)) (q (w 0x3ec2cf8dd080a3 0x2c4488869100a2 0x14001802110ca 0x83c131830e80a3) (w 0x24415e82ae81ff 0xc3448481f103ea 0x145407c80ff108e 0xc48380550cd6))))) (q (q (q (q (w 0x2c448780510042 0x2c441380c680ab 0x155407c860a821f 0x43c480866b0a2a) (w 0xc00280550392 0x243c488802110ca 0x3e61038bf080ab 0x7bc1c48d6f02b1)) (q (w 0x15602e8054821f 0x238402d8ddd02b1 0x380a02dc15d0e0a 0x24042aa83af0596) (w 0x3e442380f70146 0xe24487805b0392 0xc00280b11222 0x17402a80510042))) (q (q (w 0x8606080d88007 0x58403d80630265 0x3db460740518216 0xf142cf80c1072e) (w 0x20c1a140558042 0x16e156809906da 0x560b0855b0029 0x16e4a6866300b5)) (q (w 0x156c28a800b1211 0x5c02d800b8216 0x1560588055130e 0x7ac14e868701c9) (w 0xdc10f807b032a 0x5c0b9810b10c6 0x219c40988610182 0x27202dc01910fa)))) (q (q (q (w 0x1c7c00b829d0d0e 0x16c1e2859f1d5e 0x18e058801910fa 0x389c37686a70481) (w 0xa741d7866b0a2a 0xe241ac81e3063a 0x18c00b810b0182 0x6402a8813040a)) (q (w 0x30a202ac05d0162 0x20cc17982f502e6 0x54307802d1196 0x155c0e4816100a2) (w 0x5c03e853d000e 0x14540138908802b 0x1461128976804f 0x5430785811d5d))) (q (q (w 0x1440168f1702c2 0x560e48557002e 0x232c419817311cd 0x3c5c00a859f1d5e) (w 0x42c0138051005a 0x155c0e480b1002e 0x15402e853d000e 0x2cc0248212800f)) (q (w 0xc9c02881f50122 0x155c0e480170016 0xc02a800700ba 0x7b415f4007800a) (w 0x99c02d83c5084a 0xf3432e86170c86 0xa1c05a86a70122 0x77c431802d064e))))))))) (q (q (q (q (q (q (q (q (w 0x724430801702e6 0x6443e881310ce 0x2bc308400b8162 0x146c06f85810b3e) (w 0x1e445780b3053a 0x77c060838901f2 0x1c43e800b002e 0x6400280550392)) (q (w 0x242003c0030162 0x7c092830d009e 0x115437c400b8a2a 0x260c23840158cc6) (w 0xd243e882471ab6 0x34846e685cb06ca 0x5fc08481ad030a 0x250c4658833122a))) (q (q (w 0x2c00a83c30032 0x2e00b81df072e 0x7e23b808d012d 0x77c00f803900bd) (w 0x5403c836b002e 0xc002800b0722 0x5c15683248017 0x11f422a8477013e)) (q (w 0x7d4186401f930e 0xdac00b81df0a2a 0x156c034826b1b72 0xe5c082801f129a) (w 0x2e00280030016 0xe60b0810904d5 0x67202ac29111cd 0xb402a8027067a)))) (q (q (q (w 0x5400b81df00a2 0x155c0e48003000a 0x4141b240278016 0x7245d183971c16) (w 0x2c400580270aae 0x924045400b800e 0x11c405b898305ca 0x1eac6ad88cd057e)) (q (w 0x12dc3e88349037e 0x172c6e68d2103a2 0x21840bf81ad030a 0xf0c348881310ce) (w 0x9e00c887d002a 0x9e40488e270619 0x167c07f80b2805b 0x13c042803b0b02))) (q (q (w 0x77c28a802d0cba 0x9c1c48079002e 0x5414e8691040a 0x2c4003801910fa) (w 0x9e001800b000a 0x77c28a877d0c15 0x21f41e18691002e 0x9c0e485550032)) (q (w 0x2c43e8015053a 0x2c400c8005000e 0x99449e40038006 0x2e1c98002800f) (w 0xc116825b022a 0x5c0058214802b 0x3102001c0150006 0x144a6826d05ce))))) (q (q (q (q (w 0x25ec07d893510aa 0x424434400b90fa 0xb0c0078107021a 0xa8a007c037036a) (w 0x37c48040158122 0x9e06083970696 0x2c44888591002e 0x11cc0a2402d90ca)) (q (w 0x8cc3e783731b32 0x74c31385fb120e 0x115c2b18795161a 0x11f422a8ef115fa) (w 0x6b40a088fd104e 0xee058859108c6 0x5ec594893f074d 0x1f3c401879108de))) (q (q (w 0x126429185fb0bae 0x23f448380150c2e 0x5648083550e0a 0x303458685b504a1) (w 0xe3c01d80150a42 0xdc470870506aa 0x8d4462807b0542 0x118c34380d303d6)) (q (w 0xcc0d68c3b019e 0x5c2c888fd104e 0x560588a330182 0x24448083810155) (w 0xd6432e8663118a 0x2c400b80150cb6 0x7dc07d835e802b 0xc00280b1002a)))) (q (q (q (w 0x2041b087ae802b 0xce0f5823500f6 0x1448880150059 0x164403a40158006) (w 0x1644042402d8162 0x25642f7403b8162 0x3c027c0b503d2 0x118c43183c5006e)) (q (w 0x39478087370e3e 0x5c0168867035a 0x1d52016c0b10b22 0x13a028c021078a) (w 0x1c0401b800f035a 0x2fe443183c50e06 0x204c43081730eaa 0x164400b805110ce))) (q (q (w 0x2c4016866306b2 0x14943c084b0801f 0x14d40c783c50046 0x11547608ef115fa) (w 0x312011c5911992 0xf1458f85ef1b12 0xb62c88cc903f6 0x218c0f5807b006d)) (q (w 0x3c04011802d0042 0x1a3c06080170216 0x2c400786870d12 0x3e00a8003000a) (w 0x5c1a58f751299 0x2c4060839702ca 0x3c43e8003000a 0x3c00c80b0801f)))))) (q (q (q (q (q (w 0x116c692400f802a 0x34942c7803c802b 0x4ba011c455031e 0x4241b28e0b0252) (w 0x1a041ad402d872e 0xa04129825f0166 0x61c09d83ad0762 0x42417083651c06)) (q (w 0x1a407780910f8a 0x198c480871f072e 0x1644042865b0cba 0x2c41cb89110d22) (w 0xc00b8005001e 0xeac0ee83b0806f 0x1f9413b832b0166 0x11441c083210f92))) (q (q (w 0x3a433585350cba 0x2fe406386f31202 0x164434888fd104e 0x380c1c58364807b) (w 0x43c0f7808f0fba 0xb8401e88c50712 0x164438f891110ca 0xdc48886910162)) (q (w 0x5c0078003000a 0x2c42c88136806f 0xc0078037007b 0x59c437404f800a) (w 0x13f467a858f048e 0x11540c786631a4a 0x124400d8ee880a3 0x1dac16f84731602)))) (q (q (q (w 0x1a2c04a886f0f9e 0x63c29e80510d26 0x198c22a8045003e 0x24d442a83970282) (w 0x23e40c380f28037 0x9845bc8b250222 0x261c055813b08d6 0x382c05080650122)) (q (w 0x253433580d904ba 0x237200dc1090036 0xdc058801b005a 0x14001800f002e) (w 0x19c061401b809e 0x1e432e81470f76 0xe142c88389010a 0xf41cd401f8162))) (q (q (w 0xc00280370036 0xc040a9401b801e 0x13cc02c8cd2805b 0x10dc0168d8f0ed6) (w 0x12ac18284a4805b 0x121c21b814c806f 0x140c01b403d8492 0x197469284510bde)) (q (w 0x140c2288036809f 0x11c66485ef0616 0xde2c986170cba 0x24ac1e680a5141d) (w 0xcbc19882d680a3 0x13c048805080ab 0x5c33581fb0b26 0xf6402a404f80d2))))) (q (q (q (q (w 0x23742f7842b084a 0x1a2c42a8037028e 0x164c02786930d22 0xf040fd80690162) (w 0x6c00b866b08fa 0xde0028003001e 0x219c40981a1003d 0x7e05880190622)) (q (w 0xdc00f86910735 0xc002800f002e 0x25343488808803f 0xee201bc3c1008a) (w 0x3c1e0801f0eaa 0x2c400d80030b26 0x1e410380a8809f 0x1461cb814711c6))) (q (q (w 0x1ba443785030515 0x24d446e842b065a 0x1a4c348868b10aa 0x244028804f0d0e) (w 0xf040fd8037083e 0xc002801b001e 0x1044354037803e 0x116401e4041929a)) (q (w 0x161c4378377047e 0x1dc2d985eb0bda 0x21f43dd88dd07b2 0x3e6c0e083cd10aa) (w 0xcbc19880731256 0x198c1e081fb163e 0x73c3b0403d808a 0x24ac28185ed0516)))) (q (q (q (w 0xcb419783310dd2 0x1a2c42a8935163e 0xf434386930d22 0x104022841f0122) (w 0x7ec0028017006e 0xc00d800f0782 0x1a441d4401f803e 0x3c0018911006f)) (q (w 0x3e002801f0036 0x1642e480bf0bd1 0x1b9a00dc76b0fe6 0x80c12381f51cea) (w 0xd3c0ed866b04de 0x3c0348399007e 0x253200fc017000a 0x71c4bd403d806e))) (q (q (w 0xf401b8855126a 0x1400f80030022 0xaa2008c017001e 0x1fc59e806f033e) (w 0x12c07d845b044e 0x7e1dd81f70b26 0x53c22e80950035 0xccc07d8a31044e)) (q (w 0x6e0fb85931c76 0x10ec221821d0459 0x106100843e807b 0xbbc116820d0879) (w 0xf61c9803d069a 0x76c01e803710f9 0x2afc124801e808b 0x12c00d853b00e2))))))) (q (q (q (q (q (q (w 0x33cc1dd859301f6 0xdc49a885512f6 0x6e0ed803d008a 0x1b200fcea91155) (w 0x7a025c94d1c76 0x2cc02580bd0d0e 0xdfc03c844103aa 0xe4c01b81db03fa)) (q (w 0x10447c401f869e 0xdc00f88dd0036 0x5c0ed803d008a 0x14008800f0006) (w 0x4601f88d08007 0x110a00dc20d0111 0xd3c376815101ae 0xc0ed8091083e))) (q (q (w 0xe00b800f0726 0x3440a18681062d 0x80411680cd0196 0x9cc1c983750886) (w 0x84438401f8182 0x5c0ed801e806f 0x38a001c003001e 0x52007c5b70b06)) (q (w 0x1dca00ac58f0d26 0x44c0be8267092e 0x68c49e878f1d6a 0xb3c7b2861f0bf6) (w 0x260c0e5862d0492 0xe8437f8bf90c2e 0x2ae43ff85950b0a 0x7e00286910006)))) (q (q (q (w 0xa00dce410035 0x7740594025804a 0x4ac0798e650ada 0xd944c380571c16) (w 0xa340b8403d872a 0x5ac0ee81890ab2 0x15c705812b01e6 0x2374000803d130e)) (q (w 0xe541b28219007e 0x21f401280030212 0x524385817c807b 0x187c49e878f01d6) (w 0xc002823f01fa 0x2a8415283348083 0x1c2c1aa83e319fa 0x1e3c0be80ea808b))) (q (q (w 0x1a025c61f127a 0xf8c67e8e8b1e2a 0x26c02040078e16 0x1060028003002a) (w 0x253402084f50ff1 0x185c02380931cba 0x197407a8c6b126a 0x1e8c11880050006)) (q (w 0x2c2c05a802c8083 0x1a2c383819f0d5a 0x11447c804b056a 0x185c02380150136) (w 0x24d4002865d0006 0x1494173402d8462 0x13d44a68b0b168a 0xe4c1a7802d0ff2))))) (q (q (q (q (w 0x31ac02082470496 0x9404980f50f46 0xc30b803d008e 0xb649a80050cba) (w 0xec4486836116c9 0x23e41b28e0b030e 0x24d41b380070726 0x9845898986800f)) (q (w 0x24f41288c3d0a42 0x1c2c00780dd126a 0x24d430b8047002a 0x1974513823f1cba) (w 0x2b6a007c003000a 0xe1c00788f9030e 0x1fe41c383651c16 0x397411f894d000e))) (q (q (w 0x54012809301fa 0xc30b803d008e 0x3ab401680050cba 0x1e8a003c025005a) (w 0x3e012800712aa 0x87425f85ab0365 0x61c19d86ad067e 0x382c2b6812711f2)) (q (w 0xe4c1b2834f083e 0x4d423b40158006 0x382c3e18783005b 0x1fe41c383651292) (w 0x940038093002a 0x1e4bd800f0006 0x12007c95510d1 0xc00386ff1b86)))) (q (q (q (w 0x21c2012c0b1002b 0x15b414a403d8212 0x3cc34c81811306 0x44b8812b1cca) (w 0x86401f801100ae 0xc00288711e52 0x1c01e8b1b048e 0x7a008c025002a)) (q (w 0x23b42f287f90136 0x20744aa865d0522 0x41c086891d107a 0x540038003000a) (w 0x4601280110832 0x61c356821d0365 0x4743ff88ed0b02 0xb423c401f923a))) (q (q (w 0x7c3fc87c31292 0xe4c20c8f290ada 0x260c20f8b1b069e 0x1a4400180111d5a) (w 0x9400a8005000e 0x460b4829e800f 0x5607d81f71efd 0x1c00282b91221)) (q (w 0x20d200fc0030126 0x1a42ac8a770372 0x44a689870cd6 0x215449a88dd038e) (w 0x141a7803f124a 0x7c00383950006 0x1c00184f110fa 0x7e4bd8007002a)))))) (q (q (q (q (q (w 0x7c1e38c270005 0x21f2003c017000e 0x1c04989110446 0x1cc4305401f8006) (w 0xed400985550d4e 0x1bf4291800b0a2a 0xf8c59a89870be6 0x1c2c0a0874b06aa)) (q (w 0x1432e86170006 0x4e0bb88dc8017 0x7c09088f90016 0xe4c3a5834f076e) (w 0x1c00180931222 0x18440f282948017 0x2524220810308c2 0x145416383b50272))) (q (q (w 0xe4c090834f0e96 0x2c040cd826c804b 0x198c07d81410006 0x4c002894d08aa) (w 0x23e400f800b004a 0x1d2c1a783b71476 0x24c48883930242 0x5c4bd80070006)) (q (w 0xf1c70e80b08017 0x1434880070072 0xe5c001800b0dfe 0x18d412380d88027) (w 0x2404331815d08aa 0x1bfc00286910126 0x4c058800b0006 0xeda009c00305aa)))) (q (q (q (w 0xe4c3a5834f0572 0x2c0018013000e 0x1f741c54013800a 0xe241d783650802) (w 0x3d9449e8149118a 0x92412585890b36 0x1ffc17082cf048e 0x185c52f8abf04fe)) (q (w 0x23f400586ff0d22 0xc0028019104e 0x1184186401f8026 0x9628a80af041e) (w 0xbcc05c842d1871 0x64003826905ea 0x6a2016c01f0026 0x7940cc849b0526))) (q (q (w 0xe243d88279028e 0x16cc4838c0d118a 0xb430a86110aaa 0x1c00c8515004a) (w 0x1832012c01f0026 0x69423085b3015e 0x12a4272828f0dd2 0x16041c0802f0942)) (q (w 0x5041c482e9070a 0x19ac00c80030a2a 0xd41c58362805b 0x303448380e10202) (w 0xbe00c8141070a 0x16cc0178e910f61 0x7c01685150c1a 0x1a4400186ff0026))))) (q (q (q (q (w 0xb6003800b000a 0x1c00f856d015d 0x5042c081ba8073 0xf401c802c807b) (w 0x2c00286910026 0xa9c33e402d8006 0x2ec2fd827d0c32 0x11c41f387270f9e)) (q (w 0x166c1c085450f8e 0xba408d85c10b86 0x50437f8385005e 0x19ac41388fd08fa) (w 0x14348801f007a 0x9430480030016 0xb42aa89070a42 0x960098019000e))) (q (q (w 0x389c0cc849b0021 0xe243d88279028e 0xc335802d004a 0x1434884cd003e) (w 0x2c400580030dfe 0x209c06389008023 0x4c00580050032 0xc2008c0b10022)) (q (w 0x44009c74b0726 0x2c00182b9000e 0x10e2003c017000a 0x22bc5a781d903ca) (w 0x1c7cd80228017 0x2532008c0050cc6 0x6d447c40198696 0xc00a8e8b0f46)))) (q (q (q (w 0x5d4445401f800e 0x7c46e815f105e 0xbac0158e4d04c2 0xd1c0608393176e) (w 0x244443e894d0cd6 0x1c51980170032 0x24440de83468033 0xb3200fc007000a)) (q (w 0x8d4121807b00d6 0x1a1c3d1810d03d6 0x4471d83470182 0x11f400f891110fa) (w 0x1c0028a330032 0x464bd80030126 0x17bc343850305f5 0x164400180070ffe))) (q (q (w 0x1c01380048033 0x1a9c0b1401f8b22 0x242fd81190ec6 0x6b4343868903fe) (w 0x1400387ff0032 0x132004c5910006 0x1a1c08c82350d06 0xd641d7803b015a)) (q (w 0x2446281e30712 0x209c47e80051202 0x28cc00f82d50556 0x1c06080030126) (w 0x138c3e083c88013 0x23140c789070086 0x158c1c480f1161a 0x11f422a8ec101be)))))))) (q (q (q (q (q (w 0x23f400f80c10012 0x5c0028093000e 0x442c880030dfe 0x66003834a8013) (w 0x1a1c1df81e111cd 0x3643f88bf90e36 0x1bfc0608379003a 0x1c07385910006)) (q (w 0x198c22a8028803f 0x141cc8019003e 0x660048011002e 0x1c1b080c917f1) (w 0x2a00fc0030dfe 0x7c007827701da 0xe4c175802b176e 0x39c43983470182))) (q (q (w 0xc0008367000e 0x3d41a3400f8cd6 0x8e0038a85003f 0xa8449e86fb0971) (w 0x316c6358b4104c2 0x30407a8bb7046a 0x8c22e862b068e 0x1a1c3448cc91876)) (q (w 0x19ac00787ff035a 0x39c2c88003000a 0x1fc2007c017000e 0xcc086810712aa) (w 0xe4c3ff80150d0e 0x3c43583470182 0x39c2c8800306ce 0x21a2007c017000e)))) (q (q (q (w 0xebc03080ad171e 0xe4c175815f1c9a 0x19ac07388610182 0x30fc28187b6802b) (w 0x2ca435386af0dd2 0x11c66480e31a72 0x2fe434386890d1e 0x1bfc00286170cba)) (q (w 0x234a011c5910006 0x9dc0768b190016 0x3d45db8061107e 0x3041c982eb12aa) (w 0x540118949068e 0x1c07385910cd6 0x16ec2a589428017 0x1a2434780e30b66))) (q (q (w 0x158c0f1804917f2 0x2c41989151196 0x5c0028007001e 0x2400c85910dfe) (w 0x2bf2005c0030022 0x1644002800b003e 0x2600380090022 0x1ffc476868703c1)) (q (w 0x20742cc871b077e 0x5041bc801d006e 0x39c00180110dfe 0x5c00380090162) (w 0x6cc04081b08017 0x134374400f86c6 0x241c28a866b01c2 0x240401a82b3056e))))) (q (q (q (q (w 0x3c40f582350f12 0x1a1c47080171466 0x167c00281bb02aa 0x24c16a80c10162) (w 0x24c48880070006 0x55c00b40118006 0x30448880d51202 0x5040038005023e)) (q (w 0x4400180930162 0x1c16e80168023 0x33416c40158022 0x9b41ba83930d0e) (w 0x310400b82470e96 0x1c002894d0cc6 0x5443e80fb0022 0xdd40668442802b))) (q (q (w 0x6606082730726 0x8541e583290769 0x1c00a8393002e 0x1d2c00c40158022) (w 0x1c3ff8687002e 0x542cf80110006 0x1b43a58978802b 0x4600a80110033)) (q (w 0x4e0088013002d 0x1c3c26881130421 0x564678cf31542 0x5e06080cf06c9) (w 0xe2c15980af001d 0x2402007c1e1046a 0x3c34380e501b6 0x16042c4801511c2)))) (q (q (w 0x1bfc51980c111fa 0xb540028911035a 0xc0498021070a 0x760098011000e) (w 0x1c3c00a857319cd 0x3c1798318802b 0xa84043801511c2 0x1c5c343823503d6)) (q (w 0x30447e8385003a 0x24440d686ff1466 0x24c01082d5000a 0xc0098011000e) (w 0x4400380170712 0xc04980131222 0x1f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,69825498636343),(1,126),(2,100),(3,45),(4,794709),(5,1253473),(6,869299193969377324),(7,786517),(12,12952797268),(13,7121285486749557202972),(27,46182441386008),(41,11602029736067659326807039755094706603395811319814),(54,2097236),(61,79724055724060),(64,77524495597596),(83,869297544097824796),(88,1572948),(96,1351724),(105,12282134572),(115,132504104607788),(131,10000424988),(134,10000310300),(139,9445602261634723971100),(175,1044936280902074531),(186,869299193969410195),(195,102814740275228),(215,121506035245084),(217,990879889287708700),(218,102815276302364),(226,792723703766818860),(240,1062952328209129516),(243,106115624263846),(270,106113677795356),(300,71335257271255916770066476),(313,12953460780),(344,96218744381484),(356,106115422871596),(374,141303351337057),(412,8892389086208466378796),(418,1062946279082991660),(419,12953223212),(433,990879888884989980),(547,89070441758748),(903,69825297080375),(951,1049460773397643367),(1023,69827377856604),(1038,89070240825428),(1047,106115691372688),(1065,7932969247590541803664),(1194,132504104493158),(1196,32039854998554296940249104),(1360,69822948237334),(1443,81915763957768),(1701,117660026429592),(1721,563003286043729945),(1764,572010485097168925),(1778,68725986779165),(1861,69822948237350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2292738 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (w 0x3e00780190161 0x6cc04081871039 0x460da844706c6 0x3a009c2c9014d) (w 0x9ec0f340098012 0x3a00ac82f10a6 0x2401b400b8016 0x8740094017800e)) (q (w 0x4600480070022 0x16040d781c50ffd 0x111a009c0070006 0x1c4bc834712aa) (w 0x1dbc14b40198012 0x1c3c13081110b66 0x444768e8b1542 0xe4c1a380c10026))) (q (q (w 0x44b882730032 0x1c00488d112f6 0x32000c00f0006 0x361c683ed0036) (w 0xac436e807b04b1 0x352c00a8339048a 0x41c40e827102be 0x241a380c1021a)) (q (w 0xe3408b800d04e6 0xe3408b82ed000e 0x504003800f0006 0x2472000c001002e) (w 0x4058400d8012 0x2d1c1a340018012 0x37240298959017e 0x17bc344868f1ae6)))) (q (q (w 0x21c446881f70ffe 0x140048007107a 0x3c2cc80030dfe 0x25ec00480b10002) (w 0x5d440e40058012 0x3041f681e1068a 0x1ffc476868701a6 0x2c400380031bca)) (q (w 0x400785990012 0xc4bd82ed01ce 0x1c036800f000a 0x3400580090162) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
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
  intro h26 h28 h44 h56 h58 h59 h60 h64 h84 h90 h94 h122
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u114 := (R u122 (R u121 (R u90 Z2981 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2292738 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3816,(R u1 Z6 1),(R u1 Z6 1)⟩,Z777,Z1591,Z2476⟩,⟨⟨Z290,Z3961,Z290,Z290⟩,(R u84 Z997 84),Z1822,(R u101 Z2736 101)⟩,⟨⟨(R Z461 u26 26),Z4067,(R Z461 u26 26),(R Z461 u26 26)⟩,Z1129,(R u101 (R u71 Z2000 71) 101),(R u57 Z3110 57)⟩,⟨⟨Z626,(R Z4141 u114 114),Z626,Z626⟩,(R (R Z1391 u89 89) u123 123),Z2329,Z3415⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3906,(R u1 Z41 1),(R u1 Z41 1)⟩,Z800,(R (R Z1627 u28 28) u160 160),(R u57 Z2506 57)⟩,⟨⟨(R u71 Z319 71),Z3979,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1023,Z1865,(R (R Z2801 u114 114) u126 126)⟩,⟨⟨Z514,Z4087,Z514,Z514⟩,(R u71 Z1169 71),(R u57 Z2067 57),Z3211⟩,⟨⟨Z679,Z4161,Z679,Z679⟩,(R Z1469 u157 157),Z2349,Z3501⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3923,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u65 Z843 65),Z1657,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u7 Z342 7),Z4016,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1067,(R u101 Z1895 101),Z2843⟩,⟨⟨Z546,(R Z4105 u106 106),Z546,Z546⟩,(R u84 Z1219 84),(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3262 u123 123)⟩,⟨(R u7 Z713 7),Z1514,Z2394,Z3604⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3943,(R u84 Z183 84),(R u84 Z183 84)⟩,Z917,Z1735,(R u60 Z2655 60)⟩,⟨⟨(R u1 Z395 1),Z4050,(R u1 Z395 1),(R u1 Z395 1)⟩,(R Z1098 u150 150),(R u101 Z1935 101),Z2902⟩,⟨⟨Z589,Z4122,Z589,Z589⟩,(R u122 (R u90 Z1330 90) 122),(R (R Z2273 u106 106) u124 124),Z3324⟩,⟨(R u71 Z748 71),Z1565,Z2434,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3824,(R u65 Z22 65),(R u65 Z22 65)⟩,Z782,Z1597,Z2480⟩,⟨⟨(R Z295 u69 69),Z3966,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u84 Z1004 84),Z1834,Z2758⟩,⟨⟨(R u90 Z478 90),Z4072,(R u90 Z478 90),(R u90 Z478 90)⟩,(R u7 Z1139 7),Z2029,(R u57 Z3117 57)⟩,⟨⟨Z632,Z4146,Z632,Z632⟩,(R u90 (R u84 Z1422 84) 90),Z2335,Z3427⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3910,(R u65 Z62 65),(R u65 Z62 65)⟩,Z804,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2553⟩,⟨⟨(R u71 Z327 71),Z4003,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1032,Z1869,Z2817⟩,⟨⟨Z522,(R Z4091 u114 114),Z522,Z522⟩,(R u71 Z1175 71),(R u57 Z2080 57),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z687,Z1487,Z2370,Z3522⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3927 u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z871,(R u37 (R u1 Z1677 1) 37),Z2626⟩,⟨⟨(R u71 Z361 71),Z4037,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1076,(R u101 Z1901 101),Z2856⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4109,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,Z1223,Z2203,Z3300⟩,⟨(R u7 Z720 7),(R Z1521 u26 26),Z2408,Z3632⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3947,(R u84 Z187 84),(R u84 Z187 84)⟩,(R Z938 u20 20),(R (R Z1763 u106 106) u114 114),(R u84 Z2683 84)⟩,⟨⟨(R u1 Z405 1),Z4054,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1103,(R u101 Z1939 101),Z2908⟩,⟨⟨Z594,(R Z4128 u126 126),Z594,Z594⟩,Z1352,(R u37 Z2281 37),Z3351⟩,⟨Z758,Z1572,(R (R Z2457 u44 44) u176 176),Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3868,(R u65 Z31 65),(R u65 Z31 65)⟩,Z790,Z1602,Z2485⟩,⟨⟨(R u7 Z304 7),Z3970,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u84 Z1014 84),(R (R Z1842 u44 44) u164 164),Z2771⟩,⟨⟨Z493,(R Z4077 u126 126),Z493,Z493⟩,(R u7 Z1148 7),Z2052,Z3166⟩,⟨⟨Z644,(R Z4151 u126 126),Z644,Z644⟩,(R u84 Z1428 84),Z2341,Z3449⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3914,(R u65 Z66 65),(R u65 Z66 65)⟩,Z811,Z1641,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u71 Z332 71),Z4007,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1050,(R u37 Z1879 37),(R Z2829 u56 56)⟩,⟨⟨Z529,(R Z4095 u56 56),Z529,Z529⟩,Z1196,Z2126,(R (R Z3237 u59 59) u191 191)⟩,⟨(R Z699 u94 94),(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R Z2381 u106 106) u126 126),Z3546⟩⟩,⟨⟨⟨Z141,(R Z3931 u56 56),Z141,Z141⟩,(R (R Z890 u20 20) u26 26),Z1712,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u71 Z365 71),(R Z4041 u106 106),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1083,(R u37 Z1907 37),Z2888⟩,⟨⟨Z573,(R Z4114 u106 106),Z573,Z573⟩,(R u84 Z1227 84),(R (R Z2220 u105 105) u123 123),(R (R Z3313 u124 124) u126 126)⟩,⟨(R Z728 u143 143),Z1555,Z2414,Z3645⟩⟩,⟨⟨⟨Z264,(R Z3951 u106 106),Z264,Z264⟩,(R u84 Z945 84),Z1788,(R u37 Z2703 37)⟩,⟨⟨(R u65 Z424 65),Z4058,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1112,Z1958,(R u57 Z2923 57)⟩,⟨⟨Z598,(R Z4132 u106 106),Z598,Z598⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u37 Z2290 37),Z3380⟩,⟨Z765,Z1582,Z2463,Z3750⟩⟩⟩,⟨⟨⟨⟨Z35,Z3898,Z35,Z35⟩,Z796,Z1606,(R u57 Z2493 57)⟩,⟨⟨(R u7 Z314 7),(R Z3974 u114 114),(R u7 Z314 7),(R u7 Z314 7)⟩,(R u84 Z1019 84),Z1852,(R Z2777 u56 56)⟩,⟨⟨Z500,Z4082,Z500,Z500⟩,(R u71 Z1161 71),Z2056,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨⟨Z652,(R (R Z4156 u114 114) u126 126),Z652,Z652⟩,(R u84 Z1437 84),Z2345,Z3491⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3919,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u1 Z825 1),(R Z1653 u94 94),Z2600⟩,⟨⟨(R u7 Z338 7),(R Z4011 u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1056,(R u101 Z1889 101),Z2836⟩,⟨⟨Z540,Z4101,Z540,Z540⟩,Z1212,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3257⟩,⟨(R Z704 u94 94),Z1504,Z2386,Z3599⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3937,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u90 (R u84 Z901 84) 90),Z1728,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u71 Z370 71),Z4045,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1089,(R u37 Z1913 37),Z2894⟩,⟨⟨Z579,Z4118,Z579,Z579⟩,(R u57 Z1251 57),Z2258,Z3319⟩,⟨(R u71 Z740 71),Z1559,Z2424,Z3663⟩⟩,⟨⟨⟨Z285,Z3955,Z285,Z285⟩,(R u84 Z952 84),Z1814,(R u37 Z2714 37)⟩,⟨⟨Z447,(R Z4063 u126 126),Z447,Z447⟩,Z1125,(R u37 (R u7 Z1974 7) 37),(R u57 Z2927 57)⟩,⟨⟨(R Z620 u5 5),(R (R Z4136 u56 56) u106 106),(R Z620 u5 5),(R Z620 u5 5)⟩,Z1384,(R u101 Z2304 101),Z3386⟩,⟨Z772,Z1586,Z2470,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3820,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z778,Z1592,Z2477⟩,⟨⟨Z291,Z3963,Z291,Z291⟩,(R u84 Z999 84),Z1825,(R u101 Z2742 101)⟩,⟨⟨Z467,Z4069,Z467,Z467⟩,(R u7 Z1132 7),Z2011,(R u57 Z3111 57)⟩,⟨⟨Z628,Z4142,Z628,Z628⟩,(R Z1392 u123 123),Z2330,Z3417⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3907,(R u1 Z43 1),(R u1 Z43 1)⟩,Z801,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2511⟩,⟨⟨(R u71 Z320 71),Z4000,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1027,Z1866,(R (R Z2804 u114 114) u126 126)⟩,⟨⟨Z515,Z4088,Z515,Z515⟩,(R u71 Z1171 71),(R u57 Z2070 57),Z3225⟩,⟨⟨Z680,(R (R Z4163 u56 56) u126 126),Z680,Z680⟩,(R Z1470 u157 157),Z2353,Z3503⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3924,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u65 Z849 65),(R Z1658 u94 94),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u7 Z343 7),Z4034,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1072 u69 69),(R u101 Z1896 101),Z2850⟩,⟨⟨Z547,Z4106,Z547,Z547⟩,(R u84 Z1220 84),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u7 Z714 7),Z1515,Z2401,Z3608⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3944,(R u84 Z184 84),(R u84 Z184 84)⟩,Z928,Z1751,(R u60 Z2661 60)⟩,⟨⟨(R u1 Z396 1),Z4051,(R u1 Z396 1),(R u1 Z396 1)⟩,(R Z1099 u150 150),(R u101 Z1936 101),Z2903⟩,⟨⟨Z590,Z4123,Z590,Z590⟩,(R u122 (R u90 Z1334 90) 122),(R (R Z2275 u106 106) u124 124),Z3325⟩,⟨(R u71 Z749 71),Z1566,Z2435,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3825,(R u65 Z23 65),(R u65 Z23 65)⟩,Z785,Z1598,Z2482⟩,⟨⟨(R Z296 u69 69),Z3967,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u84 Z1008 84),Z1837,Z2760⟩,⟨⟨(R u90 Z480 90),(R Z4073 u114 114),(R u90 Z480 90),(R u90 Z480 90)⟩,(R u7 Z1141 7),(R Z2034 u56 56),(R u57 Z3118 57)⟩,⟨⟨Z635,(R Z4147 u114 114),Z635,Z635⟩,(R u90 Z1423 90),Z2336,Z3443⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3911,(R u65 Z63 65),(R u65 Z63 65)⟩,Z806,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2560⟩,⟨⟨(R u71 Z328 71),Z4004,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1046 u5 5),Z1870,Z2819⟩,⟨⟨Z523,(R Z4092 u114 114),Z523,Z523⟩,Z1177,(R u57 Z2083 57),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z689,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R Z2376 u106 106) u126 126),Z3524⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3928 u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z883,(R u37 (R u1 Z1678 1) 37),Z2630⟩,⟨⟨(R u71 Z362 71),Z4038,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1078,(R u101 (R Z1904 u69 69) 101),Z2858⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R Z4110 u56 56),(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,Z1224,(R (R Z2217 u105 105) u123 123),Z3310⟩,⟨(R u7 Z722 7),(R Z1525 u26 26),Z2409,Z3633⟩⟩,⟨⟨⟨Z189,Z3948,Z189,Z189⟩,(R Z940 u20 20),Z1765,(R u84 Z2692 84)⟩,⟨⟨(R Z410 u137 137),Z4055,(R Z410 u137 137),(R Z410 u137 137)⟩,Z1106,(R u101 Z1940 101),Z2909⟩,⟨⟨Z595,(R Z4129 u126 126),Z595,Z595⟩,Z1353,(R u37 Z2284 37),Z3352⟩,⟨Z759,Z1579,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3895,(R u65 Z32 65),(R u65 Z32 65)⟩,Z791,Z1603,Z2486⟩,⟨⟨(R u7 Z305 7),(R Z3971 u106 106),(R u7 Z305 7),(R u7 Z305 7)⟩,(R u84 Z1016 84),(R (R Z1843 u44 44) u164 164),Z2772⟩,⟨⟨Z496,Z4078,Z496,Z496⟩,(R u7 Z1149 7),Z2053,Z3168⟩,⟨⟨(R Z647 u69 69),Z4152,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u90 (R u84 Z1431 84) 90),Z2342,Z3469⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3915,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u1 Z814 1),Z1642,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4008 u106 106),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1051,(R u37 Z1880 37),(R Z2830 u56 56)⟩,⟨⟨Z531,(R Z4096 u56 56),Z531,Z531⟩,(R (R Z1205 u20 20) u56 56),Z2135,Z3245⟩,⟨(R Z701 u94 94),(R (R Z1499 u89 89) u125 125),Z2382,Z3548⟩⟩,⟨⟨⟨Z156,(R Z3932 u56 56),Z156,Z156⟩,(R u84 Z891 84),Z1724,(R Z2643 u113 113)⟩,⟨⟨(R u71 Z366 71),Z4042,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1085,(R u37 Z1908 37),Z2889⟩,⟨⟨Z574,(R Z4115 u106 106),Z574,Z574⟩,Z1228,(R (R Z2222 u105 105) u123 123),(R (R Z3316 u124 124) u126 126)⟩,⟨(R u71 Z733 71),Z1556,Z2418,Z3647⟩⟩,⟨⟨⟨Z267,Z3952,Z267,Z267⟩,(R u84 Z947 84),Z1791,(R u37 Z2706 37)⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z4059 u114 114),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1121,(R u37 (R u7 Z1962 7) 37),(R u57 Z2924 57)⟩,⟨⟨Z599,(R Z4133 u106 106),Z599,Z599⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u37 Z2291 37),Z3382⟩,⟨Z768,Z1583,Z2464,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3901,(R u1 Z37 1),(R u1 Z37 1)⟩,Z797,Z1608,(R u57 Z2497 57)⟩,⟨⟨(R u7 Z315 7),Z3975,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u84 Z1020 84),Z1853,Z2783⟩,⟨⟨Z503,Z4084,Z503,Z503⟩,(R u71 Z1163 71),Z2057,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨⟨(R Z673 u142 142),(R Z4157 u114 114),(R Z673 u142 142),(R Z673 u142 142)⟩,Z1447,Z2346,Z3495⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3920,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u1 Z827 1),(R Z1654 u94 94),Z2606⟩,⟨⟨(R u7 Z339 7),Z4012,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1058,(R u101 Z1890 101),Z2837⟩,⟨⟨Z541,Z4102,Z541,Z541⟩,(R u84 Z1213 84),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z3258 u123 123) u125 125)⟩,⟨Z705,Z1508,Z2388,Z3601⟩⟩,⟨⟨⟨Z178,Z3938,Z178,Z178⟩,(R u84 Z902 84),Z1729,Z2647⟩,⟨⟨Z386,(R Z4046 u56 56),Z386,Z386⟩,Z1091,(R Z1931 u166 166),Z2895⟩,⟨⟨Z581,Z4119,Z581,Z581⟩,(R u57 Z1253 57),Z2267,Z3321⟩,⟨(R u71 Z742 71),Z1560,Z2427,Z3665⟩⟩,⟨⟨⟨Z287,(R Z3956 u56 56),Z287,Z287⟩,Z954,Z1817,(R u37 Z2716 37)⟩,⟨⟨Z453,Z4064,Z453,Z453⟩,(R Z1126 u94 94),(R u101 (R u71 Z1988 71) 101),(R u57 Z2928 57)⟩,⟨⟨(R Z621 u5 5),(R (R Z4138 u106 106) u126 126),(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1388 u89 89),(R u101 Z2311 101),Z3388⟩,⟨Z774,Z1588,Z2471,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3821,(R u65 Z19 65),(R u65 Z19 65)⟩,Z779,Z1594,Z2478⟩,⟨⟨Z292,Z3964,Z292,Z292⟩,(R u84 Z1000 84),Z1828,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u90 Z469 90),(R Z4070 u106 106),(R u90 Z469 90),(R u90 Z469 90)⟩,(R u7 Z1135 7),Z2022,(R u57 Z3112 57)⟩,⟨⟨Z629,(R Z4143 u56 56),Z629,Z629⟩,(R (R Z1393 u89 89) u123 123),Z2332,Z3424⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3908,(R u1 Z44 1),(R u1 Z44 1)⟩,Z802,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2547⟩,⟨⟨(R u71 Z321 71),Z4001,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1028,Z1867,(R (R Z2805 u114 114) u126 126)⟩,⟨⟨Z519,Z4089,Z519,Z519⟩,(R u71 Z1172 71),(R u57 Z2074 57),Z3226⟩,⟨⟨Z683,(R Z4164 u56 56),Z683,Z683⟩,(R Z1472 u157 157),Z2354,Z3505⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3925,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z859 u89 89) u113 113),(R u37 (R u1 Z1666 1) 37),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u7 Z344 7),Z4035,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1073 u69 69),(R u101 Z1898 101),Z2853⟩,⟨⟨Z548,Z4107,Z548,Z548⟩,(R u84 Z1221 84),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3298⟩,⟨(R u7 Z716 7),Z1516,Z2404,Z3610⟩⟩,⟨⟨⟨Z185,Z3945,Z185,Z185⟩,Z932,(R (R Z1759 u106 106) u114 114),Z2679⟩,⟨⟨(R u1 Z398 1),Z4052,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1100 u150 150),(R u101 Z1937 101),Z2906⟩,⟨⟨Z591,(R Z4124 u56 56),Z591,Z591⟩,(R (R u90 (R Z1335 u89 89) 90) u94 94),Z2276,Z3327⟩,⟨(R u71 Z751 71),Z1569,Z2439,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,Z787,Z1600,Z2483⟩,⟨⟨(R Z298 u69 69),Z3968,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u84 Z1009 84),(R (R Z1839 u44 44) u164 164),Z2762⟩,⟨⟨(R u90 Z483 90),Z4074,(R u90 Z483 90),(R u90 Z483 90)⟩,(R u7 Z1143 7),(R Z2035 u56 56),(R u57 Z3123 57)⟩,⟨⟨Z637,Z4148,Z637,Z637⟩,(R u84 Z1425 84),Z2339,Z3445⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3912,(R u65 Z64 65),(R u65 Z64 65)⟩,Z808,Z1637,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u71 Z330 71),Z4005,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1047 u5 5),(R u37 Z1873 37),Z2821⟩,⟨⟨Z525,Z4093,Z525,Z525⟩,Z1182,Z2122,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z691,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R Z2378 u106 106) u126 126),Z3525⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3929,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z885 u20 20) u26 26),(R u101 (R u65 Z1692 65) 101),Z2639⟩,⟨⟨(R u71 Z363 71),Z4039,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1080,Z1905,Z2886⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R Z4112 u126 126),(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R u84 Z1225 84),(R Z2218 u105 105),(R (R Z3311 u124 124) u126 126)⟩,⟨(R u7 Z723 7),Z1553,Z2411,Z3635⟩⟩,⟨⟨⟨Z247,Z3949,Z247,Z247⟩,(R Z942 u20 20),Z1773,(R (R Z2694 u114 114) u124 124)⟩,⟨⟨(R u65 Z415 65),(R Z4056 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1108,(R u101 Z1941 101),Z2910⟩,⟨⟨Z596,Z4130,Z596,Z596⟩,Z1358,(R u37 Z2285 37),Z3359⟩,⟨Z761,Z1580,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3896,(R u65 Z33 65),(R u65 Z33 65)⟩,Z794,Z1604,Z2487⟩,⟨⟨(R u7 Z306 7),Z3972,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u84 Z1017 84),(R (R Z1844 u44 44) u164 164),Z2773⟩,⟨⟨Z497,Z4079,Z497,Z497⟩,(R Z1151 u151 151),Z2054,Z3178⟩,⟨⟨(R Z649 u69 69),(R Z4153 u114 114),(R Z649 u69 69),(R Z649 u69 69)⟩,(R u90 Z1432 90),Z2343,Z3472⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3916,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u1 Z819 1),Z1651,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z334,Z4009,Z334,Z334⟩,Z1053,(R u37 Z1885 37),Z2833⟩,⟨⟨Z535,(R Z4099 u126 126),Z535,Z535⟩,(R u84 Z1209 84),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3246⟩,⟨(R Z702 u94 94),Z1502,Z2383,Z3551⟩⟩,⟨⟨⟨Z159,(R Z3935 u126 126),Z159,Z159⟩,(R u90 (R u84 Z892 84) 90),Z1726,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u71 Z368 71),Z4043,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1087,(R u37 Z1910 37),Z2890⟩,⟨⟨Z576,Z4116,Z576,Z576⟩,(R u57 Z1248 57),Z2254,Z3317⟩,⟨(R u71 Z736 71),Z1557,Z2420,Z3651⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3953,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u84 Z948 84),Z1799,(R u37 Z2710 37)⟩,⟨⟨Z440,Z4060,Z440,Z440⟩,(R Z1123 u94 94),(R u37 (R u7 Z1971 7) 37),(R u57 Z2925 57)⟩,⟨⟨Z605,(R (R Z4134 u106 106) u114 114),Z605,Z605⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u37 Z2294 37),Z3384⟩,⟨Z770,Z1584,Z2467,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3902,(R u1 Z38 1),(R u1 Z38 1)⟩,Z798,Z1609,(R u57 Z2499 57)⟩,⟨⟨(R u7 Z316 7),(R Z3976 u56 56),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u84 Z1021 84),Z1854,Z2795⟩,⟨⟨Z509,(R Z4085 u106 106),Z509,Z509⟩,(R u71 Z1165 71),Z2059,(R (R Z3183 u58 58) u190 190)⟩,⟨⟨(R Z675 u142 142),(R Z4158 u56 56),(R Z675 u142 142),(R Z675 u142 142)⟩,Z1448,Z2347,Z3496⟩⟩,⟨⟨⟨Z87,(R Z3921 u106 106),Z87,Z87⟩,(R Z833 u145 145),(R Z1655 u94 94),Z2607⟩,⟨⟨(R u7 Z340 7),(R Z4013 u56 56),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1060,(R u101 Z1891 101),Z2839⟩,⟨⟨Z544,Z4103,Z544,Z544⟩,(R u84 Z1215 84),Z2170,(R (R Z3259 u123 123) u125 125)⟩,⟨(R u7 Z707 7),Z1509,Z2389,Z3602⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3939,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u90 (R u84 Z904 84) 90),Z1732,(R u60 Z2649 60)⟩,⟨⟨Z387,(R Z4048 u126 126),Z387,Z387⟩,Z1093,(R u101 Z1932 101),Z2896⟩,⟨⟨Z583,(R Z4120 u114 114),Z583,Z583⟩,(R u57 Z1254 57),(R (R Z2270 u106 106) u124 124),Z3322⟩,⟨(R u71 Z745 71),Z1562,Z2430,Z3666⟩⟩,⟨⟨⟨Z288,(R Z3958 u126 126),Z288,Z288⟩,Z958,Z1818,(R Z2722 u181 181)⟩,⟨⟨Z455,Z4065,Z455,Z455⟩,(R Z1127 u94 94),(R u101 (R u71 Z1997 71) 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R Z623 u5 5),(R Z4139 u106 106),(R Z623 u5 5),(R Z623 u5 5)⟩,(R (R Z1389 u89 89) u123 123),(R u101 Z2317 101),Z3390⟩,⟨Z775,Z1589,Z2473,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,Z780,Z1595,Z2479⟩,⟨⟨Z293,Z3965,Z293,Z293⟩,(R u84 Z1002 84),Z1831,Z2753⟩,⟨⟨(R u90 Z472 90),Z4071,(R u90 Z472 90),(R u90 Z472 90)⟩,(R u7 Z1137 7),Z2026,(R u57 Z3116 57)⟩,⟨⟨Z631,(R Z4145 u126 126),Z631,Z631⟩,(R u90 Z1421 90),Z2333,Z3425⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3909,(R u1 Z45 1),(R u1 Z45 1)⟩,Z803,(R (R Z1630 u64 64) u160 160),Z2548⟩,⟨⟨(R u71 Z322 71),Z4002,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1030,Z1868,Z2806⟩,⟨⟨Z520,Z4090,Z520,Z520⟩,(R u71 Z1174 71),(R u57 Z2076 57),Z3231⟩,⟨⟨Z685,(R Z4167 u126 126),Z685,Z685⟩,(R Z1473 u157 157),Z2359,Z3506⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3926,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z864,(R u37 (R u1 Z1672 1) 37),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R Z360 u136 136),Z4036,(R Z360 u136 136),(R Z360 u136 136)⟩,(R Z1075 u69 69),(R u101 Z1899 101),Z2855⟩,⟨⟨Z551,(R Z4108 u114 114),Z551,Z551⟩,Z1222,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3299⟩,⟨(R u7 Z719 7),Z1520,Z2406,Z3613⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3946,(R u84 Z186 84),(R u84 Z186 84)⟩,Z935,(R (R Z1762 u106 106) u114 114),(R u84 Z2680 84)⟩,⟨⟨(R u1 Z401 1),Z4053,(R u1 Z401 1),(R u1 Z401 1)⟩,(R Z1101 u150 150),(R u101 Z1938 101),Z2907⟩,⟨⟨Z593,(R Z4125 u56 56),Z593,Z593⟩,Z1341,(R u37 Z2278 37),Z3328⟩,⟨Z754,Z1571,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3866,(R u65 Z26 65),(R u65 Z26 65)⟩,Z788,Z1601,Z2484⟩,⟨⟨(R u7 Z303 7),Z3969,(R u7 Z303 7),(R u7 Z303 7)⟩,(R u84 Z1013 84),(R (R Z1840 u44 44) u164 164),Z2770⟩,⟨⟨(R Z488 u106 106),(R Z4075 u56 56),(R Z488 u106 106),(R Z488 u106 106)⟩,(R u7 Z1146 7),Z2051,(R u57 Z3124 57)⟩,⟨⟨Z641,(R Z4149 u56 56),Z641,Z641⟩,Z1426,Z2340,Z3446⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3913,(R u65 Z65 65),(R u65 Z65 65)⟩,Z809,Z1638,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u71 Z331 71),Z4006,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1049 u5 5),(R u37 Z1876 37),Z2824⟩,⟨⟨Z526,Z4094,Z526,Z526⟩,Z1184,Z2124,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z696,(R (R Z1497 u94 94) u125 125),(R (R Z2380 u106 106) u126 126),Z3545⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3930,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z887 u20 20),(R u101 (R u65 Z1698 65) 101),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u71 Z364 71),Z4040,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1081,(R u37 Z1906 37),Z2887⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4113,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R u84 Z1226 84),(R (R Z2219 u105 105) u123 123),(R (R Z3312 u124 124) u126 126)⟩,⟨(R u7 Z725 7),Z1554,Z2412,Z3644⟩⟩,⟨⟨⟨Z261,Z3950,Z261,Z261⟩,(R u84 Z944 84),Z1787,Z2700⟩,⟨⟨(R u65 Z418 65),Z4057,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1109,Z1957,Z2911⟩,⟨⟨Z597,Z4131,Z597,Z597⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u37 Z2287 37),Z3372⟩,⟨Z764,Z1581,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3746⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3897,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z795,Z1605,(R u57 Z2490 57)⟩,⟨⟨(R u7 Z311 7),Z3973,(R u7 Z311 7),(R u7 Z311 7)⟩,(R u84 Z1018 84),Z1846,(R Z2776 u56 56)⟩,⟨⟨Z499,Z4080,Z499,Z499⟩,(R u71 Z1158 71),Z2055,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨(R Z651 u69 69),(R (R Z4154 u56 56) u114 114),(R Z651 u69 69),(R Z651 u69 69)⟩,(R u90 (R u84 Z1434 84) 90),Z2344,Z3488⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3918,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u1 Z823 1),Z1652,Z2594⟩,⟨⟨(R u7 Z336 7),Z4010,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1054,(R u37 (R Z1888 u5 5) 37),Z2834⟩,⟨⟨Z538,(R Z4100 u126 126),Z538,Z538⟩,Z1210,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3247⟩,⟨(R Z703 u94 94),Z1503,Z2385,Z3598⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z3936 u126 126),(R Z162 u20 20),(R Z162 u20 20)⟩,(R u90 Z895 90),Z1727,(R Z2645 u123 123)⟩,⟨⟨(R u71 Z369 71),(R Z4044 u114 114),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1088,(R u37 Z1911 37),Z2893⟩,⟨⟨Z577,Z4117,Z577,Z577⟩,(R u57 Z1250 57),Z2256,Z3318⟩,⟨(R u71 Z739 71),Z1558,Z2421,Z3661⟩⟩,⟨⟨⟨Z284,(R Z3954 u114 114),Z284,Z284⟩,(R u84 Z950 84),Z1813,(R u37 Z2712 37)⟩,⟨⟨Z444,(R Z4061 u56 56),Z444,Z444⟩,(R Z1124 u94 94),(R u37 (R u7 Z1973 7) 37),(R u57 Z2926 57)⟩,⟨⟨Z609,(R Z4135 u106 106),Z609,Z609⟩,Z1372,(R Z2299 u173 173),Z3385⟩,⟨Z771,Z1585,Z2468,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3905,(R u1 Z39 1),(R u1 Z39 1)⟩,Z799,Z1614,(R u57 Z2503 57)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z3978 u126 126),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u84 Z1022 84),Z1864,(R (R Z2800 u114 114) u126 126)⟩,⟨⟨Z512,(R Z4086 u106 106),Z512,Z512⟩,(R u71 Z1167 71),Z2061,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨⟨(R Z678 u142 142),(R Z4160 u126 126),(R Z678 u142 142),(R Z678 u142 142)⟩,Z1451,Z2348,Z3500⟩⟩,⟨⟨⟨Z88,(R Z3922 u106 106),Z88,Z88⟩,(R u65 Z840 65),(R Z1656 u94 94),Z2613⟩,⟨⟨(R u7 Z341 7),(R Z4015 u126 126),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1064,(R u101 Z1892 101),Z2841⟩,⟨⟨Z545,Z4104,Z545,Z545⟩,Z1217,Z2185,(R (R Z3260 u123 123) u125 125)⟩,⟨(R u7 Z710 7),Z1510,Z2392,Z3603⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3941,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u90 Z907 90),Z1734,Z2650⟩,⟨⟨(R u1 Z389 1),Z4049,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1094,(R u101 Z1933 101),Z2901⟩,⟨⟨Z587,(R Z4121 u114 114),Z587,Z587⟩,(R u122 (R u90 Z1329 90) 122),(R (R Z2272 u106 106) u124 124),Z3323⟩,⟨(R u71 Z746 71),Z1563,Z2432,Z3668⟩⟩,⟨⟨⟨Z289,Z3959,Z289,Z289⟩,Z969,Z1819,(R u101 Z2729 101)⟩,⟨⟨Z458,Z4066,Z458,Z458⟩,(R Z1128 u94 94),(R u101 (R u71 Z1999 71) 101),(R u57 Z3106 57)⟩,⟨⟨(R Z625 u5 5),Z4140,(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R Z1390 u89 89) u123 123),(R (R Z2325 u105 105) u125 125),Z3413⟩,⟨Z776,Z1590,Z2475,Z3810⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
