import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2305422 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3391829) (lf 155653) (lf 155653)) (node (lf 8486285992611741450374) (lf 138551887888456) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 12175328519692063703106) (lf 62129722712109)) (node (node (lf 5435957257) (lf 3441021) (lf 5435957257) (lf 5435957257)) (lf 16040468655) (lf 12544200348022960848916) (lf 974899)) (node (node (lf 14563877001) (lf 139648178307096) (lf 14563877001) (lf 14563877001)) (lf 864791196094234776) (lf 105181121531399715726917660) (lf 141304224555201)) (node (node (lf 53330676293649) (lf 123157382692916) (lf 53330676293649) (lf 53330676293649)) (lf 9371810785588751483038) (lf 1925351) (lf 3260711))) (node (node (node (lf 581639) (lf 3211615) (lf 581639) (lf 581639)) (node (lf 11342766245) (lf 17047347326) (lf 11342766245) (lf 11342766245)) (lf 7315496973) (lf 139104127590573)) (node (node (lf 1812127763) (lf 11543830572) (lf 1812127763) (lf 1812127763)) (lf 62126769446953) (lf 999917878962077846) (lf 25233924200)) (node (node (lf 2214830101) (lf 131951865233436) (lf 2214830101) (lf 2214830101)) (lf 104466155389082) (lf 139103053717661) (lf 3416479)) (node (node (lf 7084274890716363292816) (lf 1867958) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 46734412161093) (lf 16040927463) (lf 3375413))) (node (node (node (lf 756688309946753158) (lf 3359083) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 129205167038635) (lf 15302656096) (lf 129205167038635) (lf 129205167038635)) (lf 1712335) (lf 110621361574202983892762670)) (node (node (lf 99516339658901) (lf 14362402902) (lf 99516339658901) (lf 99516339658901)) (lf 132504104607913) (lf 123709622493337) (lf 17181941996)) (node (node (lf 1302559) (lf 15302197288) (lf 1302559) (lf 1302559)) (lf 3557138461) (lf 123710025195735) (lf 3326223)) (node (node (lf 1351717) (lf 131953878499386) (lf 1351717) (lf 1351717)) (lf 98531217821735768159698950) (lf 66528037642313) (lf 3375425))) (node (node (node (lf 647199) (lf 3506545) (lf 647199) (lf 647199)) (node (lf 792728653582860428) (lf 138554572243056) (lf 792728653582860428) (lf 792728653582860428)) (lf 123709085524113) (lf 111225344864161882050265136)) (node (node (lf 118209782161559) (lf 92369177608216) (lf 118209782161559) (lf 118209782161559)) (lf 12282405017) (lf 104576584825608357357961242) (lf 140754602934462)) (node (node (lf 14966579351) (lf 123156845821996) (lf 14966579351) (lf 14966579351)) (lf 106115691405495) (lf 1585320401457348640) (lf 3244315)) (node (node (lf 125906229502117) (lf 1695811) (lf 125906229502117) (lf 125906229502117)) (lf 119310502125765) (lf 136905372803273) (lf 3424585)))) (node (node (node (node (lf 9518817198302440767492) (lf 3539285) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 22542605918217) (lf 15033172047) (lf 22542605918217) (lf 22542605918217)) (lf 1794255) (lf 13429788191944845393964)) (node (node (lf 82209907429036952849055752) (lf 3408255) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 16040583343) (lf 990910679573102740) (lf 1666398940255895602)) (node (node (lf 10404224882845128286226) (lf 12215091228) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1116998272785121432) (lf 123709890977949) (lf 9482770506747171700928)) (node (node (lf 88521357631641) (lf 136351522422836) (lf 88521357631641) (lf 88521357631641)) (lf 4362592289) (lf 15906709733) (lf 3424553))) (node (node (node (lf 1630343) (lf 3342687) (lf 1630343) (lf 1630343)) (node (lf 25841543503907) (lf 126458065109076) (lf 25841543503907) (lf 25841543503907)) (lf 14832738501) (lf 8855504637150434525356)) (node (node (lf 1220629) (lf 1491079) (lf 1220629) (lf 1220629)) (lf 91882494582086001678942224) (lf 122060220711062) (lf 8523849851)) (node (node (lf 88521223397525) (lf 94569274638376) (lf 88521223397525) (lf 88521223397525)) (lf 8389140539) (lf 9298167940976811344028) (lf 3547567)) (node (node (lf 8265006124671490523280) (lf 16912924796) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 11953868503918561476612) (lf 16040911047) (lf 3506485))) (node (node (node (lf 9887797121270329483268) (lf 3309933) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1053944579064422562) (lf 138553498501216) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1712209) (lf 140203773485287)) (node (node (lf 98966516727957) (lf 1867911) (lf 98966516727957) (lf 98966516727957)) (lf 3557187603) (lf 123709622395033) (lf 2089087)) (node (node (lf 2080595991) (lf 138549740404776) (lf 2080595991) (lf 2080595991)) (lf 11658900736126092673052) (lf 140202699612375) (lf 3211543)) (node (node (lf 24741763391493) (lf 109964048269376) (lf 24741763391493) (lf 24741763391493)) (lf 1035945575865442438) (lf 13282196222757367775272) (lf 3506497))) (node (node (node (lf 1433745) (lf 3252619) (lf 1433745) (lf 1433745)) (node (lf 1062946280693858444) (lf 139654889193596) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 8265082710607389065360) (lf 132507192107241)) (node (node (lf 1253401) (lf 102264782405656) (lf 1253401) (lf 1253401)) (lf 16711688375) (lf 122060556427418) (lf 141304359002353)) (node (node (lf 35736342749209) (lf 136350985551916) (lf 35736342749209) (lf 35736342749209)) (lf 106115691372719) (lf 123710025179297) (lf 3522845)) (node (node (lf 1368103) (lf 1867843) (lf 1368103) (lf 1368103)) (lf 8560262142083443769540) (lf 1925227) (lf 3195211)))) (node (node (node (node (lf 1409359877) (lf 3490135) (lf 1409359877) (lf 1409359877)) (node (lf 26940786647049) (lf 15435874383) (lf 26940786647049) (lf 26940786647049)) (lf 5436448837) (lf 130307900350637)) (node (node (lf 10805715081) (lf 3539327) (lf 10805715081) (lf 10805715081)) (lf 35737416622121) (lf 990910679573102740) (lf 8523800679)) (node (node (lf 102815008792731) (lf 109961632350236) (lf 102815008792731) (lf 102815008792731)) (lf 8254906427) (lf 123709890928845) (lf 3187075)) (node (node (lf 88521223381137) (lf 12886392896) (lf 88521223381137) (lf 88521223381137)) (lf 17248559295) (lf 1062977070777794724) (lf 3195179))) (node (node (node (lf 40133852209157) (lf 3473761) (lf 40133852209157) (lf 40133852209157)) (node (lf 58827831861283) (lf 139652204838996) (lf 58827831861283) (lf 58827831861283)) (lf 14832738445) (lf 62129856929839)) (node (node (lf 15944596496389) (lf 12886007872) (lf 15944596496389) (lf 15944596496389)) (lf 132503030849709) (lf 119311441764505) (lf 8523833403)) (node (node (lf 121506572230797) (lf 105564391079976) (lf 121506572230797) (lf 121506572230797)) (lf 8389091373) (lf 53332690034775) (lf 3326217)) (node (node (lf 2886000675) (lf 109963645616186) (lf 2886000675) (lf 2886000675)) (lf 125908377247941) (lf 1071984270166769830) (lf 3195197))) (node (node (node (lf 112711552966797) (lf 3285391) (lf 112711552966797) (lf 112711552966797)) (node (lf 7315267629) (lf 16644866168) (lf 7315267629) (lf 7315267629)) (lf 62128917192777) (lf 9372026984762365821102)) (node (node (lf 1237015) (lf 16107233392) (lf 1237015) (lf 1237015)) (lf 3557187621) (lf 9150593986187843240088) (lf 69826438225983)) (node (node (lf 86441664369572614550798358) (lf 102266124582956) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 69823350956091) (lf 9371954918371161129118) (lf 3375385)) (node (node (lf 95119098552483) (lf 117660629778496) (lf 95119098552483) (lf 95119098552483)) (lf 44535120453641) (lf 132506789404873) (lf 3195205))) (node (node (node (lf 1695903) (lf 3449251) (lf 1695903) (lf 1695903)) (lf 7449485359) (lf 6107619411) (lf 9445818464107210014928)) (node (node (lf 1261021641035644936) (lf 13892780056) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 16711688373) (lf 68725718605909) (lf 141304358969569)) (node (node (lf 35736342732825) (lf 102266661453876) (lf 35736342732825) (lf 35736342732825)) (lf 140200686117023) (lf 9445746397716005191888) (lf 3391779)) (node (node (lf 10847144907794660253702) (lf 16912449603) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 8560262142083443769480) (lf 13355992209000642732074) (lf 3342667)))) (node (node (node (node (lf 4630814725) (lf 3178845) (lf 4630814725) (lf 4630814725)) (node (lf 10920940892388331929636) (lf 16644694136) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 6241755205) (lf 139104396091597)) (node (node (lf 14027071633) (lf 10470088732) (lf 14027071633) (lf 14027071633)) (lf 62125695672361) (lf 12618104422856248672278) (lf 206716307161192)) (node (node (lf 102265185861787) (lf 117658213859356) (lf 102265185861787) (lf 102265185861787)) (lf 12752216234) (lf 123709890863261) (lf 3285391)) (node (node (lf 123705863938193) (lf 1695926) (lf 123705863938193) (lf 123705863938193)) (lf 565315) (lf 13208400242012188368934) (lf 3522861))) (node (node (node (lf 40134926082057) (lf 3359079) (lf 40134926082057) (lf 40134926082057)) (node (lf 96218878664867) (lf 131955757547606) (lf 96218878664867) (lf 96218878664867)) (lf 663631) (lf 69826438324327)) (node (node (lf 46730922074117) (lf 1695879) (lf 46730922074117) (lf 46730922074117)) (lf 132503030833321) (lf 119311441666201) (lf 8389501021)) (node (node (lf 990879889489084564) (lf 13892911144) (lf 990879889489084564) (lf 990879889489084564)) (lf 8389140533) (lf 53332690001951) (lf 3211535)) (node (node (lf 1351843) (lf 117660227125306) (lf 1351843) (lf 1351843)) (lf 1630279) (lf 62129454243881) (lf 3211583))) (node (node (node (lf 253969) (lf 3408241) (lf 253969) (lf 253969)) (node (lf 95119232770189) (lf 136354877866086) (lf 95119232770189) (lf 95119232770189)) (lf 101553901283135817486237712) (lf 62129856716849)) (node (node (lf 10256524826167014998022) (lf 16912539772) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12819292311) (lf 1794139) (lf 14093884496544365527102)) (node (node (lf 14966595743) (lf 11543371820) (lf 14966595743) (lf 14966595743)) (lf 69823216705567) (lf 53332690051105) (lf 3490073)) (node (node (lf 125906229436579) (lf 131954281152576) (lf 125906229436579) (lf 125906229436579)) (lf 12101424440460528091144) (lf 132506789388457) (lf 3211591))) (node (node (node (lf 1140957193) (lf 3187075) (lf 1140957193) (lf 1140957193)) (lf 7449600047) (lf 51132995510293) (lf 9445818464106941382832)) (node (node (lf 119307280507029) (lf 126454038577176) (lf 119307280507029) (lf 119307280507029)) (lf 12953395353) (lf 53332555767837) (lf 141304224751841)) (node (node (lf 53330676293661) (lf 12080242740) (lf 53330676293661) (lf 53330676293661)) (lf 140200551866543) (lf 9445746396616225063072) (lf 3195173)) (node (node (lf 100617059360931) (lf 15302459464) (lf 100617059360931) (lf 100617059360931)) (lf 745549) (lf 16040943787) (lf 3244369))))) (node (node (node (node (node (lf 286725) (lf 3424597) (lf 286725) (lf 286725)) (node (lf 8486322024707295297670) (lf 139651399532616) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1695949) (lf 68727060930637)) (node (node (lf 3288604689) (lf 3506557) (lf 3288604689) (lf 3288604689)) (lf 11745452199) (lf 1531274456545656852) (lf 1007699)) (node (node (lf 7969714099905612644488) (lf 92369446043676) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1116998272919437464) (lf 105181121517887267174711324) (lf 141303956250849)) (node (node (lf 87045020344130017658339344) (lf 15302295604) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 9371810785588483047582) (lf 1892515) (lf 3309863))) (node (node (node (lf 1122439) (lf 3244383) (lf 1122439) (lf 1122439)) (node (lf 11879653543) (lf 117661971955796) (lf 11879653543) (lf 11879653543)) (lf 100344827939109294114897932) (lf 130307497500845)) (node (node (lf 3422740499) (lf 12080021511) (lf 3422740499) (lf 3422740499)) (lf 62125695639569) (lf 122060287959190) (lf 17249018089)) (node (node (lf 6241394717) (lf 136349911810076) (lf 6241394717) (lf 6241394717)) (lf 4362559541) (lf 139103053652125) (lf 3449251)) (node (node (lf 8265006124671624773784) (lf 15436529766) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 46734143692805) (lf 15638257863) (lf 3391797))) (node (node (node (lf 900812294652502150) (lf 3391851) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 102816082649251) (lf 126458870415456) (lf 102816082649251) (lf 102816082649251)) (lf 1695943) (lf 140203907735787)) (node (node (lf 117108525703317) (lf 15033171975) (lf 117108525703317) (lf 117108525703317)) (lf 132504104607889) (lf 136903762026697) (lf 17181941980)) (node (node (lf 2214846487) (lf 126455112319016) (lf 2214846487) (lf 2214846487)) (lf 8389042221) (lf 140202833862875) (lf 3490065)) (node (node (lf 24741763391523) (lf 138550948364346) (lf 24741763391523) (lf 24741763391523)) (lf 127008023060679) (lf 66528037642281) (lf 3408193))) (node (node (node (lf 9961593105864873607174) (lf 3539313) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1062946280693907620) (lf 139654083887216) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 132505178546321) (lf 13577312605488510795824)) (node (node (lf 118209782210711) (lf 94568200896536) (lf 118209782210711) (lf 118209782210711)) (lf 16711606453) (lf 14967087323) (lf 1153061708313116862)) (node (node (lf 14966841503) (lf 15302230060) (lf 14966841503) (lf 14966841503)) (lf 106115691405487) (lf 1585320401457250336) (lf 3277083)) (node (node (lf 810742502202319010) (lf 14227767363) (lf 810742502202319010) (lf 810742502202319010)) (lf 110514274869385) (lf 132506789159081) (lf 3457353)))) (node (node (node (node (lf 1335431) (lf 3359063) (lf 1335431) (lf 1335431)) (node (lf 26940786663433) (lf 15034081376) (lf 26940786663433) (lf 26940786663433)) (lf 1925339) (lf 139104396091627)) (node (node (lf 9731940489) (lf 3441023) (lf 9731940489) (lf 9731940489)) (lf 8781505959783715651750) (lf 120960776315028) (lf 8523817079)) (node (node (lf 10404368998033204142098) (lf 102265050841116) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1531963) (lf 139103053766869) (lf 9482770506747171569856)) (node (node (lf 106113677910173) (lf 138550545711156) (lf 106113677910173) (lf 106113677910173)) (lf 4362477601) (lf 15638241477) (lf 3457321))) (node (node (node (lf 1122313) (lf 3375457) (lf 1122313) (lf 1122313)) (node (lf 32438613270563) (lf 131955623329876) (lf 32438613270563) (lf 32438613270563)) (lf 15906480325) (lf 1957999)) (node (node (lf 29138736029715) (lf 12482723847) (lf 29138736029715) (lf 29138736029715)) (lf 91882494649641645491191824) (lf 123709622509781) (lf 8389615723)) (node (node (lf 121506840682651) (lf 98967321215016) (lf 121506840682651) (lf 121506840682651)) (lf 3959857197) (lf 9298154428528259072156) (lf 3178761)) (node (node (lf 1335331) (lf 17047142526) (lf 1335331) (lf 1335331)) (lf 117111747322053) (lf 16040911015) (lf 3522869))) (node (node (node (lf 95118293082253) (lf 3162479) (lf 95118293082253) (lf 95118293082253)) (node (lf 1417261) (lf 139653010145376) (lf 1417261) (lf 1417261)) (lf 53331750395977) (lf 140203773452463)) (node (node (lf 116558702772373) (lf 15435874311) (lf 116558702772373) (lf 116558702772373)) (lf 3959840803) (lf 136904298930329) (lf 69827243663455)) (node (node (lf 4228112407) (lf 139649252048936) (lf 4228112407) (lf 4228112407)) (lf 1564735) (lf 140202699612319) (lf 3227927)) (node (node (lf 29139809902597) (lf 12885549120) (lf 29139809902597) (lf 29139809902597)) (lf 1646665) (lf 132506789404901) (lf 3522881))) (node (node (node (lf 1302663) (lf 3375481) (lf 1302663) (lf 1302663)) (lf 1433647) (lf 5839167571) (lf 141303419347177)) (node (node (lf 18143619768341) (lf 105563317338136) (lf 18143619768341) (lf 18143619768341)) (lf 12282306713) (lf 1810525) (lf 141304359002337)) (node (node (lf 53328528793625) (lf 138550008840236) (lf 53328528793625) (lf 53328528793625)) (lf 106115691372703) (lf 141302345490593) (lf 3359007)) (node (node (lf 25841275035683) (lf 15435874371) (lf 25841275035683) (lf 25841275035683)) (lf 7969930299079227113608) (lf 7449976939) (lf 3244363)))) (node (node (node (node (lf 2483101701) (lf 3359067) (lf 2483101701) (lf 2483101701)) (node (lf 57727112224777) (lf 16107044943) (lf 57727112224777) (lf 57727112224777)) (lf 6241787981) (lf 139104127639725)) (node (node (lf 11879456905) (lf 10200743943) (lf 11879456905) (lf 11879456905)) (lf 62125695688745) (lf 1761367) (lf 8523800663)) (node (node (lf 120407194837147) (lf 10469629980) (lf 120407194837147) (lf 120407194837147)) (lf 94905178124557991190806554) (lf 139103322218709) (lf 3195139)) (node (node (lf 106113677893785) (lf 1491011) (lf 106113677893785) (lf 106113677893785)) (lf 17248559281) (lf 1892455) (lf 3244331))) (node (node (node (lf 22541666230281) (lf 3490145) (lf 22541666230281) (lf 22541666230281)) (node (lf 10994520702001000833058) (lf 123159664394326) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 15906480269) (lf 69826572574823)) (node (node (lf 29139004497941) (lf 13422878792) (lf 29139004497941) (lf 29139004497941)) (lf 132504104607919) (lf 123709622509769) (lf 8255266875)) (node (node (lf 88521223348365) (lf 11274838056) (lf 88521223348365) (lf 88521223348365)) (lf 8389091357) (lf 69825498701915) (lf 3178765)) (node (node (lf 10699336765825203077155) (lf 12482895930) (lf 10699336765825203077155) (lf 10699336765825203077155)) (lf 116561924391109) (lf 1908841) (lf 3277117))) (node (node (node (lf 112160656195725) (lf 3309935) (lf 112160656195725) (lf 112160656195725)) (node (lf 7315234853) (lf 16913301628) (lf 7315234853) (lf 7315234853)) (lf 53331750363153) (lf 9372022478413690945710)) (node (node (lf 17044108140563) (lf 16643981319) (lf 17044108140563) (lf 17044108140563)) (lf 3557072917) (lf 9150562459341049888920) (lf 14093884496544902529118)) (node (node (lf 10805829787) (lf 105564659515436) (lf 10805829787) (lf 10805829787)) (lf 69823350956079) (lf 9371954918370892693662) (lf 3408153)) (node (node (lf 99517145063587) (lf 123158187999296) (lf 99517145063587) (lf 99517145063587)) (lf 44535120437257) (lf 136904835915977) (lf 3227973))) (node (node (node (lf 1695919) (lf 3473785) (lf 1695919) (lf 1695919)) (lf 7449468971) (lf 5839151123) (lf 9445818464107210014896)) (node (node (lf 1261025489527685128) (lf 116558433779736) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 12148088985) (lf 51133398294557) (lf 141304358904001)) (node (node (lf 53328528777241) (lf 105565196386356) (lf 53328528777241) (lf 53328528777241)) (lf 105015911309487) (lf 9445746397716005191840) (lf 3457315)) (node (node (lf 10847144907794593103878) (lf 116561655005256) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 8560262142083443753096) (lf 16040960235) (lf 3457357)))) (node (node (node (node (lf 73735) (lf 3195229) (lf 73735) (lf 73735)) (node (lf 10920940888539839889416) (lf 16912449615) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 7315497029) (lf 139104396091565)) (node (node (lf 14027202705) (lf 11274616839) (lf 14027202705) (lf 14027202705)) (lf 35737416605713) (lf 12618104419007622332438) (lf 206716307161192)) (node (node (lf 119857371906203) (lf 123155772080156) (lf 119857371906203) (lf 119857371906203)) (lf 12752216218) (lf 139103322218653) (lf 3293443)) (node (node (lf 123708011454621) (lf 14228570196) (lf 123708011454621) (lf 123708011454621)) (lf 581699) (lf 13208400238713586106406) (lf 3457327))) (node (node (node (lf 79791760605864921497911300) (lf 3424615) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 102816082665643) (lf 136353804124246) (lf 102816082665643) (lf 102816082665643)) (lf 647239) (lf 69826438324271)) (node (node (lf 46732801155093) (lf 14227767303) (lf 46732801155093) (lf 46732801155093)) (lf 106114751766673) (lf 136903762043033) (lf 1711436586065690716)) (node (node (lf 990879889489084556) (lf 116559507521576) (lf 990879889489084556) (lf 990879889489084556)) (lf 4362444829) (lf 69825498701855) (lf 3244303)) (node (node (lf 11476983971) (lf 123157785346106) (lf 11476983971) (lf 11476983971)) (lf 56630687899719) (lf 66527500755017) (lf 3277119))) (node (node (node (lf 385041) (lf 3441009) (lf 385041) (lf 385041)) (node (lf 130303739125925) (lf 138553901154406) (lf 130303739125925) (lf 130303739125925)) (lf 132506252353741) (lf 62129722499121)) (node (node (lf 10256777031044749778950) (lf 17046683655) (lf 10256777031044749778950) (lf 10256777031044749778950)) (lf 104465886920854) (lf 6376104027) (lf 14093884494345342271550)) (node (node (lf 10671579287) (lf 13892943916) (lf 10671579287) (lf 10671579287)) (lf 11732417495893935505438) (lf 53332689952801) (lf 3522841)) (node (node (lf 99517413531813) (lf 136352327729216) (lf 99517413531813) (lf 99517413531813)) (lf 12101532526851584983048) (lf 136904835899593) (lf 3227975))) (node (node (node (lf 5435957261) (lf 3219847) (lf 5435957261) (lf 5435957261)) (lf 91277957943850287122169894) (lf 1531274456545771588) (lf 9445818463007429755056)) (node (node (lf 10268876937) (lf 131951596797976) (lf 10268876937) (lf 10268876937)) (lf 16711688361) (lf 68725987057741) (lf 141304224751809)) (node (node (lf 35736342700049) (lf 13893009460) (lf 35736342700049) (lf 35736342700049)) (lf 140200551866527) (lf 1892581) (lf 3227941)) (node (node (lf 127005875298467) (lf 126457259802696) (lf 127005875298467) (lf 127005875298467)) (lf 876621) (lf 1925291) (lf 3260753))))) (node (node (node (node (node (lf 286739) (lf 3473749) (lf 286739) (lf 286739)) (node (lf 1384489) (lf 14227767375) (lf 1384489) (lf 1384489)) (lf 1794253) (lf 62129722466349)) (node (node (lf 5436088337) (lf 3359103) (lf 5436088337) (lf 5436088337)) (lf 12819226795) (lf 121510599237829) (lf 1007667)) (node (node (lf 1269787) (lf 94568469331996) (lf 1269787) (lf 1269787)) (lf 1116992775226982552) (lf 123709890978005) (lf 141303956119745)) (node (node (lf 87046200935750735069642768) (lf 126455917625396) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1581121) (lf 1925283) (lf 3375401))) (node (node (node (lf 1237127) (lf 3277151) (lf 1237127) (lf 1237127)) (node (lf 8560081976655523119240) (lf 123159530176596) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 14832771277) (lf 139104127393965)) (node (node (lf 5570224147) (lf 12080701492) (lf 5570224147) (lf 5570224147)) (lf 62126769446929) (lf 118761685827734) (lf 17249018073)) (node (node (lf 6241361941) (lf 138548935098396) (lf 6241361941) (lf 6241361941)) (lf 4362559533) (lf 9298167940976811344076) (lf 3482023)) (node (node (lf 8265006124671624773776) (lf 16107618416) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 46734412128261) (lf 15638257831) (lf 3424565))) (node (node (node (lf 1155085) (lf 3178861) (lf 1155085) (lf 1155085)) (node (lf 129205167022243) (lf 131956428636256) (lf 129205167022243) (lf 129205167022243)) (lf 1827023) (lf 140203907735783)) (node (node (lf 117110136316053) (lf 15033491552) (lf 117110136316053) (lf 117110136316053)) (lf 3959857203) (lf 119311307448473) (lf 140754468831452)) (node (node (lf 4228128799) (lf 131952670539816) (lf 4228128799) (lf 4228128799)) (lf 8389042205) (lf 140202833862871) (lf 3391763)) (node (node (lf 29139809902627) (lf 139650460008506) (lf 29139809902627) (lf 29139809902627)) (lf 963883583378350214) (lf 62129453998121) (lf 3440961))) (node (node (node (lf 1187975) (lf 3359091) (lf 1187975) (lf 1187975)) (node (lf 1062946280693907596) (lf 138555109113976) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 132506252353681) (lf 13577312605488242360368)) (node (node (lf 819742003801809030) (lf 98966247473176) (lf 819742003801809030) (lf 819742003801809030)) (lf 12953510057) (lf 14832853147) (lf 140203706269886)) (node (node (lf 1318945) (lf 126455380754476) (lf 1318945) (lf 1318945)) (lf 106115691405471) (lf 1585320401323032608) (lf 3326235)) (node (node (lf 1026915284316102818) (lf 14362001475) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 114912455614601) (lf 136904835670185) (lf 3490121)))) (node (node (node (node (lf 1327238) (lf 3408215) (lf 1327238) (lf 1327238)) (node (lf 57727649128487) (lf 1867855) (lf 57727649128487) (lf 57727649128487)) (lf 128657491869900) (lf 132507057873069)) (node (node (lf 10805715085) (lf 3473791) (lf 10805715085) (lf 10805715085)) (lf 1450033) (lf 118761551593620) (lf 8121147495)) (node (node (lf 10404369013426366930962) (lf 105563585773596) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 4228341811) (lf 121510733455517) (lf 9482770504547611443392)) (node (node (lf 123705863954589) (lf 139650057355316) (lf 123705863954589) (lf 123705863954589)) (lf 1441187619047604256) (lf 15369543845) (lf 3506473))) (node (node (node (lf 13745036271621) (lf 3408225) (lf 13745036271621) (lf 13745036271621)) (node (lf 58826892337187) (lf 136353669906516) (lf 58826892337187) (lf 58826892337187)) (lf 13758931085) (lf 62129856929895)) (node (node (lf 46730922074131) (lf 12483354682) (lf 46730922074131) (lf 46730922074131)) (lf 97318524526761) (lf 119311441764553) (lf 8523833451)) (node (node (lf 86322065875085) (lf 12215189544) (lf 86322065875085) (lf 86322065875085)) (lf 3959857181) (lf 9298167940976408625308) (lf 3211529)) (node (node (lf 2617548835) (lf 105565599039546) (lf 2617548835) (lf 2617548835)) (lf 125907840344261) (lf 15503777959) (lf 3359035))) (node (node (node (lf 112710479126669) (lf 3211631) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288703013) (lf 15436906598) (lf 3288703013) (lf 3288703013)) (lf 62128917192781) (lf 9372026984762366017742)) (node (node (lf 116560313385109) (lf 15436144742) (lf 116560313385109) (lf 116560313385109)) (lf 3959840787) (lf 9150593986187843240136) (lf 69826975227967)) (node (node (lf 6375596055) (lf 98967589650476) (lf 6375596055) (lf 6375596055)) (lf 35738356244527) (lf 140202699579551) (lf 3277079)) (node (node (lf 10773096719422698307588) (lf 13893107776) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 44535120453701) (lf 136904835916005) (lf 3547567))) (node (node (node (lf 1433735) (lf 3408249) (lf 1433735) (lf 1433735)) (lf 3288719399) (lf 6107603027) (lf 141303419347153)) (node (node (lf 18143619751945) (lf 10201096216) (lf 18143619751945) (lf 18143619751945)) (lf 16711606441) (lf 53332555817045) (lf 141304359002305)) (node (node (lf 53330676293663) (lf 139649520484396) (lf 53330676293663) (lf 53330676293663)) (lf 140200686117047) (lf 141302345474265) (lf 3178785)) (node (node (lf 56627600613411) (lf 16107044931) (lf 56627600613411) (lf 56627600613411)) (lf 8560226109437932765320) (lf 7315742763) (lf 3260747)))) (node (node (node (node (lf 4630585349) (lf 3391835) (lf 4630585349) (lf 4630585349)) (node (lf 57727649128457) (lf 16107823216) (lf 57727649128457) (lf 57727649128457)) (lf 7315529805) (lf 139104396091621)) (node (node (lf 14026940553) (lf 10201653272) (lf 14026940553) (lf 14026940553)) (lf 62126769446959) (lf 52232641372183) (lf 7986798679)) (node (node (lf 120409073885339) (lf 13892812828) (lf 120409073885339) (lf 120409073885339)) (lf 105015911211163) (lf 123709890928797) (lf 3227907)) (node (node (lf 123705863938201) (lf 13423263816) (lf 123705863938201) (lf 123705863938201)) (lf 17248559265) (lf 61029808136231) (lf 3309867))) (node (node (node (lf 40133852274697) (lf 3514795) (lf 40133852274697) (lf 40133852274697)) (node (lf 10994736881380318609451) (lf 15302574166) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 8707854109071898083468) (lf 62129856897071)) (node (node (lf 46731190542357) (lf 1695751) (lf 46731190542357) (lf 46731190542357)) (lf 106114751766697) (lf 136904298930391) (lf 8255135803)) (node (node (lf 121506572181645) (lf 109962437656616) (lf 121506572181645) (lf 121506572181645)) (lf 4362510381) (lf 53332690034719) (lf 3326221)) (node (node (lf 11208532131) (lf 13893058618) (lf 11208532131) (lf 11208532131)) (lf 125358017413317) (lf 66528037642343) (lf 3309885))) (node (node (node (lf 112161729937549) (lf 3342703) (lf 112161729937549) (lf 112161729937549)) (node (lf 90673421184014633310388236) (lf 17047519358) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 62128917192721) (lf 1974385)) (node (node (lf 47830433718291) (lf 16644104312) (lf 47830433718291) (lf 47830433718291)) (lf 1387137825643986964) (lf 9150593986187843141784) (lf 14093884496544902529086)) (node (node (lf 10805829783) (lf 11543273516) (lf 10805829783) (lf 10805829783)) (lf 69823350956063) (lf 1843297) (lf 3424537)) (node (node (lf 99517413499043) (lf 15302393920) (lf 99517413499043) (lf 99517413499043)) (lf 57729796874249) (lf 136905372803301) (lf 3260741))) (node (node (node (lf 927837191354318982) (lf 3506553) (lf 927837191354318982) (lf 927837191354318982)) (lf 4228243495) (lf 1744981) (lf 8892402629997261095088)) (node (node (lf 1261025489527668744) (lf 123155503644696) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 16711590057) (lf 53332555767885) (lf 141304358772929)) (node (node (lf 35736342732817) (lf 12080144436) (lf 35736342732817) (lf 35736342732817)) (lf 105015911309471) (lf 9445746397716005126304) (lf 3522851)) (node (node (lf 100617059377319) (lf 117661166649416) (lf 100617059377319) (lf 100617059377319)) (lf 647245) (lf 1941739) (lf 3178833)))) (node (node (node (node (lf 188423) (lf 3277149) (lf 188423) (lf 188423)) (node (lf 10920940892388331929608) (lf 16913129596) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 5167947789) (lf 132507057627309)) (node (node (lf 7674638256168252833928) (lf 11275395112) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446957) (lf 12618104422856248573974) (lf 25233924214)) (node (node (lf 119859250970779) (lf 15302098972) (lf 119859250970779) (lf 119859250970779)) (lf 104466155389082) (lf 139103053717709) (lf 3326211)) (node (node (lf 123708011454617) (lf 14362787926) (lf 123708011454617) (lf 123708011454617)) (lf 680003) (lf 108203214782563847118569510) (lf 3178801))) (node (node (node (lf 110511187435657) (lf 3506535) (lf 110511187435657) (lf 110511187435657)) (node (lf 102815948431523) (lf 138552827412566) (lf 102815948431523) (lf 102815948431523)) (lf 778319) (lf 69826438291503)) (node (node (lf 46732801187861) (lf 14228185172) (lf 46732801187861) (lf 46732801187861)) (lf 132504104607917) (lf 123709622493385) (lf 141304224653533)) (node (node (lf 990878240020267148) (lf 117659019165736) (lf 990878240020267148) (lf 990878240020267148)) (lf 8389140525) (lf 105784551419033653416149022) (lf 3260687)) (node (node (lf 1368227) (lf 15302344762) (lf 1368227) (lf 1368227)) (lf 98530627489893313900199942) (lf 66527500754985) (lf 3309887))) (node (node (node (lf 647185) (lf 3457393) (lf 647185) (lf 647185)) (node (lf 130303739125901) (lf 139653412798566) (lf 130303739125901) (lf 130303739125901)) (lf 123709085556881) (lf 13577312605488510992464)) (node (node (lf 10256777031044682629126) (lf 17046757502) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12953510069) (lf 6241869851) (lf 140754603065566)) (node (node (lf 12819095707) (lf 116559775957036) (lf 12819095707) (lf 12819095707)) (lf 11732696719620923834398) (lf 53332555735073) (lf 3162395)) (node (node (lf 125905692598437) (lf 138551351017536) (lf 125905692598437) (lf 125905692598437)) (lf 12101532530700077023240) (lf 136904835899561) (lf 3260743))) (node (node (node (lf 2214731785) (lf 3391869) (lf 2214731785) (lf 2214731785)) (lf 11879702699) (lf 1531274456545771540) (lf 1007735)) (node (node (lf 14563877013) (lf 136349643374616) (lf 14563877013) (lf 14563877013)) (lf 16711688345) (lf 68725718556749) (lf 141304224686305)) (node (node (lf 53328528744465) (lf 116560312827956) (lf 53328528744465) (lf 53328528744465)) (lf 140200551833775) (lf 1925349) (lf 3211559)) (node (node (lf 127005875364007) (lf 131954818023496) (lf 127005875364007) (lf 127005875364007)) (lf 745539) (lf 1941613) (lf 3342673))))) (node (node (node (node (node (lf 548883) (lf 3490133) (lf 548883) (lf 548883)) (node (lf 26940786663461) (lf 14228774996) (lf 26940786663461) (lf 26940786663461)) (lf 1925325) (lf 13429734148749316948012)) (node (node (lf 5436219409) (lf 3383707) (lf 5436219409) (lf 5436219409)) (lf 16040452267) (lf 120960776315076) (lf 679987)) (node (node (lf 50031738724379) (lf 98966515908636) (lf 50031738724379) (lf 50031738724379)) (lf 1116998272919339160) (lf 139103322218715) (lf 141303419248833)) (node (node (lf 87046201075363972919820304) (lf 131953475846196) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 4362592305) (lf 128658297356450) (lf 3408169))) (node (node (node (lf 1368199) (lf 3318163) (lf 1368199) (lf 1368199)) (node (lf 1400875) (lf 15302557780) (lf 1400875) (lf 1400875)) (lf 15906513101) (lf 9298240007368016167116)) (node (node (lf 82814444134824463330082835) (lf 1490951) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 91880723694654925561987088) (lf 999917878962077846) (lf 140754200363224)) (node (node (lf 85837127537679366701088780) (lf 139648446742556) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 4362559517) (lf 8265136760400524181660) (lf 3514795)) (node (node (lf 8265006124671624741008) (lf 16644489336) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 11953832472922519257092) (lf 131407277777095) (lf 3473717))) (node (node (node (lf 9887797112474236461060) (lf 3195245) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1053937981860438178) (lf 136354475212896) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1958095) (lf 140203907735727)) (node (node (lf 117110136348821) (lf 1867783) (lf 117110136348821) (lf 117110136348821)) (lf 3557187619) (lf 136904298930377) (lf 16980476124)) (node (node (lf 6375612447) (lf 136350717116456) (lf 6375612447) (lf 6375612447)) (lf 11658900732827557789724) (lf 140202833862815) (lf 3162391)) (node (node (lf 29140078370853) (lf 12885450816) (lf 29140078370853) (lf 29140078370853)) (lf 1035941177416278150) (lf 66527500509225) (lf 3473729))) (node (node (node (lf 1302673) (lf 3391859) (lf 1302673) (lf 1302673)) (node (lf 1062944631225090188) (lf 139654620758136) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 8855446076609906966728) (lf 13577312604388730732592)) (node (node (lf 963857191877664902) (lf 12215058456) (lf 963857191877664902) (lf 963857191877664902)) (lf 12953510041) (lf 14967070875) (lf 141304359002361)) (node (node (lf 35736342749213) (lf 131952938975276) (lf 35736342749213) (lf 35736342749213)) (lf 140200686117051) (lf 141302345490653) (lf 3391773)) (node (node (lf 1026919682362613922) (lf 15033172035) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 128106595147913) (lf 8855486620552901755048) (lf 3162443)))) (node (node (node (node (lf 872488965) (lf 3424599) (lf 872488965) (lf 872488965)) (node (lf 57727112241161) (lf 1867983) (lf 57727112241161) (lf 57727112241161)) (lf 1679437) (lf 139104127639781)) (node (node (lf 11879456909) (lf 3506559) (lf 11879456909) (lf 11879456909)) (lf 35737416622125) (lf 120960574849172) (lf 8121147479)) (node (node (lf 10404369013426501148690) (lf 10469531676) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 4228341787) (lf 139103053766813) (lf 3162371)) (node (node (lf 123708011454623) (lf 12483739706) (lf 123708011454623) (lf 123708011454623)) (lf 12953575601) (lf 130307497435301) (lf 3522857))) (node (node (node (lf 22541666164741) (lf 3440993) (lf 22541666164741) (lf 22541666164741)) (node (lf 58827831877675) (lf 138552693194836) (lf 58827831877675) (lf 58827831877675)) (lf 15906611405) (lf 69826572574827)) (node (node (lf 46732801122323) (lf 12885426183) (lf 46732801122323) (lf 46732801122323)) (lf 106114751783085) (lf 136903762043093) (lf 8523833435)) (node (node (lf 121506572230805) (lf 102265856147496) (lf 121506572230805) (lf 121506572230805)) (lf 8389091381) (lf 1826911) (lf 3227913)) (node (node (lf 2885984291) (lf 12482797626) (lf 2885984291) (lf 2885984291)) (lf 125908377215173) (lf 131407143297191) (lf 3178813))) (node (node (node (lf 112711552868493) (lf 3244399) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288702989) (lf 16107995248) (lf 3288702989) (lf 3288702989)) (lf 53331750395921) (lf 8855513644349823500462)) (node (node (lf 116560313417877) (lf 16107044871) (lf 116560313417877) (lf 116560313417877)) (lf 1482805) (lf 8265118743802991411352) (lf 69826975096895)) (node (node (lf 6375858207) (lf 12215222316) (lf 6375858207) (lf 6375858207)) (lf 35738356244511) (lf 8265145767599913156766) (lf 3326231)) (node (node (lf 10773132750418740527108) (lf 116561118134336) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 40136939708425) (lf 136905372803303) (lf 3178821))) (node (node (node (lf 1433759) (lf 3424633) (lf 1433759) (lf 1433759)) (lf 4228259887) (lf 5704933395) (lf 141303419314353)) (node (node (lf 1261025489527685140) (lf 10201194520) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 16711606425) (lf 68725987057755) (lf 141304358969585)) (node (node (lf 18143888220177) (lf 12215287860) (lf 18143888220177) (lf 18143888220177)) (lf 140200686117039) (lf 123709890961569) (lf 3244321)) (node (node (lf 56628003282983) (lf 16643981379) (lf 56628003282983) (lf 56628003282983)) (lf 8560262138234951729288) (lf 7449960491) (lf 3293515)))) (node (node (node (node (lf 4630618117) (lf 3440987) (lf 4630618117) (lf 4630618117)) (node (lf 10920688686960707141640) (lf 16643981391) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 5436448781) (lf 132507057823917)) (node (node (lf 11879587985) (lf 10469212167) (lf 11879587985) (lf 11879587985)) (lf 35737416605737) (lf 12618104422856248672326) (lf 2039929)) (node (node (lf 120409073901723) (lf 116558702215196) (lf 120409073901723) (lf 120409073901723)) (lf 104466155389082) (lf 139103322218701) (lf 3252619)) (node (node (lf 106113677893777) (lf 1491023) (lf 106113677893777) (lf 106113677893777)) (lf 1153027620231053472) (lf 13208400242012188368966) (lf 3391789))) (node (node (node (lf 40134926016521) (lf 3539297) (lf 40134926016521) (lf 40134926016521)) (node (lf 10994736881380318601250) (lf 126458199326806) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 1695823) (lf 69826572574767)) (node (node (lf 29138736029701) (lf 1105999) (lf 29138736029701) (lf 29138736029701)) (lf 97318390276241) (lf 136903762043081) (lf 2072701)) (node (node (lf 720662262378037388) (lf 11274936360) (lf 720662262378037388) (lf 720662262378037388)) (lf 4362510365) (lf 69825498701911) (lf 3162383)) (node (node (lf 11476967587) (lf 116560715481146) (lf 11476967587) (lf 11476967587)) (lf 125358554316997) (lf 62129454243913) (lf 3326269))) (node (node (node (lf 139271) (lf 3375473) (lf 139271) (lf 139271)) (node (lf 130304007577771) (lf 131956831289446) (lf 130304007577771) (lf 130304007577771)) (lf 101553310987325458780586000) (lf 62129856946257)) (node (node (lf 47830836387863) (lf 16912449543) (lf 47830836387863) (lf 47830836387863)) (lf 12148048020) (lf 9150593986187708924056) (lf 14093884496544902398014)) (node (node (lf 12819112095) (lf 109962706092076) (lf 12819112095) (lf 12819112095)) (lf 69823216705583) (lf 53332690051153) (lf 3473689)) (node (node (lf 125905692565667) (lf 126456722931776) (lf 125905692565667) (lf 125905692565667)) (lf 12101532530700077023300) (lf 132506789388489) (lf 3342661))) (node (node (node (lf 1187857) (lf 3539321) (lf 1187857) (lf 1187857)) (lf 7449468967) (lf 51132995624981) (lf 9445818464107209818288)) (node (node (lf 10268893333) (lf 15302066200) (lf 10268893333) (lf 10268893333)) (lf 16711590041) (lf 68725987057749) (lf 141304224751857)) (node (node (lf 53328528777233) (lf 109963242962996) (lf 53328528777233) (lf 53328528777233)) (lf 140200551866551) (lf 9445746397715736690848) (lf 3178789)) (node (node (lf 127005875314855) (lf 123158724870216) (lf 127005875314855) (lf 127005875314855)) (lf 630851) (lf 15906726059) (lf 3211601)))) (node (node (node (node (lf 319495) (lf 3162463) (lf 319495) (lf 319495)) (node (lf 10920940892388331913224) (lf 17046683727) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 7315628109) (lf 139104127590605)) (node (node (lf 1543675923) (lf 11543085063) (lf 1543675923) (lf 1543675923)) (lf 35737416572945) (lf 122060287959238) (lf 206716307161192)) (node (node (lf 1286173) (lf 126454307012636) (lf 1286173) (lf 1286173)) (lf 12550750362) (lf 121510330736797) (lf 3350935)) (node (node (lf 123708011454609) (lf 15033876576) (lf 123708011454609) (lf 123708011454609)) (lf 1613893) (lf 13208400242012120989734) (lf 3309873))) (node (node (node (lf 110512261177481) (lf 3228009) (lf 110512261177481) (lf 110512261177481)) (node (lf 129204227498147) (lf 139652339056726) (lf 129204227498147) (lf 129204227498147)) (lf 909391) (lf 110620845065368920025317422)) (node (node (lf 46732801122309) (lf 14362001415) (lf 46732801122309) (lf 46732801122309)) (lf 132503030833297) (lf 136904298930389) (lf 140754468831452)) (node (node (lf 990879889489035404) (lf 123156577386536) (lf 990879889489035404) (lf 990879889489035404)) (lf 8389140509) (lf 105785658223678075989245982) (lf 3293455)) (node (node (lf 1400995) (lf 126456320278586) (lf 1400995) (lf 1400995)) (lf 98531217785703672605851654) (lf 57731273269289) (lf 3350935))) (node (node (node (lf 253959) (lf 3482023) (lf 253959) (lf 253959)) (node (lf 130303739076749) (lf 136355548954736) (lf 130303739076749) (lf 130303739076749)) (lf 132506252353737) (lf 13577312605488510992432)) (node (node (lf 100615985504407) (lf 85772107743256) (lf 100615985504407) (lf 100615985504407)) (lf 12282405033) (lf 6376087579) (lf 140754603065534)) (node (node (lf 14966579355) (lf 117659287601196) (lf 14966579355) (lf 14966579355)) (lf 11732696719070832476190) (lf 1585320401457348688) (lf 3195163)) (node (node (lf 125906229469349) (lf 139650862661696) (lf 125906229469349) (lf 125906229469349)) (lf 12101532530700077006856) (lf 128108474212521) (lf 3342663))) (node (node (node (lf 3288473609) (lf 3416479) (lf 3288473609) (lf 3288473609)) (lf 12819243183) (lf 1531270608053633044) (lf 974931)) (node (node (lf 14563942553) (lf 138548666662936) (lf 14563942553) (lf 14563942553)) (lf 16711491737) (lf 51132995575837) (lf 141304224686273)) (node (node (lf 53330676293657) (lf 117659824472116) (lf 53330676293657) (lf 53330676293657)) (lf 140200551833759) (lf 1876131) (lf 3227943)) (node (node (lf 6715398561535624495238) (lf 136352864600136) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 876635) (lf 68727060930667) (lf 3375445))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1002620c1e905b51d663ac883510ea1a7261fc323138930f628584e89877114c1ee47218e4221f261cc5f90ce930de05480f4963f11443508b1f10dd30d605d80f497c713dc23e4be187862f845f14c338d0611f2618c45107bd1e8e3d18801185f0b54343847c8f4f14bc254478b8f4e1e2a616c1ed0b3530ae0f4821c9853044418b4c2785760abc03a475590e21d523adc87701ea1ca6394875a8e731ce40314b37966e1e2a392c7250f15309603187f510f21cda611c68f08d61a7c57f847c8f1321c43c44c2183c20b5a60fc0b5181d307656b8564951f087c1c68a8f0f11306e54787e0983311442b24c178fd6100260ac3c709ae1292609c0e1094930460bf80ee981f05cc6054c0d8bb61a9a605c03901e930263468a5c980f02ec23f47ed8392087a38cc4010e321fb2602c1e90b35300e028826897fb00e43508bfd01e130063508bff81de2ff643a8bfb906a1d625fcca8f0ea92fde25d8aea97eb09041334bf38b8a2fc622883dc9017221c4054bef86c20c6a5f6c42f0bee10325f5c4e502350d7e031835f17d31cf442887ba97cf075c00646e385660dc42a386e297cb1a2c34e4be38b0210325f0c541093d2f5e44c8bd697bf22645eec58300192f6e48e8bd98af6247a5ebca9312392f561b68b3a85670b0c159807497a70dbc36f4bd18c162f3e30c840c979b0f0c24f4bcb8d161a6a3f3c3a70fce21e43e747118e221f9c2004bc98c6614dc36c4bc790f61c4a5e2c2a508aa199a0d4c31b09ce1b920d1c1a300ce06a25e1c07f00fa0e325e0c15f09ce15425dfc46b09311b6e343847e8db31b6c33e86d8977b1a0434286d69777171c350480390e2200a54cca9905ad2df62648b7c97730b5c5dbc1e112812ed637e8b18976708f418c4bb1972e01d45d7c11106ea0c6a5cbc23b172d2e1e11d8b86975b15242744bab8c8a1bcc36f4ba98c6619725d3c5fd0d8d2e9637686c097470f0c2544ba1862e062c11d8074973f186c1314b9d83b6032c16b4b9b8fd210025ccc0c716bd2e5e1b98318972b151c3704b938dce1b0a5c8c32513852e3e524833d12c10dee1bc837b00e92e3633f869c97171bac5c4c5450dc12e1e0888074970b122c4be4b838a361bac3614b81847a0c7a5bfc0c316bd2df60ca8102960f1294460471f88021c7c3f84365960e23221b1c36306c92dee29b86d696f32aac18c4b77855a01d25bac00d04860c62558cab100e92dce19e894896e3030c0814b6f8bc21a9a248c3af09212db628d86c296d70cd4191895096d30dbc1b8807496cf1b9c3534b65867223fa5b1c23d04c52d8619a833912d52d7e290848a96bb16142064b5b86960c6a5acc98916af0ce45324b55866a25a25a9c5b516a325045a7c57b12852d360ea82d68ecf21fc3b34b4b8d362d262da8b17962e23da5a3c4eb0d7d2d16347869c96871b1c31088f6968310ac21486be967f185435f4b3d8c421afa59dc6450dbd2ce630d86be8fbb21443ee4b378e4a21ca59ac23d06412cce1e184a48b5f16bc3724b31867625a2390c72110da1a72597c8b115262752550caa105a92cb61b686de86cb0d9403a4b2b804e0032594c27f02ae01d2593c8b115251e9e39287a68ed31ca43b44b2591422a4c4b14b239646260a586cb0d16052c8e4528a9296431f14391c72310de1a7258fc5650e4620ba067c475019d2c76235847e9637185c15e845f0e0e19ea58cc61b0d812c5e2bd88f8962b2a441c64b138af626123afc87b0ebd1e5e43f8796962323440064b0f91aa0032586caff0d3d0b0616082b505722762160c9530582259a585c8a500192c2631086c0960f07742ef8224960b22840064b0389f2120a3c8c87b0f212c0647b889515252bfe543886c95fb188436342f985e60be44b94afb85e6262257cc5b50d352bde45e8a0700e92bd6458800c95e722b40064af18dd6274a577c9830bae261a576c97313161bec4c4478190a21e02560c60f15812bae2e686a68e8f21e43a34ae9959e20aa573c15f02352b9621483b48c6b18d43168ae380c6100439c8ae190f61fa256fc39f09192b7628a848a95b717543534ad98a421b0a56bc7c9106720d44194ad58cbe1b4c42bcacf10ad2af655e8884907721c441d4ad389f22b460bc8560959f221c4424acd90e221ba565c8390b312b260ad80e4958f04542744ac58c66197a561c5210d8d203e438880e9583187c2064abf8af627ea55ec8870f812aee28c850908192ae639487aa956f1e8c43f8752956b1c9c3d44ab390ca1a22395c06300761cdc43c872a9563044418d4aaf818e0b5a556c261155708f40064aa9809609a2553c7df0e83018c38f8740954b012c04e42038376080a551c2bd072d063e0c7819f00e92a863d5869f0e5221da54fc46b0d111c9e3938806849309a413281b704912a76282851108192a6e43f887c88cb11942ba4a9983aa003254bc88710712a564fc88b3152715fc0064a9190de2a3e43887c4951b0024031871310f61ce2545c0090e2f1c5c38a47cb8e521f2a544c6150d812a1e43f8800950b02a416b4a838012100438a88690fd51e9639187a49503002438f871c94ff21f443f886c94fb21fc3d14a7b80c60aa439b88790f3929e618a826494ef06640c6807494eb066c1cb4a738c8e1b7a538c50f0a461032537c9a30b6a2692536c3af090d29ae52685b5149d) (ReplayFast.packedGroup 6 0x1a74437886d065e21c443f898f110220043d1852b0bbf0aec157807506c6044418e8241157514ae120847d0382098c3418cae88c3177c2c8438f871e32644b1895b0afa2aea1c7c6b708ea06741c783b78ade32a4454899918d90e3e64e899917c20edc15782bb071e03a4655811f0a550ede64e83b708c114ae5be8abb025e090418e446188c2132619789b488c30cbc230857d13790ede1db8999094f325455d4461865e0d1464f43b7833e0eda204c87b0ef1100e1e184a6876f1adc23a83b7065e0d142048403153d10261a280e908c22dd45be44038806102429544618d3a0cbc4358887110a1adc23a83b7069613240ce846116d20d8c4e089c50d521b5431987e7979a26fa230c44508821f9a1dbc4c9033a118401e83b709c61f9e1c88576807f0d0c4c88bab007e253a212c60306cb1f9c200403f8d6e11d4275803f0d0219f433f8ca911ce02ec23e832f1002201c4c7887f106a0d9c43688830f521a8435d82d50b6626842fe81c10b2210a458d8524807f32b401f832f0d6e11d42948aa506ca0abc4548ab1131d0d96656803f0d2e0b3c1828ba10046009c1b2403f8d6e11d42948697059e065c15d804b007e2dd409b809d09ca10942924cad8d6e11d45528cad194f1adc23a852900d2065c15d804b16ea04dc2728525080e10bc53c824897570d0c5d5894e994304bc18d4c9b92ca15ec4b14bab9322326c5d58ca1055e329a655cb3500e9329e45486b708ea2a94294807517c22cd60888b34994322a44c886b708ea067464d8bab194d2fa65f480628e7b214439e4c9b975622a46504bcd8af626f25d5c6b708ea14a40ce82bb007a012c04e84250a4a1394271813717561a342b789a309722f325d5c6b708ea14a45baccb30d39067e34b82cf033e2dd44a78cab0046326c01f8bab057a2e8264dc19f129e32ac01186b708ea2a9464d8b75129e32ac34b82cf007f00fc1824cab833e2dd435b8475154a14a434b82cf195632b418286b708ea14a465582bd09d6178c5d5869d174221b4013889510fe089405d81c10f452eae345868d13562eac4d14ba18d6e11d4294869d065e32cc4c78b878a522a945c3812b174132ce436887f100221bc438888109d602a409a87a308fa07043418cb184d232be2fe86ba995b22a464d4cab857a065c1f94ca98d1626aa5bac19f1952008c01e8ca119561adc23a8529065e25440118b1b0a4a10c401e819d154a03ec09b811116ea01d2655c19f1952008c01e8ca10d6e11d40ce82bd194d3246648848299532c940cf88a90d6e11d40ce82bd0a520fcc6508ca799462f82652cbe704d1328e2948b87025e2cd659a800c970f2c6c5c3842f0a49328635b8475154a326e1b18be1865e263a5c3caa50a522c6c2928431026e2e1c1324b1b89ca0c6a552c403081214922b7c68f133911a64dd89c50a6e26e21f9c4631549067e34b84750d6e0b3c383845f08d2253c15e8c9b033e2c6c074819d099215bc5f08577007a14bc27183f296371a5c1678304953f22641b1890a8adf0af422f87070d6e03a40ce84c917c215dc29784e3076e0fce64385b30d3621ac4438885065e0e5c1a58c4f11ba0d8c4e243b7813a10c4025852a833f0b3c35b84750d2e1c1c64d82bd08be178c33d86790c1a067c1db802308be1c1c33c83f3190e13942718577031e0a241438345065e0c7464f43f38ade0d14197839706c6327a1dbc6b708ea1c1c15e82cf0d2e326c2f18b1b08be178c33d842f08ea0fcc25983b707da19e401485a907910fce1db83f2833f01a40cf803f0ca6027412f85ab04491b8e4438865153d11a638384690dc632661a2890488d31c1c34b84750d6e0b3c64d870708be0af464c86b708ea15543648469065e0d1464f836714ea247264fcabb12152df6012802311322df444a4c9d868a2422371c45f12b622842848abb0c861b8c4ad8c870bae258a565c8871595326e20184091936047c2954c9b88be0af42228c6b122a178c0cd857709920c1264cc6430c1a19da636c4b318d911a615e86170bae19ec6358b1b08c614a44628a4b16d211a40c58396989311ac624869c992f26b464ac2410631324e1a2890c99230e7c2c84c8f82620c7a646c57b1281322e235847c9913268463dc57b13452336466800c97c31a2c3478c091442240451f85d117c231ea643c6790cf610bc2f9840c833b064c0ce8528990b295c2bd8a4e990718ac36a4c818af6295263dc4b9078631ec29284e3093d31fe2bd88f698131a2c6044c7d8af627525f0c4c907862f8463dc429084a0fa263cc245063d0da61b5836900e931b637a854518da15da63bc1c7128131d62a2849e8b7731d42e385bb128531d649a85bd13f531ce05e8c2298e30df41bf807498df31644ea4c6d88c22da43704c6b888e110433c487d90fa21fc43686a0893711ac24d4c69804a0032633c57b134131962e1869a88d301d432386730cee175c212846898c716f4296c57b148514a629684050a5131865218c5f8af6290262ec57b14ad316e456807498b315ec4eb4c578a5e128a62ac57b0afa194a629c5f9048d314600681d183a208f4130447188e214c424b4c4f8d521b5a626c04b032204fa387c8790e1e00223e9c8690fa5312e437887110b51cbe434872e98932bfc23d4785952e1e12623cab508f93116290848e98870ce44ef47f18fe2)) (q (ReplayFast.packedGroup 6 0x184420645df8216002438b8760833b012c0ce812a8a4b100431f87e910f621320cfcacf10d504ae09d831504c100fe1a1803f033e254c64c812b09d6177c4ad895912aa227c17388e301760cbc4a88b1b05ca24a42928abb0dea1c1c2f4896d12ce1a2c2e18af88a4b13ac4718a9f12c6070405d895b114225644aa889f0d2e11d435b8525081e10a421785910b661a84611887d10d621b44af888710fe2214400871f08fa1aac33f86bb0bfe17ac4b386f30bae172c4b682b389ae0f1c369852f093d04ae09582e5125104ae09585df05ce256c450832f12a22c6c1598abb0632091400642b389d6238c54f8963038202ec4ad88a112b2255444f869708ea1adc292840f085210bc2c885b30d42308c43e886d12be21fc38f86ab0d7617fc4b382b30bae172c0718c148257177c1cb812b065e2fbc4a845df86c21c720cfc19f094f0d145eb439389c61b82182c42f0862099215ec025004e0b6a15ac8871072165a0cfc03f033e0c1419784eb14e60af415a82af05762e1c1c9844705ce1e8c37a86de872729cc15782bb170e0e4c25388ac872729cc15e82b5055e0aec5c382e7154a02ec1c98a7f023e01d42ef8b9516f92e1e1b0836b065e29d64da8c5a94e713ac5398a750dea1c1c17282e70f460cbc5c34b698b862f2a3d1c437116a278450a8a2111e224e434580bb0b8631943d1886d0c062da25c3c11f14fe2a9405d84a716fb13ac4d788ab136627144978c9f0d16170c2f48af998ca1e8c436860310fe1c7a552c4a711d129fe25389c094e70cbc1b0850909d626d4456836900960b9c47480bb0a5207041348bed04c10c160cf89cd157629cc4e6819f060a09fc55d803f09d629fc15f804b056e276449885c314f222c4120837713be1e8c2fe819d04cd29fe45889cd007e01d41ba8a7894e70cbc64b452b8c861b7a182c19f139a2aec182852a8f471aa45e58a7f0d7514ae4e6852b14f1067e01f819f14e61e8c57c84eb16ea0aec35b8475154a2ec25b4c87f16d11e8e0cf803f0f462be657c8027004a0d8416d47a394e6067c01f84eb0f462dd617282e715060cbc4dd4a83950602ec19789af115626cc49785c30d4221f4436887f10022f8c34186bb0c062da62ff871e95070cbc4744a73833e00fc5418af914e60af45834af9865e22b2539c03f033e2a0c2758af914e61aa4345869d065e21bc43689c110e221fc44088010d7617f417389bb0d6e11d455284eb0d2e23a405d852917c6120c0e0846b073e300c4de89b90a4a164427185d70b960f1c26b849e94e71adc23a8aa5166a065c0c58aab00ea2c1c3798a72966b0e5c55586f3160f0cbc4e04af98d6e11d4552836d06d2329c558c68b15570cbc4e24a8389d611d435b8361163614942178a8311a20af41738c03112a070454fc0bb0a512a0e35b8475154a1e8c15d8bb08f471adc23a836116360b3c1728525086210bc1328c03036e32940f345298f4621fc436869d0d0219fc62382d4833f067c53c42c18d1a2be20cfc6b708ea00fc458852913be1a2c354819f13a6272c4e388af154a13ac34e886b10de221c438888511021aec30185ff05822c6c29284310d521a2c34e886f10e2220435d89d50bfa22c45f38aab04cd0b06354834b06e60dd462786d500ea14ec299863700ee2b8a0cfca79007e276445886b708ea2a940cf82bf056201d41ba8b34833f13ac54189df0d521a2c34e886f10e2220435d85fd10d6221c442803f0d6e1a5c38589d9116211d45528b75033e2c6c29282c11805067e1a5837306ea1b5403a862b009619dc04c819e950722c401f852914f30cbc4d648838c2e1642294c37716f100fe1a1852919320d0c294895b007e2aec2be8962900f17cc36f471d865e2542294c03f0a522f8464e899911521c744cc8abb0a5618444d0477986ce0c6238fc8010f4611f40e581c508de11b4541471d85760abc03a8363166914ae55d8241191e0992294c03f139a0d144868abb065e26b41208c8f0582099c182c61113a90b06458819d97ce275201fc343129e0c1434689a3133e00fc4ca8ca90cfe19f44c8834309d61adc1608be30176239c5f0836703390b06400880710fe20d443688830d422eec35d85b30b8224b42fe89a505821bcc3228672833b22a423a8529154a06746508b1b0a4a10bc2188137022226845f38c27071d0c161828be0884b109403143cd8abe0f3424b430593220c1445486b708ea0aec1578529154a14ac6554305807e1a74436887f1002264423a86970e3a135c18280250052231444a80bb17c611ac58343058d6e11d42948b750d2e0b3c2958b8700963144182471d932222a435b84750a5206742958ca31636012c292842f001a08f4132452b8d6e11d45528ca706c511860318183084b1cdc43c876c876f18cc62c438f9556098a0cfca79026d00fe1a184eb079626440cf803f071e0edc295895512b2256c4b388e301761a74230886f10da2aec438887f0bd2220440087a308fa120c341846d0032109435d43b7876e0d140cd89088a5713ac29584618d3a0d14230886f10da237c4908897121e244c481887110fe02ec44088010f4611f40e581c50d0611bc23680090d761c742ff86030e3d118634e834510de21b446f887110fe02ec44088010f4611f424181c10d060e7c35d85fd08c22472295c4eb115226644738abb0176) (ReplayFast.packedGroup 6 0x24dc4998a8c90bb279c50488c3151921463a08828909704545f74847858e0b245454843885e10ac247431d82220dd418e42bb86ee0c62157c2af05760d8e1b18c2900e92106272831e907f08f4409460d84ca18342064835847a2bd2413c5c717f9207e462800c903723640064817912a003240ac8a90019204e45e800c902323040064801913200323fdc8c900191fce46e800c8fdf227400647eb916600323f2c8b908191efe45b800c888700a40064203804e080a1e4c44307910f1622183c4878f110c1e343c188760f021dfc43b077d0ef621d83bc87830e6c1e043bf87360efa1dec39b07791ede3df87b68ecb1efc3b2474f8f7e1d3a39ac7bf0e691cc63df87308803209c2004063904e018a004c82700111f8e42887fa8fab21443ea47e190d220fa3bfc8690efd1dee434877a8e9721a43a547db90d21f6a3e8c87b17351c4e43d87128f9b21ec42347b190f6206a3d6c87b0fa11eae43d87b08e5721e439547a390f2212a3aec8790eb91e6e43c881e83671f340d9478f8f9a1e3a3ccc7cd0f311dd643887e08d1321fc344474390fe1d0a39ec87f0e791cde43f8736814f21fc0534089906a02223b9c83510211dc641a87e48847217c211427b90be09ea39dc85f0e751dae42f885c8e8b217c3f145f1910e17c239fc8870e7d054644381508d13219c34445f1908217c23a1c8430be1138640b84e08e7f204c270473d902a1382211c7f3084510063f7840084f71e6c13d41b38eea06ca39dc77303651cde3b881b282a31dac0a840a78e8a029a044c7430111018e39f80628e571cdc031471b8e76018a004c71b00111c7e6358c868a4b10fc29247158b822c7a383c01b0e55194e25b8b328ca3184c5fa41f3803e07ca06cc01d01b107c600f81f088b310e422c43a787320e9a31fc43f0c7d190621f86408a7f10f429f453d887a14f21d4c399075100ee00d803a878300841e043bf80420efa1dec0210779115e21c845681bb007406e40db803a036a327c44718a9119e1bb86e48083008c02044418882119a073c02501cd039601280e484070a0c1014201804e0802326c4470c9d07fe01381fe8aa311142a84553888e19322a7c4470ca113c6222854e899311142a94465888e194a021c023008510de1438c52871f04bc5f54369888a2f0218bc0251591026e1a2809b17ad0ace2f586d2829f1cf4031412b80122f1c3a4409b8566132445682b311e202ec4f088b5086e1114223812b01360c2c1b0839705ca24e43728a210d521a2c34e886b10de21dc436888710e21f3443f8865110a220442d878f0f560c5c5058707142a1e8c2e184650d72053a18bc38f03390ace095809b059e11d401f88ad062e29fc15983970dea2ac4095809b059e11d401f88ad062e29fc17282b3072e1bd41b48aab065e1aa434e88770f9a1eac3c7886f10e2216c440886b110e2214432886d10fe26bc45589b311d2270449780bb0b8611940a785ff0d72180c38f414f8daa197c149814e88cb02ec35488010c5e18dc319846510d21fac27884830d76106c38f44f189e22a92232c0bb0e2a1dfc232868705920b1c603800903e600bc00c821a88cb1c5416a81cb038a00242378688829f1b4c32f814f05460dae5f4835a86d31c1c1cb836b06d2012c232813b09ce0472159c317025622b404d803f05661a2c555836d072e1bcc19789bb138213dc5ba42b385ca2aec19789bb09ee2a0c59a8b070d921a74436887f100221ac44388850d2e11d44d788ab136623a44dd89c5125e02ec27b819d17c61eb43548483038211ac2fe839f083626f44dc871f0b2217ac2eb85cb05652aee23a82cf14ff29fc1b44317825622b404d803f08ea0b3c1b0831682572664095438f83821a74436887f10022f8c34187210bfa0e3a559c40115c22082556c5b50fcd1c4e3898008915b026c45682e713312a9627e8400915b026c173812a90fb170c527465d8cba199c31782a315c504ae0958be08f5b13dc1978abb138904ae0958b788e4313dc390412b807e04ac04d46ab865e26f2095c12b17c114a644387ac82570d8c025812b17ce26820cec4f70a51026e04d8c928333025c594409b8332026c04b8991116227341978bb11359026e53c88b116f2324c53c819904fe0d2c4c888b1139a00fc34b86b706ee0dd44ef87e900ea1a2c4ec8709011e0adc04d813f126202a4632886b10de21b4443887110fe22144408c4f0a5e15d44e984f7115a21f20ccca79068a24345528991116227340ce84f713a606645d8419d833a23ac55988b1153e07041c786ab15592aee354868b0e431c8435d4ab394f22a940ab819d11d60d144868991116227341bb837313be01d453b86a90d1602344e9869d09ee21bc54f8871038222046584aa5833a22c44e6803f08ea0b3c1a2890d154a29e418bcc95156620e40288259081a045418b4ab3871e1aac41c4aa5833a264445889cd007e11d41678a7906e60dd403a8a7f809620e2539c5430dc106760ce8a788b5f16bc16d419d833a264464988b1139a06445d8419d992622c45bc89911162273401f837306ea067403a48ad838214a243ec801139a22c43f489d91396271c45784f717c61a0c35d85fd0bfe180c133871f047624c415b80749073033409f47e9857e0ac403a471d910e2aca38bc1b900191aae12e831887e700f41f946118c46))) (q (q (ReplayFast.packedGroup 6 0xeda371c6e301b9041e236810709e6136c39f43b78d161a744358acf0e3a11ac29e83b70da533a616e8d06994f136c29e42b38d161a744358acf19ce21b454388770e52340c3588cef0566329a66ec39d073211fa653c0f5005e302c652872b0f9e170c66f8c2319ba2c72159c68b0d3a21b45438cc710ee1ca4652886b159e340c3588cef19ce1ce439587af0b8621cc3b582cf02e60acc1ce865d99d20d22159ccc719de11f423f84f50aba15641cc865d05661f4226fc86309be1a5c6808ca69a233294395814f0f9e1d341d380011a1f00bc686c0dd01e1329e6538d089a17342c4ef86e913b1342e37686ff14c534264c686ed12e5329e19588f10dda329a478c8f112d9339634e886b19da21dc3948ca519c9341e4c88701133d34160858aaa9a071ac46788cc301dd137e431869709be34061c2830899ff0a7c0bd838c99fb05a40a680ee99a31f44412853d1846106458e44db88da136c23e45df86a21ac45678cef02fe31b4608838d0522053c3a680dd059a338a26fc8630d161ac434e886b159e33bc439876b10ea137c45189730e021bfc4c0898719d6170c6738cd1015202d4483813f008a177c39c808982fa02222efc6b1130202a409c810519f225d45678cef0bbd33ee57e898299f311b427685330e7d33ce0e1834899a31a2c34e886b159e339c2e1898119d625d445186b119de21cc3b5886d150e21dc3948cc7172a1ce42efc98319d22bf44a644df8d161a744368a8710ee2ae4394886b0d6202ec16282d5065a07140e58ced194a334426f8059006603c438e812b88d611bc09580dc89bf32943588ced159e33bc2948cf3181603bc6618cf706ae339c36b86d50c7a2aac26f85de99871ac40a68cc299ef1cac39c87cf0e2611bc23e847f19eb10641d34cf38d6233b45678cf1030e1dbc6718a8a99e305140a386d699c310940c34cd18d161a7443b872901763294358886b058a33b455c82d5039607141968acf19de21b4543852919d6331c5ca8cd1181603bc670835719ce1b5431e8aab0bbf02842ef4cd181761a2c34e88770e522e544358acf19d632941628ab905aa072c0e2832b0d6233bc4368a8719a233b4672cce50e7133be21f843d0da533b61ce871c811300cc15184550111337e07780f5172a00bc39c814f0f5a1d3466f80dc99d71ac429d8cc299d30a645f986010c0a1f425f9c6670cbe11345f94ce78d620d5c31b86d499cb1c4c671c46f0e3933461ab8cd10dfe329a670c7390f5a1c4c66fc46f08fa11fc66ec4f5074d334636b86d5087a1564241847d073211bc66e86c70c42259c44f8cd099bb293c4638cd18c6e2a32431c863129233444a3493992721032668c92f0d861bec498832512520fa657e8940812b0fbc1f480950081316e1a88c5a90c7218c4d489c314ca3344171898a99b711642b14cd994a6335e2bf881a99ab075440d4cd383b2206a668c2e9199d30362638c0c999f0c8c4ee486390c632fa666c6330d221b4a665c4d9081933262b186590db1331e23684ed08f90e461c882da998b19942ad86d899870d6436b4ad58b7218cc56a4cc18c361b1a65fccb714a132f642b865e997700ac07a4cb98c1e1b1a65bc57f161d32d6191897c994715ec51348639946218a659c1e91963034416d4caf939a1032656c323138132ae0e38962994b007400d80f099471b0c37d8ca3194a26b262acc550949329e4a98afd13a9329637d89d50df60cac57e895299470c8c64e4ca18f822b3c36c4c9f877e125a64ecb6b19332bf44de4c978a760372649c35306aa1c6a647c4590e221fd2431c8630d85321e30f860f15d931b6358835116f52bb64bd840c957b17cc326499982fe05c448d48bd9332103245ac2a102fe22d41c648638dee218c4d282e3130d218e55e898f05c625c2430c4510cca218c42d88610e5222f255ec6fb157a26441718aec98ab038c2a8849e97fb02d427c847c957b2ff455e8c5498d71ac45bd4abd98d60b8c55e4c5b8d622fb255ec2a10dce26344c286910c661ac41a886d5157a316a45ac7c910661f143ba8755116931ae2bd8c5898b71be41c6817f05c6260262cc2e31305315615086e70df2267c4d5817f0d620d441c687c1159e2fb46444c5396f62672628c4ed188f13d43f84bfd97fa1b0a614c4490ae93056229844b17352ff647486fb0dce23ac48086b106a21bec37b86e7162e23ac47d82a1120218cc2dc8bed111a1dac5facba70cbd2fce31787d096f71a4c5bd4bed8d2218cc36a4be983aa205a5f3c57b14b52f862f08ac8979b12dc6064bc782ba058c2744bc194b22eae2bd8a5097432bf45284b9b8a6614ec5714b95806605f407a4b878072171410f4b7d8af629625bacb4d161d2cd64ad8bcf12cd2ca6237847c963f1bec37389de960f13d42b24af98dfa1b12570c4b50d4d2b2625b86a69577296c558c57b14a52aae35886d5062609cc2f78aa580c6214c31f4a83864e249253fcc570dad282e3198b1693c306ac58848f18d8e188452a48c1889a2b8a45ec775106622b245bc32511c522d60bf88ac91670c944a648ad807217142288c0b07be11e42b24899878e221e2c18442910b0704542487f886618a243dc925064e270a43cc03917e521c621d8aa7078121be0d5871290d321a44828325121521a6193833b12a1219e37b85cf0d4d219637d86c290bf) (ReplayFast.packedGroup 6 0x1a82030c0090cfe106423f868f198e33742aa806102fe020c1b28215005e0e8c07a8bfb0eaa1f24417834886cb236c37488ce842b05fc10a8bfb0eaa1f2443a882f17760d2210ac17f181603d41b286a1042a34441d3834d0f9e1eb41c6879b0fee1f2429f84591066158a1b2c87710ea1f2c419834993c21cac0a787f5104a1164118c53f0ac5020e1c2868f0d2e19542e182a10e1a1a84600887710e6007406883250f961dac363838d0bfa0d2c1a6865f0e7218ac3e886e50bd2020c2028625086621a44af813b0a9a0472041c68d0d1e020c2b785491179020e16d82bd001a11140fd840d0a9228da030c0090cfe106423f868d0d1e342c2e186a110ee1e3c39480610bbe0e8c1498d1080c3170c35088730ed621d43b888770e52018404182930ed9020e652872b10e21f3c1d3803917e101862e186a110ee1ca46528cc719ba1f4438887390f9e1e0c1d34009998e3374167869d10d621dc43a85290f961ca44198ca5010601840b58c0b01de03d40a5814d01a6052401785630ac213e427a8009071a0a8422c87f90fee2a2c3e8822f85961acc118831280131a744358cdd00121a0c359836508fd00262948cdd188e1a1c189822b0fe208bc118834900121ed2115c7b7150208ac1a44c4799ba11fc38e82cb183f1c3c3e783a6961b1fc454087af85961c72041c69d10ee1f2c041817f0f5e278614887bd869a0e323d7c69d10ea20cc0bf882110ee1ca407a802f18163044652886b0f5e1ef2410c439087a158a3dec17f198e33743958739029e1c6c3fa88250e9a206420c87bd0d661f4240cc46b08de03723deccc719ba106422c85630a7e1c7406a82cb15151ebe34e88770e5205fc07a802f18163294439876b0b860a8436385fd0cbe199c21f844d0e56337c3e781eb874e2c72041c69d10e61dac6638cdd059e0d7468585c301060a4c3b681eb0fa21d7622684f50cce106c24141eb8d3a170c3c181eb0d061d723c1c29310e61dac43b878f0072114410e82770cc91d766638cdd08321c443e7869d10ee1e3c2e1829308fe15662ef83a683d720843a482930b861a7443b8729194a21d4419878f198e1564235846f0a7e1d74078802f03d51db63188bf483d7331c66e87f10e221f3c0f5475d8e5234320f5c7b719ba2a040f5821d043200e41d38b0d19e5156614988770e523294439876b0f1e21ac6638cdd08fe10642ac85df0e3a0b2c545870f182e1f3c318866508a20e9a2efc02f0032087a2acc86b083b0b3438e435d943e1bb44e540838d3a21dc3948ca5198e337439c80830d061acc20c87d081071a7443b8729194a053c3a688250e72018c3de872b0f9e1ebc2e1878f19ba020c1ae8687059611fc5fe8713003200bc10f829906910d7634e886b10ee1ca466e88751066331c38e846b0a7e03c43e88d0f0ebe21dc3948ca5198e3374389823106ba307c1d38b0286bb21ac294810b06ba0c4a078c44d09ea157a041c00500020b34672405b8d161ac434e886b10ee21b42948acf0f961ca45438cef194a340c66e805b070a0d4436b86d519fe0c9c26d808301e2041c31e863b076e14f4410875f0fa21064343846f1a09106623e841908fd0ede66e846b163a11f420c83578e322074280410789b61cac0a78819104a14f42358b1d08fa106428040f186a233fc5678d03194a177a041c68b0d6233bc36486970caa170c673862f0e1a1ce40a7855519a1016e345869d10ee1ca40788b9506ae1a2c34e88770e5200cc07a80850106016c4368a8719ba21ac65288730ed61e3c2e18667043a199410f85eb0c6606b40838687059a11fc0f980190e261df2083c1ad19ba1ac467181070f9a1c4c00c81c90906107c30441078efa07ca078c10701e20d5e0c382ab93a61bf44ec41878e021bfc52240f18d161a744368a8719ba21ac56788770e52340c65286b119de21d44198529198e03c407780f5005e061c1ab86d518d609cc31d82ab06261a1c16582cd08fa0ace5408c468557331c66e80a101ba1d243af87d1021613d458184110ac9061e66e86b1159e33bc39c83b7159e33bc0a7874d19c61b8a078c68b0d3a21b45438cc719ba21ac56788770e52340c65286b119de1e6429482cf02e603c41ab86d70daa156431e82730c7609c4241847d0d0e11bc555810b0ec21d8c3ae87190f5e0e9420e841b06922a2c0e1825481e31a2c34e886d150e331c66e886b159e21dc3948d03194a1ac4677880b0e721c6c3ed80f10d0e0b2c166847d08fe1c4c27a855907461f4468886d30c72327a078c68b0d3a21ac56788770e52340c3588cef194a053c3a687390e561ebc3ce817310da2a1c66e82cf0e3a11ac23780dd01e200bc3898cf3030e0aac10789d50e6e2bf41158952855733cc3c782ab036607b463742ab845606c41558218830f1bfc4f08712820f1a2c34e886d150e33744358acf10ee1ca46818ca50d6233bc2e18ce70e720acc0838c01181603d40178187076f0b2c1668712830f053c3a6872b0f9e170c67180dd184633d458e41078d161a744358acf10ee1ca468186b119de3294673814f104a018c3c1872b0eda1ce42e1886d150e33743c78a97030e33a408383b70d0e0b2c166847d08fe1c4c27f8019074600bc3e88d11043603c431781f30da61cfe24a8596876f1a2c358869d10d621b454388770e522b3c08389d51a06)) (q (ReplayFast.packedGroup 6 0x26cc4d788ab0d2e19542e182a10e1a1554155821502d205c45d3868b0cce197c139862f0c6e1ce408387d10d5e1b5a155c5c317ca21dc39483b710e61dac4368a870f1e26cc4558ba706a60a84333865f04e618cc15543b780660d5e0bd80f485570d541508c930e821dfc3fe845700722e1c155821c80b7271437586e91376270402d8237993a25c20d8c6211379016e47485c30d4221cc3b588770f1e1e64150817f042a26cc4d788ab0d8e17f45e2865f04f2016c05480b5015a02e416b890b038204fc10c804504be254412a81b10bde2a2c3c9823680b730040a5835e8013218c004805b076e23941958356876f23ac16e88e686af2d0c4714313974e0c3e3338bf308aa1ce202dc05b11f60c9466088e2859b0754601840c814f0b34237868880b7016c1a883850d621a2c36488ef11261a5c32a85c305421c3434d855510d62b3c62d86d519ce18bc191832711ca237c18780a9014d0c3e1a8868b0d3621dc3e583270d6221ac567838d19e21b5c4368a870f1e136c1db81070a7a2f0c41182b3843e08743bf82ab835a07ca0c3c4db08fa036e20c835680b7240437686eb0dd223ac47a88fb064e237c02d80a9014e0c8c47240a791d61b1c16b813f04be22da02dc8eb0542170c04186a110e61dac4368a8710ee1e3c477889311da331c02d86c70bfa036c5e286670cbe1134053818704ee1ce438d87d10efe18b40f941878432004c10e40db8356205a053c71315161ce43188c1680b723bc4498ba700b5020e1a7816d0429016e2e186a110e61dac1508667178a21b4543886b059a11bc23e855d042a0d34188834f061e338c0a780a70d1e1d3406d400990c6137c00480a9016a02b405c805b05661a2c34e886b10ee2b3c3c78083030e0c4c19282aa86270c4c37e853592ce0d665a68b108627291466089608547087c076838c810702a42e1808300660a8c3cd40838d16339c2e186b119de02a41898ce901060a6435889c705ae22bc0e082190a6a1c4c3be873903e60d645f6453583562bd2189c5c301520d4415082d7042a0704076821e8567177c3b685c30eca1a84150831310ee21cc3c7876b0a6a04fc36382d70566097c219807700a914d648d86eb124d0ace36382d70bfa0704333865f170e087c10c843904ee006c39c872b00c61fd4429845707ee0fec38981ed0c81016e05c80ad016a02a42aa805b0a6a0acc32e408381061b1a32ec8190cb9236e13886d490331bfc16e89a48cbb1b2434b870d0d8e18544ea42b38d161ac434e886b159e33bc439876b10ea20cc43b878f0d92155434b86550b861c3416e89930cba015c019817d0546115410f821d0ac619942b281ad0a6618bc159465d8d620b744c98acf19ce33bc67582cf114e242439c81390f56041467c865c8f6b13b42b045358d92155434b83850e1a0c9402f86c68457007400d80f280bf185430d896280b702d4054805b1a16170c35088730ed61b1c2fe822b0532199c22a805e8457020c376822b12d9020e48682d712a6097c09f405f816a016c68585c30d4221dc3c78083017202b4054805f01da1e6a02fcd0b0b861a84439876b10ea20cc43b878f0f321b1c2fe86670cbe113402f86ed14aa1bb416b81d90fe508ae5a687f280bf17f416788af121a271c16b813f0382011412f821912a609dc12a85ef045606c43f88a8b09da1c6c29a856080b7020c05c80ad016a02a402f805a8f37087c3adc1c105ad016e192805b05ad018622c856480b71b1c02d88f10dd2259a02fc17f0b860a8418982150d420d34188886b10ee21cc192830d0f1e1dac36385fd178a0b5c0e08219003e1ce40308ced0e2607b402f40618d1a017e64d805b83c2097c09f891c8013137c431805b001200cc02f85df0eda170c3b286a102f61d6a02fcb9517f6017a004c0090bbe170c350886d0eda2a1c03087648edb1bb43808a4a8ecb2bc44ef45df89ba298c37e8a4a89bb1bac3748a4480c3170c15086a110e61dac1898061083b10e421f866486270d3c0b4821480c3170c35088730ed60a8403086c70bfa199c139c4130822120a030c7b50b861a8443b8729194a21cc3b5878f10d614a41508cdd0eda05c420e86870d0611b42378061069a1b1c2fe865f0c6209cc3f883130eca042a030c2a10b861a8443b8729194a21cc3b5872b029e01843a68819104d10760b885290542337423e847f0bbe1e6c1ff86b509ba107419286c70bfa197c46d827304ee0c4c10e82cb059a00e4387806091b7177c167872b00c61ddc030885300722e1c320821d03da073a20ec2a10bbe0d34395873900c200e45c3821d035a1074389479b85421e6c5fa47b58b861a8443b8729194a21cc3b5886b0a520a8466e86810cfa19fc346847d08321db40b883890d8e17f432f879b07fe1374189827300c6214c320479b8a0220740a786310e311db62e186a110ee1ca465288730ed60a846058215069a1cac030c6c70fea17f422b866680130024393805f90ea1a842e1876d1a15002604182cf19ba0024340867d0cfe11fc5fe841900c2017c0b5879b1a16170c3508c0110d621dc0a580d3029214a43948313181603d4017822b0fae0e9a3cdc16b069e08543b6c3250d8e23c4374896706cb1884527435d8ac611643fc83498fa60e9a10ac5c305422c543504083943e0d74374817f142620842e1882f159a) (ReplayFast.packedGroup 6 0x11f2688c17f071920f627586c29077165c41e883b0ee6222c24b8683179d343e2578b5e9a1b143c2064d0b897e1a9a683c613081934162fa86289a0705fc150803908a2171407a87570eaa1dac3e2882f0cca0e34368856299f31be45704cf58a261be43614cf38be61b02676c2a1170d2b96572848a96832d041da458f891e163c3634ce9898a1232672c339065225c2671c76b0f8d337e4d682e30c0d3346257849e99971f641de4c478506311a64fcbb31035311e0dd824698831c0c35385cf0bc20f1a612c16101cd2ffe19b89dc97e71f6c60b4aa78b32165c0f78aa707792fc60f78ae2951b0ed424340b1805e02c407a40d581ae03545464bcf8d2614dc3694af18906331c1d08ae2943f07844414a1d8e06117c2638578942b02d40b88c0a94171bc460646358cce197c22a844d0c6903ae27b846b0d2614dc5f1849901d61582503c055027d28162bd89e18afe233240cc853006220641978b22829b050c0a68560916f1d3c414481990320b74456c9a10afe2052344c2cb0d111ad613885248c631c3c35a4293852618c2437c6430db9218e44b890f15c5206640c803090bf07845424853937a21262bf8af2908f282c32f44df8d1a137a411c0dd01e5181e194832f12e5100620088490c0d1e763ce8a408ab7156c4d0481986522cba3f6c7f708b11ec631d86d48f5f15fc588479d8afe207a3c9c52f0bf21b923b2c57b181113f627e86030d751d7621c843d0abd1cb61ce839908f5156e16b81e1129d0d5e16e89a0854f329466e8ae2825b256444f895515c500c64318009125e00c44a4812d0d8508c61b68b88825b252409689310dfe08c2096c949025a08c65a98944806300c43618948806324ec4a480310dfe24c4096c325198224a2018c8e11292251401889310dda1c044a5893f025a02ec118892a825b1a2c350886b159e33ac673893110e61dac43a883310da2a1c43b87291266226c49b8cc7046224ac195812d08aa05f407a856500fe13d418786650c5e10044248608825b1a844368a87198e1a2c4358acf19d6339c35888730ed621dc39487390e561e74153875d0fa218bc33286d308a2156c096423185ba24b2096c68b19ce03d439680ee80632384191892b006202a45dc8325125100c61c289450d4221b454388770e521f2c4358acf1292226c49b869700621b2434586b119ce0d443d883270e1a1b5c2aa810717860d5a018c6a110ee0c8c49587cb113a252c375893f02fe08c440c80310f261fb4193828d053a24f448189290d8e2ee43128613127200342a484e903aa04b40df826080631a8443b87cb0eca1ca40bf80f5182221b45438cc710ea20cc4358933113624dc0a78741104a0c44396803108a2158c29f846b01aa1ebc42f48198d4221cc3b58ba717891cb638d87070e96000400a8b1d01b908c635088770f961d94394817f01ea21b45438cc710e61dac43a88331266226c49b889d0cfe1a3c23f80150d8e17f45e2823119fa19042b1845100761cb4437800c84630054383814f07a620941184765852a1d923f6c68f01ae1f9e5ff869c8eef00bc3f646b58eee073a359c17b0e35197632e80f286231a0c35986b508321fc2186c30d06221c723dec21f035a08723d8c8770e5221ac567868b1a051e4e1a7816907191db613b821c8ecb05fc3de41f383e60872318c6310cbd1976659821c8c8302b40698c008013002466c45ef988208722efcc2508ad020e50e840c8013218c00488f30d86020c2de855d944e137e2bd8a28810726dc363808314621a2c50289e3117617f45138cb90c42185430f895d14560dac14c84d9064a273c3808a250d4221ac4398acf0ed6339c675830e86d7281c2064083940a281c45d86ed0dd61ba44e78a2514560a840bf80830d420c94193821510ea21cc4ae834b069a20cc3b586c70bfa18943098bc50cce197c39c844d0c561ec4372852f0ac2332c281400980121b0a1b2cb1313050a8e18982a282df00cc0b780f48557186c31282aa8627185430f82ab942a1032151ca4f141e2f3a0d8c61b06c903c63478bbe80b7259c30a89628013218c00488e900b626b407880bb055625c2078c8e900b626b437689c50dfe270438089bb01e223a4345869d10ee1ca45ca85c3136622ac13a81b105260daa0d8c68b0d3a21cc3b585c3136626bc45581b10c6e2fd20d8c5c304ea1a2c34e886d150e331c439876b062503c60d8868b0d3a21b45438cc710ee1ca4439876b10ea20cc3b8886b159e170c4d989af17ea18bc31b82a30a7605ac36b80f1115a03d43418c17005e0d2423f41b18d8e0a640d8895085570b744c742a3936626bc455831284eb05ac0a58c0080b723a44d989af1156016c5f2886b10ee21b456787cb0e522ae4543827512e202ec1db82a313821bf44dd817f01ea302c01782ab06a60d54649884705aa071467b42ab81ea00bc1db838d0522084416a8847177a33f438d42a381760aaa13ac8e900b62f9443b878f0f96137c05480b5015a02e416b890b027e09d44e0855d01520b5c47486c7038226cc4d788ab0c32186c30a805512a2079403b829703560a8c5458c9284eb07044d989af1156170c15082190546087c13a835500661ce438981ab15e5137e15584de8abb16f43f344df93821b1c30a89bc85572f9443b8729076e21cc3b5886d150e21ac56786c9070a)))) (q (q (q (ReplayFast.packedGroup 6 0x80416d431d86963712145c6c9070501c61458071063a0bec4e6431d85f60c74157c5230d8e187c4ea4071851601c415743638a1e2b1a038c07106c501ce0df831880e30bd44bd807300e21b241c282ed07062ecc19a895a884f1be45b6436386c60c762c2831c86c7075c17a85230d8e187c4b1833513050c762068115037e0c7a157c28b055e0c162bf8a54855f0abc3738c3b0d86143c5ae42af888e111451086e70db90a2e2bf8a5283af160c02841d1928a21f452f418b829603ba066c94b128625144a386331796312c32f409d944e02ec47b4051801608f40288dd51bb20c740668dcb013903363f4861d04c90276028823d1bb20c740e882bb1baa101c6de8b8103ae36cc2a9809d1bae07541308267051a17f40668a4e81f705941c640cd94aa1aa465e8a4c813b0d8411e805100160abc13081d5036a37541328427060a36e414583630316027409f80fb019937665c0823d00a2075c4d04dd79b9227526eacb8116b9374e3e58d108137260404d8a469ba303446004dcf8d2625fa6e5c34b176533163e2885b198a0e326dec1b9170208f402881d704ce341c5294b77867226420e8c00b03a20adc5bb4db980a208f46de800b170208f402881d71b7236dc1578dcb13a9184619c89d683af075c30882669b9b261c150892a9b97294c6e4c3391305371e11e8319063e0574028800b17021fa43064dc58d522dea6e1ca49067226026dfcdbf0719370632a8daf128136fe0bf8b6511c936f60dc82609b770a846934051970201426dccb810a421b1c683c6251a0d01460288b5c8c1b099430e860c9b6f07545574dab927e24d449e8dab128536d64c38bed1309314e629899e9b67250452685b9149d36c6243812f091936be52785c513f136b61d5851f090d30ee373842f885e1b0201bc037187536ae4a285b7129536a6285851d11792e0608a8b809b4f130c5364da5817611f26d1c0ad1651195e35785330da6195c2af4da199721b1c30f88bc966f170c3508b37170d010e021809c9b3f07845574d9d902a07644d0413b822a04ea6cdc57f048d366627186dc9b2f26846cb82d684f31b5c13c86d29b2f076440a417d82fa00cc0794d4d950e2a6c6a646738b6619ca6caca87185d364e0df881483c716440dc81e29b2308f440a4d8f822a0c6a6c6c5f70631362e28786c29b131b0c6c3c6c1032e143c30588bc9b0b031c16b81d51029360e0a7874d01b9359601c80f2884b16c42c18b2d0c9607fa0c2c425030935560b1855099d30ebc674441f8872107a0c3ccdd030d04ae1ce812a98931a3c624430f8a6e0c3a67bccdd19ed17c621c85f095e335545784107887a041a31ac41d0c69061e21e818690c317144304c15887a305269cc6931ac92e6e21f8d3888cb10e42324531887a14c206ac01d01a92b563488ad48f0717143c14863887a2e6a095c01d0255178648988628013081400440418bc20102620c029188134c637f86c299bf34c466f4871804221c259ac2ab16690c4e06088168557184c15541b18c1e0c4a02dc1b100b536064ad840c936b26d42064a19943210321e4c02907910f1e01483c69aff16e415082189afb1bdc58c4adf81522b7a6bdc241063d35e630986c097f32fe40774d779442103232dc9770b6e25fa2f8c65b0be135d63e2838c9ae7184c3624d71863208f4587458b8b16121a6b7c60f0d8135b60128029094935ae27586c6878b00a41e24c558a461b12546ccd1151a31526b4c57b130516de2db86331075114e22981810ac9359e22985629acb14dc5bd8683092d358e0b184a89ac30ddc36f4cf3851233cc3264d5f8dba058c2784ae595ca1232199c3331219357634883530c7a1b52331c5fd0cc5344e0bc84f91a25356e0e98b049ab328bc37b8a2a9aaf25ac373896c9a27344c2b04d55873a0e6424045f188ca19642f8415b82fe302a073c15b01cd354e06184c509112ffe1a28bfe922b2454206483b87761a4c29b883a958328645604bd194322f426a8c00d1022110c01284a89a9f1f940064d4d98661aea092c121024a15925e9c219166e1a7a325c64b17a52cee3748b3a832f148c30c86c68317065c0c54d4b936a29c26a4c0a90905062e0c580749a8f182c3604d45810201f42b14d438d1a16f434d4113822613a250ec4af091515de1dd849c87e3202c24e4091882a1002020c4c70e06117c1f880410122024c50e857709c61c7a6a0c6d715d2158269fc4af02c134f605680b90e2534ee0638adc997b2fb43198cbc8a6314e42988ae296df130c5b74d398c6e18bc5714d3788a216dc5d44d3588962b8a689cd131059027e04f80d89a671d2c06c4a8d880a138c5464d3185c633920fdc1fb05b519ae361866b0d8d127e228856282c312940b0849e9a5f18943634c83959e320a696cd2b105d05860b080e4883f196423286ad0da90c3e3e2882f10b6222c1c686d916f605b40c086370c5e1abc571830f08ca107c2af4d2b8f121d5407a82d3043d34a63958733008d349e1c68ce30cc534763568d1c9a4b11ac24b4d2386a60a541c64d2189d62e9a051c0a301b1347e3198bed0db21ab45cd4d1d8d5e2b8a68dc7390f560d1a460c50b091519c635786d288cb115446042818cf619c414084649a331b7436f852f0696158c56bcad70719345e54087d69a2b11442e28664885f10bc3614d13950e) (ReplayFast.packedGroup 6 0x28621fcc8b903ae2c3a030c33900c108262e78ae083670f0c02040618d222aec0d980610d261a4404e83f9146e290c37c8ae10412293460685d513f6295c20981c7167a2592104c0a9017608221fcc06118be1a4c03083f90df22bac19b84271239104e34082d50f1633b21ffc427122d0fe61fa84b518bd0fd62bd8a3486bb1a445be420f866a2bf44b441b380c21a4c34581b3041e0d74523851b07bb0cdc491435d80c21a4c3488c61096a146c1a4c3371231083e5328a49096a28f20d9c6910366083c52d8337124a146428485810105083e28b85070a361a44345820f14b2160450c420f8df2083c149c337123d083e575820d866e24720d9c0610d2231820a8c3371235018604e833900c10276348868b178101860d9815100c2071c3498691013a293452d8a29041202a46d389fb1a060ff204ec1b302a21a4c074857b14a628d4513809d095e219c5278d0318d227e2105c05b12d6185c5304209946e2874514409d8152027450e8a348367054403081c7038205fc348868b0cfe02ec19c81b30542084407a8753150e301c1cf834883671a2c0bf83390176054403081c50396071c0e086910cfe06cc27a84ed04161f0c3e287c70f922a1c3aa876b10663374603822b02b603bc07a8b9510420e7c1d3821304121f3c3e987110e1e324c0698cf70c7609ec2f682930691082e345817f067202ec0a88061038a072c0e381c10d2219fc1c6835306aa082c41b882d10621ca4543876b0456056c07a8b95180e084c67b839f083a083c50b420b82fe0e34367835506a61b340d984f5067202ec0a88061038a072c0e381c10d2220842b1820d10122014394876b0415083605d86910d1619fc603839f041a0d265e0820f87fa296c4b58a6114a6173c441420d90c2115467b88cb0af6231a105c17f0456056c07a8b950e56084c3fa84590cbe17f43638aba836705fc33f8da51012200c3e5882f04150546030817f0cfe13ac19b81510176369440488030f961ca441780f50ac208440d9415186721a4410740618d261a443458151015202ec0598339066a01846b5820d1baa102c1a4835d0a42246448f8921095e219a1aecd5912ba0aac36043498b02296a11ac05b0a421b04086c6f71241018619c8151016602ec054869100c20434107cabb0aba14845ed420b8ac206ce367838c821b1a4c348868b19da2f040d98a1d0ab901860a880ab016602ec0bf810d00c21e1c3c6878917f620cc3e2885b064620841c683390d9e15842b18455041d06ce51189f5146a130c248415182fe04340308555070a081434986910d9203a4167868106460b5419c88530f521e9419a8bfb0e4e20cc3e2822b02b603bc5ca8821071a03441a5835306aa1b3c64985610e9613ac06e800519ee0c2455d86c702a206cc25784a306d20c6a0d9c95d15fa289a0a8ca350c42257a086c681005e02dc07a8ab705a9018614f82a105220a5c0bf83850d261a44345806106720cdc1918387021a14bc0a8844b041602a405d8d6b0366083651689230a422992105c6930d221a2c33f868105aa1ea45fd872701de1064068820b036629643d18a3a836706cc02d86c11ab21bdc2908920841733041fe81b3947a296c5178a01078633420a8c38502fe0a5c14882a1053e018419c833706460e1c086853b0d161a040a882d50f522fec419815b01de159406884eb036633020a8c68b07ea1a4c05480bb015635ac2758565106e1ca4115871b00c61ce43a5879501ba08d410580f2821b1a2c1fd83f907ea155434986910d921a04084882b106e20bc5678ab90e521dd436c82d5045618fc055884f109a21543ed875f0f221d041e0810d046a0544105820d01a234b40d9844b07b906ce34986910366016c36086f7190906ce51e8a5b0ca62802084c5610826158a030c29f05420a4414b817f0d261a4433f868106720cdc191838702120b543d087a9159e2fec39388330456056c077882103660ffc0308c0706ba14ec1a4871a880712dc20147a3974627fa030c0610a7605342b1850308b21f8c40e40619042053c395881d0fea140c03041b3904206cc29d88630e36001c39ec74b01b906ce2b186d908b218fc3d187f482131a2c34986910d0202a405d80ab1ad613ac6ea85e91a1e1cf42b0882b106e2b3c39486d90456042431f820b109e2134545879103651cf6299853b10c6178446b852111750426348867f0cfa08ac07988630ac220ac4168acf0db21ad431f873d109a05243af81089a1f27bc4f2890f13c6343c4f84dd59bae372c6ea8a2c9baf28bc492851f0a1a020a6eacdcb1ab2257458c8a2a9b971484285851d122935ae6608d6b0d86356437b8a1d1471330653289691982297a6b5ca3d143a28ba696cd2d14c90ff602d86c6846b1a041fb83fb0e2606ce11a81b2841f104c1aa83530d9a05fc11586930d02324c0a7872b00c61ce43a5881d0fea21143ca80dd0a0603cc1fe83ff00721c4c11a84590e6e083c304865e9a5b02ec0598a2d1246148456c86c70e1a18545284c698b0612b46348b329a430ce419b8a6515b2248a671cd6b0ac125ee4bd838c970334842b24b5d873e0fb2548c5fd04a928863418ccc941f05fc15085c5007234b424f49cd837207920ffc1bb03fd25ee671866492b71bdc36048b991722a4c507461d952234422a9c51b0d89111e0de8200888b)) (q (ReplayFast.packedGroup 6 0x14b204dc1111762026a0cec5d102e605ac05d868d0cfe06745f1832f038e2a1c43686a10b86214c2bd896514ae31c446644df8d6e02ec030867f0cfa32a4525819d09ee2f8c58f832f0382200c54389c514aa220443683611096325435d8bbb0d4235dc2fe8a030b66371a0b5c7831bde17440b9871f09be37ac05d868107821a3c34686a1134227e40b586f28f07137c520468189be294c26f871f1bde1bb42e8817301761a3c33f8681146a2684212836d10fa1b84350854910ee21b455c8a8705aa369468784eb19821b1226fc71f0ba205cc6f7857b0d1a296c3768b090d86259427581c7153d0f062e389f882e717440b984df144d05ce0b985d10d1a0f0452646f397aa293a1e0c1730587160c3fd417382e61744161868d068a2f62161c5d10d1a14b438f85d10d1e1a346f783c10af6268c51b8a5706da1bcc59686e10c86152416189fb0b761a8443b8ab90e521e0c0548aa3091e2e9628f840c95470ec420647838d020b5460581c702ca2a8c4b242c386da1bcc3708549095a15742eb8d6d05850f062e881730d1e1a346f7857b134628dc1e089fb075e12b46d8832f17de26fa0b5c8750ee221dc394878302d621e20b9c71f174a05cc5294c0f835600320b9c5d1148237bc6ed868d02e6303c5268def0dda3564527864516762cb41b3832d131d3566490890906da2cea607c5c30d4221dc394891d0166303c4fc41738d1a05cc5264b338c8610320b9cdef1be212b42128b3310fa03446f78ddb1bc605cc48e4ba58e3e17443468def1bba2f9c2e8868d0a5a35643468def1ad615ec52b8615174937d630f86be9ad7170c34686a110ee1ca42bd891f02e635aa6acc68f0d1a03a416783af0af628dc2568d589bbb1a345f38ddb8dda2b621e0cbbb10ea1dc44368a9b10ee1ca401c85c70d1e1a3433e84510f0621e41ef83c1073e1f643d6816b015202dc24783a909d6106c35d416b972a302c0b588708e3f01846ee85d185f637bc528806105f6299c2318a65068625a4197885306ce35c2231c6ed0d862e945848ac112d2143c1a08922884b1bcc1e186450ba21092161cddb0586118c38f4bd58de62f526f9c9a115fa253a6f8c68f146929c65388d589bdf03a417d8ded859e0c226f5c68d149936e6291850f1b7137a66b6800c969f251c4a0868d169d379e054848e9bcb171c2e189fc9bc7300405480b316be24726f0c51d0a1615f450c43f587ea28da6efc06105f6299c6eecc811811376e5a086e10dbe153432380749bb3289428d89169b33292c28d892694bb195436086c30cd2182c6cc8b34947f28fc52e4dd586ee327a51fc695147d201640288529b8f0eb42c84dbd81ce0c6a6dcc58106d5369e287840c9a5b34b44d14747809203743a387329ad727ec48f80b318153566064848c8f1b144c3c64d2d8d2a2672687cc77195624a2686c1d71029341e0eb87ee99db148436384870c4a0ed266fc57d1aed333e0eb87f294e314542ae48b9917229c20ebc8b903ad014645c8050998322e4683460d91721832638c8b91b8d2a7645c8a9c984f22e46de4c0d917236e2166c8b905992ec645c8c26881b22e42064199917206625a0c8b918e10dee45c837a8fd322e43f4418f9172063a53bc8b9176101d645c8074948722e453b45cf9172075c00642fb8b9e0bb417d8a4313220cd44a74a439486173c17d82cf16823034303c8530646181c4ee4c899172075c57a46118c22296a606c8b91486173c17d8b411196075c6068c439172075c40d4c0d86722bd25bbcb7713512d0645c86e718761b0c3608b090c26343448e833713a92cf6484833713212b8628786131aed290e2e782ed00c226aa2e7c5cf14862b844d48343129d2c7e4b6834314d12b8652185cf15c2214c19789a895d715ec3fd4ae181d20b3c521830100c22ad41b389aa956b2ecc40a4a438b9e0ba455a8a43156f2d844ee834312a52ad64298cdf199d290e45c85cf05d2232c03087e306ee075c50ec2bd0019232e5ff8925067224323f1cc4314d1173e45c80e9059e1f8c18086fb0d8610bc36084eb11962874429832b065a24a44828ad90a1e2574206860f1956173a50ec8cb01d20b3c3f183010df61b0421786c3143a0d9c45c88070726103250ec0610d8613ac4a5896d038e0d044938ad90b9e28c2465c8b901d20b3c3f183010df61b0421786c31612184c43088cb10a61034196850f1239232e1b383931766353a430c06114a9213658d8d4e8fc7018417487e31099216e361842f0d82109c28389150c262412426c9df163e30ec36186c1109a32bc30985f712a60aec427c32b10a521361c9850f06ee18ee31d890c8fc71adc03083350646214c3f18d5712da1b0c21786c106ee0aec1c985f71b011f8e030832310a60cdc3f18377100b22e449381d70fe51f8e1918853057a2de23d4c5211b960904482409d81763042030c06101391e365a084868f130c8c429406180c21a44644406180c21a443c687888b9f1a0405d85cf0cfe36923d2c323125d153e143854e8f470cdc48447a1866e240a3c8c33912911e3603082ed19191e2e1e181608f130bb44a14787868a0cbc3afc9230e4f0fe442946cd865e214a31dc32d10a515762568a6c80c301843488c6f013a1a442ae809d05d2319a2e7cab505a9157617489a289231a445e0441392d21b0c28b85071af2) (ReplayFast.packedGroup 6 0x1b1c386860b0c3224e408a8c3c9953148464fcad919031b1c63fc61b0e1931f657b895d1b72313263dc323137931d65b0898b067a25323c8c791125522ce5b588b312e131c630d826488bb11745854aeb8b062baa615c16d0ac1302667284a713151e963d2892a97ef0cdc4934be3866e245a59eca35167a24725ecc337066a24125eac93d1276240c59ec53716792f3619a8928976318bc6284ba583ae20425c4c989145a2cf62358b3c96fb07f45d7807483fb07f41b982da96cb22e409c4a5d97a21b1a52bc1d3161d280e286851f15d919b6361866d0d8d0dc6518869314450bf6501869313e9083e01f8dcf131900fe10782fd0d1a268c01f88f905ce083c34682fd007e23e44d182eb041e1a3417e8a4d041e1a3417e89d706e2295c6048a5d05fa083c60486e915110dc617e820f0d1a250c2e182a10d2e0dc44d1803f11f2038460483370d42247c43b878f064626fc1bb816b057a07a410c81c712ca014453b806904012d3e6b68a92967b02f468946f5864626e217ecc6705fa0b9c37a4b2d9766205a52eca5d16ed2c7e312840c85fb31f458f8b77163e0bf452ec33914b92c7e2bd8b1e884b10943634b1f963e0cdc5eb4b1f86460cd435b8963137a2b8661387fa9547128c2978a718916298e275856094bb129c6ea8ab6947f064408142fd841e1a2c640420f807e0bf447e820f05ce269a4f0c8530ecb1d944b448618a921b923b2c3f912450bf610782fd007e0ba4473471f94c61a4c51c460794d21a4c51e42ff89622dfa107c20f13b60cdc19a8323124625a442983f9041f181c01f820f05fe239a37ac03f18fd083e303886113221d9410786f50e3e12ec19c8337066a26a448486e716ce30ec36086c314ba143c2f38b090c1e3602430c86118f92206032800c90c3083c30383390dea1c7c55886e717ee0b0a3b2c607041e1c7c4c889a1179a1b9c19c89a88e3f34b42c08b77167a1b9c61d8da70d851bd616783008c0f00fc30388fd05d6181c4ed820f0dea1c7c01f88fd01c21d921f9c2bf03220fca3c3c6c70f0715f41cb4765866e0cd4191892312d2214c0288b97040205aa38fc607175514462888a188deb181c5d583708de7184c20645a7896a151467c84ab0b4e31d2303c20f007e181c17788ea8a6317a4298463b807a01d2303c60705de18ea366c4f10dc9181e01f86e705de181a107c20f0d2b319c340c9ab0d22268a2b4c9ab0d262672107c569041e29421aec335161225a2107c35d14cd079e35b88d5059e0cdc19a8323124625a44298c270c3629dc15f804b155209941208397041e079a325c3c71825192619c8c428c7700fc2e846238d8610bc360892715c225b2303c337066a0c8c46f88e311d2075c361842f0d82143c3098d4e8ba32d944754579947e1a443498a368ad300fc17788eb0a8f0cdc19c83350646237c47188e90a5b309c40b44df8c4a148c36344d3875e29c2255c6eb0db9129e167860687c32adc4ee8323094d0db631d82fb866e0c8c485403f807e0bec34683e106da0b944d1436d86da0f8617d868d07c2275c19c8337066a0c8c48f8965137e309c46644a7993e270a231c9cf067228ba1f0cc6707c2377c1bb8bdd00162bd422ec32315e510d64e78323136d0f861f08c66884b143c29188bc87c30af45ee42fb807e0bec4d383e105ca276a1f0c2fb06720cdc19a8323124625a41d8c853075b309c58743978a1e148c50c437186e21a343478a3686e328ec34a8a5886db0db4633436f929e184c6d4436d85ca00fa1b3c9e1149908c62868ba4833b122c1f0848e83371ba436140e581ca293a0c7c115081905ce56382aa82d70ddc16d40e58b8227e204dc3ab081901862568dac807f00fc17d8b4e807f37bc030803f094e37bc04d80610dea00fc0728b891be103960b582fb06861e1c4b4406190c200fe0ce8def0136018437a816b070a03a40b9803f031e2e241b680e4831f1a3c2128511144505ce0ce8def01360184074817308ea066c1b6836706de22a40c78818833705ac6f7809b00c206741a2868f0dea2e24370856f1232151c0cd8343072e0af45d8895e82e703a40b9836d0ade0396072899a82e71a3c37a8b890dc2109451183b1090e12f42b489f51bce05cc2b7419d9bde026c030816b033a0d9c366419d85f623540ce84750dea03a45c48a730dc21b7c51d85470d2a29641a2864b0c92248c0c7807514321464026845d0af2134c1d684350c460d0c4b4419d85f603a4516819d14760396255854509461bd45c4836d06e203920cec2fb0d2a2df20b9c0390b8e2eec413887701a20e5c3c782db051a30aa030c06105f61d94533416b813637bc0b581730dea08c4347819d0dea118c5c484a786da2682231c4250a2e1bd4361423182d60bec52841739bde026c430816b82d605cc37a868f033a1bd43468231084a2e241b68c7a884b1bd4347868d0ade28dc1b68b2d14e6192420642318a2e37d20cec9a9046228f20b9c76502d70bec0308a6708c6299204dc09b094e05aa04dc1730ba237bc0b5809b033a29040ce8def0ba205cc0b584df01761a3c33f8be31bd62a1c51a886d084a21f4350409b89be02ec1c282fb059e14b44cf89f706da2eec43b832f06861ca44dd896118162fbc0b282bd013514b6346867f17c62a1c4368bbb0d4227ec4ca8bd51bc906762e8868d033a))) (q (q (ReplayFast.packedGroup 6 0x3e44ea4183984615842af814d013e02143a5876f030503f64ea80fd12a62bf428785230afa32ba07ec4b901c225cc19589ad175e03e407e850f0aa103f61e384a881f31b1c36186150e1901365758e1d01f201345fb898c809b03e402680e101a22bac07e8943125624f45ea8537098a2f9449a886b07760fc207ec04d01c2034457580fd15d6013407080f901a20fcc23a84c51b610fce5f2886b10160d2429b80f117c503e657580f9131a0cd44b683f3187d0c1618287f287e701443f940f9809a037c07080d10d2e03e449e8e0f0a6e2f9461e886b101603c207cc04d01c2034457580f901fb26144bf85bd0a6e1a84435880b093a03c41dd897d098a25da07ccbe510d6202c02680f901be038401280d11c2603f41f9849b117503f602680e10d2e2bac0de80fc87e721ac405869715d603a426683cb07e638341a889b908d203c44db43f38d2e03a45cb8a77189a0fcc275850f0a461c34584887d14520d2c5d28c950eba0daa514c86b159e202c5d2853701e228a2709cbe51c262f94435880b07da0cd46fa895e809b2bac0268e1d930205444c083231c3a26ea03ec07d030938764c08e159c2a386e19a89609c2b014440f404d809a263470a8bf68aef052c2bb4e15809a263452a833511e234b6287852319bd327e1a58c8f9c0237ea07ec69701d203f42908c9f116503f634b84cd0d3a323c1e5886b1c1a2b3c1a88d2d137222ac4db89bf0b7a36b43ae404d81fa01343d0892a809b03f40268aeb01d2385423a84c50b761a844358875101620cc1a485371c2e38641aa83531b6225d44bc898512ee241c41d83bb02ee05e431c84710e8204243f84db18b7636c43504e198a6e21ac567880b159a22fc5bd8d390db21ab4357843b061e04c40bc891f0776244270bc01d0042127270ac697099a0f2c6548ddd97b20d2434e886b1c0a21d4419886d150e2b3c405849b1a4a382c6ee89849c1721ac405853701e2358c1a58bb31bf5358e21d839b08d614dc4368a8710d62b3c5e48b7b0db21ab4357863d1c1604c2654cbe312f90d261a4897e81fb013434b8aeb01fa13142dd86a11952358c709c697116606f629080c30d8e1b0c38686550c36065c30581bd06960c6c08a8d811c230cd457641bd90d62b3c40588bf01fe14dc5bd8d390db21ab4357813102ca063c09c4131887621d441988770f960e34084813105220eec29240fd809a03f40de8e0f925e24f4636819f17c906f634b84cd07962bac0748e0d06960d4416d81bd15e5383634e8875106621b454388770f9621ac567880b117e1bd429b8c6d16f61b644df89b3115626dc34186ad0d5e18cc31e80f10262382e0b681810c751bd637a897e991f0c9419a897081fb013434b84cd07962bac07480fd00a238041a58c8f1ac72f344954c8f8d3a0fb4435887710da21d456687cb150e20cc3f2c80b09362b3c45f80ff16f634e429b846b0d5a1abc21d86d901e20c3c098816d030218ec31e8ddf130918ee68e814f08321d3404f43ed9c0625f207ec0fd0fdd04c61c681090ac60a7c6474101804618ea07fc97f066a257a07ecaeb0d3a21cc3b58875106621ac567804d0d2e133407e80ff020204c46b1430f8542170c1874131975e2e5c34b81310636325408a83ed0bfa186c31082ab10fa0a8432f863311990fb636386c10a461c343f283f300e904c65d78b9706962e941f68131145328a457b8bc907e628aa098c53702610fb618a82410272143c2918d4e82630f2418f81310c2618842c341318d2e1b1c36084eb02621c34624855f04ca0e7c224866f07d9380e19a895c8ebb21d4419875d06aa21ac4058537184603c42b0809f030237e63a58c929ac72c2c19a8b04809b2bac25c83c71bf201347028bd9047a380c18f404d9bf203fc07e8aeb09720f1c02688b31ac638260de82da9ac706e47048d6307013826142827f04c617d4254836916c901360268e0185b606ec18c404d975e002c1b980750b0a2d9445c8115027e01342064df99bf23802702ce051c0f0c9c1b689709c0b0bec4834e0386d212a2700c801066e2c2a6fbc621161237dc1344bd997b237fe4a6833b120d37f628781389bf32c2c00687fb066a37e45824dfb85b60c6414182009bf32bf428785230afa1f926fbc7e90e1937d629b80f09acf1b5436c86a90a6e28f20bbc1771acd37c66f289ba9bdf0c8c4dd8337123637ae19a8de792c237960eb881e8e3b158408484ed0fa1028e56786ad16f60d54051871c9bbb232c19b8335122e249c48789131232241429b8d2501e20efc3ef87db0e9e37742b084eb15fa2cf26f1cd59094d349629b8d24917f2b3c405839b1a72279224dc01d0042126c45f4ddf866a2b3c405895f12aa256429b846b01e2125c1df87d90fbe1f6c3a78ddd0ac2042427687d10d5a2dec1aa871d059203626eec46b02da0e2404f8b7b198e10643568c169b9f232c4c5833f120d371e38d8c9305220e326dcc337120936c634b8337066a245c4888903121e225c48989050962171c48c876d1b5b13ac640cc810d851db629b8875106621dc3c7886b159e202c229855f0ac2112c1c5816d07122dec69c86d91a3a0f443b64c0d866e2f7a531cc750712298c18ec0c3181a313453b8025004e2364408831d05b535ae0eb88129ab3192463a4d2d92be31b44a84c3d927612c42908ad90992) (ReplayFast.packedGroup 6 0x276c17089310b7a1a6c43a883310d625cc05e89ad0d62129c1b689db0b2600dc074818313a22b3c62b811f115e272c23984eb07e102f604989db0b26323c49885bd0d3621b4543886b159e202c1708973006e0d2c0f3890d017a13e41f9847d13a207ae3418a7e83cf22c42c98037012e192c4e4855f13a106963588a7e812f0dd41b98075020228fa049c2e1012e14dc235809301a21264405880f105621ac44584b90d3a29940a1c1e71311024e04b853705c211d40748093017e2e2449140bf8a6e124c23a85930d3a21ac43a880b1066349456983bb1bba240a049c09705c2164c01b80bf13120c8c4298c8f131223541ba837300ea0644081803d0116024c4ff81370b6e045418a8a5f0c1a2d5204fc69d10d6202c692843b0a6e03c470b849302ee21d4419886d150e21dc3c78acf08d6358c2de835506a61d741c384f509da027c6a2863b16ae2b8a04fc4ed09ea16f41dd843b0a6e087c10e81cb0b2a1b4c3568c51182e1d3c3e9809f03d502fe04b82e10d3a21ac5678c6d0a6e202c0788d251c2e164c07480bf125625c464f8d62817f1a74435880b1a4a0eec21d887510662b3c636853701e2385c249817710da2a1c43b87cb08d6164c01b80e9066a02fc49a8929125e323c5d78b97069604045bd8bc90db2040c31e81650286158c043838c817f03a434e886b1016349429b80f11c2e0cd443a8833092605dc4368a8710ee1e3c2c983c9006e358c2de834b06aa06941c3827f020605942b1844907d60e7c58e80bf015e0b4c04f8bd30e9207b4389427f805617ba0d2c3bb10d62b3c63685931362382c4ab40978b26025c0d2421b8afe20420d2c2e1069225fc19a832312be0d744dc409785c200dc070809713121a7443a8833034a241c0fccc5715a5069601b82e101c2025c4c4869d10d62a5c49585bd034a304c1dc8c7304fd069601b85930c960b8407089890d3a21ac54b892b0b7a12941dc8029056a261c10d81f9032201d40d2827f980a0b6a0fcc103007a0f9c08083e5161607e416d827f051219e433a870b0c321af430d8a0684370b8401b80e1131224ac2de869d10d612941dc82b5130e00a42c9864b159e21d441988770f1e1f2c4ba88a30382086c0818165032201d41358aef088e25c43588351064a1b5436b838d129a18ac31c828d053e3024431861b09ea19d43dac4490ac9111e03a837305b607e4585421b85c200ac1f3810107ca086c10f81e9051a0a5c16d894d051231320d2c199050a0dcc4598b9f1811062629987b4812f0384170818907ba1a747028d33012e21ac1ba8a9705b631c40f483b90b35025e22380e1006e12941dc869d06720cdc699886b124a0ad44908c3f0206069419a8097011a34844824c3f8b26038401b84a5187e0f1a69ac57f0885111e2c980e1006e12941e38c3f0206069404b808d088e0f74699c3370b7a240a638c0371825111e1dc8443036e0f7434e8339066e21ac4928335056a24146388920831300dc0c480e118e6164c070806f088e0b6a0c4c0370b26192c61f81889a43186c1344c7382c6128a61fc0e1006e129461f8100989b19d433c861b0e15062601b80e1020606240c884a5005201d461fc44303f20b6c1b98788856b18cc15a44b98a6e12e261ec987066a259a32dc65b130d1fb61938323120d00de17580368e471584391882e82871ab431d814d028613d438e87ed0ac5167e3858d2084db09b42cf4b578c722f3a575c6d90c660cd419b86c71242186c4824ad189d62b42514c33713af0cfc4c5483b920e0ce449247b98daa357431c88628d971b2c2cc4293852626123d3c32710a51dbe19f89268aef0cec4b0455f877634921aec051102100de170803706ba0bbc4ed44cd885e29143058da686bb00dc1ae82ef131112e627b847086bb00dc1ae82ef16ad12c66be892086bb00dc1ae449b80a2204a1aec2ef03cf079c386835d14a101364b4870d1612294201bcaeb009a00dc4b989df13a627741a2869d10d621d44058acf1066277435489d7115e271c4e580e9065e126c4e885371b8a2f3c13c84730c7213ec27b84ef0fa2273c3dc84c506b615dc4e4449b8d5222bc4e580e901c212c425c89cf078e13dc3d3847384f215842af8cf1010a118201bc04d006e370a07ec07714ed00de0268dcf009a2bac07480fd114625e44c689851256262c2de8be510d621d44058acf0ee220cc24d897f0a6e37141aa84cd12fa13144bb83bb092e00dc24e84731a66324a266c4f70eb9126e4c58acf01c212c425c897d078e13dc3d38471989e11a61c4856087af05dc51e8a010a6e0eec41d8d3908e200dc31c863d06aa2b8c1c4810882ef0e6c1ce89e50a6e125a07ec04d1bc5036660480511035013657580e9009a25cc4e588af13be24c44e989d70b7a1a74435887510162b3c41980fd121a0f5c4e8853707e6273c26289c9077620ec0bb849d092e18f4341847316f6052c0a7874d01b10fce27c8c7287af243457580e109720f1c1b6834113aa254c57e857f0952138c6aa8dfa81fb01344e989df12621a7443a877110d62b3c4058aeb13ae16f445789c713961a5c07480fd13a214dc0c189cf098a030c29089c9077620ec24e8471092e00dc31c863d0d06123c5bd839f029634d41eb418393a6277c29b811f12621a7443a883310d6202c4eb85bd01e2060c275869707e3)) (q (ReplayFast.packedGroup 6 0x4c608f8e06807b00f44358acf028604c40c8c97118da25fa051c0a30e3905de21a897c828721ac01e80e1159e00dc0a189710d620d4453f4143807a04c602c80be81e30c8c4df40bf864626fc2bd8c7a807b0b8401e8be502f200dc43a8833017e14dc2b08ad309d60cdc5c240bf90ea20cc0bc833712fe03840458aa312f9022e43a883303f100f634e805917b602fc249886b10ea20cc5678059007a022c4c584b91b8a25f41a58c75192a280c18e408b826218444c2403d892621ac40581770a6e385c02c8037037a04dc07883ed02862efc06888a516fa25e40c88103007a022c4bb813f0b8e13ac3b640f180b221ac40588770f96124c0de8137175e05dc29b887510662b3c01b824b172e066406880f118f906665cb824b175e31f429b85cf0046009c08182db02ca0d2c0848189071a08545bd86d90d5a1ad20a1c493037a03a41f6833510d6202c692843b092605dc29b8e1710ea20cc4368a871bbe171c3b684eb01f2258a09bc985066a01464b28051119902fe02c8bdb00b200dc05f413186722ac205fc3f500532ebc07080bf094a07f401480750322040c045813701ef0da4251405980b2274c07b89bb064604c207bc0f702630b844c040f78b260cdc70a891a81bf0c8c4c4409f90a60ca45324097922e0fb4613881281270fe44b44059806e0b84049809712e624c44ed89cf00b203dc061890d15ea0db44658d4310d62b3c09889d10682254c11e8bb3063e0d2c1ba838f17921b1c30d89d880b3025c49889db05c225cc04989cf00b2129c6a189ad0656254c4358acf0d62164c01b809f13a214dc66689d90c362b0c1b64059812e24c44ed82e112e6350c43a883310d62b3c4058093139e037c5ff89dd0d520c2c45789c71396164c01b80e9013e274429b8dc5179e09e466684730c7213ec27787110e321fd43dd835b00b233c40a58563093a0eec22c40df812e024c4e780370286066406f82d906362fac2454199812e24c404989cf13b6350c01b8593013e274429b886b159e202c0cc8c9f16f506664e78683092e0eec4e48ce913a9050e29083f0812f024c04b8a2d05c226242cf809705c2050a04bc09305c2025c0cc819d12fa030c7038906833b10d406182fa8333025c04982e10b2600dc0cc892b12fa25c42de819d013e25fa0cecc6d033e1a820ccc0970332129a04fc0e1013d066604b8093006e10d45bf836c813f12941e384a30916123427183e30aa20564081409781260b8401b8097125625f404f80f70186241c58589d702f216f4098897f0a6e1a8443a883302db1584275833b0d861b1c63f894c8263128c0df8198813f0b8404b892b0b7a024c4be813101a2038416c897f0a6e1a84435887510162b3c41984990d062dec04f898b067e298c483409f90ea20cc170897f0a6e25f401b809f09162b44483413185c2025c2c9813113160cfc63a890700a22c2a098c2e1012e24ac2de809312fa00dc0b686a1037a04c46ff416d894a00a4251848b09c61474006858515d9025e0498097127605b406187a082db025c3d08093012e24ec170803716be1e4204bc09305c2164c01b809701ee05b4465859302da06742c98d4302da21ac5678349066e14dc5ec8801047a2ecc18f834b06ea0e3c57541b58c4215f46e586c6833b0cd419b89051002128c11e819986d20c7a0b6c0c3102601447014097812600dc04b80e105b205b44658335066e0c6448b87a9091505b66a1886b159e0b8404f8c75192a05b204fc31905c200dc5bf883f07d9025e04b88cb012e00dc2de8d43066a21ac04982e1013e2f64098cb9710d6202c1708593006e0d240bb85371c2e04c464741839b96245a098c53710d62b3c405859306960dd470c8b7b179234e436c81010d5a1abc09881650205027e2c98db9172e323c1ba84a5077200a41e382b500ea04040818199011a0cdc48b89210c3606743d48264812f024c1708593013e350c2c9803718ea02fc04b8c9510d62b3c0b6c11f0672118c6eb831c812f350c43a88330ee221ac567880b06720d2c6b3843f0b7a236446b809707ad02fe32584a5191e00a404b409f85c200dc5bf849b07d9024e59782e1012626243c482e1012626242c983dd161e01445aa4093812603dc170803701d21a744358acf017e381422e809f12e21ac41a88c6d0dae315c4bf409f83561a74439876b10da2a1c43b878f10d62b3c05483390646270c4d9892f115616f404f86f502da0d2c1aa835305b607a40da81bb1166060c4e086331afe0a843328d150396115467b41838c36099c09a86c682db0c8c19a8951019f29fc341847d09d6326205fc2e10b2602fc495833712061fbc0288bcc817f0b8434e88751066024c07b803701d2033c0b680bf120e07e41a4416d85c225e4451869d10ea20cc4368a8710ee1f2c435880b159a03dc0548593006e03a45858051129a0a5c700816d069625fc2af87e482db16f434e886d150e331c43b87cb10d62b3c54b8e01069612941c683b902da060453f8cdd0d061ab42cd841917e1033e1708093019e03a4170809f0672024c07b80a90b2600dc0f381831022014407f41e79036014463a41838d3a21b45438877157221ac5678593191e0d2c252844300a202f653f86850d060b5423e8d0f09d603e2049c0931262276c2de869b10d6202c05e80d101c237d44e840bd8126) (q (ReplayFast.packedGroup 6 0x325a132c32310a600a434e881110da2a1c132899b0f0e2682132c811066a2ebc415893b12ba2e5c57b82b700963204291850f06d620fc309826490571a7443a88330f220cd44368a8710ee1ca401480af0f0e258c415817f186a027405d8a9f0aca004c645848304e603741e987490f5a0e9a415c0290a5b1adc29647878d6e03e4291850f0f0e309c3108b090e1a1fbc40b85d903ba02ec6484787866a1e1a408c029059e0814184439d873a0e644f18c0711d9203e00e88bb013a224a234c6af0a6611a436b402980520c123f2cbb30fe51f662be8a408ca3184c120865104c60adc0294649867e241c01b8ce487af0ce446583d7156d028e05189188b6f1c3456c42f9934626944ce85b7132907f64658ab70b9e129a0f3cab7191229e2014c02903ce19244ee82f903f9192640787d90c920bcc3f246498c92232a17cc34505f1203e19b833f05e6262a0fec1fd05f11f964c58907093a33923ecc2f318e9192632484a68f770cf44a747a19ad2033a3cfc57d06d50ec64918335076225a23c8c53b18550aa61c6856504e20aa20c0c181071a021c2b247878afa36023c2c57d15d90ec635b83b08f0718843c3476d875a248a1d8c323076110fe21f843d0db11d76193898e805300a40f3875d129e1db44c886b7066e2424191898f184e20523aec02903ce1d743b6c2f312dd1d7619a89908e9f182c2064745865237c218ac961169a207a0f3c31503cd1c9e19488528c770c6431d831e8c7f360465c8962885710ac314452588ca18fc2928855089e1d0237aca6507cf0cfc1f389228d6b0cf45c8467992d60ca44a8465b8afa36a2325c58114b10d760348382862b0d7418a463d8c662b2a0fec1fd1219111e5cd8d1d0da90da636c86d70d5e2e6a057c0af16510d761ae844706d118ee0ae811a8c7318cc15085370a760e344bd87c108a2115454b8aa6888f00a419b84468c230a843198ca10719183637b8ada8bdf25ac1918c4310a516fe361842f0d82143c305836a8b7725346be89868b3f167c5278d7d12c5167e144855f92ce15460eb8b1089f715ec02844ef930a219c4c344a5929a12760eb8b0a89371bdc0cb86c30d82143c3058aec8933259c37b86c30d82143c3058b34892f075c3fd435d86d200a41ae8908891b35f44d2435d80520d72212c24104b61092239c6f71b110d761ae844785ee25ba1b4c02906d2264220fc56500f6049a0fec1fd094d0da6014836912590aa60438063083e1e7c15444438c421fbc21dc1d516c50fd629b8ad287e30cdc4c4436986d200a44d3833712de0fc41f9c34b02da0cec1c743f197ca05e443b87cb067e26a4193833b042a0e344c7894f134a0a3430d89a103c2364413143ed97a21c321f5c18105360e321f3c33d12d20ca439343e5990225a21f1c3291ad626da1eec33d16090c3e2bd886b117e2b3c56681ed146e28444fd853716f60c3c3b686d90d5a1abc27a852487af310c25343cd8afa24e20d2c329067a06921b4c02906d224221ddc96f066a0e3e55a894e86d30da401480c11b2d0da6014896f06bb0c8c19a81a5834a263a1adc2a115ae127a18ec29f02ea0e3218ac02913210bee484833f13510b666108b4d0ff50b4e5bb896e858732044b142898c2a256a13fcd07125109e64ea80f913b907f66448ab682af055c1c141f9882211ea0f6c5bb14b216fc4ff41eb8f0603e20f3c029133d061608a8dfc810b02140c241bd8c26253a0ddc13f0d8e10cc02a41a59a1a253a0cccb7512d106460ea8b0e82ef2d34408416d86a2263a0a1c297184225a209bc327138900a6014813705c2263209bc02913be0cd419b892712da0c8c66789c480530bac01441038e8a21ca080c6c10c4a184c361850b081903fe510849881e31b0c3608d8d072d03861068982819f196c4c24097812e259205fc7850b3900a61778028817b0cdc49040a3923e24842db8910812f257c4ab85b712cd00a617080291302274c19b891b064626ec6f3833513a501660a58498805300a402c8c6e805300a402c8bc080530b84014808b981228a401ec83b1ab200de58581d718e900a602c8037028600a401b805910d62b3c05f8190805300dc02c8143006e00a402c8875106600f4061808b120e25fc0bc853702d9022e0618293066e030c5ef403d806e00a402c803d19520a4c1a4853710ea20cc56989070af62cf201ec13719461adc09b803d10da2a1c054846b08fa13ac07c82c2807b204461380fe806f00a402c803701c200f406184a50886160c149403d81c200a40548059006e2f944358acf007a117404581fb0696025c0d28970812f05dc435886d150e2b3c19180cf1165022e0788984807b1adc01e897d066e025a01ec0e100b200dc01e8293181a022c483403d90da2a1c4358acf01c21adc01480a9006e12942218c271c020d2c01e81eb08fa13ac07c8982807b21b45438877157221ac56780bc80530b8401e8791007a00a449e8b4510ea20cc29b803701462d7c481817914e1028e01e8029127a383c4958b4510ea20cc435880b0a6e24cc49b8059128600dc074893b17aa34942358bbf01a22ebc0fe8199126a0efc08087d90fbe040c3a781650145066629b8b4510d6202c43a88330332067627580f91281066623583cd189100a601e892b064624bc495803700521e820a1cb4507e900f634e82e10079) (ReplayFast.packedGroup 6 0x21dc3e581810f2221cc3b5878f10d62b3c566889311da239425885c30542126416b8cc50cae07845cd860511c512c647288e103be129e16b88e489331e442e182a10432331433382770c5e11a423244358bca2b22003c007165d10ce3128cae87d3187c36343d78906159407a808104e60f4c22c803b0e621ff2168c6d5094e1b5a15bc33f1235001667b800501ba14dc58e8109074d001e00383d6842700bc07a4007800e084c5f1426584ca1842109c007086a084c0038d6a84cb16e431c4213800e380a0d7c6c3027710bc109412d8c2609041314007800e37ba086cde512350386287813a80ff13ac27c810d0d85001e03f834b01c20c8c4298337066a001c06984b11209034e0d6831b12ce045437b81971a8e3602003c07f070e0cd419b835506960384132817f0646214c05d802901a620343a9882d10b2203c60880f5104203440d78c930e96001c096890905da09ee5ef8c8e84272c6c29340078736001c69280dc825b0d2c0bf818906a60d540d6812c835f11546a282130ac904b64a782db06320bb462389290bd200cc0968465160d034e03f8335066e0d2c06981af1209084e27586d10cc61b1a0d7c32310a62ecc40040d380fe0d2c191885301a606b444f40d381c20994191885300fe0d2c0148a87073a034c03b8455035a02ec4a78baf06360c640d38115035e084c27586c71b1a360430f82ed1a1d084e0bf8565106e1ca42fd8c11188e32c20d7c31b022a02ec16782d109d61b1c6c68d81086620e2069c32310a60d2c1a9835501a606b626f81d7192a0c6c08a8d4e81a70c8c4298a87017625644a787410632089c069877b0176340c0e5878681a72a1c6638a7d05a20b5427584f518a21a143638b9b0bfa1d0a03fc0e104ca05fc19b833500fe24146be892101a622443e58909071a0a840d640d382fe24146be8921121e244c44b80d30f8620b41c68189054a13ea069c9051afa2424490817f0176034c152838d0f8a1d545ca81ac81a702ec5438a7d1242243c44b85d101a606b6176890280ff0cd4070832310a6167c070826502fe126405d80290426229c0d788911112223c44687cb0e522a1c419838d01ea0e7403f82b702fe02ec0d641af84ca02ec0bf821301c2126434b8029087e06bc1528455071a1f0c3e287c70f922a1c3aa876b10660e7466380f5172a159401a84eb09ea1b1c2fe8d270cce18cc3178c170fc217220d7c8a7132610fc0bf8773066a02ec53e8a870ba202ec0bf83e90f8a1f1c3e48755106606b660880f50a5a004c05d86e30e2606bc0d682950c6e09ea1f4c0d307d214b62758afd13410fa60bf8d23087e02ec296847d090620dc34180190e521b5436b80f50c5e14ec578870684270384132817f0646214c24c80bb00520fa43f782131122222444787cb0e522a1c4198d23071a304407a839d05420adc38984eb15fa0bb44a0471382fe20843c887128fdf075c0bf82a5071a1f141768755172a1fba109c43f02fe02ec109839b000e33743ff88091006202c3e58729105e3494691838d1822332429d8d82842710fc0bf82130ee71f0c416818909f71c3c231c4f5089a1592109ca7d150e084a1f4c80f0eaa1f141c682a105da226a109c0bb0932174406982ed0176084c27583e8842711f43418bed16a1034e05d8cc7087e05fc15081cb038a34443e287c70f921d543b58833182203d4371821309d613d436385fd06d2197c069846289330cd424c833509f61dec4a743699736111c3b983688ef70bb44944773852a155c693470f9a460e34223853b19910ade0bf80bb14fa2a1c16882d50ba213d4448888f0e521dcc4198c11056e03d227dc335113e25540bf832310a602ec1508d110f821f0c3e287c70f922b3c53e8a870eaa1dac4198c1101ea2e5401785d11956071410986e309d61b1c2fe865f0c6613ea371c791025611f22e8ccc705aa30bc3428bbd09ea1b54253c53b1735118e5408bb0879f20dc2b2426580520c8c132885285a329f46ca4265866e237c0e6c33504c90386070846301c200a42e8833911962adc2538a4914ca05fc05d869d10ee1ca407a833913e2235c50d83cf00260b444368a87182221d4419886b11b20cd44d4870f06aa0d4c38984f50f9e03f41a98355192634743a5877b039a001437147cf802602ec01980390f0f071467b4713802602ec6d284830aca04ac1e98081038a1c1a387c3391352070405d869d10da2a1c0bf88770e5203d443a88330f9621ac5678a1b11ae27c419a82cf1b7e2f0c14682110a5a13d452988d91436235c4f88a771552082c6918d1f17cd14b605d8cc702fe36943c8868305250f3e05d869d10da2a1c0bf88770e5203d4608887510662ae4435880b153e0b5427a82b687630e5c64040e181c20cdc1d8429385521b52070c0e1144a0cd44b08dad0525061e34186ad030d0a4e01488f5064626ec54f899f03820cd44b08337123623145d78a77009637dc52042658a5a238a070c029059e0cdc19a881104ca237c482829309d62bf40704293859e1a7443b8729122e027406880bb02fe30d44898875106621b4543886b159e1e4454f8da50aca1584645848300261a0c04083d30a5e0d24488870717463574149426584ca13ac1918c9d09d603e419a86b715c2258a15bc687058e0b2460380150e261c3c3a487cf074e0f4c1e785631a4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc9414781430a5e0b2c4f48862828727a40a1425189d61794161414183b205fc34e88770f960e344358acf093202340ce84eb0bca13b427a8663040a195408f800700520f2c26b825107d60c94147814113d214ec297843f15c60b2e2f4830e828313ac2f281970d8e182c4f489bd0d3a21ac56786d70d5a10fc27684f515c60504206811506360c7c14282df070509460bf869d10ee1f2c1c6886b159e10fc43a87710e5213d4275866304a21b5c5bd86d50a5e14ec2ab827114f62f0c07a80f308f203441ec83b9094228d2128c6b7049232044aa419d83b205fc331808d0caa12640ce88911112223c44587cb150e20cc566838d030220843c885610aca2f94146825113fe0b2c4b4828f0e561fd41d8845884a327bc29783f707be25a20cec1d9011a12640ce8251105e2b345f283a185be269a165c5e303b6186c165826905ae04d4336425182fe19540c487910aca09443e187c5150e1d545668be507420ec63988272874327bc21f817f0cc6042c040873101e90b2e0ed82b90c36098c31c83970d8d09460bf8565089215842978791031210fc33182050caa0e340c0828d049e27bc4ff810b0bc6103c128832510a60d8c5e88a190d8e18e418f812f0e2509461c6828d0aca11244b481db0c36098c31c83b0849f06040bf838d0ac214dc2b28791031210fc34e887710da1ca45438da30e5a042c208827308f602e434186d504e21c6c383874b104506760ec817f0cc6023424c819d106e20b441788310f962a1c566838d17ca0fdc4b4824f04a20fac19288530e863504325844b0742108a0cec1d902fe198c04682050932001c0c485610aca114c225819d05961f0c54383f712d20664325c9ef0a5e0d8c0cb8a190e861ee432547438d0611f4398c0a90e27295c16b43f78f062942165c17f0ac227bc2b2844b0a5e10fc08f86b7071a0b2c1efc325051e214c60a83630bd2065c50c419d8aca112c22485610a5e114c3c8843f040a195408f86b70d3a21dc43687cb150e0e34396828d07ca0c941478c151a3a17a436a862b033a0c3e4de8363032e10320cec6150bb219d2046c1d902fe02344a3869d10d621dc4368875159e1f2c5438833061e06741ef43e58492236c53d43df926a0e3414681891266226c49b86550f2215940c084490216104423d86830daa18ac4a086150bae19d2187c1d902fe02344a3869d10ea20cc0c488770f9621ac5678007033a0e34499889b126e047c35b85610aca14bc22582cb064a0a3c4978c1506c617a40cb893885971e4415482490da902360ec817f011a20dc41787cb159a0e345f2829712d2186c36383970afa2942124c6b10d5a1abc1a387b70fe107ae4f78655028614bc3638c8117a225a41b18199864a214a0a1c8210ac61b5c22c86ad0e3a1fda046c08d0f8a2b345f28a51011a1f145668be503d5042e22c87f70fea1f4439586ad0f6102360ec817f1042198c08f84990d6e001c014838d051a0a5c148829f028613ac27a8199011a14ec0a787410f660c3c1a380f90216222c5668be507c9042e0bf86630caa0f944f480a78d3a21dc394886b0a5221b40bf88210a76053c3b1871b0e961ce429b81890f72029c0858aab0596037469e80ee811b208432a86b70ac611643fb87f50f561cac1a38141061633ac004888b034e2b34034808d17ca27bc4b4871d0c3617a412441998052001c0ec8499028613ac0bf838d052e208408f80f90e6206642ab8a5100721a742e3887710ea1ca43b8815b08f20f7a0ccc6b703321b5c358834683331edc18786d71122222c3948acd02b62f940548198861f13ac3568c8112aa31420a1c17f071a0a7c1488297031220843318655023e1adc3c885610aca1c6c0a7872b0e7214dc22487db0f661fd41a386b1061e11641de83f707f610440a187130a4a1b54398c88b159a2f94528471394a21c3e34e85bd10d621b454b8a87090630b469e4143852e0a3430a870f0bae19d431586d51112222c5438acd0286120a387c9ff12ae1a740f0886d05ae2a1c6a4430f8d6205fc1c68449079600e422584d7061e1ac401c817f0cc60a7c148871b0e9614dc52886e38d3a21dc4368729014e208a187c53702fe0e3414f8291051a198c30a86e30b9628ec4f2869d0f720c3a371c17f1122222c3948acd01ea050e5f280a90285172e297817f0cc61b5431586750b960f1c25080d101e62fec43a8be513de1ee452c466391a61d64115401186aa05fc5f288770f96348c43a883310da2a1c39485610aca368c38a853708aa324c3a580dd01e603bc00887068caf0e34152870e8c73182c61c46058d8e0c6c08a8c87130512660038b2283b300a424c88fb03b20a2447b45e58c2a1b1a0ecc02903b20d2c1a888e90ba30c640df881683b3076401488f511fa001c472817982f213ac1d2c0f911ed05e634e886d150e21d441988770f9621ac567818111ee02a423e86830dae120c3c8889311da23bc2bd88f90f7235741d08273074a159467b817903560c4c46f41d98052001c47281d911ed1266003859f093117265f488e28b3f00a400388e50a5b0b8c47344fb969a205a0ecc2d703b2205a24cc655005223d438684fb107a126227dc34b06a223a4258c31b0d821b0c21784e51b1a103224cc8fd0d3a21b4543886b159e126423e868317da2c5a24cc0a911ee23f434e88751066) (ReplayFast.packedGroup 6 0x23405480b5009a0b8c16b804906310236115843f01ea120c619827307320232026c189087e02a405a82e305ae1cb4026807b08c6111a03dc48d129d0136135838302ba0c7c024c94f084a2422023c2df128d003e0268351069607640bf84990052198c024807b09d613e4007885312460c6c07886c7022a0fb2007c3870d3a21dc3cc872909f213ac1a8834b02fe003c02380a9172a03d403c80b10217043c0b6404786a20d2c0bf885300ee21dc3cc8729049602c418c86c705ae011403c8d8d036e03cc623824701a201bc0d3813f05b62422007c17f0d3a21d4419882110da2a1c43b87990e5213d427c84eb06a60d541a8834b19261f4c3a5804701ea003c058816d0216043e16f892e821703bc07a8821181600be0178004801f003c694404786aa0d4c395873309d60d441a580b9008e214c058c3190d8e089c548407b809207640268351069601ec429831906360cec49180f1022a1c340cb8a19048a2c3a03dc24b02fe198c1a9835506a20d2c34e886b10ee21b443a8873152e1ca43cc878f150e20cc3968da3104206242b085650a6e1b4422480b108a6113c14d808100f603d407980b901ba1d243a687ad0fa234f43c087dd0bd208b40d583bd04aa17f41d3847b0d0e1cec085821f0b2e07c2085c5b310a61b0418c870d086e091c13e8674816305fc34e88751066158436885370aca20844368a871b461cb443b872910d62a5c439835306aa324c39c874b0efe037460880f3017234f408582970e0e0f4c60a83d107aa11ec11680b0821705fc34e8875106620841aa83530e7221b4543872d10ee1ca46d185610a6e324c3a580dd182234f405c80b501e61cac39987410ffa1dfc36885650f3221ac54b887306a20d2c0858417082a0954113831910a5042e3968863008e08b412a860108b200e41e983d107aa11ec058c5970d0e07c439d4049809213ac07c82c2809307640bf8663009a0d4c1aa83510696126435b800700aa285c4d3885312d2325418d8c81020a13941cb85271246103c21780b50e1a195416f8947016201240b787530eaa1d9c417841e80931d0439587fd0e66116402483ce81630e1c08540498e521da40588049024d042e1e580b5040a00e40ad875714a21c942bd81ed043d01561aa817f0d3a21dc43688750e522a1c4198da3104215842b2853700aa02d407780f501ba02046fc405582fe1a7443a88330ac214dc2b2886d150e368c43b872906aa0d4402a808101e603741a387ab0e9101560bf869d10ea20cc410835306aa0d4468d404d80aa0504491833b009902361e982d1021501360a0804d00aa050449184f903b202d44698a1702fe195404688911112223c3e58729150e20cc1c680f509061e442b28181002a09cc1e9845907ae1fd4148872a811b195402a8141124613e40ec80b511a627bc50b817f021e1f0c3e287c9150e1d54419848301ea06243c88565010209cc046410f8caa05044b48055124613e40ec80b511a6285c0bf849900520e340878837105a1ca454380f509062f0c1cf8c331a821b5429d827114f600e44ff8a510bae287a0a1c7b91781043e491832702fe0e3427c80b511a6285c0c48ad307ea1e442b281810a5e28ec0a1844b082e09cc4ff87ff10122a5c394876901de049c06880a1021e2e8c3b0876314b21f6c0a783bd04e209b20a1c17f09f2159422483f5147606043c88ad303120e344b4861b0caa234c4f78a1702160f2c26b814302af0e844a3414387960a3446989ef142e0a4401c8d1d0b9629420a0c05503b205fc35b80070d3a198c435887710ea2b3c3e58833071a05040a1806706760a744904143831210fc27c84f5121e195c490406782fe1a7443a8833031221ac567843f10da2a1c43b87cb0e5a1594033844d0cad05060ec817f0d3a21dc3e5838d0cc601540a0833b051e0a6c14b814309d6179448e4143921e195434e886b159e10fc43a883310ee1f2c0bf87910ac21594127844b123a34742bd87b9123d050632a81d902fe198c02a86b7000e019c27584f919022412033c17f0d3a21d4419818910d62b3c21f886d150e21dc39487cb0e5a019c3c88565030202d4581827301ea02361e9810a80ab076400380550e1a023450b89ef11a6297c0a08969053a047c0bf838d107a05fc3e4883308c606243e18a870f2e1f04567829d0f22159422a844705a21a0c3568da30d8211f43f885fd01721cd45408047045209520a0c6c31af20e5a046c70d02fe198c41e817f0d3a21dc3e5838d10ea20cc4368a8710d62b3c08f86b70e5a15842b2852f00ce0a5c14e8325051e093c4e08c1506c617a415186c080cf1a7443a883302fe158429b85650f2221b4543872d10ee1f2c0c08189071a21ac567843f00ce1b5432c82a904e2371c39c87db0e961eac04680390dc60d1a046c69d10d62b3c21f873910da2a1c396810b07f6104429283bd0e1d019e396868303f2092202ac08d03b205fc24c819d09d60504640896900aa22443e58729071a0c9414688530d8e19ac3058bd1022a295c18f82d7188e02a465d822480ab1264046819d09d605046408055028625a202ac6b1032e1b1c4298bd1022a0c6c18f82df050a0e0c0ab806700aa03820a1c6d70a5e0c94429836314b905060ce84eb0bca13d40ec817f0cc6195434e886b10ee21d456787cb10660e340a0825107d6)) (q (ReplayFast.packedGroup 6 0xef423d86870e6e07c42c985970b660a0429a424f950e368c396817f06a60d54649872b0e721d2c3bf87f501ba11640798c1107a60f541e88d3d08f6165c34381f10e6d01561a8896b00aa270c27c8c431249085e16f88e682fb075c18940918122057619e809281fb0cf447f4091840a02440bf866301261aa427b833f065203ae0538be513c1029e6a08533087a21ac43b886d10ea2b3c3e58a8710661cb4127409385be26a2048c8ff00cf238c194833f11d209b446f402f8052001c007870b04ca019c048809316e60cf414b817f0cc60d2c53289a917ca21dc43688750e521e3c5438833013e00bc019817d1966085a017ca1b06a60d5464987d30e96286c0bf8a53014e02a4608802f01e9029e66982d6813f00e42e3821e81270d440498949125e0cfc0264093812613e419f805582fe198c02a8a64812705fc3318093013e25a41a8875e813f13dc354817f06a60d541a5869d0e4221ac43b886d10ea0e1c4058acf0e521e3c543883319de03ac6d1872d0312159420a809f014e00cc0be8b95042e034405481e905b6365a053c35306aa324c3a0874b0ffa03746b28458813f17fc232409382fe198c1a9835506a2286c46c896b124a26a44e183470f6603f40a7409186a223fc474833f067a09c446f40678052001c007870b04ca09dc033833d14ca25245f282970c39019e0bf86630126024427c833f00ce2992049c949128e24cc49b86a909ee1a746a0886b10ee21d42998acf0f9620cc127409182ba05fc04987c10f861f143e48acf15362b34419843f17ca06244f78a650d5213dc36a86bb0aca17ac048409382ba05fc688828d0126249449189210d521a7413f8c8310d5024e0ae8d11053e0a4404980a711162b345f2809e814f1c9c0bf8663087e09f436b853b029e1ecc4f88a6500ce0d1c5f284f510ea20cc0534093850a222c5668be501250a161858d1105220a7c146817f0cc610fc13e86d50dae18ac29d814f0f660d1c14289ef04fe27b2142c4f70dae1b546888291053e05fc331828514be1a7439088750bd620cc43184150ac90a160bf8d110daa18ac146809304ff13dc34e872110ea17f441987b50ced09f635489f114ca019c27a824882bb05fc331815d1292251c49989370d5213dc34e87211a8221ac43b88750c0614cc56787cb1066195a0aec17f0cc6085415089ef14ca344435484f70f821f0c6a0815d159e2a6c29984fd05a109de47f833f0652237c474833d04e3238c136c1d7062613ea132c8e51316228c4ba8979131205fc35484f70d3a1c8463a886b10ee21d419e85fd159e1f2c41984690aca11241848205049e00444c382b90cf617644c1424f8f220a4a007c00f09320564114c2e3133d076629183e8836f2fe41c64159801e076424c81590aee061e5238be510ee1f2c39480b510da2a1c4358acf1186282464084eb1b4611f46198c8b08da061c49f819d85be267a0c3c17101de05bc0c383550e7a324a0c3c38d0dae0a4467e88510a79056600781d9093205644cf8a4717ca21dc39482df030e0c941a589bb063206741c480ef01a2380440f419d81520b5c0db881e830f291c5f2886d150e21dc3c787cb10d62b3c46189e714121adc49f8297071a05ec0b48181033a03b408381871aba31820cec93f148e087c6318a4083031b5c36c86830d5a1abc0c080ed01b7036c6194181842e087c13b85c30b7a2a920acc00f133e003c4b0810d13760d44007849912c204344dd82df127e246c52381d900522f9443b87cb0d6e01241c681650012143c29180578fb21032024ca4717ca21ac56786b10dae0b7c49f886d150e21dc39488c30d6e0a7c1488315015233f4083400f801e076424c804900ae0d2c1a8885306320b8c6c940578676015c171805c80af015c054817f053a0e3404680ad049d043e171892c811b05fc05487c50eaa03bc3e4883308c6062411587c1159e01fc17a84eb0d8e17f4068843f02fe0b8c4c9892d04ca0da445a89a301ae2654329899c80ff1f24419817f021e023202ec9a508e6242202bc2d705c63672024c00f093201241a5835110a60b8c1c74049801e076424c8029009213ac0ce807700fe015c02e40ad82fe2e5414f87551ae9017618586b705ea00c40d3815902a61b0c11486f712cd015e358805d00ae05fc152838d0f821f14567875518d61b5462d86d70c5e14bc05680f501de2e5401a80d105ea24d44a18403127902b627684f5017202b423b82e313262c3203fc4eb10a61b0c37b807f02fe0a941c687c50eaa06041718b950459094621f83e484531b1c27482aa833b076424c800f009213ac27a84ed033a08a41fe86b104a21f043e187c5159e2a1c3aa843f19d61b54673862f054d09460bf838d0542093e171822d85ea24b203fc55f00fd08a642982e309f207e64a781ed9a1a24220cec499001e060605482e30ab5013613f8902809301240bf804d02bb0a9422a8c1d0719012617a804902fe0b8c429815d02fe03c41c6415d8f821f0c3e287c9159e2a1c3aa8833045601343588d410a66118c39682d0821f14ec3c88d41105a2a1c6194049821e01220a0cbb7125102362b281890f821f0c3e28acf150e1d54046410f85c60bd4078c92d01630a8403d404982fe0e343e087c30f8a1f245678a870eaa20cc3c8856500921154026c2e300f501262b281890456) (ReplayFast.packedGroup 6 0x1032127c6f9066e0cd442d424d8c2609262838914847f1b04361842f0c1e141c48a833b1b01087e108833b16da241a108c94d0d82189430986c30a0e2bb20d2c211034a0366529857b059e0e145b080d9119508460d2898b03e70b8c4d441a586720692020c4c7188201020d2c1a505c619220f5cc5913410146028891e83930cf44b141c382d21aca0cec7bd03e5063e1678b611196310c60441898aa224820c3c32910a60cf419f81f082f3006c07682730285015602a894c8107363c0414159809a214a0abc5b9054235fc10f81ef028700cc01c85de828333bc42b841c817f008400d801f017e087209ac38505a504be1928966812331d419c8090821b145c35f410b88b60eca078cbed033e0b02056c6fd0d861b042838bd0811b0e6c2cb407f8282003e0ed8d5a800b0014007893f0d920e1423a8007033a2602024c17b0e71003e1c286c9000a11d40038981011a003c19e8325067629244dd891b02b2070416b8a4100fe207a007c3850d9200a4002808d148e23d434e88770f96003c1028475000e26044b080ad149205640c381c11236043416b89bb060e207c02480eb071a059440c40ad800a1d1415b40a795fa2902046c0050d920e1423a800704522602007c00f03821b241c28475000e00144c0899f06aa0d4c01488f505c6291c34e887710da1ca4543808d12c22e3c0e481c314820b5c07c80a909d60edc6d1885c811b0e143648029000a11d40038981133e0d444dd82e311ea043419f81871491003e00286c9070a11d40078a4906a226ec19f891b1bca2e3a033c4eb19f5001600286c9070a11d424c402f929a2ecc58540138fa61562002c0050eb600ba002c6c9070a11d4003802f00ce0014009808d015a05fc33180a902161a74435887710da2b3c3e58a87087e03c466e80a68217004c056815681e305fc126838c814f05fc43a8833031221dc3e5838d0e5221ac56780f51786029c27c84f50492195c36b853b04a1029e4368a871866029a056c6c9070a11d40178067000a004c046802901e205fc33181c105ae02a4056810b09d613b427a812f0012068c09981350f821f143e48acf0eaa2b344198c0b17ca27bc0f5885314be1ac4168413582fe0704688828d049a084415080f517f621d45f289691a42297a097c02f000a004c04683850d92070403380f105ae02a408584f509f213ac056817f0d861c3409787c10f8a1f245678755159a20cc6058be503d6248a097c0a9021613e40bf8d11049a08443b2875901e9042e056817f0cc60a0407a87510ea61d545fd8acf150e20bc43a8c33090615942b08be5073209cc0a140f182fe299434e88770f961ca4688824d042225ac07a80a9049d023601781c10d920e1423a80070052129c1c286c90052001400988fd00ce05e447f407f81f204bc63c88b880270b8c17a892d0026001401781c105ae02a4056810b05c60bd4078807f09f2023402e40f19a220934078410b85c6019c4d440eb826a143c45c8cc1047e099a009c3850d9211d42cf401195d2127a002c35110a60e143648029005e019c075834b0382042c0bf8663000a09b418d82d7015209c416f8997134e1a7443b886d10ea1ca4543883301ea004c00884eb09f220f436389090e1a18646c6818e84e305fc331834b005e1b241c28947126e1a7443b886d10ea1ca4543883301ea004c00884eb09f21b0c36389030e1a18646c68115127100460bf801107ad09b64d482df12910016364802f00ce0d2c1c2802901d6042c0bf8663038209b416b80a9000a070416b831b070a35c44b4833b14a2248c09780f8800b05fc34e800510ea20cc410426d82fe198c0e08a1b14ca2a14002c17f0d3a21dc394821310ea20cc4368a8706aa0d4c6058c11172a324c3e9874b0009042e1c280290ba103ae1a881c110a60b8c4d482d701d6070416b834b063604540978da1134103ae23a80ca80cf0e143648475000e019c35b864880cf13dc354802f00ce05fc138866302160cfc19e832901d609c40bf84f703820b5c054828101ea2fec13688750d3a32da085c067005e09c40e0833d067e0d44142829b02150a7e16f816c85370134149c2df03f10a161a882d701520a141aa835309ee1aa4435887710da21d45678729150e20cc25c8b951822368c677801c84e305fc27b86a903820bd41718271067e0cf46a08329087a14cc42982d70152013414080ad01ea01fc3a887530eaa34445678a871a9a20bc15086d50e5a120c2b285eb0822100207ec33d067e07e2033c6b70d920e1401480fd00cd0a3e0eb831305ad0a1634e89e0850302b4108807f1a2109b65fd88750d3a2942017c6c9070a11d4017826c803b00746c14271867a253c19f890911520d4413841f1923a125c4b1402f8d920e1423a800f005e001c13b81f084ff0784132427d8afe2c1213bc2e3034b0cfc0d2890884e3173c429426d801e3362132c6170cea098c11d864e849f335416b42138172084a10bcc0f1a7907c6604815d93160cf44a68091867e015624e8906805f00a4003800f0e160994017809102ba085c0bf866300aa0e8427b86a9040a1a74390886b10ee21b443a8a97159e1ca44198cef08e212e400886d102fe159420a844903122a1c6d1872d0bfa0d4c1aa84010bd217b4127808108a603d407980a9017203743a4874d0f5a34f43c087dd074e))) (q (q (ReplayFast.packedGroup 6 0xfd42078aec84e719541708dcc81bf073407d82a910a60b8406f41cd826203ec32a800f05520f5c1f583ac8263195407d827305c204c207dc0050caa0e6c00782a908ea23f40e683cf11be146c5a588e90d6e21dc3e580fb06460c7207dc8e100620a8407d43cf839a0c9c47441cd855223f45a48655001e09cc0e683ce82af10e40ab41438872050a098c3850261104621f84468037006c3e740db8d52036a203c8210e39050e00d8142810b10e4042426d8dfa09b2201c6910c7910062038650856b1a4415a43fd840a20621fdcad90b7d0fde33e86ca87eb143c57e43f3870a30221f2c3cb1b810a0e21683b483ff0a0c0ff41cd91be0b7c0e688e487af09cc0078005079e0f9419a83f30d6e0fd428d8c2707ad0fd61e9891d0a2e141c2be891487e7003c13983cf07ca0cd459243e585c22c8a1d6c6b712460b844c483ad16a90f3e154800511fa237c470851b05421a6c439876b0d8e17f44234273855209cc19b83cf063a0f9417083ed8b6a0d921e7c3cf07ca170c170892a87d7170c5a943cf91fa170c4704273801e0e6c0028273066e0cec17083cf12990fa64c18afd03ba145c283812d15d90f3e08f8cfb0a2e141c1e78aec87cb0b844c4427384e6238419b831d85be2392139c2a911fa1a6c439876b10da2a1c43b87cb10d62b3c08f800505420c7419d838d11c604840b382730a0e0e841e7c2410c7509ce47788ed11261b1c2fe86250c26197c333840d0c6e136413984468737003c002834b06a20e6c1e7898f0777242447383bb1b1e065428d8ab501821b1c6d0813f1b1a21fa1ecc51b0d8d0f3e1cd8351001e00141e788e91216146c1708971066a25441a88c98879f0e6c0078005079e00141a5833507b20f7e28d85170a0e241464a891487b30cd41a583d31b1e0f545d983d795fa1fea1eac63f03b2258a1e9c91d15fa24121e7c34b079e0b84483851b0c090f4664386c6879f237c28d8d8f0d8e3634206861f11ed0e6e1f9833707350ece00d801f11360a842e1821c8763197c332841508ad0e6e1a8839b11d20b844b8439b86960e6c170802f867600ba1cdc33b0736238a1d0c51704a1038e01280e300e90e6e1a58b2c82fb053c4128083194e1b4c0be8b9b09fe09cc09384210ccd05f623684f309c102fe2dc8bc081071a0c1d0400f855200142aa80bf001e235c4f88a1b14ca29840be869d10d621dc4368acf0f961ca4543839b0176020c18a83370627036c36b8cfd0625020e1548a650d3a0c8c4e188730ed60d2c4d48337124a0ec40688b61070e325404182db03ee088c1108a5b180618cc2da85fd0cbd0ec605d869d10ee1ca41c480ee8737003c4c5839b13510e8620c8d1c87370b7c05f436982e202d407743478d3a21ac54b8171016a1cfc600417d801e0e140be818f831e262a0bec0bf001e0bcc47f400f861e0ce40074055851e1a6a007c6a900aa05f434e886b159e003c06ccd691b69003e19e80bf001e01540be80d90d521a744358acf189e21b454d84fd0daa18bc31b88770f960c543948a8719de2a14153ccfd09b60a9a18ac17b054a0e3202ac0bf06a201540b682df12e10a3e6338a6e80ab02fc19e833f00aa0cf419f829281b302fc06c828f070a0bcc604428f867a0cfc179805481b303640c0c32911d1036605f833f11be239419e88e303b60a3a05fc0bf0302036206dc6ad0d5e036a189c6d50dae18dc08340db8d06036a129c6330b321b6433281ef028e02120c0c339017d03b62e1869b10e61dac4368a8710ee1e3c4358acf033a05e40768667020e094c0c040bf862602fc55d4313817e061c19f833d065215ec0f6c051137d01f600d807c82fb0aa41f340bf855200142aa817d017e252446b89f114362994530898b0b720a846a1863310d621dc4398a970f961e3c3b586650cbe10540ac86ad0d5e16643e8871103de0124422838d0c120d54129815682b318cc2dc82a11a8621cc3b5865f0cca105443b878f0e5221ac56780f11aba0d540a1815703820e2461b82d6817f02fc18741418aa20d444e040bf8d520aa405f8947067e03c419e835102b102fe31986a9055200142aa85b9054202fc19f833d02820ca44f08c6501e221ac43b886d10e60d4c1aa8a970e521e3c5438a9b0ed6023427e86650cbe050c0ab87bd07121ae41098da30c6105f60be88ff13160b844d4417d86261b2415483850e1205f44c388fb05c22692097c12f138105f60be892d055216e44d3833d0d36253c4358acf18b60cfc0f6898e82fb05f449582e111c105f631986a9055200142dc82a1067a0c5434d886b10e62b3c3b58c5b17da333419f8665069614bc224817d11ca25c44a68907192a06546c785750a322bb20bec2e111c623a446f817d18410c564c482e111f90c4e0c38a52861f0cf44b3833f12420ca42a889c085a736f46fd42d182e202d40db404982d20122154c005034a0b0c00281a50df209b40d2800505a2214c37c82a885a31be45b686c30d8210bc165c5070de618a42fb863a85871be411fcb0916da08fa15bc6f904d90aa6193842704990a6e5b686c30d8210bc48e8507067610343098962849b21a414286c3049a1b02142c5170c4a1b12140c2e3134106f65b686c30d8210bc4848507117a0cec0de4271869605b418d83190d861b0421784e50bee22f2136c6c10d8610bc30582518a0e) (ReplayFast.packedGroup 6 0xb7c567865514de268c4ce82b50c66125436c408d80aa011c345869d10ee1ca41b48013127a035c04640ed870e0d5404680fd06960c6402a80470d161a7405a88730ed621b45438005067603b436384eb0a2e141c645840d0482257a076c6550bfa0b7c5378ac513450236023868b00aa1a744368a87016a337443b872902e208ac3e58d2301fa21ac5678697002619543648937127a250c64586330b6a13ac36383470bfa333406682a50105011e02389a7002608b2023c2e3008e004e02a80e9070a0814009808d0d2e0c1a046c0130d92023434a8004814b015433f82a1016a2ff468988090d9e374a046c013059e03f4364808d0d0215a44d38cf90b9a07aa046c0130552269a009c117000a155404685c30026085434e88770f1e21b454388730ed621ac567843f040a0ecc0528593023617f407e83d901d9046e02a81690542199c32f8637038605e415940ed802602340528055042a05c45ef40a580aa081434e88770f1e0ecc4358acf087e21cc3b58a97042a05ec0b481710b8600142aa82a101fa029428d85170a0e247c48a863302b217a432f86650db21abc1fb841503de1782052c055042a059407e86b701d211d400482a100aa1a7443b82050f1e0ecc4358acf087e21cc3b5821502f605a40b885c3000a155407e86b706161b1c2fe865f0c6618dc4f581ed03861dfc076408d811a0b8c5d5408d802600141718055054203f435b80e908ea2964046885318b6224419387cb12460e3428d816500110236171800501fa0294046837514a2046c491851b0d8e2b04091c54106c5046e46a811f02621b1c28b85071432046c63c800c811b0b8c04640a581fa0b8c52c85b90c66285c4f788d5002600142aa82a1147602941b981231246146c52186c70bfa32f432f8a5110b22b0454381850152036a091c0550b720a840b880b5071a06dc30887c1092a0ad2052c2e3000a02360918a5080270d44429808d0b260d4c1aa834b000a0b8c02a82a1040a03f40a384931756170c34e887710e61ca43c7876b0766107400980a50af6155432a81f1123a092c28d86c7174e36343148667081e050a052c65d033a1dfc0e140138b860a8402a869d10e61dac20e820510ee1e3c1d9886d150e1ca41a98355016a28541b4816f0026029400e414786960c6c046805501d204e607381fb16560b6a046c35110a60d2c00282e300aa081407e8c8f01a204e4091869d10ee1ca43c783690766023448f851b1b1e076465c840c827308141718a510d3a21dc3c783b3011a2932009c3b708fe10640098c92811b170c15080550d3a21cc3b5841d10ee1e3c394886b152e0d4c1aa80050aaa18cc046865f0cca056420a81571a3a070454283b6824703f4091892302621b1c28b85070676286464a89688263188459841238a36363c0ec8cb9143103f607e83f301fa1954007803f02b903f609189a90e4e048c07e89a88247195400781178d161a441718bc080ab015401f868b022e048c4c4812d85de25ba091c11700aa1a2c09182f7134d048e170811780aa239c01f88e50d160b8c47e40fb85c2269a06cc33f11bd015609680550552051c07d812305e603643c483ec81b3001432a812d028e003c08b805501b204e409182f3026222ca06cc655073604b402a82a901f6051c09182f3179621ac56789710d620362091c11700aa04b409c8147024624a43d280c1177103ee429832301f5051e15488fd169204b447482a911fa2f2c4358acf18b62c5a091c24b064a048c4594139870a237c48182f300f902161fc8b5480fb0db44834055825a0a8408b8085000a155432a839b055224244d3899711ce01544c785c310d621dc3588acf0f961e3c36b8ce706460e340a3896f00fa03043cd412d8caa003c08b8085000a1b241c2890911ce065428d83bb025a25bc19a8df2825b0304363813f05ae04e412f811106ba06ea091c8e905e624ba08bc117010a1d7208bc1170f8a2b3434e812280ab021432a805482470aa404289a6824313cc27f8410822f0cdc129811711162b3434d85c30b6a0ab458b41178caa0e6c08b8123071a05d40904123867619540078005051a0a840e682f307d22532090c11704a600142aa865507360e34090812302ce04b413982ad8b6a0ab41f642739796308c4368873150e1dac139863306ca0ab61798b50825b059c32a839b000a15542e18bcb184621b44398a870ed609cc31b812c84e710fc36c86d50cbe199434186ad0d5e1054240853d07322aca096c2050b862f2c43b878f076621b45438c2302ce19541cd843f000a15543a08829194e30cc36b41178caa003c472833b11c6047c04280050d920e1413988e1025a076c156840107421b1c3128257081a0c7c18c8117070509ce04282a9070a081418342538676047c0028655001e0aa44b48a5115fa2c3c283823d0c750736495892908862502096c655001e001447288e111c6076c09683a1168503ee4a38afb11f9021607d82eb0109037e4c1818507a1021606f8b21039a001432a800f070a02141b68b6b02630c8c28d8c98810b037c0e680fb0caa0e6c139838d05c21e944b888b3064a170c32a800f000a04c4483851b039a25c435880fb04e6037c35b855507361a6c435887710e62a5c567878f0ed610fc1d9825319ce1b54678862f010a01f4333819d0efa1f344c186091972)) (q (ReplayFast.packedGroup 6 0x5fc520413b80720a841c68d2b0f8904964bf8981023714dc0bf835a80f7034c67a82e300f503de4428a8e80f724b44ca899d133e05fc29b835b00bb017419d807a81a71b241c280d3041e0aa408d40d38d92028e171814681070574017835110a6034c05182f5010605640bc40838d92083c154808302760bb4127899f01ee1bdc32d8b3e81ef15ec17c40a3805e05741a8885301a603a405180f702b2033e092803f0d222c4a051c02f02ba0d4442980e9070a05f4180834b01a605f4364820f024a033c074816f033a028c2ea86f70c1a185459f8b09090a078a051c57b017a1b246d5817502a2028c0598d02819f06744c080cf0dee2cfc28e850b0f09033e2bd80ce833b1be425f85130b161a9a092c2a90d920e144be80070df22c2470140d381d2034c17a812502f2058625782ed02c2221c1e34179810600fc154813b85da266a092c0d305ea0d2c074812501060cdc09d816f1341025e04b896082770bb448441258d920bd410782a9070a046e0bc897c81a703a4364838501a603dc08d8977007e0aa44f984af035a1bdc0bd8174823703a406980f706961b241c2813b095e06740d686f702f6083425786c912de24ac4c08987120e03ec6d784511a060ee4092811b105d05ee6b6852119da0034363817b090d06b6257819d0d4e0c0407d85a3078d069637b80bc833b1be43c6417b8b0a10aa09dc6c9070a04ec01f8179849e001a09dc97d0026261c37b849b0d86087c09d40f786961b24171831b02f20c5c37c86a501ed05e6171827081a70d2c07486c902fa083c15480d312ee27cc4ca833702de2442069c0e90d92083c154819d070a260c127800702f205ec06941798d920e14107824f000e0cdc1a48179120a240c29b8d7d141e24820cec335067625bc4be816f120d05f61e2834b0d920b8c13883190df21bdc35181ff04520be42d885fb0a9d05ee0b7899f125a267429b8a0e82df06b40b7417982d2246a0bac337122105be290831b0d8e0c640738d8d188e0b6a0b4c6f9097e1e320b3c31709d105760d286f482b70a0c2474159895e2d3a0abc52f19a1052601f8006828f15a4154899a8287004c4d2413192fa083c154407180e20032096c8991a7d048649485cf1205046e01c87550eea056c56f83da822f0a8443c8c1b1a2103f663a8907095e075c6f440fb895e2a32078c33d12ba0cfc1f1891681bf1c0c1718681041215a2052ca270026293a040c6c906e2004c38f40478a0a1442017c047005e26243c48081008e00bc4c486b7066a0cdc3b68968810300bc0238b5880ab186c2a94047814a00bc02a8047025a0e1401f86c90052020419b824f124a030c56e40a5805e015419c812c81230244672404780aa011c01f82a9070a1b240148339049e28ba042c95d1ad6245a040c4bb0996083c0144055805e151c472402f805e0152033c32913790086194890a803f008400f859a808f011c4c4805581f623f2023c02f025a2392017c2f70a59004e009802f0f11004e009802f008e01544b886b101e20d9202ac0131312019c1544047805e0d44429402f802603f402a802f008e1a2c34e800510ee1f2c0408117015202ec483851b094a0a741c6816501bd0206023868b00aa1a74439876b10da2a1c43b872910d62b3c002802f01fa03a423a834b06aa0d4c04280bb073a32940528335070e0e240778c3501a20e3c2aa86b70caa0f7c076811b17662bf4535841d01b60204466411b92b2259406d85b5010103b60fb82da810318cc66686650102041a052c055008e03a434b80131a010216023801301fa1a2c002802f120e146c1a58604808f011c01f801300cf1a441b24047805e004c1548989010a248a017c0fd002601540b880b5008e1a2c34e886b10ee21b456787cb0e522a1c691822b01de00bc18a838d066e0a744a680a519fa1b5c0338c32814b02d466e80ed087e04846d1801c81430524050801c805f0cdc1a58013005d011e0238013066e2624041c2ed12dd011e02a801301d20e1402386970611011e00980fd07e20aa401f892b014a0cec4c086f90421004e02380830026046c14f811701520b7c4c783250ab5004e08d8083008e1a2c02a869d10ee1f2c002801301fa1adc0748475120624bc28d83510062045c0b280a9071a0b5c14e807e8237020c0098327011b24bc16f898e8107023404141178d16015434e886d150e21dc3948ca519ba045a041c0830026323208bc0550d161a7443b87cb062a21ac567843f10da2a1c39480050aaa03f435b831281db02d406b81211915023616f8c67010703f4023868b0d3a21cc3b580050026020c04682df0caa07e453789a312120a74319851b17e9023634b86550d92250c48185b5011903362fd81bf0b0d023628d86c7009a17f414e80cc8107011c34580550d3a21b454380b519ba21dc394817104561f2c691886b159e03b4046843f062a0b7c4d1863301050236076808d09260154023868b0d3a21dc394886d150e02d466e817101ea08ac3e58d2310e61dac3b4886b159e00142aa8acd0caa0d2c1aa831b020a0b7c4cb8a6f134618cc1c38665010205f2076c055008e1a2c34e88770e520da4068886d150e02d466e817104561f2c691886b159e004c4968937128618cc647834b062a020e07886d919fa020a046c055008e1a2c34e88770e520da443580ed011a) (ReplayFast.packedGroup 6 0xe14014800511e5001e038802f000e01ec6f08007070a0044017807100f6010436480f880f7001c5284071800e28b40098a5f005e02b403d404783b60c1a020c4bd0afa011c536402f800e29941f38007810a1adc00382f5005e22a44b780b3064601c4429402f85da001e0088007098602540178b4f128100be0088095000e130c6b68a93005e010404280070022025404880a301d234fc1e1899f077202945278db3054234443e082b51499028e00380950022021404884c318d2028c171892b169e004401780e901921e22051c007012a00442618b4f005e01040088085012a024400384c301d2028c1718a410192214c35880d3054234443e08acf064636d2064cd6d0192148403086c7001a17d40eb86288193037c2c381bf0192230431d40df881617ec31d40a386960d440518852812b00bc074838501be0c0406f80950f4a24ac44e8335066e048204ac0950af600440428007022e037c07e802f01f605fc07b80950b2600441e582a11a221f043e4880b159e20cc21f89e9146a14dc69c8b7b02120efc35680f081f702540208c5e81ef00bc04a80e906960d444298139063502560208011010a001c08b802f01be03a41e4809501ee250452080fb01fb261c069833510a6259c19b818881f700bc1508d110f822b3c51a8bc9149903de01780e906960d44429831b01ce323a06fc2e3125a319c06f40f18d5e2fca06fc007010a004408b8011000e130c0428b99005e03a4008800707920254171804113322904052899d134a268c29b8610812b130c04a40a5869605b4051c0cd0631001e020808500220e1400384b701460b8c0528124814700440428007021e024637b8be0800f010436480a3000d01060428011005e03a42aa84c700821be467a810f05c6029407b83371bb21b0a042c385010a236404881fd131502460f980858122037c04280f10672339419f80fc81e30e1409282a9007e1922042c091005e03a417180851a7e34d40c340858022024425b82e3005e03a43c5832910a60cfc19e86c905c61a04154808481bf0044048802f01d2037c0788dc9096e134a078c0df067203da06fc011012212dc19f80df01e234ec48e40df805e03a400880cf061e004c06f40f18aba15f454e4091870a03c40c7809101e303c417189a9067a0cfc4a78d85121102562ed83af012903c607d82e30d9215a415480f0822f1bdc5b7410f8286266a003c6c9070a083c00386c9026103ee3648a2f0c0e0aa207bc011005e03a4364897d00260aa44c38691041e26144b782ed0365033e17a804080f71244002401180f6004465b408386ea1fa203dc01114a1017624788430769004601780e9002201740b0801102ba020c067828905da01ea067c0110106177402e815d0df2342a041c083002102ce3d1896e81070bb44d0405d802205e417a80118022017404180b302b224ea059c2a9021e00fc4954083802201740ac805d02ba020c06740a58026045c154408380ba0574144802f02ba01741618083012e00e40528a2b144a0a842e28d0302fe03da052c01305521a4462e405d8022057401780e90d920e1402e80a5016624ac01f8007095e03ec008815d00ba02943648385016624ac01f8007095e0cdc0bd89028167017408740a58df212d4087892b007e0aa43c6893a80bb00440ae802f01d21b241c280a50166017408d84af01f7219c18083c701f5046e02e80a502360572092c97d007e04ea08dc6f71afa1b0c360860b02360aa401f898280bb029402e815c82370fec4ae833b0305017632a82e300b9045e01f869109dd02ce0ae82b7014b00bc008808302ba02cc07486c9070a046c05284af035a05ec0b78117034a261a08bc99905420e343e48833024a045c24f83b902ad04960a88980823703a405284af1ada0b8c09640b382ba093c0f5409793e6004c4fe40818df2093c10f4011810605740178011010224f434982a9127602cc04b86f7167e147428583cc812f1b2404b40b38d260aa467a893a812f15ec6d540818102033c161809713ea27dc29b80b3051227f2059c17f0c222afa04bc289012e261c19a896715fa0cdc11a40978586049404b817f1332148457e8e1a812f0a842e28039151e0e340e387c50eaa03d42bd80b3036a025a040c28905860b8c03dc57b05f2267a008c08302ba00bc03d88530022020419189768103020400886550235051e191898082771b24003897c82370c9419185ba8103004403d808101a61e9419181248103004467a808081a70c8c4c340818d92083c1548cb48023004417189948023020400880d30dee2b62069c2e301630c9c484401181a602c449e8945127e14dc636817f002102c60698081007236bc08d82e3155e07040588a8f02fe267a058c2970161046e358899902360e343e08acf05c6314a08dc2a1064e2482069c169010303a409d80d3099e1b2404088670af20aa406fc2e31335020604080df055224ec511811b144904ee36482fd055227ca06fc081055228aa069c6c90276037c069413b8102034e154832707fd01ee069807b02761bdc0a386f70d821b0c30583371b95051e21786c10d86182c2858aec8277034c03d8169028e2b6409d816f82ea25da09dc13b017b02f44c3414781a601ec0b489f90d9204ec4c381a5066a26942908baf12ce1b1c2648172827725041f281250276)))) (q (q (q (ReplayFast.packedGroup 6 0x25a416f815196ea2c3c0ea80eb0d8e00c4660812917590006002838501d2253c4cf80f7025a269437389a7051e1a8443a887310661dac0a28001008f011c16b4001932e229c3a08829134e1a8443a883310da2a1c43b872901d202a4600801d060e0004102815080930124429412382461b3207dc94501f621f40ec840c80930d2c039804882a303d466387070a7e127a0a2c45517022f12071c6eb17162db40718919064e26e20a1c8510a7d050652d8c8f0b7a374209dc09519b104e630c8c54826717cc3128aec82631b9c61d86c10be62bb2085c46b0dd213740858920824b1b7c3618393085e0494360412d8dbe1b0c21786c10a1e04962f9840c82470c646c785f9050e06fc123812189be103208dc5f9050e193208bc8d313de13ac1cb85310ac1043e2758008821b0c640df8b0e82172d1457f8bfc820f186408640b98e2a15846d1853f003a02e466340f383c23084075800c817303cc05c870681fb1604537403d905a20bc5438acd007a2f5a07dc6970afa074207bc6e9032e066c36f83931665037e5c584dd01be291201ec0f10079018e5c589a5133e1ba459d817f0dc220f44d1852f0d1a1c8a01dc54906c500563738c3b0d82201c576400380c61e540a788250e361cbc07a8cc7002a14fc119849f000600ea078cb8d17f901f6054807c802b053c4128cc701ea337429f8563093e1c1c00a847f0d0617c2071ca3d0dd610bc36086c3063217dc12840df8dc21b7c21785491665036e2d58c8e81a703b418440c9828a062a056c2c106c9025604a8726813f1b8404bc4e715cd02561a5805506960c6419e81bf1609024e23381a915cd022e4a78e01160901565d98049943a2052020ce01001900f634e868d18c100662fc8c46801f30841408a50800b003c00c80070d160014009826d149d003e007833f0032294a007c0070d1600140098041001e24844858329124a1bf4126400f808200f4003868b000a004c007804913820c944b3805500f702a41ac40558026001c3458005007a0104007804913820c944b38097000e1a2c34e88770e520014007851b0d6e010423a80e900620594077886d150e337411587cb10d62b3c2aa8013049601ec1db8071142627040a080db19861b5c1c68291020d003e01e800f00aa024a007c0070d16010402a88d9014a003c01e800508ea03a44a4808b03aa02541fe818d14861fa411c826102660b5a04ac5090a320242045c81b00ab010400c80668083001c34580050026015404589210dfa0102045c0550032001c3458005002602545b6405580aa00645298019039101f603f82d680ab015401e847501d220040658b4c80ab006424b403d800e1a2c0028013007a0cdc19d8a29130e2ed44a6403d800e1a2c0028013070a00f41f9807d1166146c12580510646016c57c89c080a301544c3403d8032001c3458005002600f4028833500b6022c04ac6fd149d022e2a9891c80a3261c48380498dfa2db200cc3850032022c003868b0032003c34e88770e52004c024805102e20cfc19d80b501ea082c4a4896b005617640ef82b90af6089413182df04050146028857f1036020e1948af280a3001c345800f000a1b2423a8cd7067a01440f0804d0bb20ae4441827f08be042a028c33d04f90126003868b0032003c34e88770e52001434b86c9070a03a41028049064e0cfc19d8369142a23644e1896b01a228042bd81e108be175c1328051060d012600c8049067a335a024c27d012a0814003868b0032003c34e886d150e001434b86c9070a03a42bd81e1184202a4183804908be175c13f8883057e0ac41cf8b1d043612cc0718d6d00a3020c6474049800e1a2c34e88770e52025461080a9194a092c00c857b00a216f416788750ee21e3c4358acf013e249448980491221027e003868b0d3a21dc3948095184202a4652824b003215ec02885bd059e21d43b8878f10d62b3c0eb881b0f7e1fac024c6a90072302c6ae83890716012436a809f043a1ef42048595039e0e8c1ed409580320254052c6b50cf10256003868b00321a7443b87290af6078416b80a9076e2124003868b0d3a21dc3948ca510da2a1c4358acf000a15541a886b106521b5c52d8cfd1aba041a00cc013000e1a2c00280a3012a261c00c8945012f0b7c4d24095866e0cd4490805b07b10066003868b000a1a7443b80a310da2a1c394801300320cec05a836900b6034411f86c709d615b42b38c8b094628e200cc0070d16001434e88770f96028c35b886d150e1e642aa801308ea03a4490851b1972025c1e580a50aa202543638967147217f40d8829708d6136408a8d8f063e0d2c113838d02ca2d9407080a9008a2c74645841904aa006428083a70faa2072052ccb90d6e27040048351064a059402d8967071a0fd414682cd1621025e003868b000a146c65c820501461a5c0098475070a03a404b80a50aa21b1c18381b1022a363c18f83731b350296003868b000a1a7443b80a30d6e1ca4009847501d22704004832502ca259c42f8c0a81471bf411f40958a361b1c09181b0812316142064085944e004c527801104da021448e8a53067a258c1948497137902160098a4f00220cec4b1833f176a294a02ac6fd120e01544a6407b928a1bf44948055120501c637e805480831b0421786c30c160922017cb3912990046003868b0d92) (ReplayFast.packedGroup 6 0xc9c311402d8002001404a8a6916da249c1a5802d026d003e18d81af022a10bc00786c0805b1b0c21786c10a0e003e6c68d76800300041a58063001d00061c48001017600b401f800f059e0d2c1c28337066a0c8c4f0869d10ee21b43948a8701de322c06884eb006a08dc24980e900320f4a01ac001017600fc34e886d150e322c27583351be6003a00cc2bb061205ac0fa8baf1b1e00bc00c86e50dbe1bac278402d87120004167802d066a0c8c1a4895f174a26e2016c005001e000405d803f08ea0e140748035070e0cdc19a83230cc6278434e887710da21d44398729150e20cc3b58c35073a331c429834b009203bc06880c913c20b3c074802d1212248448280d302d6323c15e8c95172e193448f822104461b9443085b50c6a153448a85fd00ea013c134402d8696012401d80e906960b3c07780d1063200b4135808b048200bc45e81d9134100be18c824106360444069816b191e0af4110822300ea2c7c554402d86960c6c41080c906be2e54016802e8093195437486e10dbe14bc2a486430ac22cd45a3402f8632363c088855f005e1c1c03b84551a8a159429784eb0dca0f541438afd119201d201ac34b001e2e2c6f78000805f127c01a8142801f0254000834b070a0f82000c00f0092241c19d894d016a1fb44b8800108d6124c09d834b070a03a4031831906362624120823b01ce1a3c34e886d150e2ff4645898109d625bc375802f01a6193436f4049801e0004235813b0696018c4c4868f0d3a21ac024830d12e101261a5813b00c601246c7800109260c6c08884f1001e26044c483890d1e1a746c7831910ea20cc05886e50d8e17e414381bf0266091a024cb830275003e09d800108d60e241a58063001e0124347869d10d60c341a5838900f211ac024868f0d3a21b45438bfd092603a4485831b01ce242416f827a809301e4235849301d2248c193833b016a214c4b4831b01ce012416f816b191e16ac372852f1a25012623a838501d2012203cc0790d1e1a7443b886d0e522a1c05c830b064e246c375824c8173124c23a80e90172134448d89bb067602d41b48961163a03d4068899f05be2ecc1cf802b02d624fc16985a5142a16b41f789f681731bac36186c1085e13ac2838c8b016a201c48a40799246291c19d86eb0825003e09d8001001e1a3c34e886b08d60c341a584931706214c019c31b1b1e0444091400f82762e0c1a5806300020e241c38a47142e234c00b8a5f00f2214c192834d069e25a44d382df09be251c05f80b9106e20b4394878f150e19740198741001e10341fa8a50801f27bc50b85e918a211ac23e80a9001d02e62318ba109d6045c22a856480f30d2c09d80630219005e37486c30d82143c5e840158dce362c00a400180020d2c09d897f171626041c48063131202e43f6890712e20cec05a84f9063604140718987015a21dc43688750e521da4543883306d2032407a81271606368c231801700f21d1a071c94d0dd2036e5848982817300041a5813b00c626241c4838701b60d341a7830b116603dc4c383ed01720fd44c140b992f2228c002897f1716260405688730ed621d441981450e8220a439c87ad08c621b454388770f1e1ca426f897515da17a45718c5108da306423d85590171036e000834b12e201cc58540b189d6148c2b0879315d9018e3738124800300041a580950276038c0748063016200f406d8a3312320c9c19d8ad31372257c297831b05be2ecc37280e705a616ac16d40db8002036c06ec32717ad036e1a5813b0002018c0588005012a038c01e81250dd20e2406d89bb1216270455680b509f22b4c3508c0104ea21b454380dc81b7018c1a5813b05be0004058809501c600f41c480df02562f5c05a8ad307d6300429780d10dca036c16d412b81620d2c04a80e30712246c49f80b50b8630040688c5f191d037e16f81250dd2037c4908945067602d456989670a5e32545cb81570dca300432680d10b5e12a2058c34b024a1b9c15e8923064e0cec4298b7912d1018e00080b1133a0d2c09d8005012a038c000812b00c61a8443b886d10ea1ca45438833133e242405a84f906d22b4c13a80dd998e368c06e88b70a7d018e23a834b01d2018c2da812d07d62e7464d412d86762f6a095c475070a03a442981af0dce248c19d896900932e7418340018696025409d80e307120e1c024830b064a0d341a780950696000415e80f7025a04ac51c895f05be0fac0b981768257001400082bd05be04ac1f586a110ee21d443987290f1e20cc3b58169028a05b40b78a9902e702a4600800d01a238220b7c2df07d61a8443b878f0e52197401c88730ed61074115873912aa05bc16b81c1043207a416d80d1042e30020b7c9550d4221dc394822b0e7221d4419846310da2a1c4358a9701523004663800d01a21f440fd89650d1a18b4553416d8d4221cc3b5841d10ee1ca41158741105221d4419886d150e24cc49480b909be13ac62886c70bd217f4206865f0c5621820b4c41d04560b7c15e893f12c2197426f803300721cac3fa83b10c56218420686130d8e05860798a4082570b7c07b80df119e284c4a281570d4221dc394878f0426197401980390e561d043fa88290a6a1a8443a883310da2a1c0548b111802331c0d5812b02b314fc20c8cda82af16f4642412d825a1b9c23a80e91476)) (q (ReplayFast.packedGroup 6 0x1bac04f402f86ee0c6c374809e803300ec00e8377002e003c34b838501d2363c00c8b97005e034424e803f01761f9a00cc001001e007401d803d01d20e1434b80170032010c1bb8b8b12c2253401f869d10ee1ca404e80d10115010e19a829d162a02b200cc3770636039c00c403d803a0ddc6c7803b002e00f401a83771b1e03dc3638c3d0a463254206403d8496010a01dc017003a0ddc09286eb007605fc039881e8077005c002801d06ee0b7c09286eb0616003c000803b009a085405080bf016a24fc49b889b07d6032427c86a1184630041c6831510d621dc436803d029a0a543948a87000502fe16f8902809b00040078017003a0ddc01d81250dd21bac0858a39007a037a01dc11f05be00ec10a83eb009a1a8414e8b1480770ddc16f8d8f024a1ba401680fb0d4221dc3e5838d052e259c01a81d709be325442686c6803b00ec00e80b382e22f5a00ec03b003a02ca05cc33b066a241a00ec00f000202fc32a801d071a1f145668081851e1a8200ec0e9070a003c34b803b017e02e402380a90caa0a541528081132e242414784f90d423004611886d10ea2a1c4198da300390206040899e817f005c01d80b901de269205cc94f01430cec5eb4081802e1bac11f829a8077005c01d817f00c501de03b8deb130101de5c1801680c72e0c4cf404189ba0104361404993022bb42b0852f10dd010e61e819b0dd204e428786c1006a182c7084041899a1b0201dcd0d006e005c00780010caa01041c687c5159a1a74350856f134200ec0ec80fd1179010614e894e806f005c4d2819b0dd2361a00bc017006e008643d833f004100de1c280171196003c0008037124a05c405a804106ee0c6c0218949042a29840a083770c8a024a021c2df1315010600b82fa806f0cfc5eb403382fe000435088770f960e341488729042633fc4368a87180200cc235868f01ae03543a083110d1100ce0bf8c010d4221dc3948c0b00021f2c1c68291042633fc43a883310d614a410a8005014200cc320814d19fa13d42b184590ff21fdc545822f080d00ce350886d150e331c43b8729181621d44198077029e1cac23788250fea056200ec14d0039005e00b872719b1005e00b8339070a2adc00786971baa0b3c1c280e90605005e01b800f0066005c0eb8697070a03a4020800c806700cc16f87bb13510106012802702d60c1a019c015001e1a5c1c280e9001a01cc1bb8306802f047c1258292802b002c1ee88d8801f003c019815d002e1b9c4298869064e03c2007c03302ba005c37386c31876005423a838501d2003c040852707260ddc180400f8066057400b86e70d8217f436184eb18760054000847501d2018c1bc83770082010c4cc85270816138c27286dd063e18ac0df82471afa096c55e82d70ba616a405489a5125a0a846dd838d08921f0c3e28a870eaa120c00780f480871b9c36086c31876033c50582ca8083057400b806300661b9c36086c31876005423a838501d201040218527099e138c5b386dd0b1219a42d085e68087057400b806306ee1b9c0de404186f21b9c36086c31876124c02081a30a4e102c27184e5063e02e40df837b048e35f412e82570882010a020c6e7017e169c069403585562cd430589668067057400b86e70d86143c3608c3b0069005e00a815d0002251c00b8923064e0cec429896901de297c15082d101a2269c1bb88d50081005e00b8015070a03a46f6401782ba26245c18017134e00cc429832512d201245d0403386ee00ca00bc15d0d6e00544c4847501d2005c429832502a225a200bc15d00762e0c523817f002a251c00b8a5f00020a841c687c910660e1406d840d01e613ac2b0852f020a0aec2fc8466820b03a418340f39972294206dc1d914a100560ae8cbf0dce005419b833501b62414078cb091239036e3738c3b0d86143c19a86c10de636043078962802b057465f80150dce0bd4483833b01b6253200ac15d197e1b9c36184270a1e03c421a82f5002a04c46af40f182ba32fc37386c30a1e1b0461d86f302ba32fc17a86e70d86143c213849b130204c44bb894d130e05fc228829d1a3103be3748b1881c7152425140d38de215145c58cf3095503263e28acd0f862a1c07840bf820e1514437840d0a0e1b0a05cc00b1aa10256056898880f3146c2a18a7309560df43158a4318521982027c1b10546182c527404983220b5c0758b0e806b17d4206403185be24fa016c2df128900ae16f889c801f00ac5ae4001800200141a5804f0092001404a800114d2003c01686bd0062249c19d88f08063001404a800114d2003c01686bd11ba11d41c280e9006a0b7c03c89c500620c944b68c810c2618942b58d7709d200340948b4c80f30004002809514d20d2c6c78d8d1aee076452a402d800200141a5802d009f263419a832312da1f944e2402d805a01261718034805b00141a58001012a29a401685550d8e003c23a83850e1a012408f8327067627144b68b1b0a4e10a42188a5503c21644337826880930014000809514d2003c2aa83850e1a249c0cb850f1aee01244e28325009e25b203bc6a110ee1ca46008b950039013e49388dd01e62952024c34b063209143f94035800200144d5402d8d8e292c01685070a2e0c9c19d8d77138a32544b6402d9b321b1a007c005000202545348475069600b400789c5064a) (ReplayFast.packedGroup 6 0x148434b833519021e74008814900021a5c00c86550b6d0046038803f00521a5c47f890100220cdc46f8521074901c619c80710d6e079a038c6b7119501b60dc800c805700ac18c406b8c662812032c23d03ae18ea026c7af149d002600485ce80470024011404780120dea01bc009152500c60048074801b0024006402b8b260332013c5930235009601b836680472f741b340178b060d9a00ac5930401004e2c985868017164c1e340098026005402388a5001222a4005832b160a232431086c1004e00941c8401580260c2c454806d00d6009c01280170d92005200bc00b15ea004c45480171026000444a82e10646229200bc00b15ea004c18588a9002e00ac22e4017840a002c57a8013061622a400b82e108b9005e018869700161fcc57a8009002622a41848017004500c60058af500260c2c454803108b9011e16e88a880470c9c400401587020b6a004c01311b2002419788a48013004c18588a900da01ac03280270016009417082db102e0b7457a838100022bdc004833f1001004e454806d00d6019453a8025004e05ac46e800b05b60d8457a8007069601b40358065002a2364009881700022bdc0118801066e05c4452802b042a23440238beb0a1614742068d7b00e5011e36386151191008e00a88d900ca01b4035800b004a009c16d836115ea004c40b800115ee14840b588dd000e1a5c01180f91191008e00a88d900ca01b4035800b004a009c16d836115ea004c40b800115ee14843638ad902d62374003834b009a2344011802b114a0cd45828071022a2b1c18f856b04ba0382011c06500da01ac0058af5102e000457b85210d2e081410a830902ca2abc063800f03ca06140384013804a009c0b588dd00160b6c1b08af5000e1a2c011802905c2004c45284c1066e20040ca8b70802b009401382db06c21adc00a82e1008d0056012802700160b6c1b08af5102e0cfc400806500da01ac0058025004e0b6c1b08af500022bdc35b8047002a367c464407386762282009c00b10260004009808501462342038c1210c262b0a037c3610631018e14c877680af142c3a74051818604fa026c6fd07f5012e0e98aae8093147c1d58d52808f22c4452833911b1010e01f868f12fd010624383ab012100f637d8ad880771a4c4058acf01fd00de3228d60806b184c21940338292277a017cdb715e900b60038a310002240200ec405081618a200cc95d0a42047c0bf86b70d1625644aa8be510d621d41918acf10662544363803509b20454563852f0ac20424281881d0e321ab45ad86d68013002400bc2e1005e1b1c00c85f5002e103200cc02f0d8e031c4214017805e003c36186eb0d8e2abc0cd82dd018e101431481b904be005c09f400f955e031c2c74009801215fc16e80091b3e003446c83dd11610026016800f006636dc5578037005e031c24780090506007400c403385ba00ca01bc4bd1a75003e01780c7001e123c24584ad050600b41da8405027a04fc0a9811c805b0ddc55782bd0e2d003e16f800f139a2aba007c02f018e0b746db8aaf001e04fc12c82bb005a3352019c0a513ba254c19889ac80630b8c587402f8a3e2abc0dc850d0a420b7420685fb0576206c016c08315e9006608e813c801f0b7c00c82e105ba003c037837f02aa111200ec06b0019006617182e1018e006426a8ae48033160417080c705ba08c42c0848f0756005e2068031001f22040d34009880a16341da4005837e025c19040038a92059c0714001800200141824001870a000c0048e05000600244348017001e03bc00c899901ba00044e082150119006643486eb050a093436186c1064e141c30989b48013000c00b800f003a002400c817f006e0e2c45986eb0a360a140178d730d8a17f4429832307da229457686a1189601e200cc003001222cc00e8017001e000400c82150f4a2e0c429832307da2604350887710ea1f2c419838d051a00b44c140318a96044a016c8a50c420fd457e81dd04c609a4058804b1681006600b8003001200bc459800f00320c8c45289870dd2186c59c84eb0a46143c57680490c8621bc41786df02c62b343f486730d41006600188528013007400180170d6e11d40748b83003205940bf803113762314004832502c2258200cc01717060074001800f0002006410a8199006200b416f83eb0d4221dc43688750f961ca45438833071a0c5414a807d08c6137c01d840d07ea2502016c2df1251006600b8b83003a000c0078041003227044f68a13119e00b4097815700f600ca00ec003003a263c191896e806f051c4dd402f9166092c08f805100e232b200ec003002e2e0c00e817f13760c944b084df014e143c02b401d806e003c00b8003005e195400e808110ea20cc231800110ee1f2c1c682950e520c544368a8709be1a5c1c280e9008e02a401d88bd07ea268201dc8210bd2184c1538ce2805f018c00b401d8332253a00cc6e903361b04287860b006a0c946a54003802e00741bb831b0006006401e89988033000c0bf803b00ed000e01d8017003a0ddc18d830b001e000400c8bd9172e325401780bd042a00f4001803f066e1a7448d890310ee1ca404e80d101da193404940038002085405c8697000a241c4518979130202d406484f9012a0fb41c6831510d621dc43688751846300414a8729150e20cc0a68002807b))) (q (q (ReplayFast.packedGroup 6 0x7c5978027000a004c010c339002b0cf40018b22800b001400a801f165e009c1f94015800a00844294005804e007c59786ef00520ddc012852b0dc20054171809f0012001200ac6ef00520bb456d84af06ee00943708d610c8e15fc00a8c2502d500a6013801f165e26a413b801f165e04d4013c0270dde2e4c3608c3b00ad009e00f801b0dde2a22010c01f165e0c94001401391fe00045174005800a004a00fc2e91159000e1788003019a002c04682f70195006e0178a26800703240018697000e006c534800d01261dba00dc0030d2e001c1c280290065000e001800b810e0032001c00305c6031c484833f13521b041b78b928007008c373801b005a0314006801f05c612bc69f800b0006010200fc023003e1b9c00d802d001a06fc2bf8059018e1bbc01080270c76011c0678055011e01aa016c6a50915007e178802d00e60bdc018809d1602007c01a40318192034403b80cd00fa24943d3802d00e601dc066807500620202068c02d00e601dc066807500620344429808180ca0032018c0810061034619480c880ef0bc403b8001165d01de03b82f711fe0bdc17888eb05ae023406c407785ee1722017c02f13a900b634b80c9000e01dc17b802d00fa249c19f809d14d103261788b2e818701e400640778d2e01dc01b803280fb01f406380d0809b01345924035806a2c9205fc10116490076125801c801f092c00740b59a5e2c92056c0c9164900a60148b2480cb019459240a39af22c9204fc24b18e9025e0eb8b24812736dc592408b97662c92043cb4d1649020e3098b2480f308f4592406b84ce2c92030c625164901660ea8b2480570d2c015405588762c92028c2611649013606282d8806b1b04361808b0069009e18d8319004e06a404186e480930cec021c055164900f658c8b24807701e404f401781ae2c92008c5b90c66114422a844d10162a5c56780110076100c36c86d303de1a0c35680bf0b2e02b400b8cca807716e4319845108aa14dc29d80b480130024592403394aa001c4ea401b80362c92017c00111ed007e00080cc8037006c00f885301aa0ca4541401b803e006c429401f801a08f4420806480370bc44ee802f0665005e29c8058802314cc338400f801e2a5400b8ad9002e004405189d50146148401980928023012400d897300222c9c00b803d0075006e024803d0036005c59286ff003e00ee6828ac2803f1bfc0268a05115a14842ae804319721bfc2da82c110d621cc54b876b00a2007c2068ddb0a42212c4e289b9135e00ea024c017012e0d5c00b809713a900f600d8017055e018405183ab15b21bfc01e8c450152031c02488ac80a30cac4bf89871a12012e2da86330d621a840cf8bce8093376c56182e503b217f402682c110ee2ae44c18b251a1e0b5452a8a3512821a1429b829915a900f659283ab009201842908a05091e031c0068983065626f44d08bef06c2039c700401b997e005c01e8b2e802f273c00b8a2b0dfe16fa00bcb25002e289c4e7801b05ca266a00dc9cf0dda28c403586fb145a1bb4518893b16d221cc3b585c30532197c2fe86c70a1e07643cf400f801e033200bc6c30a1e148c1b58d6f144d003e1e58087165e376c00b80dd007a003c17f801b012e1e844c6401b8796030c290815b00a1003e597801701ba376c0438b2500962b0c2fe800f012e26344c385c10d4221cc3b5801a801f148400789888097037c0258983018e294447b82d712820704048404b8096260a06fca4f01bb14846984017965e00f40068b2f1bb6021c5928ac315b217f437f804d01ba00fc2e0869f189611443338299115a037c69b801681bf0b944a5409383b232e465740878a42028c0438cb913a9021e1578ad900f22b0c01b86288107057c04940338066020a042c001010900ee56786330b6a1b1c36185fd00e22ea432f853717922f3c043844d04de00ec0a580be81bb15fc52840db80f61b1a025c04b0019035e0088b1881ab36dc00640298c4200a2069ca550c2a34b4363402980521b1a068c075091503360668a26819f10142058626819b15fc4094083810629b2064c0c51699006e69b8a048033006400d40bf8032347205ec01908c102e600c80d4816b006455340b180323382056c0190fa1029e00c8740814b006438d409981762a82048c299166d023659780c1011a000440b81d5012223fc0758b4281230004060881703ae0602046c8e30002254a018c08301220034245808d09d2031406381530232068401882430ef1023604880990119027e6a3809e814701c404e40a1818a01ec245409f8d8610bc045840c813b01ec36140978a42003a028c19300a1004637f8010812b155438640938aaa13c2048c5730f3902362b8879c8117141c3ce40838a0a1e72040c5430f3901f628a879c80f7144c3ce40798dfa1e7203bc7050f3901d625f879c80e71bc43ce40718e021e72019c4bd0f39004637486fd0021006601b8a0c80230044597800714ce006419c833506460cdc4028d56805314742858cde803300445978007007e00a40168337124e2b643f1401180e200444ee803300321484285890d06da0d044a988350c750066008869700e209e2008c01117ee004434b82cf0292232c5ec8335066e0db4640850b0f5218ea008c33500e217bc00880010d2e00645188521066a32044b640198292) (ReplayFast.packedGroup 5 0x2ae44d086b713d2231c05d82d5000a00361728940800b02ec23a80e9172a072c0e28019014a30d45458165021e02ba001c00305ca2682001c9410d8200044c1803f13d2231c002802d0006003c63b8341065626f400580bb0d32026443b886d0d0e0b1c164878f150e01d420c89a100ae013c14c8b8700c6345c2ac400b91ee0b9c4d0400594a2001436083850002260c0018013003a0d0403b8059081a17dc03789a080071b0400089830146018420686c3004e1394196885317de2682000c00106ae2752000c00106760e14014806d05ad000600080670ff6000419f802480030e14000801b05c22682000c003001603145298001001a0084527802b005e007c4a0402f91ee05c45288215064e0d2c04589bc80570e14005802980d600a400d40278d821b0c2178083004d0086023803c801300e401a81031775000600080078012260a000ca53000200ac00383271379001e01d800114a600bc0038697070a008419d80330086012407280bf00aa01ec06d804d01062c04006807f081a05c43508079178e21dc3e5838d051a0144029806905160b7c4a0404994a600bc19d805f0d8e142c04040218676001c00083c114a600ec017800d010e02b40328b010a1605c436386a1042a017c43b89fd0e52008201dc00114a600ac1a5804906a226f2010c0c500422c02015c02f005201cc02e86c68003000400fc2df13410006529807d1602021443b87cb0076008c00f80010019007e4a08b0102fe02344de802b1a220a3414b805b003d00ae01589bc811b001c34b83850caa085402a834b06a212c44de403b810a21cc3b58941005e001c01d80db10fa293c2fe82a10cbe18cc0114085800e1a84016c02d004501f6042807d005e131406288c1000e1a5c1c2833b00e6122436186c70136182c02a4085805e1314050407d809a00ba02bc05717dd000600080cd064e00a4192808680ef2194597407594fa2a1c36d82d480a7047c02940738a422f5a035c0c117ad01662918bd680af04545eb40558d920252023c6e9060901063768304802b005405840118d22004201ac5c1186100ce28e80b480130c8c429833717ae0cd40044031827e2f5a017c085144d00b62de89408053031c5eb40279b4e2f5a007c335001d009604b8bd6801f0d040078bd6804302a406380b31815007e02a800c802f1a2c673401590e221e405e4013909e2c8a002c0050d2e007c5978007002a249c00983371645004e0028697003e2cbc00380150026249a00ac01f165e001434b800701a61a5c0038a690fc60052009c33b000500160098b2305ee0012009c037003e2cbc010801f165e294c19a8016800b)) (q (ReplayFast.packedGroup 3 0xb1c16484f5183d00164d0800d000a000c37d8a510002260c038804100162f944358acf0dfe293c0f889bd002e00fc67582c510e61dac43a877110ee1ca455c8a97070a27a4463887d00260b545ca81cb038a029c3ef80090046012c3198011077a1994103859c80132e5405387d7104e002460580b90752005420d8d368027000c1ca80011306002c05b80ab0152000c37d8a510dfe0014513807300e201045f2886b159e293c0f889bd002e00fc675887513d2231c01880450112029454581ab0ff5001600186fb14a200044c180710082002c5f2886b159e1bfc52781f1137a005c01f8ceb058a21b454388770e52) (q (ReplayFast.packedGroup 2 0x260c1a280011306000c52983430006294c000898303e21aaa001c00313aa000400340038002260c0018341000600044c1832d137a2684061806e8007268417280030df62944000898300e2010437f89a1000a0b9c47b8be510ee1e3c4368a4f13d2231c4a08c7710fa0244031800f007e02ec04c8a9f00ea) (ReplayFast.packedGroup 0 0xdc0018a530002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305422 : (runProg 6 (evenMask 217) (s2305422,get4 s2305422 0) p2305422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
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
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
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
  intro h27 h28 h30 h44 h50 h58 h64 h66 h73 h92 h113
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3708,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z966,Z4112,Z966,Z966⟩,(R u37 (R Z1888 u5 5) 37),Z2757⟩,⟨⟨(R u7 Z341 7),Z3876,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1165 71),(R Z2142 u58 58),(R u57 Z2922 57)⟩,⟨⟨(R u92 Z592 92),Z3959,(R u92 Z592 92),(R u92 Z592 92)⟩,(R u92 Z1441 92),Z2353,Z3306⟩,⟨⟨Z778,Z4027,Z778,Z778⟩,Z1603,(R u121 (R u113 Z2525 113) 121),Z3503⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3752,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u92 Z998 92),Z4131,(R u92 Z998 92),(R u92 Z998 92)⟩,(R u37 Z1915 37),Z2797⟩,⟨⟨(R u1 Z398 1),Z3902,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1200,(R Z2218 u105 105),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u30 Z664 30),Z3976,(R u30 Z664 30),(R u30 Z664 30)⟩,(R (R Z1499 u89 89) u125 125),Z2374,Z3331⟩,⟨⟨Z805,(R (R Z4044 u27 27) u50 50),Z805,Z805⟩,Z1723,(R u113 Z2621 113),Z3563⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3801,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1058,(R Z4147 u50 50),Z1058,Z1058⟩,(R u101 (R u71 Z1988 71) 101),Z2832⟩,⟨⟨Z478,Z3924,Z478,Z478⟩,Z1226,Z2262,(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨⟨Z705,(R Z3993 u50 50),Z705,Z705⟩,(R u30 Z1517 30),Z2409,Z3390⟩,⟨⟨Z864,Z4061,Z864,Z864⟩,Z1791,Z2664,Z3614⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3831,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1123 u94 94),Z4163,(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2055,Z2882⟩,⟨⟨Z529,Z3940,Z529,Z529⟩,(R u92 Z1423 92),Z2299,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u71 Z749 71),Z4010,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1580,(R (R Z2458 u44 44) u64 64),Z3445⟩,⟨⟨Z908,Z4082,Z908,Z908⟩,Z1846,Z2690,Z3654⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3715,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z973,Z4118,Z973,Z973⟩,(R u101 Z1895 101),(R Z2778 u50 50)⟩,⟨⟨Z360,Z3882,Z360,Z360⟩,(R u71 Z1175 71),(R Z2165 u105 105),(R (R u57 (R Z2929 u49 49) 57) u58 58)⟩,⟨⟨(R Z620 u5 5),(R Z3963 u27 27),(R Z620 u5 5),(R Z620 u5 5)⟩,(R u92 Z1446 92),Z2359,Z3312⟩,⟨⟨Z785,Z4031,Z785,Z785⟩,(R u30 Z1609 30),(R u113 Z2568 113),Z3510⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3757,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1024,Z4135,Z1024,Z1024⟩,(R u101 Z1936 101),Z2802⟩,⟨⟨Z440,(R Z3906 u27 27),Z440,Z440⟩,Z1205,(R (R Z2222 u105 105) u123 123),(R u57 Z3106 57)⟩,⟨⟨Z679,Z3980,Z679,Z679⟩,(R u30 Z1504 30),Z2378,Z3339⟩,⟨⟨Z810,(R Z4048 u27 27),Z810,Z810⟩,(R Z1737 u50 50),(R u113 Z2632 113),Z3569⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3816,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R Z1075 u69 69),Z4151,(R Z1075 u69 69),(R Z1075 u69 69)⟩,Z2011,Z2843⟩,⟨⟨(R (R Z487 u66 66) u73 73),(R Z3928 u50 50),(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,(R u57 Z1245 57),Z2267,Z3211⟩,⟨⟨(R u7 Z716 7),Z3997,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u30 Z1526 30),Z2420,Z3424⟩,⟨⟨Z876,Z4067,Z876,Z876⟩,(R Z1817 u97 97),(R Z2671 u50 50),Z3618⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3854,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1128 u94 94),Z4167,(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2059,Z2886⟩,⟨⟨Z546,Z3944,Z546,Z546⟩,(R u92 Z1427 92),(R (R Z2325 u105 105) u125 125),Z3292⟩,⟨⟨Z764,Z4014,Z764,Z764⟩,Z1584,Z2468,Z3458⟩,⟨⟨Z917,(R Z4091 u50 50),Z917,Z917⟩,Z1865,Z2700,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3722,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z982,Z4122,Z982,Z982⟩,(R u37 Z1906 37),Z2786⟩,⟨⟨(R u71 Z365 71),Z3886,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1187,(R Z2169 u122 122),(R u57 Z3010 57)⟩,⟨⟨Z628,Z3968,Z628,Z628⟩,(R u30 Z1451 30),Z2366,Z3318⟩,⟨⟨Z795,(R Z4035 u27 27),Z795,Z795⟩,(R u92 Z1639 92),(R Z2593 u122 122),Z3519⟩⟩,⟨⟨⟨Z156,Z3761,Z156,Z156⟩,⟨Z1041,Z4139,Z1041,Z1041⟩,(R u101 Z1940 101),Z2810⟩,⟨⟨Z451,Z3910,Z451,Z451⟩,Z1212,Z2253,(R u57 Z3118 57)⟩,⟨⟨Z687,Z3984,Z687,Z687⟩,(R u30 Z1509 30),Z2383,Z3359⟩,⟨⟨(R u1 Z823 1),Z4053,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1755,(R Z2645 u123 123),Z3599⟩⟩,⟨⟨⟨Z293,Z3823,Z293,Z293⟩,⟨(R u30 Z1091 30),(R Z4155 u50 50),(R u30 Z1091 30),(R u30 Z1091 30)⟩,Z2028,Z2856⟩,⟨⟨Z493,Z3932,Z493,Z493⟩,(R u30 Z1293 30),Z2272,Z3231⟩,⟨⟨Z728,Z4001,Z728,Z728⟩,Z1557,Z2432,Z3432⟩,⟨⟨Z891,Z4071,Z891,Z891⟩,Z1825,Z2679,Z3633⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3861,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1139 7),(R u57 Z2076 57),Z2906⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z3950,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R u92 Z1433 92),Z2335,Z3296⟩,⟨⟨Z770,Z4018,Z770,Z770⟩,Z1589,Z2482,Z3479⟩,⟨⟨(R Z942 u27 27),Z4099,(R Z942 u27 27),(R Z942 u27 27)⟩,Z1869,(R Z2722 u49 49),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3742,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z992 u28 28),Z4127,(R Z992 u28 28),(R Z992 u28 28)⟩,(R u37 Z1910 37),Z2793⟩,⟨⟨(R u71 Z369 71),Z3898,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1195,(R Z2193 u44 44),(R (R (R Z3073 u44 44) u58 58) u64 64)⟩,⟨⟨(R (R Z646 u69 69) u73 73),Z3972,(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2370,Z3324⟩,⟨⟨Z799,(R Z4040 u27 27),Z799,Z799⟩,(R u37 (R u1 Z1666 1) 37),(R Z2616 u49 49),Z3534⟩⟩,⟨⟨⟨Z161,Z3784,Z161,Z161⟩,⟨Z1050,Z4143,Z1050,Z1050⟩,(R u37 (R u7 Z1962 7) 37),Z2817⟩,⟨⟨Z455,Z3920,Z455,Z455⟩,Z1221,Z2258,(R u30 Z3178 30)⟩,⟨⟨(R Z701 u94 94),Z3989,(R Z701 u94 94),(R Z701 u94 94)⟩,(R u30 Z1513 30),Z2389,Z3384⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4057,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,Z1765,Z2654,Z3608⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3827,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1108,Z4159,Z1108,Z1108⟩,Z2034,Z2869⟩,⟨⟨(R Z514 u27 27),Z3936,(R Z514 u27 27),(R Z514 u27 27)⟩,(R u92 Z1373 92),Z2276,(R Z3235 u64 64)⟩,⟨⟨(R u71 Z740 71),Z4006,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1569,Z2439,Z3437⟩,⟨⟨Z899,Z4075,Z899,Z899⟩,(R Z1840 u44 44),Z2686,Z3644⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3866,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u7 Z1149 7),Z2135,Z2910⟩,⟨⟨Z576,Z3955,Z576,Z576⟩,(R u92 Z1437 92),Z2342,Z3302⟩,⟨⟨Z774,Z4023,Z774,Z774⟩,Z1594,Z2487,Z3489⟩,⟨⟨Z954,(R Z4108 u50 50),Z954,Z954⟩,(R u37 Z1875 37),(R u101 Z2742 101),Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3710,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z969,Z4113,Z969,Z969⟩,(R u101 Z1889 101),Z2767⟩,⟨⟨(R u7 Z342 7),Z3878,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1167 71),(R (R Z2143 u44 44) u58 58),(R u57 Z2924 57)⟩,⟨⟨Z594,Z3960,Z594,Z594⟩,(R u92 Z1443 92),Z2354,Z3307⟩,⟨⟨Z779,(R Z4028 u50 50),Z779,Z779⟩,Z1604,(R u121 (R u113 Z2529 113) 121),Z3505⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3753,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u92 Z1001 92),Z4132,(R u92 Z1001 92),(R u92 Z1001 92)⟩,Z1931,Z2798⟩,⟨⟨(R u1 Z401 1),Z3903,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1201,(R (R Z2219 u105 105) u123 123),(R u92 Z3096 92)⟩,⟨⟨(R u30 Z668 30),Z3977,(R u30 Z668 30),(R u30 Z668 30)⟩,(R u30 Z1501 30),Z2375,Z3333⟩,⟨⟨Z807,(R Z4045 u27 27),Z807,Z807⟩,Z1727,(R u113 Z2623 113),Z3564⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3803,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1060,Z4148,Z1060,Z1060⟩,(R u101 (R u71 Z1997 71) 101),Z2834⟩,⟨⟨Z479,Z3925,Z479,Z479⟩,Z1228,Z2263,(R (R (R Z3207 u94 94) u122 122) u125 125)⟩,⟨⟨(R u7 Z710 7),Z3994,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u30 Z1518 30),Z2411,Z3397⟩,⟨⟨Z865,Z4063,Z865,Z865⟩,Z1799,Z2665,Z3615⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3832,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨(R Z1124 u94 94),Z4164,(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2056,(R Z2883 u64 64)⟩,⟨⟨Z538,Z3941,Z538,Z538⟩,(R u92 Z1424 92),(R u101 Z2304 101),(R Z3262 u123 123)⟩,⟨⟨(R u71 Z751 71),(R Z4011 u50 50),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1581,(R (R Z2460 u44 44) u64 64),Z3446⟩,⟨⟨(R Z911 u66 66),Z4085,(R Z911 u66 66),(R Z911 u66 66)⟩,Z1848,Z2692,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3716,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z976,Z4119,Z976,Z976⟩,(R u101 Z1901 101),Z2781⟩,⟨⟨(R u71 Z361 71),Z3883,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1177,(R (R Z2166 u105 105) u122 122),(R u57 Z3000 57)⟩,⟨⟨(R Z621 u5 5),Z3964,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1447,Z2361,Z3313⟩,⟨⟨Z787,Z4032,Z787,Z787⟩,(R u30 Z1620 30),(R u113 Z2570 113),Z3512⟩⟩,⟨⟨⟨Z141,Z3758,Z141,Z141⟩,⟨Z1028,Z4136,Z1028,Z1028⟩,(R u101 Z1937 101),Z2806⟩,⟨⟨Z443,Z3907,Z443,Z443⟩,Z1206,Z2250,(R u57 Z3110 57)⟩,⟨⟨Z682,Z3981,Z682,Z682⟩,(R u30 Z1505 30),Z2380,Z3351⟩,⟨⟨Z811,(R Z4049 u27 27),Z811,Z811⟩,Z1749,(R u113 Z2633 113),Z3570⟩⟩,⟨⟨⟨Z287,Z3818,Z287,Z287⟩,⟨Z1076,Z4152,Z1076,Z1076⟩,Z2022,Z2850⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z3929,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,(R u57 Z1253 57),Z2268,Z3225⟩,⟨⟨(R u7 Z722 7),Z3998,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1553,Z2424,Z3425⟩,⟨⟨Z878,Z4068,Z878,Z878⟩,Z1818,Z2674,Z3619⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3858,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1129,(R u57 Z2067 57),Z2896⟩,⟨⟨Z547,Z3945,Z547,Z547⟩,(R u92 Z1428 92),Z2329,Z3293⟩,⟨⟨Z765,Z4015,Z765,Z765⟩,Z1585,Z2471,Z3460⟩,⟨⟨Z918,Z4093,Z918,Z918⟩,Z1866,(R u37 Z2703 37),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3733,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z986,Z4124,Z986,Z986⟩,(R u37 Z1907 37),Z2788⟩,⟨⟨(R u71 Z366 71),Z3895,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1189,Z2170,(R u57 Z3011 57)⟩,⟨⟨Z629,Z3969,Z629,Z629⟩,Z1473,Z2367,Z3319⟩,⟨⟨Z796,(R Z4036 u27 27),Z796,Z796⟩,(R u92 Z1650 92),Z2594,Z3521⟩⟩,⟨⟨⟨Z158,Z3762,Z158,Z158⟩,⟨(R Z1044 u5 5),Z4140,(R Z1044 u5 5),(R Z1044 u5 5)⟩,(R u101 Z1941 101),Z2811⟩,⟨⟨Z452,Z3916,Z452,Z452⟩,Z1217,Z2254,(R u57 Z3123 57)⟩,⟨⟨Z689,Z3985,Z689,Z689⟩,(R u30 Z1510 30),Z2385,Z3372⟩,⟨⟨(R Z833 u49 49),Z4054,(R Z833 u49 49),(R Z833 u49 49)⟩,(R (R Z1760 u66 66) u97 97),Z2647,Z3602⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3824,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u30 Z1094 30),(R Z4156 u50 50),(R u30 Z1094 30),(R u30 Z1094 30)⟩,Z2029,Z2858⟩,⟨⟨Z494,Z3933,Z494,Z494⟩,(R u30 Z1305 30),Z2273,(R Z3232 u64 64)⟩,⟨⟨(R u71 Z733 71),Z4002,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1562,Z2433,Z3433⟩,⟨⟨Z892,Z4072,Z892,Z892⟩,Z1831,Z2681,Z3635⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3862,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1145 7),(R u57 Z2080 57),Z2907⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z3951,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R u92 Z1434 92),Z2336,Z3299⟩,⟨⟨Z771,Z4019,Z771,Z771⟩,Z1590,Z2484,Z3483⟩,⟨⟨(R Z943 u27 27),Z4105,(R Z943 u27 27),(R Z943 u27 27)⟩,Z1870,(R u101 Z2729 101),Z3675⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3743,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z994 u28 28),Z4128,(R Z994 u28 28),(R Z994 u28 28)⟩,(R u37 Z1911 37),Z2794⟩,⟨⟨(R u71 Z370 71),Z3899,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1196,(R Z2194 u44 44),(R (R (R Z3074 u28 28) u58 58) u64 64)⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z3973,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2371,Z3325⟩,⟨⟨Z800,(R Z4041 u27 27),Z800,Z800⟩,(R u37 (R u1 Z1672 1) 37),(R Z2618 u49 49),Z3540⟩⟩,⟨⟨⟨Z164,Z3787,Z164,Z164⟩,⟨Z1051,Z4144,Z1051,Z1051⟩,(R u37 (R u7 Z1971 7) 37),Z2821⟩,⟨⟨Z456,Z3921,Z456,Z456⟩,Z1222,Z2259,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R Z702 u94 94),Z3990,(R Z702 u94 94),(R Z702 u94 94)⟩,(R u30 Z1514 30),Z2392,Z3385⟩,⟨⟨(R u65 Z849 65),Z4058,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1773,Z2655,Z3610⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3828,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1109,Z4160,Z1109,Z1109⟩,Z2051,Z2875⟩,⟨⟨(R Z518 u27 27),Z3937,(R Z518 u27 27),(R Z518 u27 27)⟩,(R (R Z1393 u89 89) u123 123),(R u37 Z2278 37),(R Z3236 u64 64)⟩,⟨⟨(R u71 Z742 71),Z4007,(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z1574 u27 27),Z2444,Z3439⟩,⟨⟨Z901,Z4076,Z901,Z901⟩,(R Z1842 u44 44),Z2687,Z3645⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3868,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1151,(R (R Z2138 u44 44) u58 58),Z2911⟩,⟨⟨(R u92 Z586 92),Z3956,(R u92 Z586 92),(R u92 Z586 92)⟩,(R u92 Z1438 92),Z2343,Z3303⟩,⟨⟨Z775,Z4024,Z775,Z775⟩,Z1595,(R u121 (R u113 Z2516 113) 121),Z3491⟩,⟨⟨Z958,Z4109,Z958,Z958⟩,(R u37 Z1876 37),(R u113 (R u101 Z2745 101) 113),Z3692⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3712,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z970,Z4114,Z970,Z970⟩,(R u101 Z1891 101),Z2769⟩,⟨⟨(R u7 Z343 7),Z3880,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1169 71),Z2154,(R u57 Z2925 57)⟩,⟨⟨Z599,Z3961,Z599,Z599⟩,(R u92 Z1444 92),Z2356,Z3309⟩,⟨⟨Z780,Z4029,Z780,Z780⟩,Z1606,(R u121 (R u113 Z2532 113) 121),Z3508⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3754,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1019,Z4133,Z1019,Z1019⟩,(R u101 Z1933 101),Z2799⟩,⟨⟨(R u1 Z402 1),Z3904,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1202,(R (R Z2220 u105 105) u123 123),(R u92 Z3097 92)⟩,⟨⟨(R u30 Z671 30),Z3978,(R u30 Z671 30),(R u30 Z671 30)⟩,(R u30 Z1502 30),Z2376,Z3335⟩,⟨⟨Z808,(R Z4046 u27 27),Z808,Z808⟩,Z1730,(R u113 Z2624 113),Z3566⟩⟩,⟨⟨⟨Z247,Z3810,Z247,Z247⟩,⟨Z1067,Z4149,Z1067,Z1067⟩,(R u101 (R u71 Z1999 71) 101),Z2837⟩,⟨⟨Z482,Z3926,Z482,Z482⟩,(R u57 Z1242 57),Z2264,(R (R Z3208 u94 94) u125 125)⟩,⟨⟨(R u7 Z713 7),Z3995,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u30 Z1519 30),Z2414,Z3403⟩,⟨⟨Z866,Z4064,Z866,Z866⟩,(R Z1813 u97 97),Z2666,Z3616⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3833,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1126 u94 94),Z4165,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2057,(R Z2884 u64 64)⟩,⟨⟨(R Z540 u73 73),Z3942,(R Z540 u73 73),(R Z540 u73 73)⟩,(R u92 Z1425 92),(R u101 Z2311 101),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z758,Z4012,Z758,Z758⟩,Z1582,(R (R Z2461 u44 44) u64 64),Z3449⟩,⟨⟨(R Z913 u66 66),Z4087,(R Z913 u66 66),(R Z913 u66 66)⟩,Z1851,Z2693,Z3658⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z3718,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,⟨Z977,(R Z4120 u50 50),Z977,Z977⟩,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2783⟩,⟨⟨(R u71 Z362 71),Z3884,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1182,(R (R Z2167 u105 105) u122 122),(R u57 Z3001 57)⟩,⟨⟨(R Z624 u5 5),Z3965,(R Z624 u5 5),(R Z624 u5 5)⟩,(R u30 Z1448 30),Z2362,Z3315⟩,⟨⟨Z788,Z4033,Z788,Z788⟩,(R (R Z1631 u28 28) u64 64),(R u113 Z2577 113),Z3514⟩⟩,⟨⟨⟨Z152,Z3759,Z152,Z152⟩,⟨Z1030,Z4137,Z1030,Z1030⟩,(R u101 Z1938 101),Z2807⟩,⟨⟨Z444,Z3908,Z444,Z444⟩,Z1209,Z2251,(R u57 Z3116 57)⟩,⟨⟨Z683,(R Z3982 u27 27),Z683,Z683⟩,(R u30 Z1506 30),Z2381,Z3352⟩,⟨⟨(R u1 Z814 1),Z4050,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1750,(R u113 Z2636 113),Z3589⟩⟩,⟨⟨⟨Z288,Z3820,Z288,Z288⟩,⟨(R u30 Z1087 30),(R Z4153 u50 50),(R u30 Z1087 30),(R u30 Z1087 30)⟩,Z2025,Z2853⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z3930,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,(R u57 Z1254 57),Z2270,Z3229⟩,⟨⟨(R u7 Z723 7),Z3999,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1555,Z2427,Z3427⟩,⟨⟨(R Z887 u50 50),Z4069,(R Z887 u50 50),(R Z887 u50 50)⟩,Z1819,Z2675,Z3620⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3859,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1135 7),(R u57 Z2070 57),Z2899⟩,⟨⟨Z557,Z3946,Z557,Z557⟩,(R u92 Z1429 92),Z2330,Z3294⟩,⟨⟨Z768,Z4016,Z768,Z768⟩,Z1586,Z2473,Z3469⟩,⟨⟨Z921,Z4095,Z921,Z921⟩,Z1867,(R u37 Z2710 37),Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3735,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z989,Z4125,Z989,Z989⟩,(R u37 Z1908 37),Z2790⟩,⟨⟨(R u71 Z367 71),Z3896,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1191,Z2188,(R u57 Z3013 57)⟩,⟨⟨Z635,Z3970,Z635,Z635⟩,Z1487,Z2368,Z3321⟩,⟨⟨Z797,(R Z4038 u27 27),Z797,Z797⟩,(R u92 Z1651 92),Z2613,Z3524⟩⟩,⟨⟨⟨Z159,Z3763,Z159,Z159⟩,⟨(R Z1047 u5 5),(R Z4141 u50 50),(R Z1047 u5 5),(R Z1047 u5 5)⟩,Z1957,Z2813⟩,⟨⟨Z453,Z3918,Z453,Z453⟩,Z1219,Z2255,(R u57 Z3124 57)⟩,⟨⟨Z696,Z3987,Z696,Z696⟩,(R u30 Z1511 30),Z2386,Z3380⟩,⟨⟨(R u65 Z840 65),Z4055,(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R Z1761 u66 66) u97 97),Z2652,Z3603⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3825,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1099,(R Z4157 u50 50),Z1099,Z1099⟩,Z2031,Z2859⟩,⟨⟨Z497,Z3934,Z497,Z497⟩,(R (R Z1312 u28 28) u58 58),Z2274,(R Z3233 u64 64)⟩,⟨⟨(R u71 Z736 71),Z4003,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1563,Z2435,Z3434⟩,⟨⟨Z895,(R Z4073 u50 50),Z895,Z895⟩,Z1837,Z2684,Z3637⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3863,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1146 7),Z2117,Z2908⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z3953,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R u92 Z1435 92),Z2340,Z3300⟩,⟨⟨Z772,Z4020,Z772,Z772⟩,Z1591,Z2485,Z3486⟩,⟨⟨Z948,Z4106,Z948,Z948⟩,(R u37 Z1873 37),(R u113 (R u101 Z2732 101) 113),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3746,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z995 u28 28),Z4129,(R Z995 u28 28),(R Z995 u28 28)⟩,(R u37 Z1912 37),Z2795⟩,⟨⟨Z386,Z3900,Z386,Z386⟩,Z1197,(R Z2195 u44 44),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R (R Z651 u69 69) u73 73),(R Z3974 u50 50),(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,(R (R Z1497 u94 94) u125 125),Z2372,Z3327⟩,⟨⟨Z803,(R Z4042 u27 27),Z803,Z803⟩,(R u37 (R u1 Z1677 1) 37),Z2619,Z3545⟩⟩,⟨⟨⟨Z185,Z3791,Z185,Z185⟩,⟨Z1054,Z4145,Z1054,Z1054⟩,(R u37 (R u7 Z1973 7) 37),Z2824⟩,⟨⟨Z459,Z3922,Z459,Z459⟩,Z1223,Z2260,Z3198⟩,⟨⟨(R Z703 u94 94),Z3991,(R Z703 u94 94),(R Z703 u94 94)⟩,(R u30 Z1515 30),Z2404,Z3386⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4059 u50 50),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,Z1787,Z2656,Z3611⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3829,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1112,Z4161,Z1112,Z1112⟩,Z2052,(R Z2880 u64 64)⟩,⟨⟨(R Z519 u27 27),Z3938,(R Z519 u27 27),(R Z519 u27 27)⟩,(R u92 Z1421 92),(R u37 Z2285 37),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u71 Z745 71),Z4008,(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z1578 u27 27),Z2450,Z3441⟩,⟨⟨Z903,Z4077,Z903,Z903⟩,(R Z1843 u44 44),Z2688,Z3647⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3874,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1158 71),(R (R Z2140 u44 44) u58 58),(R u57 Z2919 57)⟩,⟨⟨(R u92 Z588 92),Z3957,(R u92 Z588 92),(R u92 Z588 92)⟩,(R u92 Z1439 92),Z2346,Z3304⟩,⟨⟨Z776,Z4025,Z776,Z776⟩,Z1597,(R u121 (R u113 Z2519 113) 121),Z3500⟩,⟨⟨Z961,Z4110,Z961,Z961⟩,(R u37 Z1882 37),Z2753,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3713,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z971,Z4115,Z971,Z971⟩,(R u101 Z1892 101),(R Z2776 u50 50)⟩,⟨⟨(R u7 Z344 7),Z3881,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1171 71),(R (R Z2164 u105 105) u122 122),(R u57 Z2928 57)⟩,⟨⟨Z609,Z3962,Z609,Z609⟩,(R u92 Z1445 92),Z2358,Z3310⟩,⟨⟨Z782,Z4030,Z782,Z782⟩,(R u30 Z1608 30),(R u113 (R Z2537 u97 97) 113),Z3509⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3756,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1023,(R Z4134 u50 50),Z1023,Z1023⟩,(R u101 Z1934 101),Z2800⟩,⟨⟨Z410,(R Z3905 u27 27),Z410,Z410⟩,Z1203,(R Z2221 u123 123),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z674,Z3979,Z674,Z674⟩,(R u30 Z1503 30),Z2377,Z3337⟩,⟨⟨Z809,(R Z4047 u27 27),Z809,Z809⟩,(R Z1735 u50 50),Z2626,Z3568⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3811,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R Z1072 u69 69),Z4150,(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R u101 (R u71 Z2000 71) 101),Z2841⟩,⟨⟨Z485,(R Z3927 u50 50),Z485,Z485⟩,(R u57 Z1244 57),Z2266,(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨⟨(R u7 Z714 7),Z3996,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u30 Z1525 30),Z2418,Z3422⟩,⟨⟨Z875,Z4065,Z875,Z875⟩,(R Z1814 u97 97),Z2667,Z3617⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3835,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1127 u94 94),Z4166,(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2058,(R Z2885 u64 64)⟩,⟨⟨(R Z541 u73 73),(R Z3943 u27 27),(R Z541 u73 73),(R Z541 u73 73)⟩,(R u92 Z1426 92),(R u101 Z2317 101),Z3291⟩,⟨⟨Z761,Z4013,Z761,Z761⟩,Z1583,Z2464,Z3452⟩,⟨⟨(R Z914 u66 66),Z4089,(R Z914 u66 66),(R Z914 u66 66)⟩,Z1854,Z2696,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3719,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z980,(R Z4121 u50 50),Z980,Z980⟩,Z1905,Z2784⟩,⟨⟨(R u71 Z363 71),Z3885,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1184,(R (R Z2168 u105 105) u122 122),(R u57 Z3002 57)⟩,⟨⟨(R Z625 u5 5),Z3966,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u30 Z1450 30),Z2365,Z3317⟩,⟨⟨Z794,(R Z4034 u27 27),Z794,Z794⟩,(R u92 Z1637 92),Z2586,Z3515⟩⟩,⟨⟨⟨Z155,Z3760,Z155,Z155⟩,⟨Z1032,Z4138,Z1032,Z1032⟩,(R u101 Z1939 101),Z2808⟩,⟨⟨Z450,Z3909,Z450,Z450⟩,Z1210,Z2252,(R u57 Z3117 57)⟩,⟨⟨Z685,Z3983,Z685,Z685⟩,(R u30 Z1507 30),Z2382,Z3353⟩,⟨⟨(R u1 Z817 1),Z4051,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1752,Z2639,Z3598⟩⟩,⟨⟨⟨Z289,Z3821,Z289,Z289⟩,⟨(R u30 Z1090 30),(R Z4154 u50 50),(R u30 Z1090 30),(R u30 Z1090 30)⟩,Z2026,Z2855⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z3931,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,Z1288,Z2271,Z3230⟩,⟨⟨(R u7 Z725 7),(R Z4000 u27 27),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1556,Z2430,Z3430⟩,⟨⟨(R Z889 u50 50),Z4070,(R Z889 u50 50),(R Z889 u50 50)⟩,Z1822,Z2678,Z3632⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3860,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1137 7),(R u57 Z2074 57),Z2903⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z3949,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R u92 Z1430 92),Z2332,Z3295⟩,⟨⟨Z769,(R Z4017 u27 27),Z769,Z769⟩,Z1588,Z2474,Z3471⟩,⟨⟨Z924,Z4097,Z924,Z924⟩,Z1868,(R u37 Z2716 37),Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3737,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z991 u28 28),Z4126,(R Z991 u28 28),(R Z991 u28 28)⟩,(R u37 Z1909 37),Z2792⟩,⟨⟨(R u71 Z368 71),Z3897,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1193,(R Z2191 u44 44),Z3052⟩,⟨⟨Z641,Z3971,Z641,Z641⟩,(R (R Z1494 u89 89) u94 94),Z2369,Z3322⟩,⟨⟨Z798,(R Z4039 u27 27),Z798,Z798⟩,(R Z1656 u94 94),(R Z2615 u49 49),Z3528⟩⟩,⟨⟨⟨Z160,Z3764,Z160,Z160⟩,⟨(R Z1049 u5 5),Z4142,(R Z1049 u5 5),(R Z1049 u5 5)⟩,Z1958,Z2815⟩,⟨⟨Z454,Z3919,Z454,Z454⟩,Z1220,Z2257,Z3158⟩,⟨⟨(R Z699 u94 94),Z3988,(R Z699 u94 94),(R Z699 u94 94)⟩,(R u30 Z1512 30),Z2388,Z3382⟩,⟨⟨(R u65 Z843 65),Z4056,(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R Z1763 u66 66) u97 97),Z2653,Z3604⟩⟩,⟨⟨⟨(R u7 Z303 7),Z3826,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1106,Z4158,Z1106,Z1106⟩,Z2033,Z2862⟩,⟨⟨Z500,Z3935,Z500,Z500⟩,(R (R (R Z1339 u89 89) u94 94) u122 122),Z2275,(R Z3234 u64 64)⟩,⟨⟨(R u71 Z739 71),Z4005,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1568,Z2437,Z3436⟩,⟨⟨Z897,Z4074,Z897,Z897⟩,(R Z1839 u44 44),Z2685,Z3641⟩⟩,⟨⟨⟨Z334,Z3864,Z334,Z334⟩,(R u7 Z1148 7),Z2124,Z2909⟩,⟨⟨(R u92 Z575 92),(R Z3954 u50 50),(R u92 Z575 92),(R u92 Z575 92)⟩,(R u92 Z1436 92),Z2341,Z3301⟩,⟨⟨Z773,Z4022,Z773,Z773⟩,Z1592,Z2486,Z3488⟩,⟨⟨Z952,Z4107,Z952,Z952⟩,(R u37 Z1874 37),(R u101 Z2736 101),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3750,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z996 u28 28),Z4130,(R Z996 u28 28),(R Z996 u28 28)⟩,(R u37 Z1913 37),Z2796⟩,⟨⟨(R u1 Z389 1),Z3901,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1199,(R (R Z2217 u105 105) u123 123),(R (R (R Z3076 u28 28) u44 44) u58 58)⟩,⟨⟨Z652,Z3975,Z652,Z652⟩,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2373,Z3328⟩,⟨⟨Z804,(R Z4043 u27 27),Z804,Z804⟩,Z1712,(R Z2620 u49 49),Z3550⟩⟩,⟨⟨⟨Z186,Z3795,Z186,Z186⟩,⟨Z1056,Z4146,Z1056,Z1056⟩,(R u37 (R u7 Z1974 7) 37),Z2829⟩,⟨⟨Z460,Z3923,Z460,Z460⟩,Z1224,Z2261,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R Z704 u94 94),Z3992,(R Z704 u94 94),(R Z704 u94 94)⟩,(R u30 Z1516 30),Z2408,Z3388⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4060,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,Z1788,Z2657,Z3613⟩⟩,⟨⟨⟨(R u7 Z311 7),Z3830,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1121,Z4162,Z1121,Z1121⟩,Z2054,(R Z2881 u64 64)⟩,⟨⟨Z525,Z3939,Z525,Z525⟩,(R u92 Z1422 92),(R u37 Z2291 37),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u71 Z746 71),Z4009,(R u71 Z746 71),(R u71 Z746 71)⟩,(R Z1579 u27 27),(R (R Z2456 u44 44) u64 64),Z3443⟩,⟨⟨Z905,Z4078,Z905,Z905⟩,(R Z1844 u44 44),Z2689,Z3651⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3875,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1163 71),(R (R Z2141 u44 44) u58 58),(R u57 Z2921 57)⟩,⟨⟨(R u92 Z591 92),Z3958,(R u92 Z591 92),(R u92 Z591 92)⟩,(R u92 Z1440 92),Z2347,Z3305⟩,⟨⟨Z777,Z4026,Z777,Z777⟩,Z1598,(R u121 (R u113 Z2523 113) 121),Z3501⟩,⟨⟨Z964,Z4111,Z964,Z964⟩,(R u37 Z1885 37),Z2755,Z3707⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305422 ok2305422)
