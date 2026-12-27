import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2042415 : Store4 := (node (node (node (node (node (lf 1161964990027055108) (lf 6913040483) (lf 15033171992) (lf 1161964990027055108)) (node (lf 7449600047) (lf 140203773452463) (lf 14362001487) (lf 7449600047)) (node (lf 140200686117023) (lf 9445881521099197104318) (lf 140200686117023) (lf 140200686117023)) (node (lf 1712209) (lf 3211615) (lf 1712209) (lf 1712209))) (node (node (lf 2214731789) (lf 9076870068535266394278) (lf 15435874332) (lf 2214731789)) (node (lf 16174817457) (lf 9445818463007429755056) (lf 139652339056726) (lf 16174817457)) (node (lf 565315) (lf 3350935) (lf 565315) (lf 565315)) (node (lf 1531274456545771588) (lf 3457383) (lf 1531274456545771588) (lf 1531274456545771588))) (node (node (lf 1261038683667218440) (lf 136905372803273) (lf 16643981356) (lf 1261038683667218440)) (node (lf 135252682399910) (lf 17114783927) (lf 135252682399910) (lf 135252682399910)) (node (lf 126457663258823) (lf 3506487) (lf 126457663258823) (lf 126457663258823)) (node (lf 136904298930377) (lf 3424633) (lf 136904298930377) (lf 136904298930377))) (node (node (lf 53330676293657) (lf 7584194605) (lf 12885590080) (lf 53330676293657)) (node (lf 368669) (lf 8523833403) (lf 368669) (lf 368669)) (node (lf 5436448837) (lf 3342667) (lf 5436448837) (lf 5436448837)) (node (lf 69825498701911) (lf 3441023) (lf 69825498701911) (lf 69825498701911)))) (node (node (node (lf 1122313) (lf 13134568226422340206660) (lf 17046683672) (lf 1122313)) (node (lf 12819226795) (lf 62129856946281) (lf 17046683727) (lf 12819226795)) (node (lf 140200551833775) (lf 141304358969537) (lf 140200551833775) (lf 140200551833775)) (node (lf 53331750363153) (lf 3408225) (lf 53331750363153) (lf 53331750363153))) (node (node (lf 3288604689) (lf 57731273498697) (lf 12214255660) (lf 3288604689)) (node (lf 3691405347) (lf 811091) (lf 139653010145376) (lf 3691405347)) (node (lf 1613893) (lf 3547567) (lf 1613893) (lf 1613893)) (node (lf 1761367) (lf 3211631) (lf 1761367) (lf 1761367))) (node (node (lf 4228128799) (lf 7449976939) (lf 109963377180726) (lf 4228128799)) (node (lf 66524279136281) (lf 2039929) (lf 66524279136281) (lf 66524279136281)) (node (lf 12101532530700077023300) (lf 3350935) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1810525) (lf 3539321) (lf 1810525) (lf 1810525))) (node (node (lf 123708011454609) (lf 15906717900) (lf 126456722931776) (lf 123708011454609)) (node (lf 34638576148511) (lf 16846250171) (lf 34638576148511) (lf 34638576148511)) (node (lf 14027432133) (lf 3391829) (lf 14027432133) (lf 14027432133)) (node (lf 140202833862815) (lf 360455) (lf 140202833862815) (lf 140202833862815)))) (node (node (node (lf 647185) (lf 1892455) (lf 12885426204) (lf 647185)) (node (lf 16040583343) (lf 62129722695761) (lf 819284) (lf 16040583343)) (node (lf 1581121) (lf 141303956250849) (lf 1581121) (lf 1581121)) (node (lf 132506252353737) (lf 3375461) (lf 132506252353737) (lf 132506252353737))) (node (node (lf 14026940553) (lf 66528037642341) (lf 13422362668) (lf 14026940553)) (node (lf 34638441930791) (lf 2056439) (lf 139654083887216) (lf 34638441930791)) (node (lf 55531042021381) (lf 3244303) (lf 55531042021381) (lf 55531042021381)) (node (lf 1540278906820018198) (lf 3441009) (lf 1540278906820018198) (lf 1540278906820018198))) (node (node (lf 12819112095) (lf 16040943787) (lf 123157516910646) (lf 12819112095)) (node (lf 137451705688234) (lf 206716307046456) (lf 137451705688234) (lf 137451705688234)) (node (lf 8560262138234951729288) (lf 3227975) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 53332555767837) (lf 3391869) (lf 53332555767837) (lf 53332555767837))) (node (node (lf 126456052433063) (lf 69826572574767) (lf 819267) (lf 126456052433063)) (node (lf 106115691405495) (lf 1720444884832075870) (lf 106115691405495) (lf 106115691405495)) (node (lf 663631) (lf 3539285) (lf 663631) (lf 663631)) (node (lf 1585320401457348640) (lf 360472) (lf 1585320401457348640) (lf 1585320401457348640)))) (node (node (node (lf 1302673) (lf 13208364209916567371846) (lf 688156) (lf 1302673)) (node (lf 12953460911) (lf 13577312604388730732592) (lf 123159664394326) (lf 12953460911)) (node (lf 140750441922736) (lf 1157564758318907584) (lf 140750441922736) (lf 140750441922736)) (node (lf 5839167571) (lf 3506533) (lf 5839167571) (lf 5839167571))) (node (node (lf 30238650343447) (lf 132506789404873) (lf 15033172012) (lf 30238650343447)) (node (lf 11437260579666835947558) (lf 16712130775) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 56630687899719) (lf 3178785) (lf 56630687899719) (lf 56630687899719)) (node (lf 135254830145734) (lf 3391859) (lf 135254830145734) (lf 135254830145734))) (node (node (lf 35736342732825) (lf 7584194661) (lf 139650191573046) (lf 35736342732825)) (node (lf 483373) (lf 136905708339416) (lf 483373) (lf 483373)) (node (lf 876623) (lf 3195211) (lf 876623) (lf 876623)) (node (lf 6241820749) (lf 3506557) (lf 6241820749) (lf 6241820749))) (node (node (lf 127555161342088) (lf 140203907735783) (lf 13422592072) (lf 127555161342088)) (node (lf 106115691372719) (lf 141304358756543) (lf 106115691372719) (lf 106115691372719)) (node (lf 1712335) (lf 3473751) (lf 1712335) (lf 1712335)) (node (lf 123709622460577) (lf 647192) (lf 123709622460577) (lf 123709622460577))))) (node (node (node (node (lf 73735) (lf 7181475939) (lf 819224) (lf 73735)) (node (lf 11879702699) (lf 8855513644349823500462) (lf 819279) (lf 11879702699)) (node (lf 140200551866551) (lf 9445881518900173848766) (lf 140200551866551) (lf 140200551866551)) (node (lf 53331750395977) (lf 3277151) (lf 53331750395977) (lf 53331750395977))) (node (node (lf 5435957261) (lf 1908841) (lf 16107044892) (lf 5435957261)) (node (lf 16174686353) (lf 1007715) (lf 15033204832) (lf 16174686353)) (node (lf 581699) (lf 3416479) (lf 581699) (lf 581699)) (node (lf 186923151433810) (lf 3506535) (lf 186923151433810) (lf 186923151433810))) (node (node (lf 1261038684137005064) (lf 16712081641) (lf 17046683692) (lf 1261038684137005064)) (node (lf 16510337207) (lf 16577781975) (lf 16510337207) (lf 16510337207)) (node (lf 126458200178887) (lf 3522871) (lf 126458200178887) (lf 126458200178887)) (node (lf 123159866687688) (lf 3449251) (lf 123159866687688) (lf 123159866687688))) (node (node (lf 87045020344130017658339344) (lf 7315693645) (lf 117660629778496) (lf 87045020344130017658339344)) (node (lf 1423172670513840156) (lf 17114816747) (lf 1423172670513840156) (lf 1423172670513840156)) (node (lf 6241787981) (lf 3178833) (lf 6241787981) (lf 6241787981)) (node (lf 69825498701855) (lf 3473791) (lf 69825498701855) (lf 69825498701855)))) (node (node (node (lf 9740205138888510980100) (lf 1603340847951945826) (lf 360476) (lf 9740205138888510980100)) (node (lf 16040452267) (lf 62129856946257) (lf 17047347326) (lf 16040452267)) (node (lf 140200551833759) (lf 141304358904033) (lf 140200551833759) (lf 140200551833759)) (node (lf 62128917192721) (lf 3440993) (lf 62128917192721) (lf 62128917192721))) (node (node (lf 5436088337) (lf 66528037642343) (lf 12482723884) (lf 5436088337)) (node (lf 3959840803) (lf 811059) (lf 16107044964) (lf 3959840803)) (node (lf 55531042054213) (lf 3326217) (lf 55531042054213) (lf 55531042054213)) (node (lf 47834326425623) (lf 3309935) (lf 47834326425623) (lf 47834326425623))) (node (node (lf 6375612447) (lf 7449960547) (lf 12214460470) (lf 6375612447)) (node (lf 66524816023577) (lf 25233924200) (lf 66524816023577) (lf 66524816023577)) (node (lf 119311039013001) (lf 3547567) (lf 119311039013001) (lf 119311039013001)) (node (lf 6510321755) (lf 3187075) (lf 6510321755) (lf 6510321755))) (node (node (lf 1368103) (lf 1957999) (lf 131954281152576) (lf 1368103)) (node (lf 69823216705591) (lf 208915397443676) (lf 69823216705591) (lf 69823216705591)) (node (lf 15906513101) (lf 3424597) (lf 15906513101) (lf 15906513101)) (node (lf 1843297) (lf 14362001415) (lf 1843297) (lf 1843297)))) (node (node (node (lf 647199) (lf 61029942616135) (lf 548892) (lf 647199)) (node (lf 1450033) (lf 62129722499121) (lf 15435874388) (lf 1450033)) (node (lf 4362543153) (lf 141303956250817) (lf 4362543153) (lf 4362543153)) (node (lf 132505178546321) (lf 3391845) (lf 132505178546321) (lf 132505178546321))) (node (node (lf 11879587985) (lf 62129454227529) (lf 1695788) (lf 11879587985)) (node (lf 34638441930775) (lf 2056419) (lf 34638441930775) (lf 34638441930775)) (node (lf 97926681079912863791333380) (lf 3375385) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1540282755446259734) (lf 3457393) (lf 1540282755446259734) (lf 1540282755446259734))) (node (node (lf 14966595743) (lf 1941613) (lf 12214632502) (lf 14966595743)) (node (lf 16778772667) (lf 1153058410315186392) (lf 16778772667) (lf 16778772667)) (node (lf 8560262142083443769480) (lf 3293511) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 6510321741) (lf 3416479) (lf 6510321741) (lf 6510321741))) (node (node (lf 1450151) (lf 69826438324327) (lf 13422420040) (lf 1450151)) (node (lf 106115691405487) (lf 1720444884832075838) (lf 106115691405487) (lf 106115691405487)) (node (lf 647239) (lf 3359063) (lf 647239) (lf 647239)) (node (lf 1585320401457250336) (lf 12214255640) (lf 1585320401457250336) (lf 1585320401457250336)))) (node (node (node (lf 1433745) (lf 13208364209916567371814) (lf 14362001436) (lf 1433745)) (node (lf 16174686383) (lf 9445818464107210014928) (lf 14362116182) (lf 16174686383)) (node (lf 140750441922720) (lf 3187075) (lf 140750441922720) (lf 140750441922720)) (node (lf 6107603027) (lf 3359079) (lf 6107603027) (lf 6107603027))) (node (node (lf 47832447000599) (lf 16175145191) (lf 819244) (lf 47832447000599)) (node (lf 11437260579666835947542) (lf 16712130743) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 98530627489893313900199942) (lf 3522861) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123709622509769) (lf 3252619) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 53328528777241) (lf 62129722662989) (lf 12482936890) (lf 53328528777241)) (node (lf 483357) (lf 140754200363224) (lf 483357) (lf 483357)) (node (lf 12175328519692063703106) (lf 3244363) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 6241820701) (lf 3359103) (lf 6241820701) (lf 6241820701))) (node (node (lf 15704899755) (lf 132507192058031) (lf 139651399532616) (lf 15704899755)) (node (lf 106115691372703) (lf 9445881521099734106334) (lf 106115691372703) (lf 106115691372703)) (node (lf 1695943) (lf 3490135) (lf 1695943) (lf 1695943)) (node (lf 141302345441441) (lf 1695768) (lf 141302345441441) (lf 141302345441441))))) (node (node (node (node (lf 188423) (lf 6778806307) (lf 15435874328) (lf 188423)) (node (lf 12819243183) (lf 9372022478413690945710) (lf 16107044943) (lf 12819243183)) (node (lf 140200551866543) (lf 141304358969585) (lf 140200551866543) (lf 140200551866543)) (node (lf 62128917192781) (lf 3318163) (lf 62128917192781) (lf 62128917192781))) (node (node (lf 2214731785) (lf 62129454243941) (lf 16643981340) (lf 2214731785)) (node (lf 132504104607889) (lf 1007699) (lf 126458870415456) (lf 132504104607889)) (node (lf 680003) (lf 3449251) (lf 680003) (lf 680003)) (node (lf 186922681647172) (lf 3539303) (lf 186922681647172) (lf 186922681647172))) (node (node (lf 2214830107) (lf 16175145161) (lf 102266795671606) (lf 2214830107)) (node (lf 16510279846) (lf 16577781943) (lf 16510279846) (lf 16510279846)) (node (lf 1646665) (lf 3195197) (lf 1646665) (lf 1646665)) (node (lf 136354476007624) (lf 3473785) (lf 136354476007624) (lf 136354476007624))) (node (node (lf 87046201075363972919820304) (lf 7315693613) (lf 123158187999296) (lf 87046201075363972919820304)) (node (lf 1564735) (lf 17114816731) (lf 1564735) (lf 1564735)) (node (lf 7315529805) (lf 3342673) (lf 7315529805) (lf 7315529805)) (node (lf 105784551419033653416149022) (lf 3506559) (lf 105784551419033653416149022) (lf 105784551419033653416149022)))) (node (node (node (lf 13490069641) (lf 1603338648727339076) (lf 12214255644) (lf 13490069641)) (node (lf 12819226791) (lf 62129856946225) (lf 14362001492) (lf 12819226791)) (node (lf 7084410014100092207262) (lf 141304358904001) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 101553901283135817486237712) (lf 3490145) (lf 101553901283135817486237712) (lf 101553901283135817486237712))) (node (node (lf 5436219409) (lf 62129454243913) (lf 12885426220) (lf 5436219409)) (node (lf 34638441930803) (lf 679987) (lf 17046683748) (lf 34638441930803)) (node (lf 46734143692805) (lf 3162383) (lf 46734143692805) (lf 46734143692805)) (node (lf 1540282755446358086) (lf 3375473) (lf 1540282755446358086) (lf 1540282755446358086))) (node (node (lf 4228112407) (lf 7449960491) (lf 12214501430) (lf 4228112407)) (node (lf 4228341811) (lf 206716307046456) (lf 4228341811) (lf 4228341811)) (node (lf 8560262142083443769540) (lf 3178821) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 6241869909) (lf 3219847) (lf 6241869909) (lf 6241869909))) (node (node (lf 30239724199971) (lf 69826572574827) (lf 139650862661696) (lf 30239724199971)) (node (lf 69823216672815) (lf 2089087) (lf 69823216672815) (lf 69823216672815)) (node (lf 15906480325) (lf 3473749) (lf 15906480325) (lf 15906480325)) (node (lf 53332690051105) (lf 819207) (lf 53332690051105) (lf 53332690051105)))) (node (node (node (lf 647215) (lf 61029808365639) (lf 13422362652) (lf 647215)) (node (lf 62126769446957) (lf 13577312605488510992464) (lf 16107044948) (lf 62126769446957)) (node (lf 141300197744801) (lf 141303956119745) (lf 141300197744801) (lf 141300197744801)) (node (lf 132506252353681) (lf 3424613) (lf 132506252353681) (lf 132506252353681))) (node (node (lf 14027202705) (lf 66527500738633) (lf 688172) (lf 14027202705)) (node (lf 31339772698647) (lf 17114800375) (lf 31339772698647) (lf 31339772698647)) (node (lf 1671365) (lf 3408153) (lf 1671365) (lf 1671365)) (node (lf 135254830153943) (lf 3482023) (lf 135254830153943) (lf 135254830153943))) (node (node (lf 14966841503) (lf 62129722712165) (lf 126456051843126) (lf 14966841503)) (node (lf 16778748074) (lf 140754200477928) (lf 16778748074) (lf 16778748074)) (node (lf 647245) (lf 3457353) (lf 647245) (lf 647245)) (node (lf 53332555702301) (lf 3441021) (lf 53332555702301) (lf 53332555702301))) (node (node (lf 1908903) (lf 110620845065368920025317422) (lf 13422461000) (lf 1908903)) (node (lf 106115691405471) (lf 1720444884831944766) (lf 106115691405471) (lf 106115691405471)) (node (lf 778319) (lf 3408215) (lf 778319) (lf 778319)) (node (lf 1585320401323032608) (lf 12885426200) (lf 1585320401323032608) (lf 1585320401323032608)))) (node (node (node (lf 1695903) (lf 13208337187768711561254) (lf 15033171996) (lf 1695903)) (node (lf 132504104607919) (lf 9445818464107210014896) (lf 126458199326806) (lf 132504104607919)) (node (lf 1153027620231053472) (lf 3285391) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 6107619411) (lf 3408231) (lf 6107619411) (lf 6107619411))) (node (node (lf 31338296188951) (lf 16712016103) (lf 15435874348) (lf 31338296188951)) (node (lf 11437233557518980268054) (lf 17114783975) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 98531217785703672605851654) (lf 3359031) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904298930391) (lf 3375481) (lf 136904298930391) (lf 136904298930391))) (node (node (lf 53328528777233) (lf 62129722662957) (lf 109964048269376) (lf 53328528777233)) (node (lf 532525) (lf 1040507) (lf 532525) (lf 532525)) (node (lf 1925325) (lf 3260747) (lf 1925325) (lf 1925325)) (node (lf 1826911) (lf 3383707) (lf 1826911) (lf 1826911))) (node (node (lf 7315267629) (lf 140203907735727) (lf 688207) (lf 7315267629)) (node (lf 140200686117047) (lf 9445881521099734106302) (lf 140200686117047) (lf 140200686117047)) (node (lf 1827023) (lf 3539287) (lf 1827023) (lf 1827023)) (node (lf 9445746397716005191888) (lf 688152) (lf 9445746397716005191888) (lf 9445746397716005191888))))) (node (node (node (node (lf 581639) (lf 15772475619) (lf 16107044888) (lf 581639)) (node (lf 16040468655) (lf 1974385) (lf 16643981391) (lf 16040468655)) (node (lf 140200551866527) (lf 141304358969569) (lf 140200551866527) (lf 140200551866527)) (node (lf 62128917192777) (lf 3375457) (lf 62128917192777) (lf 62128917192777))) (node (node (lf 5435957257) (lf 66527500755045) (lf 17046683676) (lf 5435957257)) (node (lf 3959873587) (lf 1007667) (lf 131956428636256) (lf 3959873587)) (node (lf 811075) (lf 3514795) (lf 811075) (lf 811075)) (node (lf 186923151433796) (lf 3309933) (lf 186923151433796) (lf 186923151433796))) (node (node (lf 6241394717) (lf 16712016073) (lf 105565330604086) (lf 6241394717)) (node (lf 35737953558553) (lf 16577650871) (lf 35737953558553) (lf 35737953558553)) (node (lf 44535120437257) (lf 3309885) (lf 44535120437257) (lf 44535120437257)) (node (lf 104576584825608357357961242) (lf 3506553) (lf 104576584825608357357961242) (lf 104576584825608357357961242))) (node (node (lf 123708011454623) (lf 110016382146554406048989228) (lf 12885721152) (lf 123708011454623)) (node (lf 69823350956087) (lf 17114816699) (lf 69823350956087) (lf 69823350956087)) (node (lf 7315497029) (lf 3375445) (lf 7315497029) (lf 7315497029)) (node (lf 140202833862871) (lf 229383) (lf 140202833862871) (lf 140202833862871)))) (node (node (node (lf 13422952585) (lf 1603340847951945796) (lf 12482723868) (lf 13422952585)) (node (lf 16040452263) (lf 62129856716849) (lf 15033172052) (lf 16040452263)) (node (lf 9371806279240076607646) (lf 141304358772929) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 132505178579145) (lf 3514795) (lf 132505178579145) (lf 132505178579145))) (node (node (lf 10805715081) (lf 66527500755017) (lf 548908) (lf 10805715081)) (node (lf 31339772796967) (lf 1666398938913718322) (lf 139653412798566) (lf 31339772796967)) (node (lf 55531042086981) (lf 3211535) (lf 55531042086981) (lf 55531042086981)) (node (lf 1540282755446358038) (lf 3408241) (lf 1540282755446358038) (lf 1540282755446358038))) (node (node (lf 6375596055) (lf 16040960235) (lf 117659958689846) (lf 6375596055)) (node (lf 12752216234) (lf 25233924152) (lf 12752216234) (lf 12752216234)) (node (lf 8560226109437932765320) (lf 3211591) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 6510321749) (lf 3375485) (lf 6510321749) (lf 6510321749))) (node (node (lf 15503646887) (lf 69826572574823) (lf 14362001475) (lf 15503646887)) (node (lf 69823216672799) (lf 69827243663423) (lf 69823216672799) (lf 69823216672799)) (node (lf 13758931085) (lf 3490133) (lf 13758931085) (lf 13758931085)) (node (lf 1585320401457348688) (lf 229400) (lf 1585320401457348688) (lf 1585320401457348688)))) (node (node (node (lf 9961593105864873607174) (lf 61029808136231) (lf 1695772) (lf 9961593105864873607174)) (node (lf 62125695672337) (lf 13577312605488510992432) (lf 17046683732) (lf 62125695672337)) (node (lf 106115624206496) (lf 141303419248833) (lf 106115624206496) (lf 106115624206496)) (node (lf 8265082710607389065360) (lf 3457381) (lf 8265082710607389065360) (lf 8265082710607389065360))) (node (node (lf 7674638256168252833928) (lf 136905372803303) (lf 14362001452) (lf 7674638256168252833928)) (node (lf 34638307680279) (lf 16712130791) (lf 34638307680279) (lf 34638307680279)) (node (lf 1630279) (lf 3522841) (lf 1630279) (lf 1630279)) (node (lf 135254427492550) (lf 3359091) (lf 135254427492550) (lf 135254427492550))) (node (node (lf 1318945) (lf 7315742821) (lf 131953610063926) (lf 1318945)) (node (lf 532539) (lf 140754200477912) (lf 532539) (lf 532539)) (node (lf 745551) (lf 3162443) (lf 745551) (lf 745551)) (node (lf 6510321693) (lf 3473789) (lf 6510321693) (lf 6510321693))) (node (node (lf 1450121) (lf 132507192090855) (lf 123158724870216) (lf 1450121)) (node (lf 140200686117051) (lf 1720444884026638398) (lf 140200686117051) (lf 140200686117051)) (node (lf 909391) (lf 3424599) (lf 909391) (lf 909391)) (node (lf 141302345490593) (lf 13422362648) (lf 141302345490593) (lf 141302345490593)))) (node (node (node (lf 113261375897744) (lf 9076870068535266394310) (lf 819228) (lf 113261375897744)) (node (lf 12953460881) (lf 9445818464106941382832) (lf 131955757547606) (lf 12953460881)) (node (lf 140750441808032) (lf 3326211) (lf 140750441808032) (lf 140750441808032)) (node (lf 51132995625029) (lf 3424615) (lf 51132995625029) (lf 51132995625029))) (node (node (lf 1261038684137005078) (lf 15638257865) (lf 16107044908) (lf 1261038684137005078)) (node (lf 12752183462) (lf 17114783959) (lf 12752183462) (lf 12752183462)) (node (lf 127008023060679) (lf 3424567) (lf 127008023060679) (lf 127008023060679)) (node (lf 136903762043081) (lf 3408249) (lf 136903762043081) (lf 136903762043081))) (node (node (lf 53328528744465) (lf 7584194637) (lf 12885549120) (lf 53328528744465)) (node (lf 532509) (lf 1007675) (lf 532509) (lf 532509)) (node (lf 128657491869900) (lf 3293515) (lf 128657491869900) (lf 128657491869900)) (node (lf 53332690034775) (lf 3408255) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 11068532859376786292748) (lf 140203773485287) (lf 1695828) (lf 11068532859376786292748)) (node (lf 140200686117039) (lf 9445881521099733975230) (lf 140200686117039) (lf 140200686117039)) (node (lf 1958095) (lf 3391835) (lf 1958095) (lf 1958095)) (node (lf 1859683) (lf 14362001432) (lf 1859683) (lf 1859683))))))
set_option maxRecDepth 524288 in
private def p2042415 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xaf413b42818726082a13bc28101fe0bf210fc06f058a0302103c277040e087a142c279057a0bec02a82fc85071394142409f85720b5204cc42b01c2103a019c09f0132028415a83090762046c01982ff05620b8c2858282852f089414b4535862a0b6a26fc2f509be07c2299c03b027206c214bc37b04de0a5a298c2b90a1d14be15a8305097914b60728057022d0fb60ee83ec875b015c1d6427184e209b426d43a784b208cc1d3450f837e13d21d6c259030e140c1d6838d0731136617584d903dd141e1378506874712dc1654341874606ca19fc341067e0d7c1f0850e89af0e1426b81f08287050c0df81408a5701bc062418b833206b20c2c18b030914a601d83d7055a06ba28dc2bb0979143e0d782a501a908de15b82368a170adc11e82d487370e6c10c407580ea031225ac4b906e90da610484b50341016602c81a306d200fa27fc1af066600fa27bc05b007d0e8e1af83a288e308f41d043ed87da0bea06bc0d708e113d612382d88137028c04d44d58256080409c851309d20d9c1b684bf065a0864145814888e3037c20743ed84d608621e9c1e105e10f361ea836b07750f2e15d82d887770664288436f86120dba1d3c1cf05d60f541b5839504160aa428843618a4e0b3a1a6c1d7083103a6053803901d10c6e07582f284cf099c0ad83a684bf076412f82ea858305c40ba81ee84b7120c23883ed09b5080e16184f681d303a405d412f840604bc12d834a82f70b0407e80c282c3077417a413381de03b419740ab82c605840d3400186c20c6c000834d015605ec099438182e205d40f9416782ce069a023c04703450ce61c0800a80cb0ce403243b982ee05d41784127824a049c1d4412f8406083c097834a876b0ae4285425584d60882101c2550406082a14bc4d5052d0ece21483a185760b521c7c2b505761162199c05306650e160e881a286ff0bc426581ac86f709bc179433186620d4409e4185830a136a11bc23705a90d261c1800a840b0adc15c849c82a70b9c0a9417b840a0ea20a1c17b028505060bd8140827b05cc09e413b82e604ea09ec123027904ee091813a86570d24195415b870a056a1a9c38506a50d461dd835086970f3427a4345879a0d1200bc3cb002d0cee1a5833a855f0f4c15741c787a6071a1afc38f06f50d661da83b286ab0ed41d0432d876a0d52157c3b9055d071e1bf81c682b70d7c0ad4017865a005a198c331002d02260bb8358803b007404444f9848a146a142c22709fd09d605384f8831b05c40c64133824204ca0f2c17704e9002e0ba81e48007000c005413d800e04f209dc0070275065e188850e806705f4019417982f2065a141c17f050509460bf82848117022c128421f858604fc10f43dd833200ec0d74323839e0c8a1dbc2dd06470c8c17543a987ba0eda1acc15b04ea0d641e683a88a4f0f6c1de4525858e030a25bc4b705d5148e11582ca8a430c3413c829c86730ce400b4063802e018c19cc32d07960ce2087c01b0032043a13fc27f05f9140613c85010a29147e11c8279053d13b60cc81a28607030407cc0fb01f2007a094c1290299042e04f84ec82130424085801e8603014c1de42b186060ac418041b1833206c228ec26504c212aa128c25100f5146e0518519801a01e20efc19d03be06b228bc2dd05e9145615e8279043d0d861b0815a87a3037c213432386460f42289c1990256069425a82088a23073c0d1450f8482070416d450d854a068a281c12b0a05142e0de82d68a130c4c25e43d7807602ea19bc33704110e5e175833787ae0e5a194c329066d0cbe19780168a0f04e410082188a0b0ef416744e383320b4427181a28993061c0fa435b86b6056a1b4c4c906d1140e100820883db07b401f4373825608cc107435d8256069a18ec15b063a0d72029c3dd06e500ce0298033003d026e04d801e8a030acc17e4357848a0a8204ec0a5013a007a18dc31b06ae056a17bc26f03c20bda27fc201041513f6124824b041113ee0cc81ae854f0a9c17a4087811e021c03c43c387aa0dae1e1836a89f303ac05d44f7827e06e227ac35902b5041e06e8438820b0414083801e81eb03cc07a40d583c20bd2044c0d301aa014404443c18576030a191c323077e0b3a1d8c0ff0202007a1d6c1cf03e90e6e1d6839a8113022400f432587620c941e082ca89e70c941e082ce89e30ac406943d7876a0f5a277c201044e083207ac0f5003d12d61cb83b506d90e4e25a839289db026400f44eb87a60e4a0a9c0f701a505460a9815102d204d2274c1990349135e26b836889cf10b4050843e89cb0e4c19183bf05a1138e25c83be875f0e4c19183af05310b3611582cc872b0f0c1ca44e185760b5a26fc3db070d0eb61ee83ac89bb03ac17a44db802e056c19783cd06b10e361c7838c89b30f4426bc3d3071113561ed83ac873f0f0c1cf434386520d0a1edc3dd07b5134e1cf83c307c113461e183c0899f12fc1de44cd83c207c219fc3c3067d132e1f0837787860dda264c3d306690ede1db82ae898f06640ed81a28393072417544c583ae07c2261c2b509790dbe15a82d4864f0c9c1b744c187a60f4225fc3dd07350cf61ee833c897b090c16a44bb876a0e5a25cc3d306d100c6018807100f10c860ca80a3053d0c7e0ad836100030004190831e896f0f4425ac3d3077d12ce0d782ad0175) (ReplayFast.packedGroup 6 0xc0e0a182f905b213540bec469018e1152019c1130066105c181840b00670ad406d809905ce03dc0be803302310c0e019811901ee036404c42f988c6031c22742ed88a2031c23242d9889a031c230429786be0e62147c13900760d0410c428b822601f41fb82b5080612f4203850b080a0a2c20082d504460fec14783f500660ff41d6811e8517080415a82d504460ed41fe83ff04b2144a0c3c39b0529044e18480f30226061c15a8074830f044c11e8307060a0c2417681870632031c22b4113861201f40898205840a0a4a0c3c07d02860a4c063850d08a2114c22a818704b208cc1d7828c840b031c04a414388ba031c2244113856a0b640628307056a01bc0a181c307820be40dc4103856a035c049c103018501f601e81130812024c03e8247040a10040e08535079613d41fa83f3056e039c202840305ba096414b4205807a044c204853107fe024c1fe8197833205fc1b5851082ff073c0f082dd07aa0e2c1f082eb03de0a2c1e94113807a091c1b780f3851e0fd201ec0af0226091c01e82bb0796070404985310a560f041e680e501e6129418184a281e714fc0e780f3093900f601e80af02270a4c123836f09ad00f601e83cc821f091c087403d85da02bc04982870a62091c089846302fe00f415b84650382151416d4113848e14c4087843909a600f60f0803c821f070429a40f3872a126a06fc259087502be06f80dd0815025606e84288127091c04982db05aa0e840e082b5012a044427280f3018e116422880af089903ce123809305aa025427282b5032e044c20440958126025420380f307e90256049824705b60704298810f01e6118c232809508c103ce12382d5056a0b6c28583a101e5043e12382db038214c424f84a7012a1252079c0a101e601e40a5829f0542093c1288091023103ce038808d0231025612382d5056a0b6c28583a1007a078423684b10916028408c810f01ea03cc03884f88127024c1938319040a15040f0839f06260fd429d803d8332025401e80b1816214421cfc3270126081418c854105ba12ac21f82650a7214ea193c327065f037421f4327864e14bc1e843278126091c0898197018e041c18881c10796115a0cbc407032e1002089c1e1079a044c147c0dd07e1044e0308094815f01840f08095839e0a3a049c53107fe02bc04980c709ca143c22740938576143c05780dd086d01f6197807d0576143c0498095022602ba04ac09502260c62147c1f109da0e2204ac2470796070404a828f05ef03941e0416d82da04d2147c53f022614ea04ac1130a81024e197807d072e091c1e581c10576143c04a8309018a01ac04984ad09461244147849a81270c241cb82470796070415d850f01260c0c24b848f05ee1232181c395039e076c20e40938612024c2578303094a0a3c24e4095873e0c9c234809508790c9e1468399064e044c2308463077611921cfc467012a10ea1cac259051a0e641ca832707aa0e4a181c2bb048e11fc249806f00f2003418142f784de14dc1cf83e10186039417b4397857614aa18cc54308da0c14235420586220c5423540b1896a13ea057c4630626127a03ec3cd065e02c4123831905b20ad415b82b9022615142a38313040a01f40578450840b0ae415a82050932126c21b84a1093e073c146851d05ba0e5a057c547033201f42a084a5094602bc254454788ca118c2238467085a11640e7826505ba0bac26c83ce8a8b14d41888463088e119c22c846908d60664057c2dd04020a341378391097e0ea4057853686330cbc0e081bf06311436063850c88b311b406384588633134c21c807d02260a4a03ec19906120c4c28884d700fa0c6422b44d788860384213432f848e0e84197840d01c210a2197c0b1018e0a4c12382db037e07041978439883a038421c432f86de0f34197819909a7106c0708436879b10640708434865f073c1978427083e106c20582dd04ca0f32197c38500fa0384221407d86d60f541b381cf05ba1364175807d086d0a4e20880e1085907460f081d100b6135a058c0b108120a4c2978406852702c420482b5048e15241fa830905a902c605883fc851b096410540b1852615141f882930a8e0fcc2a483f5062a10040e7828d05ba098417583cf07b602c20f1c133065e078c17a420b8402089410540b185da091c27a82b70572101426980b106f5152604a83f08a8f0a4c15d83fd09ea0a360e081bf08020ffc0e7828d0a8b101c189811307e90a4e12383a10525043e08c811f021e014400f808d012201e40a5829e8527091c1f982db07fa070420081bf05260ffa26cc1e109b10a4e0f08093039e0b7414684070526136602983db09f602cc06a4293870e0f3c0f782eb0302094c150428d85ba0784146428f85ba07840e7828d85260f4c147828d09b10a4e1ef83e509820e34175829303dd150e1848313096115062328313094d14fe16e81cf01aa0f7c276c4b909d914ee2308313092905fe16c817f05a90c6629d8261085105fe0e0831882fb05fc0be82fa811f0a8414f808f0a7b093c128453b889e114422682dd0a73073c1e6c3cd05d5134e16d83f508120ffc20284030a6a0c4c200840704de0b741e984d30a6f0804112821a8a1b10a404a845689cb0aec15c844f018e0ffa0afc41702bd0e4e28682ea85570694154820885030aac14082d084ef)) (q (ReplayFast.packedGroup 6 0x10e405781cf08be0b04184838709120f6c103429782ee05cc0b882230486121424182590402061a086c487062a0426057845e820b05cc0bb8218815703ac0554033828200ca042c0e509e101560f680d105f900d606881a105fa0bec14e803500aa0414042810902190a161118227047909f607c811c8423149c16641b1827206c414b80b481ff09f407f82b0805b073c119812b04b200b415282a905b101461088050805f0844017401b8422006a11bc23705dd09ee15b82ee840b081417740ab81560bba10fc21f05dd08b611682ee84430884177420384060bba13bc27705dd03ce07982ee81830304177405980b20bba13cc50b05dd094623882ee847f0a14177423d8a420bba11dc51f05dd04fe09f82ee847309ec177406f80de0bba0f6c2bd05dd068e16182ee834308ec1774189847a0bba0a5c23f05dd050616282ee820708e417740d184f20bba052c211028100b609581cf031200b40d04091839a068a045c3dd007607b203ac2e705fa022c068405181220942025c11b023e029407a402f848a028408c811f005e01d403c402f80a200bc0a581028037064c00d8245053e14f4153404985c2137201cc03907920ca41de8053067a00fc024804b09650bbe21080e10879020e06482ce80f7020c03d42ed823e046c07d810a82df05bc09a42b585c20c6a043c2b5010d0b8e0f0819907ba0dd425c851085b30cdc17542bb83c206ca102c2bd04090ade11d8514856b0cd425c84c6854f064c1ab41a38336068a026c17505190126024804c84e71204139429b807613fa146c1730316120201bc09b006d0186030838109e60e2a091c123031509ce23783eb09b5081e16e83b8806f003401b408187720d2c19c8080808700ec0f08042822709cc1794043840e0f5c021852881130c340894007800e0222145c2c7036908b615e822c84c7076413182ea83eb12040cc817302ee05d41bf41b986f6149c2914147833206e2081c01f01220a7a055c33d07b602e408182f28087132c153402783620ccc0204003834e07d402180270156051c0c6800306560d92141c23509f9083e20a85310835071e0ce81c6805b0db4151820e805300a4016427f887604ac218421b855e0bbc10d4271825613ba117c32d078902fe1178139017d095609282ca843b133c10e40bf859602fc1de402d805a07ca05fc3db017d04961c683c6817f014c25f81ad054a0aa417a80bf0439048e18082ce808f011c0f8408f8246049423781e10359001600280070365017602e808e811305cc198408181020224178422d85c609fa01ac29b006a0a72110c27904720a6a05fc06b01ca02fa102c2790441042e102810a82270814089409b840a026a07cc20501f104261028108820b08140824225840a0ec204ec205013903d610280f4803f081400f420f89760822106c24105b5058e0f8816303e5081e0f0833e840b105c0708432837304e40d64189825609640d083c305d502e605380b8830b06ac10e40d583c2035429681f082fb0c4c1d04071842201c20bcc22705050136026803e82d70b7406a416184b2083a05cc0eb0171057614f816b0539041e18981068287073c1d14121839e069a040c2f501020bc2089c11f023602941d8410f897213041c941078142047a081c06b04a903ce162852a8003048400040dd82ee09c206bc1710309031e11684d48187089428340c1857a140205ac2290a05007600c801c80b308e4103403d856a125c15c84a1016a0adc257838f00b200f423d80d70959016615a805908da125c15c84a1016a0e3c0cc82b7095e109c25680d708f6043c254838506e20ca4043842680b30e3c05a80c7056a125c15c84a10076066421381db00b102d615a8408812b090c16d4087807613da019c0f1018100c6275828c801f003c0438205006600c4188824300fa070c1e540338576021c0188311050e00cc03e8095092e14ec24782dd00c20314061806f01ca05040dc81dd069a137a04ac00f006602541e8846c812b0bdc16e82bb010e00c4188800f00fa025423b845d039e0184062806f028206e40ee84de812b00c41888095050e041c2a04095801e02541ef84b9039e0d7423380dd0875025616e82bb00fa0e5c0a081610371023e0c481f2810f003c0794031801e090c03e851b05aa142c15c808700620fdc1ff840507e6100c09c80b50452080404a83fd011e06c204ac12b07f900c612182d50572142c0a182f902fa00c40818095088d040e16c80d7840208a40958533011f0a5c10640878486003c28d82d50572142c03e808708060fdc1ff84050452080409c821d073a13ac1fe812b0419021e0a182f902fa00c416c8139025608a4100821d073a12e4274403188ce031c229400f848600cc03e831301420b6c285851b011e003c14e829f02d605e400d8030801f021c150800f04a205740188178810f093c128800f8036003c043409385ba0bc2047c0a1011e01e4007801b06420654128824f0541023e050808f03f2047403ac08d00e100ce03a80330a5e0cbc2354075851600cc03a8467018e040c229407580660ad408982d705aa088c145807d00ea06f417680930606035c22e43038606035c232430381320b7c1d380d708c10bb612c814305b20bb40e783a702560a8c152836880eb01f414581130a160ad416a822300660c0c15a807505a9) (ReplayFast.packedGroup 6 0xabc020824b027a0d440264017817a085c09e834f068a0164126824900fe038a002c1d7008a0b3c1de83db03c2024c01180ef03c2011416783bd00a6001407683c7071a00ac00b836303e2016c0f781a9011e0efc01280e7000e077c031818d02ca0eda003c1e100a6019425f833d01da03bc00380610426085c02740458192008c05980ad004a03b407780e703c20b740eb8045070e0e241c5805307b6130426881b301260bac16582490512084c09e810503c901160eb82dd03c200ac0f7804500a60f6c0938005035e06cc0498017033a001c1b18063042606341658165096d011616e83bd079e0b2c175829101c205940c6836307d2005a012c02301da03bc0128045079a075c16e81e1033213641b38387008d01160f082cf077a014c00281a9011e0efc1e383db071a0114049402580ba107c11a80250831017601180e70821011616e81e103ae131402e83b703de01141248183038e0302015c02b03e1018e13680dd01ae058c0f781d500c5019615680b7035d013e02780bc80c30f6c02981e1055201040d6404f830a086a020c2a3042a0f4a011c2dd0082008c26c8367077501060a480238a0a0f6c0b540218042008c0f9402b805607ba014c1e100510076050801d056e0462012c2cb078e0e341de83db09a20b740888143039e05fc13284e701a9007615b8132801702bc2088041009e109c0058423004a103c025810d0039013e0a98039881e009606c840a8017010406482cf077e12e404884c1077a0f6c19e80af0822104c16e825f00160094207841b003a039402482ad015200e40d2404181920b3c1df84b9012213041de83db067a02bc2088413054e0adc213842305ba097c005840f004a01040248085009d010605780c9059e0efc25c809108220a9c21382b708460b74260825f004a106c1e4832907ce0ab405481a5007203bc07680b7007e040c0204039859e0efc26082dd04be0ef41ed83e70826042428b82f303ba09b41018011025a1052012c3c906520ef41ed83e7082600ec01c803f0082009403280dd01da0bca027c2b708460a9c21384130836012407280d3019e0ba403d811703ee07ec0da404985ba145c17980bb04da013c03083488017029c07480eb00920ad41eb800b04da01841c14151862608da019c06f0065010e15b8042829b0efc04140a389d612e411882590555006e051801a817f078405f414981920ff209ac24703820b6a00ec1190236042c00e82e900f6033a080c101044a042c034811e826703e403482ec820f046408d80670215007e0338069003d010e0ca81f904f90056121831305aa0ae41d0801505b608dc050829f020e00bc0e181f8802b010c1898014808709ac18982d5057212341d0844d05b604cc24b823701ca014412783fd0076028400782a1008611d40e1813909220654100822901ea086422d83a5068609d2021c00f01420ff418982d5057212341d0844d0266125c021812e82670c4c261412f848a0522092c2bf03ce0bfa086c06901e9042616e821106f504161a983aa82070094032401180220c7a031c01100c5036e00881e280cb004403240cb802204ca060c01109b500060088000813700441334077802204ba039c01102b50186008831c80b300441a540178022005a026c01106b500de0dc843e806b02bc216401581420462009c17b081a036c0a9844480230044009801502aa055c0ac8037090e00d4026822f044e096a026c037090e00d40b9817508fa0134240818b02b2004400a815502ae004c1bc835500b1013602681e70912081c1f18355006a0564008801502aa055c0098037090e0166082825a809b01340868472809b06ec026844b006e121c1fc80c9024a122415f81b4809b06ec14540358906018423e817502ee032c239804d090a00d4081813502da05a411082a109120b7417883e5071a07d4152813f037601dc0a8404d806e05c424340358906032c239806108fa040c039818f0322064c152838700a60f6c0268207034604fc02c848904f6030413482b3044a00d2039c483019611cc081806108fa05d4084828d06ee0f841038489047601cc04d8205056608fa084c037090e120c0658473020605341fc8109019203cc225422f806e121c23e82550549053609f81bb0299032e01b8487019611f2092c037045e121a084c037090e11f40e7812480c300dc243815902ae055400a801300220184084827280c300dc243829508be01841fc4295806e121c23e82a5070e0f6c103848902b2055c0aa8015002600441868273890a05c412d4109856e0422117c361040d043601b848708fa05640ab8155002a004c00880cb04b500de01b810d02b2055c0aa80150026004416a822f057209ca086c10d08f908be23e819902ea05dc0b982d5007a0b741bf4171846205c2082c227040204120b8c17702e20964192829483d706f416b414983220a82065c17302e208d40958149045e0b2a030c0cb00c100de14b81888033006401b40ff861a03fa0e2c1eb0389070e0f581c283fb07f421c406980d210e2033c067087107ee0fd8438837706ec21c41f983f210e20cac195087106460c8843883ef07dc21c41e983d210e20f3c1e708710af61858438856f0c5c21c42b1862a10e2153c30f087106f60de8438824b0b3c09282c0854b073c16041c1838210e2086c2c9021a))) (q (q (ReplayFast.packedGroup 6 0x7b40d18427000a106a000c00b0012109400783ef000210340648179083d0006000840f01e2107c007800d05ba0024212822702860b2c02383bf0062108a000c009084a003c00682dd07ce107c113820105960ef41df83db09d6130405a820905d6098c098819f039a0ea400080cd0225003e20f8265000500361f784270026002421284270042073c04183bf0006043c132841e80130024005c0af0821002600582b104f2107c00484230016000c12e800d056204d420a800f0572106c061839d09d602d420c400f8012108c12e82b1083202d41c884bf018607ac20d400d883e0024211800b056204d420a8233000e103c213803d05ce03dc006812508361064001825d002d002e00484230016105420f802d0831002e123800b01e6103420c853106de109c01283ee80170024211841f04b2091c0a2820f06de109c16e826f07a60f7c275820a801302bc1498009001e006c00c40098012002c0a280af05260c4c12182db0386090c05782930626027a004c0af0526005400580af05260c4c12182db037a002400182650742054405a80e10722103402985330835006605782930626001c023809901ea01a4025400f815e0a4c01e8508801702bc14983130032090400e8287015e0a4c00c801f001e002c120831300060e8401380e107dd009e070840d004b0b8c20d4019804a1052007c0af00520a4a004c287015e0a4c0a884030626090c00780a10a3604d400c845308f2126c00f803b0a6604e41be80270652002401f80790056015c046811c805701c403c400b837e002a014c1c1001500360f682a704ee0032012c0e1000500861538101020d005e10080b5002e0e4200fc0150929007601e82d480370ff400e801b080d00760cb83ff0a620fdc016840280370c4c0a88509048605f404a82b9005e070a006c2a70042003417f4019857206f416940178272014c25f83ed028d004617380f705f900360f4810a80170c4c106400781b2000e21a8017000e10a4001800b039e043c1df808307e1002e0018017001610fc20581db021e0efc16582310875002e00584430006001c214801707e2102c06481db076d002e00b80070852002c21b8199006a003402b801f01fe0fc40ee80c90535003601a80a1057a047a005c03503ce03fc00f808880070fc400b80070852003400180190121000e01a80070852005c06480af04a60b3c1df84b901be10fc2738003005609fc0d381db0815000e005842f01be026c00b80070852032400d82cf078e0e341df84b907920ca41de83db067a0b74039834700b202bc1f48121039e04c4001801100b6017c07180db00da02e200dc4430036037c21f401b801610bc026803504a60a1c050809b0036068411e401b802e001c21480c9006a028414282d1077e13ac186801b048a09c4218401b8402005c003842901920b441df84eb07920ca41de84bf00a600d40508351053a0a84135821904e2001c2148017019210c409d81910116138a005c0070852005c005801989720532006c2570875002e0ec8166800f001c21880170086005c0058007086210d401a82cb077e13ac00e843b087e04ac0b0400b806a002c0bd84428017002c003801705920314006843700de071405281b6801b005c0038431017e01ba005c0070862005c0a082c7017e10da003c3f1086a001c21b8199004a00d40bd844303a2102a003c525006a001c00d800a800f00d407e844301e210ac170801701f2039401481b9087e064c21d80410032003412284f904020b2c0b7814f00d6001a012c037004900a60058034803700d407e844301e210ac17080f901ca005c0dc801b087d00962928029077e011401a8047087e005c01282ca805310dc0148434806f005c01a80e501fa03c4221842b05c2002c00e8036808f0adc08d811900ce0272022c035002e0b2c0208431008708d421d40418016089c21d400b80de052c005402b856e04ba012c0170456087a00bc4410056005c1848034802f102c02083f1002e016c0eb844100560094221843f07b20e3426484cd086214c421b4041802e075c015802508860b7421f80df05d500ae21a8441005610fc25e8243057210dc00b83f108820ecc16a82e3007900ae01584310882091c03e82db037e10d421b840b002e0fc42208087076500ae00b843b005a10d200bc441006a0ac401582db002e091c2184017888200d4158802b05b6088c00b83f1031210ec12c820105ae138415c803d085210dc16e826f018604e40c3828f073a06040ee84c1039207f2015c441037a10dc21a81c10862005c01a82b107e210ec12c802b085200ec0d88278805711040de8437086a070421880350562031c1284017888200d4158843f002e10dc0de8094802f10fc2208035056202841218135086200ac13c8441006a0ac416d843507e214cc21483c1008603f400b402b886a0dd4014c4b9098e102a012c441062600d2010c2a70041008e15b8021803e047200cc0f9022a064c00c4017853e0a841278050801703ec07c810b0a31001e09b821c800b00141f7800b0831001601181e1000e066400280b3016100160f08007000a048a003c3fd019200ec0418005077a014c15d400583c20b3c1de83db0126008c02980650352023c1e3838d077e0f2419d833d05ba001401280eb01ce001c01580210052074c0e580170356) (ReplayFast.packedGroup 3 0xa9c03a400f8012109400582cf077e09840e7810e801b13ac1b9400b8016000421181a100121094050800d084e07b4068830d047a00440ae829f04a6103c00982df044a06540c98143082a08d420f400d87de00542068009084a0b74064800d001e0c8a006c423056e00542068009084a020c1de83db014200040d08019053e005c0c8840f001a105200cc2dd04d608e417980e50045005e15b829f032a03d4023400d8012109404183bf098213ac1de83db067a03240028001001a0b7421181a1082602ac05382b501d207fc1d4841f033604ac13182830101005600080330071004e02a822d05ca057a006c009084a)) (q (ReplayFast.packedGroup 2 0x2c0008005001b00cc206400b801600242128231083d00160048425000a002c13083b7039a0b3c1df84c105ba097c00784eb077a0f6c19e841307ce003404b841f00ee0a040658048801b002421280050836002c130800f059e0efc1e2835900020a640c0841f001a105405181bb027e052c094401181ee) (ReplayFast.packedGroup 1 0x180e108320fbc003840f000a00040048425015e03240068410800b000c00080d9081e02bc208800f000a109c0f68010800b036420780af0822))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2042415 : (runProg 5 (evenMask 217) (s2042415,get4 s2042415 0) p2042415).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h30 h44 h58 h59 h62 h64 h73 h84 h90 h92 h122
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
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
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u90 (R u73 Z1271 73) 90) 121)
  have u82 := (R (R (R (R u90 (R Z1336 u89 89) 90) u92 92) u94 94) u122 122)
  have u74 := (R (R (R (R u90 (R Z1337 u89 89) 90) u92 92) u94 94) u122 122)
  have u75 := (R u74 (R u73 (R u65 Z415 65) 73) 74)
  have u77 := (R u74 (R u73 (R u65 Z418 65) 73) 74)
  have u105 := (R u74 (R u73 (R u65 Z422 65) 73) 74)
  have u10 := (R u74 Z440 74)
  have u76 := (R u90 (R u74 (R u73 Z469 73) 74) 90)
  have u78 := (R u90 (R u74 (R u73 Z472 73) 74) 90)
  have u106 := (R u90 (R u74 (R u73 Z476 73) 74) 90)
  have u18 := (R u82 Z864 82)
  have u86 := (R u90 (R u84 (R u82 Z901 82) 84) 90)
  have u114 := (R u90 (R u84 (R u82 Z905 82) 84) 90)
  have good : Claims4 f s2042415 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),(R u57 Z2490 57),(R Z3953 u76 76),(R (R (R u1 Z18 1) u5 5) u9 9)⟩,⟨(R u7 Z1149 7),Z2850,Z4116,(R u7 Z1149 7)⟩,⟨Z1589,Z3261,Z1589,Z1589⟩,⟨Z2011,Z3752,Z2011,Z2011⟩⟩,⟨⟨(R u7 Z336 7),Z2642,(R Z3975 u78 78),(R u7 Z336 7)⟩,⟨(R u84 Z1226 84),Z2911,Z4146,(R u84 Z1226 84)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3328,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R (R Z2138 u44 44) u58 58),Z3789,(R (R Z2138 u44 44) u58 58),(R (R Z2138 u44 44) u58 58)⟩⟩,⟨⟨(R (R Z570 u10 10) u44 44),Z2690,(R Z4014 u86 86),(R (R Z570 u10 10) u44 44)⟩,⟨(R (R Z1389 u89 89) u92 92),(R u121 Z3038 121),(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,⟨(R (R Z1814 u67 67) u97 97),Z3578,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨Z2266,Z3860,Z2266,Z2266⟩⟩,⟨⟨Z777,(R u62 Z2768 62),(R Z4070 u106 106),Z777⟩,⟨(R u62 (R u30 Z1520 30) 62),(R u57 Z3118 57),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u37 Z1906 37),Z3670,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2388,Z3883,Z2388,Z2388⟩⟩⟩,⟨⟨⟨Z141,(R Z2562 u58 58),(R Z3959 u76 76),Z141⟩,⟨(R u71 Z1169 71),Z2860,Z4130,(R u71 Z1169 71)⟩,⟨Z1597,Z3297,Z1597,Z1597⟩,⟨Z2029,Z3759,Z2029,Z2029⟩⟩,⟨⟨(R u7 Z342 7),Z2650,(R Z4000 u86 86),(R u7 Z342 7)⟩,⟨(R u57 Z1250 57),(R u57 Z2926 57),Z4152,(R u57 Z1250 57)⟩,⟨Z1712,Z3339,Z1712,Z1712⟩,⟨Z2170,Z3820,Z2170,Z2170⟩⟩,⟨⟨(R u7 Z713 7),(R u37 Z2703 37),Z4038,(R u7 Z713 7)⟩,⟨Z1404,Z3052,Z1404,Z1404⟩,⟨(R Z1839 u44 44),Z3613,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2329,Z3864,Z2329,Z2329⟩⟩,⟨⟨Z804,(R (R (R Z2804 u86 86) u114 114) u126 126),Z4074,Z804⟩,⟨Z1565,(R u121 Z3149 121),Z1565,Z1565⟩,⟨(R u101 Z1932 101),Z3708,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2418,(R Z3901 u86 86),Z2418,Z2418⟩⟩⟩,⟨⟨⟨(R u7 Z306 7),Z2594,(R Z3965 u78 78),(R u7 Z306 7)⟩,⟨(R u71 Z1175 71),Z2871,(R (R Z4134 u106 106) u114 114),(R u71 Z1175 71)⟩,⟨Z1606,Z3307,Z1606,Z1606⟩,⟨Z2054,Z3775,Z2054,Z2054⟩⟩,⟨⟨(R u71 Z367 71),Z2658,(R Z4005 u86 86),(R u71 Z367 71)⟩,⟨Z1346,(R u121 Z2935 121),Z4164,Z1346⟩,⟨Z1732,Z3385,Z1732,Z1732⟩,⟨(R (R Z2194 u44 44) u59 59),Z3828,(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩⟩,⟨⟨(R u71 Z739 71),(R u101 Z2742 101),Z4043,(R u71 Z739 71)⟩,⟨(R (R Z1495 u89 89) u94 94),(R (R (R Z3076 u44 44) u58 58) u59 59),(R (R Z1495 u89 89) u94 94),(R (R Z1495 u89 89) u94 94)⟩,⟨Z1868,Z3645,Z1868,Z1868⟩,⟨Z2342,Z3874,Z2342,Z2342⟩⟩,⟨⟨(R (R Z969 u67 67) u81 81),Z2815,(R Z4091 u114 114),(R (R Z969 u67 67) u81 81)⟩,⟨Z1580,(R (R Z3232 u59 59) u64 64),Z1580,Z1580⟩,⟨(R u37 (R u7 Z1962 7) 37),Z3715,(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩,⟨(R (R Z2458 u44 44) u64 64),(R (R Z3941 u76 76) u86 86),(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z2615 u59 59),(R (R Z3971 u78 78) u106 106),(R u71 Z320 71)⟩,⟨(R u84 Z1213 84),(R Z2885 u64 64),Z4140,(R u84 Z1213 84)⟩,⟨(R (R Z1654 u92 92) u94 94),(R Z3314 u126 126),(R (R Z1654 u92 92) u94 94),(R (R Z1654 u92 92) u94 94)⟩,⟨(R u57 Z2067 57),Z3782,(R u57 Z2067 57),(R u57 Z2067 57)⟩⟩,⟨⟨Z499,Z2679,(R Z4010 u86 86),Z499⟩,⟨(R Z1363 u59 59),(R u121 Z3028 121),(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨Z1773,Z3469,Z1773,Z1773⟩,⟨(R (R Z2222 u75 75) u105 105),Z3835,(R (R Z2222 u75 75) u105 105),(R (R Z2222 u75 75) u105 105)⟩⟩,⟨⟨Z770,(R u62 Z2764 62),Z4049,Z770⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z3102 u92 92) u122 122),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u37 Z1880 37),Z3663,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u62 Z2346 62),Z3878,(R u62 Z2346 62),(R u62 Z2346 62)⟩⟩,⟨⟨(R (R u84 Z1021 84) u92 92),Z2837,(R Z4108 u114 114),(R (R u84 Z1021 84) u92 92)⟩,⟨Z1584,Z3247,Z1584,Z1584⟩,⟨(R u101 (R u71 Z1988 71) 101),Z3721,(R u101 (R u71 Z1988 71) 101),(R u101 (R u71 Z1988 71) 101)⟩,⟨Z2479,(R Z3949 u76 76),Z2479,Z2479⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z2493 57),(R (R Z3954 u76 76) u114 114),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1158 71),Z2855,(R Z4120 u114 114),(R u71 Z1158 71)⟩,⟨Z1592,Z3262,Z1592,Z1592⟩,⟨Z2022,Z3754,Z2022,Z2022⟩⟩,⟨⟨(R u7 Z338 7),Z2647,(R Z3976 u78 78),(R u7 Z338 7)⟩,⟨(R u84 Z1227 84),(R u57 Z2923 57),(R Z4147 u114 114),(R u84 Z1227 84)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3331,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R (R (R Z2140 u10 10) u44 44) u58 58),Z3791,(R (R (R Z2140 u10 10) u44 44) u58 58),(R (R (R Z2140 u10 10) u44 44) u58 58)⟩⟩,⟨⟨(R (R Z572 u10 10) u44 44),(R u84 Z2691 84),(R Z4016 u86 86),(R (R Z572 u10 10) u44 44)⟩,⟨(R (R (R Z1390 u75 75) u89 89) u92 92),(R u121 Z3039 121),(R (R (R Z1390 u75 75) u89 89) u92 92),(R (R (R Z1390 u75 75) u89 89) u92 92)⟩,⟨(R (R Z1817 u67 67) u97 97),Z3579,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R (R Z2271 u76 76) u106 106),Z3861,(R (R Z2271 u76 76) u106 106),(R (R Z2271 u76 76) u106 106)⟩⟩,⟨⟨Z779,(R u62 Z2770 62),Z4071,Z779⟩,⟨(R u30 (R Z1521 u26 26) 30),(R u121 Z3142 121),(R u30 (R Z1521 u26 26) 30),(R u30 (R Z1521 u26 26) 30)⟩,⟨(R u37 Z1907 37),Z3689,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2392,Z3884,Z2392,Z2392⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z2563 u18 18) u58 58),(R (R Z3961 u78 78) u86 86),(R Z164 u20 20)⟩,⟨(R u71 Z1171 71),Z2862,Z4131,(R u71 Z1171 71)⟩,⟨Z1598,Z3298,Z1598,Z1598⟩,⟨Z2031,Z3760,Z2031,Z2031⟩⟩,⟨⟨(R u7 Z343 7),Z2652,(R Z4001 u86 86),(R u7 Z343 7)⟩,⟨(R u57 Z1253 57),(R u57 Z2927 57),(R Z4154 u114 114),(R u57 Z1253 57)⟩,⟨Z1726,Z3359,Z1726,Z1726⟩,⟨Z2185,Z3824,Z2185,Z2185⟩⟩,⟨⟨(R u7 Z714 7),(R u37 Z2712 37),Z4039,(R u7 Z714 7)⟩,⟨Z1413,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z1413,Z1413⟩,⟨Z1862,Z3620,Z1862,Z1862⟩,⟨(R u62 Z2332 62),Z3866,(R u62 Z2332 62),(R u62 Z2332 62)⟩⟩,⟨⟨Z917,Z2806,Z4075,Z917⟩,⟨Z1566,(R (R u62 (R Z3179 u58 58) 62) u64 64),Z1566,Z1566⟩,⟨(R u101 Z1934 101),Z3710,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2435,Z3923,Z2435,Z2435⟩⟩⟩,⟨⟨⟨(R u7 Z315 7),Z2600,(R Z3966 u78 78),(R u7 Z315 7)⟩,⟨Z1182,Z2875,(R Z4135 u106 106),Z1182⟩,⟨(R u30 Z1617 30),Z3308,(R u30 Z1617 30),(R u30 Z1617 30)⟩,⟨Z2056,Z3776,Z2056,Z2056⟩⟩,⟨⟨(R u71 Z368 71),Z2659,(R Z4007 u86 86),(R u71 Z368 71)⟩,⟨Z1347,(R u121 Z2939 121),Z1347,Z1347⟩,⟨Z1735,Z3432,Z1735,Z1735⟩,⟨(R (R Z2195 u44 44) u59 59),Z3829,(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩⟩,⟨⟨(R u71 Z740 71),Z2753,(R Z4044 u114 114),(R u71 Z740 71)⟩,⟨(R (R (R Z1496 u77 77) u89 89) u94 94),(R Z3099 u122 122),(R (R (R Z1496 u77 77) u89 89) u94 94),(R (R (R Z1496 u77 77) u89 89) u94 94)⟩,⟨Z1869,Z3649,Z1869,Z1869⟩,⟨(R u62 Z2343 62),Z3875,(R u62 Z2343 62),(R u62 Z2343 62)⟩⟩,⟨⟨(R u84 (R u82 Z997 82) 84),Z2817,Z4103,(R u84 (R u82 Z997 82) 84)⟩,⟨Z1581,(R (R Z3233 u59 59) u64 64),Z1581,Z1581⟩,⟨(R u37 (R u7 Z1971 7) 37),Z3716,(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩,⟨(R (R Z2460 u44 44) u64 64),(R Z3943 u76 76),(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z2616 u59 59),(R Z3972 u78 78),(R u71 Z321 71)⟩,⟨(R u84 Z1215 84),Z2906,(R Z4141 u114 114),(R u84 Z1215 84)⟩,⟨(R (R Z1655 u92 92) u94 94),Z3318,(R (R Z1655 u92 92) u94 94),(R (R Z1655 u92 92) u94 94)⟩,⟨(R u57 Z2070 57),Z3784,(R u57 Z2070 57),(R u57 Z2070 57)⟩⟩,⟨⟨Z503,(R u84 Z2680 84),(R (R Z4011 u86 86) u114 114),Z503⟩,⟨(R Z1364 u59 59),(R u121 Z3029 121),(R Z1364 u59 59),(R Z1364 u59 59)⟩,⟨Z1787,Z3534,Z1787,Z1787⟩,⟨Z2254,Z3854,Z2254,Z2254⟩⟩,⟨⟨Z771,Z2765,(R Z4056 u106 106),Z771⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z3104 u92 92) u122 122),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u37 (R Z1888 u5 5) 37),Z3665,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨(R u62 Z2348 62),Z3880,(R u62 Z2348 62),(R u62 Z2348 62)⟩⟩,⟨⟨(R (R (R Z1072 u69 69) u81 81) u86 86),Z2839,Z4113,(R (R (R Z1072 u69 69) u81 81) u86 86)⟩,⟨Z1585,Z3258,Z1585,Z1585⟩,⟨(R u101 (R u71 Z1997 71) 101),Z3722,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,⟨Z2480,(R Z3950 u76 76),Z2480,Z2480⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z2497 57),(R Z3955 u76 76),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1163 71),Z2858,Z4124,(R u71 Z1163 71)⟩,⟨Z1594,Z3295,Z1594,Z1594⟩,⟨Z2025,Z3756,Z2025,Z2025⟩⟩,⟨⟨(R u7 Z339 7),Z2648,(R Z3977 u78 78),(R u7 Z339 7)⟩,⟨Z1228,(R u57 Z2924 57),Z4148,Z1228⟩,⟨(R u37 (R u1 Z1677 1) 37),Z3333,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R (R (R Z2141 u10 10) u44 44) u58 58),Z3792,(R (R (R Z2141 u10 10) u44 44) u58 58),(R (R (R Z2141 u10 10) u44 44) u58 58)⟩⟩,⟨⟨(R u30 Z655 30),(R u84 Z2692 84),Z4034,(R u30 Z655 30)⟩,⟨(R (R (R Z1391 u75 75) u89 89) u92 92),(R u121 Z3040 121),(R (R (R Z1391 u75 75) u89 89) u92 92),(R (R (R Z1391 u75 75) u89 89) u92 92)⟩,⟨Z1818,Z3599,Z1818,Z1818⟩,⟨(R (R Z2275 u76 76) u106 106),Z3862,(R (R Z2275 u76 76) u106 106),(R (R Z2275 u76 76) u106 106)⟩⟩,⟨⟨Z782,(R u62 Z2771 62),Z4072,Z782⟩,⟨Z1553,(R u121 Z3143 121),Z1553,Z1553⟩,⟨(R u37 Z1908 37),Z3696,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2404,Z3885,Z2404,Z2404⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z2565 u18 18) u58 58),(R Z3963 u78 78),(R u84 Z186 84)⟩,⟨(R u71 Z1172 71),Z2863,(R Z4132 u106 106),(R u71 Z1172 71)⟩,⟨Z1600,Z3299,Z1600,Z1600⟩,⟨Z2034,Z3762,Z2034,Z2034⟩⟩,⟨⟨(R u7 Z344 7),Z2653,(R Z4002 u86 86),(R u7 Z344 7)⟩,⟨Z1342,(R u57 Z2928 57),(R Z4157 u114 114),Z1342⟩,⟨Z1727,Z3382,Z1727,Z1727⟩,⟨(R (R Z2191 u44 44) u59 59),Z3826,(R (R Z2191 u44 44) u59 59),(R (R Z2191 u44 44) u59 59)⟩⟩,⟨⟨(R u7 Z722 7),(R u37 Z2716 37),(R Z4041 u106 106),(R u7 Z722 7)⟩,⟨(R u30 Z1448 30),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u30 Z1448 30),(R u30 Z1448 30)⟩,⟨Z1865,Z3632,Z1865,Z1865⟩,⟨(R u62 Z2335 62),Z3868,(R u62 Z2335 62),(R u62 Z2335 62)⟩⟩,⟨⟨Z928,Z2808,Z4078,Z928⟩,⟨Z1571,Z3211,Z1571,Z1571⟩,⟨(R u101 Z1937 101),Z3712,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2439,(R Z3927 u114 114),Z2439,Z2439⟩⟩⟩,⟨⟨⟨(R u7 Z316 7),Z2606,(R Z3968 u78 78),(R u7 Z316 7)⟩,⟨Z1197,(R Z2880 u64 64),(R Z4136 u106 106),Z1197⟩,⟨Z1642,Z3309,Z1642,Z1642⟩,⟨Z2057,Z3778,Z2057,Z2057⟩⟩,⟨⟨(R u71 Z370 71),Z2661,(R (R Z4008 u86 86) u106 106),(R u71 Z370 71)⟩,⟨Z1349,(R u121 Z3026 121),Z1349,Z1349⟩,⟨(R (R (R (R Z1763 u66 66) u97 97) u106 106) u114 114),Z3433,(R (R (R (R Z1763 u66 66) u97 97) u106 106) u114 114),(R (R (R (R Z1763 u66 66) u97 97) u106 106) u114 114)⟩,⟨(R (R Z2219 u75 75) u105 105),Z3830,(R (R Z2219 u75 75) u105 105),(R (R Z2219 u75 75) u105 105)⟩⟩,⟨⟨(R u71 Z751 71),Z2754,Z4045,(R u71 Z751 71)⟩,⟨(R (R (R Z1498 u77 77) u89 89) u94 94),(R (R Z3100 u92 92) u122 122),(R (R (R Z1498 u77 77) u89 89) u94 94),(R (R (R Z1498 u77 77) u89 89) u94 94)⟩,⟨(R u37 Z1873 37),Z3656,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2344,Z3876,Z2344,Z2344⟩⟩,⟨⟨(R u84 (R u82 Z1000 82) 84),Z2829,(R Z4105 u106 106),(R u84 (R u82 Z1000 82) 84)⟩,⟨Z1582,(R (R Z3234 u59 59) u64 64),Z1582,Z1582⟩,⟨(R u37 (R u7 Z1973 7) 37),Z3718,(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩,⟨(R (R Z2461 u44 44) u64 64),(R Z3945 u76 76),(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z2618 u59 59),(R Z3973 u78 78),(R u71 Z331 71)⟩,⟨Z1217,Z2907,Z4142,Z1217⟩,⟨(R Z1657 u92 92),Z3324,(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨(R u57 Z2076 57),Z3786,(R u57 Z2076 57),(R u57 Z2076 57)⟩⟩,⟨⟨Z552,(R u84 Z2682 84),(R Z4012 u86 86),Z552⟩,⟨(R Z1365 u59 59),(R u121 Z3036 121),(R Z1365 u59 59),(R Z1365 u59 59)⟩,⟨Z1788,Z3572,Z1788,Z1788⟩,⟨Z2255,Z3858,Z2255,Z2255⟩⟩,⟨⟨Z773,Z2766,Z4067,Z773⟩,⟨(R u62 (R u30 Z1515 30) 62),(R u62 (R u57 Z3106 57) 62),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u101 Z1892 101),Z3666,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2382,Z3881,Z2382,Z2382⟩⟩,⟨⟨(R u30 Z1091 30),Z2841,(R Z4114 u106 106),(R u30 Z1091 30)⟩,⟨Z1586,Z3259,Z1586,Z1586⟩,⟨(R u101 (R u71 Z1999 71) 101),Z3724,(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,⟨Z2482,(R (R Z3951 u76 76) u106 106),Z2482,Z2482⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u121 Z2525 121),(R Z3956 u76 76),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1165 71),Z2859,Z4126,(R u71 Z1165 71)⟩,⟨Z1595,Z3296,Z1595,Z1595⟩,⟨Z2028,Z3758,Z2028,Z2028⟩⟩,⟨⟨(R u7 Z341 7),Z2649,(R Z3979 u78 78),(R u7 Z341 7)⟩,⟨(R u57 Z1248 57),(R u57 Z2925 57),Z4149,(R u57 Z1248 57)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z3337,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R (R (R Z2143 u10 10) u44 44) u58 58),Z3816,(R (R (R Z2143 u10 10) u44 44) u58 58),(R (R (R Z2143 u10 10) u44 44) u58 58)⟩⟩,⟨⟨(R u30 Z668 30),(R u84 Z2693 84),Z4035,(R u30 Z668 30)⟩,⟨Z1400,(R u121 Z3041 121),Z1400,Z1400⟩,⟨Z1831,Z3603,Z1831,Z1831⟩,⟨Z2299,Z3863,Z2299,Z2299⟩⟩,⟨⟨Z794,Z2776,(R Z4073 u114 114),Z794⟩,⟨Z1560,(R u121 Z3144 121),Z1560,Z1560⟩,⟨(R u37 Z1911 37),Z3707,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2414,(R Z3897 u78 78),Z2414,Z2414⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u76 76),(R (R Z2567 u18 18) u58 58),(R Z3964 u78 78),(R (R (R Z189 u66 66) u67 67) u76 76)⟩,⟨(R u71 Z1174 71),Z2869,(R Z4133 u106 106),(R u71 Z1174 71)⟩,⟨Z1605,Z3300,Z1605,Z1605⟩,⟨Z2049,Z3763,Z2049,Z2049⟩⟩,⟨⟨(R u71 Z365 71),Z2655,(R Z4003 u86 86),(R u71 Z365 71)⟩,⟨Z1343,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4161,Z1343⟩,⟨Z1729,Z3384,Z1729,Z1729⟩,⟨(R (R Z2193 u44 44) u59 59),Z3827,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩⟩,⟨⟨(R u7 Z723 7),(R u101 Z2729 101),Z4042,(R u7 Z723 7)⟩,⟨(R (R (R Z1494 u77 77) u89 89) u94 94),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R (R (R Z1494 u77 77) u89 89) u94 94),(R (R (R Z1494 u77 77) u89 89) u94 94)⟩,⟨Z1867,Z3644,Z1867,Z1867⟩,⟨(R u62 Z2341 62),Z3873,(R u62 Z2341 62),(R u62 Z2341 62)⟩⟩,⟨⟨(R u84 Z952 84),Z2811,Z4087,(R u84 Z952 84)⟩,⟨Z1572,Z3226,Z1572,Z1572⟩,⟨(R u101 Z1938 101),Z3713,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z3939 u76 76) u78 78),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z2613,(R Z3970 u78 78),(R u7 (R Z317 u5 5) 7)⟩,⟨Z1198,(R Z2881 u64 64),(R Z4139 u106 106),Z1198⟩,⟨(R (R Z1653 u92 92) u94 94),Z3310,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨Z2059,Z3780,Z2059,Z2059⟩⟩,⟨⟨Z386,Z2678,(R Z4009 u86 86),Z386⟩,⟨Z1353,(R u121 Z3027 121),Z1353,Z1353⟩,⟨Z1765,Z3439,Z1765,Z1765⟩,⟨(R (R Z2220 u75 75) u105 105),Z3833,(R (R Z2220 u75 75) u105 105),(R (R Z2220 u75 75) u105 105)⟩⟩,⟨⟨Z758,(R u62 Z2758 62),Z4046,Z758⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R Z3101 u92 92) u122 122),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u37 Z1879 37),Z3661,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u62 Z2345 62),Z3877,(R u62 Z2345 62),(R u62 Z2345 62)⟩⟩,⟨⟨(R u84 (R u82 Z1008 82) 84),Z2833,Z4107,(R u84 (R u82 Z1008 82) 84)⟩,⟨Z1583,(R (R Z3236 u59 59) u64 64),Z1583,Z1583⟩,⟨(R u37 (R u7 Z1974 7) 37),Z3719,(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩,⟨Z2471,(R Z3948 u76 76),Z2471,Z2471⟩⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z2641,(R (R Z3974 u78 78) u114 114),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u84 Z1225 84),Z2910,Z4143,(R u84 Z1225 84)⟩,⟨(R (R Z1658 u92 92) u94 94),Z3327,(R (R Z1658 u92 92) u94 94),(R (R Z1658 u92 92) u94 94)⟩,⟨Z2122,Z3787,Z2122,Z2122⟩⟩,⟨⟨(R (R Z569 u10 10) u44 44),(R u84 Z2683 84),(R Z4013 u86 86),(R (R Z569 u10 10) u44 44)⟩,⟨(R (R (R Z1388 u75 75) u89 89) u92 92),(R u121 Z3037 121),(R (R (R Z1388 u75 75) u89 89) u92 92),(R (R (R Z1388 u75 75) u89 89) u92 92)⟩,⟨Z1799,Z3575,Z1799,Z1799⟩,⟨Z2257,Z3859,Z2257,Z2257⟩⟩,⟨⟨Z776,(R u62 Z2767 62),Z4068,Z776⟩,⟨(R u62 (R u30 Z1516 30) 62),(R u62 (R u57 Z3112 57) 62),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3668,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩,⟨Z2383,Z3882,Z2383,Z2383⟩⟩,⟨⟨(R Z1099 u18 18),Z2843,(R Z4115 u106 106),(R Z1099 u18 18)⟩,⟨Z1588,Z3260,Z1588,Z1588⟩,⟨(R u101 (R u71 Z2000 71) 101),Z3735,(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,⟨Z2488,(R Z3952 u76 76),Z2488,Z2488⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2042415 ok2042415)
