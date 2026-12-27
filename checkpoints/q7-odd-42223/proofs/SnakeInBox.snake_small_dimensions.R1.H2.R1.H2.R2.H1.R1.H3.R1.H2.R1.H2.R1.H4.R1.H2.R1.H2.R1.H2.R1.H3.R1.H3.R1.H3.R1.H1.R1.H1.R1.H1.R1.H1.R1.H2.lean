import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1453876 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3424597) (lf 155653) (lf 155653)) (lf 99517413499043) (lf 15705260236) (lf 1080992019110461640)) (node (node (lf 1140957193) (lf 3441023) (lf 1140957193) (lf 1140957193)) (lf 8707655931444491223180) (lf 134705007239381) (lf 1144046262788374702)) (node (lf 118207768879251) (lf 171527639564312) (lf 14698569883) (lf 139104664527069)) (node (lf 6375596055) (lf 106115691421873) (lf 1013431976714698912) (lf 3375385))) (node (node (node (lf 11074084997) (lf 3342687) (lf 11074084997) (lf 11074084997)) (lf 1892519) (lf 14832738445) (lf 62129722712165)) (node (node (lf 1543675923) (lf 1835104) (lf 1543675923) (lf 1543675923)) (lf 35737416622125) (lf 122610110881943) (lf 1007715)) (node (lf 88520954929289) (lf 103916399599773) (lf 139103053766869) (lf 140203773386943)) (node (lf 35736342732825) (lf 125907840344261) (lf 1876069) (lf 3178789))) (node (node (node (lf 9731907717) (lf 3506535) (lf 9731907717) (lf 9731907717)) (lf 127555161325704) (lf 132506252353737) (lf 139104127639725)) (node (lf 46731190542357) (lf 16174817457) (lf 53332287332425) (lf 16980549813)) (node (lf 120407194837147) (lf 9298023808194401632412) (lf 1826911) (lf 3162371)) (node (lf 123708011454621) (lf 179226167279687) (lf 8707908163813707907236) (lf 3178809))) (node (node (node (lf 95117487743109) (lf 3473779) (lf 95117487743109) (lf 95117487743109)) (lf 1053944579064422562) (lf 14698586323) (lf 62129856929895)) (node (lf 117110136316053) (lf 1387137825643986964) (lf 1008925627905638552) (lf 8255266875)) (node (lf 121508719763613) (lf 140200686117039) (lf 140202699612375) (lf 3211529)) (node (lf 15235063971) (lf 128107668906183) (lf 1071984270166769830) (lf 3211591)))) (node (node (node (node (lf 1335443) (lf 3359063) (lf 1335443) (lf 1335443)) (lf 11611185285) (lf 6241755205) (lf 7449960547)) (node (node (lf 9731940489) (lf 94568469331996) (lf 9731940489) (lf 9731940489)) (lf 7449485359) (lf 9003002018649834406036) (lf 111225344864161882050265136)) (node (lf 14429642899) (lf 105016045559963) (lf 53332555817045) (lf 1139548161054572732)) (node (lf 10805829783) (lf 106115624206496) (lf 6913040483) (lf 3522841))) (node (node (node (lf 13221601413) (lf 3514795) (lf 13221601413) (lf 13221601413)) (lf 11208532105) (lf 53331750395977) (lf 68727060930661)) (node (node (lf 10403094675) (lf 1966192) (lf 10403094675) (lf 10403094675)) (lf 11216124826914795126800) (lf 999917878962176198) (lf 811059)) (node (lf 720660063086346376) (lf 106115557138589) (lf 139103322218709) (lf 140203706269886)) (node (lf 53330676293657) (lf 125907571875973) (lf 13134550210374361710628) (lf 3440941))) (node (node (node (lf 10268844169) (lf 3506539) (lf 10268844169) (lf 10268844169)) (lf 58827831877675) (lf 1080987069898653896) (lf 139104396091597)) (node (lf 46732801122309) (lf 3959857203) (lf 12691792317210438467608) (lf 1135041811574325428)) (node (lf 981871590655615122) (lf 35738356244511) (lf 53332690001951) (lf 3252619)) (node (lf 123708011454609) (lf 15436792007) (lf 1892455) (lf 3440955))) (node (node (node (lf 112711552868493) (lf 3252619) (lf 112711552868493) (lf 112711552868493)) (lf 59926403964965) (lf 981902380739747986) (lf 69826438291503)) (node (lf 117110136283269) (lf 134153036538020) (lf 1794139) (lf 16980599003)) (node (lf 121508719730829) (lf 17114325179) (lf 1144037465621479582) (lf 3244301)) (node (lf 1351717) (lf 128107668971721) (lf 57731273498697) (lf 3162443)))) (node (node (node (node (lf 2483101701) (lf 3490135) (lf 2483101701) (lf 2483101701)) (lf 15369281669) (lf 7315496973) (lf 15906726059)) (node (node (lf 10805715081) (lf 1474612) (lf 10805715081) (lf 10805715081)) (lf 12819243183) (lf 1761367) (lf 1085498367919587504)) (node (lf 31337759301653) (lf 1126003273486385306) (lf 53332555767837) (lf 8523833455)) (node (lf 12819095707) (lf 55530505183301) (lf 6913024035) (lf 3326235))) (node (node (node (lf 7231862348606289805445) (lf 3424613) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11879620745) (lf 12396644407632368042000) (lf 68726792429645)) (node (lf 945840594210685075) (lf 12953460911) (lf 999917328870719638) (lf 2007267)) (node (lf 972865490711117960) (lf 139101174472861) (lf 139103322218653) (lf 8523849793)) (node (lf 106113677910169) (lf 125908377182341) (lf 130307497681061) (lf 3506479))) (node (node (node (lf 900803498022609028) (lf 3309935) (lf 900803498022609028) (lf 900803498022609028)) (lf 102816082665643) (lf 1728595) (lf 139104127590573)) (node (lf 99516339626131) (lf 1482805) (lf 123709622509769) (lf 1684415537855905878)) (node (lf 51129237069837) (lf 69823216705583) (lf 12913153249393756520478) (lf 3449251)) (node (lf 8265006124671624741008) (lf 57729259986953) (lf 108203214755541699262988326) (lf 3350935))) (node (node (node (lf 918828892453707908) (lf 3375485) (lf 918828892453707908) (lf 918828892453707908)) (lf 11068532859376786292772) (lf 12544182333624451366932) (lf 132507192090855)) (node (lf 7822230220957683957892) (lf 12819161239) (lf 6241869851) (lf 17114816699)) (node (lf 8117414157133615939724) (lf 17114325151) (lf 106389051217826615441096736) (lf 3260687)) (node (lf 29140078338053) (lf 8560262138234951729288) (lf 15638257893) (lf 3293515)))) (node (node (node (node (lf 2483200005) (lf 3244381) (lf 2483200005) (lf 2483200005)) (lf 56628003266595) (lf 14832738501) (lf 15772442795)) (node (node (lf 14027071633) (lf 1736788) (lf 14027071633) (lf 14027071633)) (lf 16040452267) (lf 103367511405016791359471638) (lf 1007735)) (node (lf 84628054252200188107210772) (lf 139101174472891) (lf 105181121531399715726917660) (lf 115457101795695841518534718)) (node (lf 14966841503) (lf 55531042086981) (lf 15772475619) (lf 3522845))) (node (node (node (lf 40133852274697) (lf 3359079) (lf 40133852274697) (lf 40133852274697)) (lf 127555161342116) (lf 114912724066449) (lf 132507057873125)) (node (lf 29139004465171) (lf 16174686381) (lf 48934106603545) (lf 1859795)) (node (lf 50031738724379) (lf 139100905906333) (lf 139103053652125) (lf 8389533793)) (node (lf 106113677893785) (lf 1026937276696404100) (lf 130307497435301) (lf 3424565))) (node (node (node (lf 42334217805837) (lf 3482023) (lf 42334217805837) (lf 42334217805837)) (lf 102816082649251) (lf 6107619411) (lf 8855504637150434525356)) (node (lf 99516339658901) (lf 11363446580124630417428) (lf 123709622493337) (lf 8389615675)) (node (lf 103914654638235) (lf 106115691405471) (lf 123710025195679) (lf 3514795)) (node (lf 6644129827) (lf 99135754527523827993837576) (lf 131407143526599) (lf 3473729))) (node (node (node (lf 1433745) (lf 3539325) (lf 1433745) (lf 1433745)) (lf 103915460010125) (lf 119311307530437) (lf 140203907735727)) (node (lf 47830836387863) (lf 1360022) (lf 14832853147) (lf 8389615709)) (node (lf 4228128799) (lf 4362592289) (lf 123709890961617) (lf 3522835)) (node (lf 10773348923200854310916) (lf 181426532859980) (lf 132506789388489) (lf 3227987))))) (node (node (node (node (node (lf 141839281831940) (lf 3473749) (lf 141839281831940) (lf 141839281831940)) (lf 125905692565667) (lf 1679437) (lf 1925227)) (node (node (lf 3288473609) (lf 3473791) (lf 3288473609) (lf 3288473609)) (lf 8707709976289488486540) (lf 134705007206549) (lf 1144045712696983726)) (node (lf 10671562903) (lf 11585104751532957909034) (lf 16846119067) (lf 139104127525053)) (node (lf 6375858207) (lf 106115691421857) (lf 1013431976446263456) (lf 3408153))) (node (node (node (lf 13221568645) (lf 3408225) (lf 13221568645) (lf 13221568645)) (lf 15503515811) (lf 15906480269) (lf 62129722712109)) (node (node (lf 1812127763) (lf 1867876) (lf 1812127763) (lf 1812127763)) (lf 62126769446959) (lf 119311441649815) (lf 1007699)) (node (lf 119307817394327) (lf 139100906021037) (lf 121510733455517) (lf 140204511707358)) (node (lf 53328528777241) (lf 112713432342661) (lf 59930162274341) (lf 3227941))) (node (node (node (lf 110510650499205) (lf 3539303) (lf 110510650499205) (lf 110510650499205)) (lf 1400875) (lf 123709085524113) (lf 139104396091621)) (node (lf 29138736029701) (lf 16174686353) (lf 53332287332377) (lf 16443547861)) (node (lf 102814874558611) (lf 9298010295745849426076) (lf 53332690034775) (lf 3187075)) (node (lf 106113677861009) (lf 127008023060679) (lf 9003056068993060733092) (lf 3277113))) (node (node (node (lf 112709673787525) (lf 3506547) (lf 112709673787525) (lf 112709673787525)) (lf 1417261) (lf 14295916691) (lf 69826572574823)) (node (lf 99516339626117) (lf 1387139475112755220) (lf 977398781112287384) (lf 8255135803)) (node (lf 103914386137229) (lf 140200686117023) (lf 140202699612319) (lf 3326217)) (node (lf 11476983971) (lf 119311039013061) (lf 1071983720075411622) (lf 3375433)))) (node (node (node (node (lf 10872832132) (lf 3408215) (lf 10872832132) (lf 10872832132)) (lf 15369347237) (lf 7315497029) (lf 109412288176133265261609002)) (node (node (lf 10805715085) (lf 1277980) (lf 10805715085) (lf 10805715085)) (lf 7449468967) (lf 9002984002601856041108) (lf 132507192107241)) (node (lf 14429708439) (lf 855787295844155546) (lf 68725718605909) (lf 1139548160517701820)) (node (lf 12819112095) (lf 106115489988768) (lf 7181475939) (lf 3195163))) (node (node (node (lf 11074183301) (lf 3539297) (lf 11074183301) (lf 11074183301)) (lf 15637733541) (lf 62127843418185) (lf 62129722662989)) (node (node (lf 14161191059) (lf 2064508) (lf 14161191059) (lf 14161191059)) (lf 11879702701) (lf 999917878962176150) (lf 679987)) (node (lf 972865490711134356) (lf 139101174472885) (lf 123709890928797) (lf 1148555359906676926)) (node (lf 88521357631641) (lf 125908377247941) (lf 13134568224772871192612) (lf 3457325))) (node (node (node (lf 110511187435657) (lf 3309933) (lf 110511187435657) (lf 110511187435657)) (lf 32438747488291) (lf 1008921229187940496) (lf 139104396091565)) (node (lf 86321931657363) (lf 3557187619) (lf 123709622509781) (lf 8523800679)) (node (lf 981886983952629915) (lf 69823350956091) (lf 69825498701855) (lf 3285391)) (node (lf 7084274890716363292816) (lf 1646665) (lf 108203214782563847118798918) (lf 3473723))) (node (node (node (lf 95118293049477) (lf 3449251) (lf 95118293049477) (lf 95118293049477)) (lf 59926403964941) (lf 1744981) (lf 13503521126143666995246)) (node (lf 6641530511650192507012) (lf 134153036538004) (lf 6376104027) (lf 16980598971)) (node (lf 6936696433977169445004) (lf 140200551866543) (lf 1144036915530088606) (lf 3162383)) (node (lf 29140078338083) (lf 8560262142083443769540) (lf 62129454243913) (lf 3195211)))) (node (node (node (node (lf 4630585349) (lf 3539287) (lf 4630585349) (lf 4630585349)) (lf 99517413499013) (lf 14027432133) (lf 16040943843)) (node (node (lf 11879456905) (lf 1523770) (lf 11879456905) (lf 11879456905)) (lf 16040468655) (lf 103367511432038939215151174) (lf 1085498367919390896)) (node (lf 31337759285257) (lf 1126004372998013082) (lf 68725987057693) (lf 8523833439)) (node (lf 14966579355) (lf 55531042054213) (lf 15504023779) (lf 3391773))) (node (node (node (lf 1122313) (lf 3457381) (lf 1122313) (lf 1122313)) (lf 15637815461) (lf 12396716473473078755344) (lf 68726792429613)) (node (lf 1220629) (lf 16174686383) (lf 1777753) (lf 2007251)) (node (lf 1269787) (lf 103915996946589) (lf 139103053717709) (lf 8523751521)) (node (lf 123705863954585) (lf 1026937276964864197) (lf 125909316706469) (lf 3178801))) (node (node (node (lf 1155085) (lf 3342703) (lf 1155085) (lf 1155085)) (lf 102815948431523) (lf 5839167571) (lf 130307497500845)) (node (lf 117108525670547) (lf 31339638579237) (lf 123709622509721) (lf 2056315)) (node (lf 10477894764999764770828) (lf 11732696719070832476190) (lf 12913288357932669026334) (lf 3457285)) (node (lf 8265006124671490523280) (lf 57729259970569) (lf 108203214782563847118569510) (lf 3375425))) (node (node (node (lf 385055) (lf 3391869) (lf 385055) (lf 385055)) (lf 11068532859376786243596) (lf 12544200348022960848916) (lf 140203907735787)) (node (lf 7822230220957885309060) (lf 12752044182) (lf 14967087323) (lf 16846250171)) (node (lf 8117414155484147122316) (lf 9371810785588751483038) (lf 123710025212121) (lf 3293455)) (node (lf 55528894341157) (lf 8560262142083443769480) (lf 132506789404873) (lf 3342667)))) (node (node (node (node (lf 4630814725) (lf 3277149) (lf 4630814725) (lf 4630814725)) (lf 161631296610338) (lf 15906480325) (lf 16846250155)) (node (node (lf 14027202705) (lf 126458199326806) (lf 14027202705) (lf 14027202705)) (lf 12819226791) (lf 103367511432038939215052822) (lf 974947)) (node (lf 84628054252200188107194376) (lf 103916399665325) (lf 123709890978005) (lf 140204578824415)) (node (lf 1318945) (lf 55531042021381) (lf 15504007331) (lf 3440927))) (node (node (node (lf 1188963496839159812) (lf 3408231) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 1044931881714614408) (lf 132506252353741) (lf 139104396091627)) (node (lf 46732801122323) (lf 106114751766673) (lf 53332287348809) (lf 137455329886418)) (node (lf 10404368998033204142098) (lf 7084401006900703232156) (lf 8265136760400524181660) (lf 8389533761)) (node (lf 123705863938201) (lf 1026937276964839556) (lf 134705543946405) (lf 3473717))) (node (node (node (lf 9887797112474236461060) (lf 3359091) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 129205167022243) (lf 5839151123) (lf 9298226494919463764140)) (node (lf 117108525703317) (lf 1387139475112869924) (lf 119311307448473) (lf 8523833451)) (node (lf 103914386186381) (lf 12953575599) (lf 140202833862871) (lf 3522821)) (node (lf 87650737709102135901454371) (lf 99135754527527676485877768) (lf 1071984270166999238) (lf 3522881))) (node (node (node (lf 1433759) (lf 3359103) (lf 1433759) (lf 1433759)) (lf 130304812884133) (lf 121510330785941) (lf 140203773485287)) (node (lf 1252017190694215698) (lf 12752044182) (lf 14967070931) (lf 1711436586065690716)) (node (lf 2080595991) (lf 4362543153) (lf 123709622460577) (lf 3211543)) (node (lf 11611185315) (lf 1794253) (lf 16175145189) (lf 3342675))))) (node (node (node (node (node (lf 1204357) (lf 3490133) (lf 1204357) (lf 1204357)) (lf 125906229436579) (lf 5436448837) (lf 7449976939)) (node (node (lf 5435957257) (lf 3506559) (lf 5435957257) (lf 5435957257)) (lf 8707709976289488437388) (lf 9003002018649834406084) (lf 1974385)) (node (lf 14429659287) (lf 11585104751532957909018) (lf 9224371956933029675162) (lf 1139548161054703836)) (node (lf 86441664369572614550798358) (lf 106115624304816) (lf 1013430876934635680) (lf 3424537))) (node (node (node (lf 10000375941) (lf 3440993) (lf 10000375941) (lf 10000375941)) (lf 15503581351) (lf 8707854109071898083468) (lf 68726792478821)) (node (node (lf 82814444134824463330082835) (lf 1884262) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 35737416605713) (lf 122609976631495) (lf 1007667)) (node (lf 119307280507017) (lf 139100906021021) (lf 139103053766813) (lf 140204511707326)) (node (lf 53330676293661) (lf 125908377215173) (lf 13134568226422340206660) (lf 3211559))) (node (node (node (lf 10268778629) (lf 3391851) (lf 10268778629) (lf 10268778629)) (lf 32438747504683) (lf 132505178546321) (lf 132507057823949)) (node (lf 46732801155093) (lf 132504104607889) (lf 48933972287513) (lf 16443547829)) (node (lf 120409073885339) (lf 1564735) (lf 69825498701915) (lf 3195139)) (node (lf 123705863905425) (lf 14362935495) (lf 9003074083391570215076) (lf 3359035))) (node (node (node (lf 95118293082253) (lf 3539315) (lf 95118293082253) (lf 95118293082253)) (lf 26941055131661) (lf 14698602707) (lf 62129856897071)) (node (lf 117108525670533) (lf 103915996881045) (lf 1008925627905540248) (lf 17114833147)) (node (lf 121506572181645) (lf 12819325103) (lf 140202699579551) (lf 3178765)) (node (lf 15235113123) (lf 128107668906181) (lf 1908841) (lf 3457353)))) (node (node (node (node (lf 1089541) (lf 3424599) (lf 1089541) (lf 1089541)) (lf 12148056197) (lf 5167947789) (lf 16040960235)) (node (node (lf 11879456909) (lf 131952938975276) (lf 11879456909) (lf 11879456909)) (lf 91277957943850287122169894) (lf 9003002017000365523092) (lf 132507192107217)) (node (lf 963857191877664914) (lf 1126004373065261226) (lf 51133398294557) (lf 1139544861982818492)) (node (lf 14966595743) (lf 1613893) (lf 6778806307) (lf 3244315))) (node (node (node (lf 13221666949) (lf 3375461) (lf 13221666949) (lf 13221666949)) (lf 11879637129) (lf 62128917192777) (lf 62129722662957)) (node (node (lf 10403111059) (lf 2080894) (lf 10403111059) (lf 10403111059)) (lf 106114751783085) (lf 972895731106496662) (lf 13651140118577370775602)) (node (lf 972861642219094152) (lf 106115557073053) (lf 139103322218701) (lf 8523849841)) (node (lf 106113677910173) (lf 117111747289221) (lf 13134568226422339960868) (lf 3522861))) (node (node (node (lf 13490069641) (lf 3211631) (lf 13490069641) (lf 13490069641)) (lf 58827831894059) (lf 1080978823225868432) (lf 132507057627309)) (node (lf 99516071190675) (lf 3557187603) (lf 119311441764553) (lf 8523800663)) (node (lf 981886983952621714) (lf 69823350956079) (lf 69825364451415) (lf 3326211)) (node (lf 8264866511433774596240) (lf 40136939708425) (lf 108203214782563847118798886) (lf 3522875))) (node (node (node (lf 112710479093893) (lf 3187075) (lf 112710479093893) (lf 112710479093893)) (lf 59926672416781) (lf 12544200349672429731908) (lf 13503584177088541573166)) (node (lf 7822122132367603810436) (lf 134152566636692) (lf 6241869907) (lf 17114816747)) (node (lf 8117288054694580748428) (lf 140200551866527) (lf 1843297) (lf 3211535)) (node (lf 55528357404707) (lf 7969930299079227113608) (lf 62129454227529) (lf 3244363)))) (node (node (node (node (lf 2483134469) (lf 3342681) (lf 2483134469) (lf 2483134469)) (lf 8412526040113556504708) (lf 14832771277) (lf 16846282987)) (node (node (lf 14026940553) (lf 1572928) (lf 14026940553) (lf 14026940553)) (lf 11745452199) (lf 103366625961301253300994070) (lf 1085498367650955440)) (node (lf 84626873552489231146975240) (lf 106115557187765) (lf 51132995575837) (lf 8523735135)) (node (lf 12819095703) (lf 46734143692805) (lf 15772459235) (lf 3440925))) (node (node (node (lf 40133315338245) (lf 3506533) (lf 40133315338245) (lf 40133315338245)) (lf 15637717129) (lf 123709085556937) (lf 59930162339885)) (node (lf 29138736029715) (lf 12953460909) (lf 53332287348821) (lf 2056419)) (node (lf 32437673631771) (lf 139100905971885) (lf 121510330736797) (lf 8523751489)) (node (lf 123708011454623) (lf 954875284611965060) (lf 130307766132901) (lf 3375413))) (node (node (node (lf 24740957921293) (lf 3408241) (lf 24740957921293) (lf 24740957921293)) (lf 129204227498147) (lf 6107603027) (lf 139104127393965)) (node (lf 117110136283283) (lf 31339638579221) (lf 119311441666201) (lf 8523849851)) (node (lf 10478164982626875818004) (lf 12953575611) (lf 123710025195735) (lf 3482023)) (node (lf 1335331) (lf 99135754527527676485877828) (lf 108203214782563297027211302) (lf 3408193))) (node (node (node (lf 148437157003280) (lf 3416479) (lf 148437157003280) (lf 148437157003280)) (lf 103915728511141) (lf 12544200349672429617172) (lf 140203907735783)) (node (lf 1237015) (lf 1556646) (lf 14832853203) (lf 16846119099)) (node (lf 8117414157133615890572) (lf 1581121) (lf 123710025179345) (lf 3326223)) (node (lf 55528357404677) (lf 8560262142083443753096) (lf 16175145191) (lf 3178833)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3244383) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1368227) (lf 13758931085) (lf 9224444023324234498218)) (node (node (lf 7674638256168252833928) (lf 1753174) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040583343) (lf 119311441748119) (lf 974931)) (node (lf 84122774184073) (lf 103916399665309) (lf 139103322218715) (lf 140204578824383)) (node (lf 18144022470681) (lf 11953940561512800755716) (lf 15772442787) (lf 3359011))) (node (node (node (lf 1188989885118226436) (lf 3424615) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 127554490237064) (lf 123709085556881) (lf 132507057873069)) (node (lf 15944596496389) (lf 132503030833297) (lf 53332287348761) (lf 16980549861)) (node (lf 87421711769747) (lf 9298023808194401697964) (lf 9298167940976811344028) (lf 8389402689)) (node (lf 106113677893777) (lf 1630279) (lf 9003074085041039229124) (lf 3506485))) (node (node (node (lf 9887797121270329483268) (lf 3391859) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1053937981860438178) (lf 12470404365078758055954) (lf 9298240007367613317292)) (node (lf 99516071190661) (lf 1387139475112869908) (lf 123709622395033) (lf 8523833435)) (node (lf 121508719730843) (lf 12953575583) (lf 123710025162911) (lf 3547567)) (node (lf 11208532131) (lf 119310502125765) (lf 1071984270166999206) (lf 3547567))) (node (node (node (lf 11678236816) (lf 3383707) (lf 11678236816) (lf 11678236816)) (lf 6936768500368374268044) (lf 117112149942421) (lf 140203773452463)) (node (lf 1252047977422446610) (lf 12752044182) (lf 16846151899) (lf 139105067180221)) (node (lf 4228112411) (lf 4362477601) (lf 1013431976714764496) (lf 3227927)) (node (lf 12148056227) (lf 1925325) (lf 15638241481) (lf 3375445))))) (node (node (node (node (node (lf 1335429) (lf 3539285) (lf 1335429) (lf 1335429)) (lf 12148121765) (lf 7315529805) (lf 7315742763)) (node (node (lf 5436088337) (lf 1245208) (lf 5436088337) (lf 5436088337)) (lf 3288719403) (lf 8117540287063797563540) (lf 62129856946257)) (node (lf 10671546515) (lf 11585104749883086422042) (lf 1810525) (lf 1139548161054703804)) (node (lf 10805829787) (lf 106115624304800) (lf 1859683) (lf 3490073))) (node (node (node (lf 11074117765) (lf 3490145) (lf 11074117765) (lf 11074117765)) (lf 11879637157) (lf 1712209) (lf 59930565189677)) (node (node (lf 10134659219) (lf 139653412798566) (lf 10134659219) (lf 10134659219)) (lf 62126769446957) (lf 122609976533143) (lf 811091)) (node (lf 88520954912905) (lf 106115557138605) (lf 123709890928845) (lf 140204511576254)) (node (lf 35736342700049) (lf 117111478853765) (lf 13134568226422340206628) (lf 3260711))) (node (node (node (lf 13490004101) (lf 3441003) (lf 13490004101) (lf 13490004101)) (lf 32438613270563) (lf 132506252353681) (lf 132507057823917)) (node (lf 46732801187861) (lf 8855301943827497320592) (lf 53332287234073) (lf 16443416757)) (node (lf 837756402579759250) (lf 35738356244527) (lf 69825498701911) (lf 3227907)) (node (lf 123708011454617) (lf 15436677319) (lf 9003074085041038983332) (lf 3391803))) (node (node (node (lf 112710479126669) (lf 3228023) (lf 112710479126669) (lf 112710479126669)) (lf 24741897609229) (lf 14430134419) (lf 69826438324327)) (node (lf 117110136348821) (lf 103366241058964) (lf 1008925627771322520) (lf 16980599019)) (node (lf 121508719730837) (lf 12819325087) (lf 1008928926708973726) (lf 3195149)) (node (lf 1017906985415508131) (lf 119310502109321) (lf 62129454243941) (lf 3490121)))) (node (node (node (node (lf 872488965) (lf 3473751) (lf 872488965) (lf 872488965)) (lf 15369412773) (lf 6241755149) (lf 15906726115)) (node (node (lf 14026940557) (lf 1409068) (lf 14026940557) (lf 14026940557)) (lf 11879702699) (lf 9003002018649834291348) (lf 1085498367919587536)) (node (lf 1253401) (lf 1126004373065261210) (lf 68725987057749) (lf 2089087)) (node (lf 10671579287) (lf 46734412161093) (lf 7181492323) (lf 3277083))) (node (node (node (lf 13221798021) (lf 3391845) (lf 13221798021) (lf 13221798021)) (lf 15637815463) (lf 53331750363153) (lf 68727060930605)) (node (lf 14161207443) (lf 132503030849709) (lf 999917878962077846) (lf 2056437)) (node (lf 972865490711134344) (lf 139101174472877) (lf 123709890863261) (lf 8523849825)) (node (lf 123705863954589) (lf 125907840311429) (lf 130307766132963) (lf 3457327))) (node (node (node (lf 13490135177) (lf 3285391) (lf 13490135177) (lf 13490135177)) (lf 58827831861283) (lf 1080987069898653840) (lf 139104127590605)) (node (lf 117108257235091) (lf 3959840803) (lf 119311441764505) (lf 7986798679)) (node (lf 1286173) (lf 69823350956063) (lf 69825364418591) (lf 3350935)) (node (lf 8265006124671624773784) (lf 44535120453641) (lf 108202919607636519910162470) (lf 3277119))) (node (node (node (lf 112711552966797) (lf 3219847) (lf 112711552966797) (lf 112711552966797)) (lf 59926403915789) (lf 12544200349672429731860) (lf 13503584176538450182190)) (node (lf 7822230220957885309074) (lf 1098981675319459988) (lf 8255152219) (lf 17114816731)) (node (lf 8117414157133615939732) (lf 17114325167) (lf 6510338081) (lf 3244303)) (node (lf 55528894275619) (lf 8560226109437932765320) (lf 132506789404901) (lf 3260747)))) (node (node (node (node (lf 4630618117) (lf 3195229) (lf 4630618117) (lf 4630618117)) (lf 1368103) (lf 15906513101) (lf 16040943787)) (node (node (lf 11879587985) (lf 1638472) (lf 11879587985) (lf 11879587985)) (lf 12819226795) (lf 103367511432038939215151126) (lf 1085497268139327664)) (node (lf 84628054144109948558278664) (lf 106115557187757) (lf 68725718556701) (lf 8523604031)) (node (lf 14966579351) (lf 55530236715013) (lf 15369789603) (lf 3490077))) (node (node (node (lf 40133852209157) (lf 3539301) (lf 40133852209157) (lf 40133852209157)) (lf 96768164659336) (lf 132505178579145) (lf 110016382146554406048989228)) (node (lf 46730922074131) (lf 11879686289) (lf 48934106603593) (lf 2056403)) (node (lf 32437539397651) (lf 139100905971869) (lf 139103053717661) (lf 8523620417)) (node (lf 88521223381137) (lf 1026932878649892996) (lf 128108474179749) (lf 3391797))) (node (node (node (lf 24740957888517) (lf 3457393) (lf 24740957888517) (lf 24740957888517)) (lf 129205167038635) (lf 5704933395) (lf 9298240007368016167084)) (node (lf 86321931657349) (lf 31339638464533) (lf 123709622493385) (lf 8389615723)) (node (lf 10478164982626875768844) (lf 106115691405487) (lf 140202833862875) (lf 3490053)) (node (lf 2885984291) (lf 99135164195684672269221896) (lf 131407277777123) (lf 3440961))) (node (node (node (lf 1302673) (lf 3441021) (lf 1302673) (lf 1302673)) (lf 130304812916909) (lf 121510599237843) (lf 132507192058031)) (node (lf 47830433718291) (lf 1556630) (lf 16846135515) (lf 2072701)) (node (lf 2214846491) (lf 4362592313) (lf 123710025179297) (lf 3391763)) (node (lf 55528894275589) (lf 876621) (lf 15638257865) (lf 3211601)))) (node (node (node (node (lf 10000343173) (lf 3318163) (lf 10000343173) (lf 10000343173)) (lf 1433767) (lf 15906611405) (lf 1941613)) (node (node (lf 1204243) (lf 139652339056726) (lf 1204243) (lf 1204243)) (lf 1450033) (lf 122610110881991) (lf 974899)) (node (lf 119307280507029) (lf 139100906021045) (lf 123709890977949) (lf 140204578693311)) (node (lf 35736342749209) (lf 117111747322053) (lf 1053968771944571042) (lf 3522851))) (node (node (node (lf 84122371432581) (lf 3457383) (lf 84122371432581) (lf 84122371432581)) (lf 127555161342088) (lf 132505178579089) (lf 139104127639781)) (node (lf 29139004497941) (lf 12953460881) (lf 48934106505241) (lf 16980549845)) (node (lf 102815008792731) (lf 9298023808194401697948) (lf 9298167940976408625308) (lf 7584096321)) (node (lf 123705863938193) (lf 56630687899719) (lf 9003074085041039229092) (lf 3522869))) (node (node (node (lf 86321394720901) (lf 3424627) (lf 86321394720901) (lf 86321394720901)) (lf 1053944579064430763) (lf 14430150867) (lf 1957999)) (node (lf 117108257235077) (lf 11363446580124630417428) (lf 1008925627905638600) (lf 8523833403)) (node (lf 103914654638229) (lf 17114341567) (lf 140202833862815) (lf 3178761)) (node (lf 11476967587) (lf 119311039013063) (lf 1044962122311188646) (lf 3178821))) (node (node (node (lf 1187857) (lf 3408255) (lf 1187857) (lf 1187857)) (lf 8707709976289488486564) (lf 121510599237829) (lf 1080995317913796782)) (node (lf 10268893331) (lf 35737953542169) (lf 14967070875) (lf 139105067049149)) (node (lf 4228112407) (lf 11806208975238511067168) (lf 1013431976714764448) (lf 3277079)) (node (lf 15369281699) (lf 1925339) (lf 16175145161) (lf 3391829))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1002457c3a50909 0x2a458c5250a72 0xba4175820d019a 0x17d4110823e9167) (w 0x7f4106800a916b 0x22e63908692916f 0x6be0df81af00f9 0x1ece3b5886d0f65)) (q (w 0x1a5245dc8750f6d 0x1ee245ec4470586 0x14a438248bf8ea2 0x1d1c43487ec9183) (w 0x1002461c00307f2 0x1ffa462c51d0a5a 0x23263ea88c790ea 0x232e1af83690675))) (q (q (w 0x1484466c5330801 0x1f6e3ae87da919f 0x1eec468c8591065 0xc3a4874691a7) (w 0x17409b87690e8f 0x1db23a4c15702aa 0xc03a874510de 0x15c09b81350ed3)) (q (w 0x167a46ac15702aa 0x25434b48d783c2 0x23662fd82c30482 0x20b441cc87d1071) (w 0x2376223858091b7 0x21ca46fc20f11b1 0x77c130487390ea 0xb72141c2850506)))) (q (q (q (w 0x1d6440248e18592 0x238e45f8876900b 0x23961618049047d 0x11c2464c8c908dd) (w 0x72403e48e7871a 0x7cc16d48e9836a 0x1d43a7877491d7 0x1dac436875e8e9f)) (q (w 0x1ab23bac075007a 0x71403e48ed90b6 0x33c231848891df 0x23ce40287bc91e3) (w 0x1edc47ac8750f05 0x23de22f84a88f6f 0x20323dfc75d0f7d 0x2206440880d90d6))) (q (q (w 0x23e62c985f10bb9 0x21ea47dc6eb0d75 0x4cc182487b90fa 0x20f6435883c91fb) (w 0x12b247fc0d505d5 0x20a4413490188be 0x240e2948488904f 0x1c22482c6e50e0d)) (q (w 0x14ac24449078a6e 0xbe40ca810c9213 0x21bc3f5490b85ea 0x243603a83f90eda) (w 0x1aea0c9c1930291 0x213c3d3490f8b5e 0x20c643588308f4f 0x1ea613985ab0f52))))) (q (q (q (q (w 0x1612488c4630161 0x136c44c49138882 0x245e26e88a0922b 0x1ab248cc44107e5) (w 0x82c11b491b88a6 0x136c067812c923b 0xb6445d87d4923f 0x35448842d986fe)) (q (w 0x1dec437878a9243 0x248e22984708f17 0x233a492c51302ad 0x104c1dd49278dce) (w 0xba2494c3f307e2 0x77410a492b83fa 0x20ba496c241047e 0x215642a882f90ea))) (q (q (w 0x1eaa497c2b100f9 0x1d743cc47ab90b2 0xac410f823e8f33 0x24ce0c5807c9263) (w 0x87417949358522 0x87c1ad82fa85e7 0x20cc42c8802926f 0xd661ac807c9273)) (q (w 0x1c9249dc8d30b51 0x87417c493d86be 0x20044358794927f 0x250e46d85d09283) (w 0x12b24a2c80508e1 0x1bc418949478786 0x252e33a87249293 0xba24a6c6e50e09)))) (q (q (q (w 0x2546360894f866a 0x1c124a9c2210479 0xbda4aac41b0832 0x6340e5495786e2) (w 0x1a5a4acc57d0b0a 0x16fa4adc2b90c96 0x21d43c9495d8c86 0x1b04100894e8f27)) (q (w 0x257e32885be929f 0x1f24b0c1ff0479 0x23cc1704963852e 0xae4105824092cb) (w 0x25a6479847092cf 0xbda4b5c21f00f9 0x774120496d86aa 0xd8c03e496f847e))) (q (q (w 0x13742c2436386c2 0xcc438449718882 0x1ba420049738a6e 0x16124bbc6e712eb) (w 0xda417b4979886a 0x25f639e88aa92f7 0x22aa4bfc3250e11 0xaac03e49818d82)) (q (w 0x258e0c589629307 0x12221abc35706b1 0xd6629b86bf08be 0x12aa188c2530621) (w 0x7ec11b49858d6e 0x26260fd81e6930f 0xb824c5c55b0e4d 0xdb403e498d8f7e)))))) (q (q (q (q (q (w 0x83c176436b86d6 0x1d663ac879686db 0xfe23cbc3650619 0x9443cb498f8fd6) (w 0x4fc1b3830e8f2f 0x1c323cbc79700fa 0x2002385c70b0d5e 0x200643b870d90d6)) (q (w 0x264633c82b30d29 0xc0a4c9c8d305b5 0x1b2c2e649958dbe 0x85c11088a50b12) (w 0xb743558470932f 0xf524ccc0c5098a 0x125a042c3d9010a 0x18242d2499b88a6))) (q (q (w 0x1dc0e946098c0a 0x19244ba41cf839e 0x74e38587090c76 0xf124bac191028d) (w 0x1d124cec3c90bee 0xb2416d499f90de 0x1d0c3f483f89343 0x25c149807c8e87)) (q (w 0x268e222807c8fd3 0x252a4d2c39f0909 0x8842ef494b8dca 0x26a6159807c934f) (w 0x12a24d5c10300f9 0x170a4d6c55508ca 0x26be36182110762 0x1ba44d8c3ab0801)))) (q (q (q (w 0x26d624289b38dce 0x1232482c32b1209 0x1adc4da49b788c2 0x26e604b807c936b) (w 0x84411e49bb831a 0x1dc442787ce937b 0xba21a9c07506a6 0xafc1c447cf862a)) (q (w 0xc3a4e0c1c3137f 0x21f440449c386aa 0x271606282e29013 0x25da4dbc521136d) (w 0x271e0e987070832 0xc2c37a818f0291 0x11f41da49c9861a 0x27362f882389397))) (q (q (w 0x23ba4e7c10505f1 0x8c1da48ef8366 0x8f42df85c30836 0x169a4e8c9af0422) (w 0x21dc41986fb0d42 0x1ee43dd87510eaa 0x1d561d485c28ea3 0x1ad42ca88c50e09)) (q (w 0x20a43c347b98d7a 0x20ce0c7814c8f0f 0x274e14a81e304c1 0x1abc1cf84cd0909) (w 0x1d2c3f749d58d6e 0xeac2e2474b87f2 0x275e10e82f48fdf 0x8da4ecc5ff0d2d))))) (q (q (q (q (w 0x264c2d249db8242 0x314238499383e6 0x277e2f885be93bb 0x16fa4f0c10505ed) (w 0x278e35a86af0bfa 0x248a4f2c39308e9 0x13044f249e78726 0x16a4353847093cb)) (q (w 0x279628889e493d3 0x2b441949eb818e 0x130c0d481189067 0xe4c2f685ac93db) (w 0x27c608284ac93df 0x246c3fe887d10b5 0x162422986cf08e2 0x246e37288ac90b7))) (q (q (w 0x1ffa4f9c5890b49 0x1fb41fc47ff91ea 0x23d608482f88fdb 0x17124fac5ef0b7d) (w 0x83c17449f7883a 0x27ee11082f493f3 0x1212147c28f04bd 0x1adc35785850826)) (q (w 0x27fe054814c93fb 0xb82500c0e705d5 0x16242e54a0391a6 0x104c34b4a05877e) (w 0x28263db811a940f 0x1e223b6c76d00e9 0x21ac3c2475d8eba 0x1e263d980748f0b)))) (q (q (q (w 0xab615d82ad00f9 0x242a15dc3bf0ba1 0x200423747b3843a 0x1aac23748018df6) (w 0x27ce1c989f29417 0xbe2506c2ff05c5 0x1b144fc4a0f842e 0x2846351846e93f3)) (q (w 0x230a509c50f08dd 0x169250ac58f0b22 0x12dc1c984711272 0x1acc2474a1788a6) (w 0xca41734487890e 0xbdc14d8932891f 0x1484282493385f2 0x286e3db82dc9433))) (q (q (w 0xc6c1774a1d8236 0x130c0628a1c85df 0xb743db8114943f 0x1fce3f983f89443) (w 0x1392511c0bf1439 0x14dc246848708be 0x23cc2374a258d7e 0x49c0284a2785ba)) (q (w 0xe12514c091003e 0x166c35d4a2b856a 0x176e33a85da945b 0x8fa517c0f50931) (w 0x1d040014a31809e 0x150c2494a3390da 0x17cc2ee454388b2 0x269a51ac6b10cea))))))) (q (q (q (q (q (q (w 0xb2417049a78d62 0xb0c026823e946f 0x7ec129827c9473 0x1af410885be9477) (w 0x28fe30b825c947b 0x29062c985950d05 0x176a521c38d07e9 0x19d43914a458b26)) (q (w 0x1a7c34e8a26948f 0x26f602389bc9493 0x14f629f83fb0a79 0x126229fc5f90b79) (w 0x1ac42e04a4b88a6 0x290c2d545c18b8e 0x290e024809c8b8f 0x1f2526c105025d))) (q (q (w 0x19fa527c36f06e2 0x1c9c30a82f50442 0xafc4974a518e52 0xd741ad807c925f) (w 0x295601580f094a7 0x107c52bc60d0801 0xbd252cc6950d2e 0x40c4b54a5b843e)) (q (w 0x11ba52ec2f705ea 0x9241814a5f88a6 0x298e08084aa94c3 0x1c9a532c3c30951) (w 0x26162ad84d1130a 0x299e339863d0d25 0x29a62f986750d29 0x1dc2535c64d0d25)))) (q (q (q (w 0x19ec3924771909e 0x153c2a6890c909f 0x90c3e283028a9b 0x107c349454f90fa) (w 0x19cc3924a6d882a 0x1bcc12b830c94df 0x13c0984a718642 0x29d608284ae94e7)) (q (w 0xb7253bca5b14a1 0x13cc3934a799416 0x42c17b44f789ee 0x1084012807094f7) (w 0x29f60248a430262 0x19ac3f5886f1099 0x9540f347eb87f2 0xaf4157807c84ab))) (q (q (w 0x213643e88ec855f 0x156c22084d10af9 0x1d0443687a091db 0xbda3a0c00303f2) (w 0x1ad42ee4a7f8212 0x2a0e2cb81e69503 0x1f1249ac0971269 0xc143da87c590fa)) (q (w 0x1f363ee87cc950b 0xa543c041046d 0x267c3bd47458e8a 0x1dc403a499f8006) (w 0x2a261af83888ee3 0x28fa545c44300f9 0x1b1c47f4a3f8532 0x26de35f89b691ff))))) (q (q (q (q (w 0x28624b3c5fb12cd 0x17fc51c4a1988c2 0x27f629389fc9473 0x72001c74d0005) (w 0x1d4c00e474d8eae 0x763ad801c8ea7 0x1d23abc76f00e9 0x1dcc03a475b8ed6)) (q (w 0x1dae3bb80a480eb 0x612052c7790149 0x1e740ed41858f36 0x76e3cf81da8edf) (w 0xa323b9c7af0519 0x1fc41fc428d8f62 0x1dde3fd845c87f3 0x182a22ec7f908b9))) (q (q (w 0x21243054779908a 0x182e423860a8f37 0x1ab23cec85d0d59 0x2194356479f90be) (w 0x1ec643186ac8f5f 0x1b42356c8610d59 0x21f43b746d190ce 0x1f9642c87e48edf)) (q (w 0x215a3f8c859107d 0x21643a947f990b2 0x1dce42c87728ea7 0x20423f3c8290fcd) (w 0x20a43a647fb9052 0x1f1e43a87c68e9b 0x1de23b5c8750ed5 0x21d43ce477990ea)))) (q (q (q (w 0x1e7e435879e8f3b 0x723d6c7dd0f59 0x1f74052401d8fba 0x76e3ee81da814b) (w 0x1d9a3adc86d0eb5 0x21bc40b476790de 0x1d1643787448fbb 0x1df2408c86f131d)) (q (w 0x21a43d1477d90d2 0x1176434845c8f47 0x1d2368c8690da1 0x207c1fc4075903e) (w 0x1d8e3e8876287f3 0xa3c8c7d10f21 0xb44e540038fa2 0x205e3748a188fa3))) (q (q (w 0x7e23cbc3210f2d 0x1d1c3d087ed0c62 0x1adc24547a19466 0x1b0c2e2481f8d5e) (w 0x20fe020809c9053 0xc2e09f83670615 0xd9e20f841b0919 0x211616582cd0e8d)) (q (w 0x2522423c6c3115d 0x165435d484986d2 0x141242cc6c310af 0x1bd4282485d8aaa) (w 0x218615b898290bf 0x1612431c4470d2d 0x1adc2444865888e 0x106c1da48678d5e)))))) (q (q (q (q (q (w 0x1da2434c5c30b7e 0x1954200486b848a 0x1c2c37386e910db 0x1194200486f8e12) (w 0x34417548758956 0x22be31689ee90fb 0x2a4a4c0c505b9 0xc0a4c1c0e301a2)) (q (w 0x115c237498f848e 0x223432484009397 0x91c2c8876e911b 0x15142a5890c8edf) (w 0x152e325870a8a8b 0x1af44514a19865e 0x2a3e0f086ba951b 0x1512548c5890ba1))) (q (q (w 0x124a214c42f0852 0x1444237442f9102 0x12a2440c4c30182 0x11d2549c10b0ad2) (w 0x20243c04a95918e 0x130c4f68497152f 0x29c0864a9988a6 0xbd417c81951537)) (q (w 0x2a7e306867e953b 0x2a86327863f0801 0x16a2551c8d10b4d 0x2a4c2564aa5906e) (w 0x1ef440289dc9527 0x2aa607a82fc954f 0x27fc0b84aab842e 0xd7415649ff82ea)))) (q (q (q (w 0x1d92156c38b070e 0x16c1248aad8e86 0x1c22557c27304e2 0x1b3444e4ab1866e) (w 0x2ad603482829567 0x14fa55bc0530139 0x1424237453f8742 0x3d408c4ab988aa)) (q (w 0x18842c585a69577 0x2afe07682ec957b 0xb82156c32f0559 0xb9a553c393154e) (w 0x1fc42e54ac18426 0xe644084ac39106 0x3f2562cabd0b5a 0x267e2298457133e))) (q (q (w 0x11ba563c0c511c1 0x462564c45509d6 0x1462565c19f0302 0x11c23a5c74b1036) (w 0x1d2c204c46f0812 0x2b36564846f1037 0x1002567c4410b01 0x10ec2c04ad18c9e)) (q (w 0x1af4321870495a7 0x115c05b847095ab 0x18842d187f30006 0xd7c17a46218c56) (w 0x2b14315881095af 0x10243f94ac5957a 0x2b6635186e10dc6 0x171256dc2cf1099))))) (q (q (q (q (w 0x119435d4add8b2e 0x2b861af82f695bf 0xc1c181817d0275 0x18dc1fc884a82fb) (w 0x166c11185dc87f3 0x1fb42c687468c6f 0x19cc37687229097 0x2b9635385d095c7)) (q (w 0x2a144c2890fd5 0x115c23847eb8056 0x284e2618a1295cf 0x2ba609a819d02a9) (w 0x248a575c4b914bd 0x119c4a349238972 0x1a9c2364aed8212 0xe3c4864aef8b4a))) (q (q (w 0x1bcc1b48a6e871f 0xaf421f8a6a94df 0x3e407b8768857b 0x2bc6082890094d7) (w 0x2bce22c845b1185 0xbd417b82251355 0x1064433422594a6 0x155c2bf4af5903e)) (q (w 0x157c5454af78a36 0x1612545c57f0b0a 0xeda57cc5270876 0x12142448afb805a) (w 0x2bfe22083f495fb 0xb7a218c4310d11 0x231c4cc4b0192d2 0x1a1c1ea49999176)))) (q (q (q (w 0x200c41c87e50b96 0xefc50b89230ffa 0xe4c2c484c50d9e 0x4644cc87828d0f) (w 0x131406081a105fe 0x26a616189a89607 0xc3a12ec1e304b9 0x4c5804b058286)) (q (w 0x7dc16f40118022 0xb7c00d89dc8027 0x46c3c188bb118e 0x972008c0c30022) (w 0x1f841e0425d852a 0x114c22b85d10e8a 0xbfc50f42958d3a 0x17ec4ae42df8352))) (q (q (w 0x1f8637386ba8783 0x177a4aec91b15a9 0x7f40054a1f8b26 0x2c1e3fd88409603) (w 0x1c1c4e386b50b79 0xcac4fc49c78c86 0x125c54b811893f3 0x354074800a952f)) (q (w 0x2c2e42687b49613 0x11bc586c7ff0231 0x24e42364b0f8342 0x2c4e463880a9623) (w 0x2c56229846f0926 0xe2a58bc6e70e0d 0x3ca58cc1bd057e 0x19fa077c0ef000a)))))))) (q (q (q (q (q (q (q (w 0xbc1da40f386de 0x1a0a58ec9551637 0x2c7e34b868f0526 0x1624590c8390b95) (w 0x14842444b23905a 0x2c9e2cc86ba964b 0x1212594c6a70b95 0x114c2494b2b88be)) (q (w 0x128e25185de965b 0x16e3ad876500b5 0x254258dcb1b0b79 0xefc2e94951840e) (w 0x11cc2d186fa965f 0x1efc3fe887105c2 0x126a2d1c7af109a 0x198c50247af960e))) (q (q (w 0xac11e4b318d9a 0xd3c4864b33803e 0x128417b4b35869a 0x2074422884c8943) (w 0x62417b4b37942a 0x6845048a0c9673 0x200a59dc2ff017e 0x36c2434b3d8fe2)) (q (w 0x2d061ca8470967f 0x16140728413076d 0x14ac48481c1090a 0x2d0e03c80509213) (w 0x8f25a2c19b0711 0x109c34a4b47842e 0x111c2af807c9693 0x14125a5c6930e52)))) (q (q (q (w 0x66439241418282 0x1c8a5a6c6750e46 0x17bc5224b4f8ab6 0xe1459c87e8948b) (w 0xe2a3f4c35f070e 0x2d344d14b518372 0x1af44e349a394d2 0x2d4e2208694938f)) (q (w 0x17720d6c1ad00f9 0x6b25aac6710b32 0x18f413041ad837a 0x16f213ec28504fa) (w 0x17bc2c98b578d7a 0x2d660f787468bdf 0xb8a460c6bf1181 0x1214059838d1276))) (q (q (w 0x6244d44b5b8912 0x88411f8131025a 0x2d7e081812e96bb 0x24025b0c2170475) (w 0x247a5b1c105099e 0x40c17d4b6581fe 0xac4529807d16cf 0x162c4254b69857e)) (q (w 0x2dae10b82369097 0x11c45b6c6a70b49 0x2dc61af838496df 0x27da489c4d71225) (w 0x1bbc56f49f78846 0x2dce37a840095bf 0x2dd6324863b0801 0x2ac24dcc1871371))))) (q (q (q (q (w 0x14a457e4ab18d82 0x2bf622f84cb0d7e 0x2dde10881ff0015 0x2de611c80930479) (w 0xeea5bdc51715d5 0x7c09740238046 0x1bbc3934b7d8256 0x132c4814b7f8aae)) (q (w 0x1fb412687569207 0x30c01b811a849b 0x17741f085e29703 0x2e160c7810c9707) (w 0xcac449834b1129 0x1b40b64b87863e 0x1b84182406d81ae 0x1dc43c7890d0276))) (q (q (w 0x2e2602682408f1f 0xbda5c5c04f0481 0x179c2e64b8d820e 0x18343414b8f8b12) (w 0xe240c687269723 0x1f21b1c07d06c6 0x1a5a5c6ca53171a 0x179c2d34b938c3e)) (q (w 0x19e43924b958b12 0x87c0d6436186c2 0x2e5e1af82f50712 0xe125ccc9651101) (w 0x3540054b9b86aa 0xca41754b9d8912 0x2e8620d83ba973f 0x28fc4244ba387de)))) (q (q (q (w 0x1bac18f830e974b 0x2ea61088240974f 0x41c4ab4bab808e 0x8fc0268a52975b) (w 0x2b45c24baf85ea 0x2ec611082f8970b 0x2ece02383a907dd 0x12625dac6170625)) (q (w 0x29c2464ae595ca 0x8241204bb788c6 0x2eee15b80411773 0x8fa5dec6130d75) (w 0xbb25dfc2390042 0x2f062d480b303d2 0x2f0e10f836f05e9 0xb1e11c8b79058d))) (q (q (w 0x122c2448419076d 0x2f1e1d68030978b 0x118c5e4c8b705d9 0x2f3628f85049797) (w 0x2bba5e7c1f305c1 0x1bec43b870d1062 0x2f460f688c295df 0x2e525e9c2810685)) (q (w 0x2f5631681f31406 0x2725ebc7fb1069 0x20022bac5770aea 0x15de22985170182) (w 0x1fec49181111495 0x44641d8841118e 0x2f6617c819505e9 0x17a42c481110ba1)))))) (q (q (q (q (q (w 0x16a2088c3bf0726 0xe5c4614bdb8726 0x162415d4bdd8722 0x50c0b942bb8bd2) (w 0x42425841438642 0x6441b9417388ce 0x2f86404849297bf 0x2a423d9c0090f65)) (q (w 0xa843c74a918bd2 0x279606089e48f1f 0xe141c382b10359 0xa0418b826097c7) (w 0x1041204be5850a 0x28aa5f4c2bf17cf 0x18b45ca4a2b865e 0x14e43854beb83e6))) (q (q (w 0x29c0054bed8662 0x2fbe2428489005a 0xd9610f836505e9 0x2fc65bc80510479) (w 0x2fce5298a7b00f9 0x2fd603c80511261 0x8e25fbc7bf1055 0x87c1588bf50042)) (q (w 0x17c450f49319262 0x2f8c58c8a52943f 0x394069800a97c7 0x2fd62fe85bc81a7) (w 0x2ebe11085f7175d 0x2a4dec5fd1379 0x2efc11c8bf983f6 0x12c41f084aa97f7)))) (q (q (q (w 0x13415f823e87c3 0x2ffe17a8bfd94a6 0x2a1a600c96d1125 0x2ec44524a878412) (w 0x30161aa82f49807 0x314603c39308e1 0x302e4fd88a49813 0x2a606c6510509)) (q (w 0x13402083c702e6 0x304615f8b88981f 0x287a609c5fd17e6 0x305e4528c158442) (w 0x202441c8b290931 0x227457888989653 0x131c25d84c1110e 0x17a42d344c18966))) (q (q (w 0x117c44e4af18b12 0x25c52c4c199132 0x306e22385830afa 0x46260ec4130899) (w 0x16a250dc4bf1436 0x100260fc39703ee 0xf52610c51b0a4e 0x1c1a216c42d0bd6)) (q (w 0x20b42d44c238c82 0x309e10682ec984b 0x2cc0964c2981ba 0xf6423880f50066) (w 0x20243f388050932 0xe4c2d4882d106a 0xefc22985890bd2 0x2cf42384c2b896e))))) (q (q (q (q (w 0x12dc1c985d1167b 0x30b62c48453077e 0x2dca587c517161d 0x19044364b738de6) (w 0x17be32185ee90db 0x14fa436c86d1119 0x1af41e0453f8c8a 0x22362c989f48783)) (q (w 0x2eaa481c6bf1205 0x17f45d949f58bfa 0x27ce2f489f29757 0x1dba543c2b7150d) (w 0xdc459c476f859e 0x2cc62f38b309767 0x1a1a4dec9bd13a1 0x1b1c5ce46878bd6))) (q (q (w 0x2e7635c8bee93a3 0x442594c6cf1651 0x1b3c6154111897e 0x2d762fa8b5c97df) (w 0x197214ac6a70529 0x240a32bc65707fa 0xbfc563465d88be 0x2b1e3588b9c9207)) (q (w 0x2c3a088c6cf0221 0x1240944b0f8182 0x1afc2908704973b 0x51442f4c2b9236) (w 0x114c25a8a2690bf 0x1872617c511018e 0x187612b863d0ce2 0xbd40f3829706e5)))) (q (q (q (w 0x1dfc07e429797b2 0x119c5314c318ee2 0x30ce31d870694c7 0x30d637a8145061d) (w 0x1b6451b88e30df5 0x30de31981f311c7 0x18cc61cc39315dd 0x1d603a88509877)) (q (w 0x1ca2428c06b0509 0x18ec3854c3d8ce6 0x31061238746987f 0x2f3a621c29d0d25) (w 0x5140b84c458592 0x311e339869282e3 0xf1c25846398c72 0x1a5420b86909893))) (q (q (w 0x14c448d87089897 0x2de05b89ca989b 0xc424e5c0c508dd 0xc4619081450dea) (w 0x313e383841f0e11 0x3961d380e50915 0x1e5a628c6410801 0x1bc03284010de6)) (q (w 0x194c3f743118622 0x18a445542038406 0x28ea314c8a31152 0x31444347ef90c2) (w 0x28ce519875e9477 0x2dba3dbc7b70231 0x1fba629c8c7105e 0xc8412983110616))))))) (q (q (q (q (q (q (w 0x7fc0fd865884a7 0xefc4a189f28617 0x1b1c5cf43118b12 0x81c17347ef81ce) (w 0x214610488509287 0x16dc01783e5076d 0xbaa2dbc48d0912 0xc943854b9f863e)) (q (w 0x3fc17c4c558a62 0x28063638a0098af 0xbaa62cc4630015 0x124a06cc6c101b2) (w 0x30c0014c5b877e 0x12cc2364c5d816a 0x31861c683ee98bf 0x2b1a06cc33701b1))) (q (q (w 0x251c47b8a9309e6 0x166c35c83c3099a 0x1df63be80fc928f 0x226444585371155) (w 0x2a4c27e86ba958f 0x1afc1e1894711ee 0x306444c88ab112e 0x2a4a3c8a5113a)) (q (w 0x166c3f04a938752 0xe7c00589ad0802 0xb435f8aed0786 0x57c38547e18cba) (w 0x106c4aa89fd01d6 0x318e32e8afd005a 0x31961d1843507d5 0x3f2511c1a11445)))) (q (q (q (w 0x1e2e051813b0f16 0x1004633c6e71845 0x31a6437852d0a3a 0x217a251c4a305f1) (w 0x68c50e485f88ca 0x13344234c6b8d3e 0x1664379861c98db 0x14a43f084848c3b)) (q (w 0x229444b84cd128e 0x1afc2358c19113a 0x26c11f47e19156 0x13144e54947812a) (w 0x26f45f84c6f8d3a 0x2bea4dec59316ee 0x2bee242848912aa 0x2cc05f83591115))) (q (q (w 0x1214016848886b3 0x3ac198838a98e3 0x2efc0288bc50122 0x17d416089bd116a) (w 0x1cdc39988951152 0x227408782d111ea 0xf2c60c88a50442 0x1b3437b88990fc2)) (q (w 0x31ce450870f0d96 0x225255dc7871575 0x1ccc4504c758e6e 0x8542cd84a298ef) (w 0x26f411c8bfb177e 0x88447a85f50582 0x31e463b88a898f3 0x22846398737112a))))) (q (q (q (q (w 0x229444e810f05a2 0x1bdc44c87e10796 0x31ce38786cb0d9a 0x1ba420083ab18c5) (w 0x2c2cd86bb0dce 0x14a42428c7111ea 0x1f841e58c730996 0x43c16888991832)) (q (w 0x884366889d0e1e 0x1f8637b86cb114a 0x228a631c8f31811 0x225c4de81e9154e) (w 0x22541608baf0472 0x31dc45485f50e6e 0x1a7c45084c311ea 0x1b3444e810f0d3a))) (q (q (w 0x31436588a50442 0x31940054aa78fc2 0x177c2cc859b0802 0x134457683c3135a) (w 0x26f25d7c2210bee 0xbfc4a449bd8be2 0x302440387bf0d3e 0x88447a89bd1146)) (q (w 0x2ebc44b84c5021e 0x2294366889d154e 0x319634e87e10d96 0x7cc447832f18d1) (w 0x1efc632889505c2 0x26f44518c09100e 0x2ebc44b84c511ea 0x1a7c3f080c5154e)))) (q (q (q (w 0x1b3444e810f0d3a 0x1f8636588a50442 0x164c1d58b730d75 0x2dce39888aa954f) (w 0x3196455872f1141 0x1f845b94c698fc2 0x2efc0758bc498e7 0x242445485f50582)) (q (w 0x132c63988950e5a 0x26f416888991832 0x22746348baf11ea 0x1f84455810f0d9a) (w 0x242636588a50442 0x17942fa86290b49 0x223c44a82b517f6 0x23444a48bcf05fe))) (q (q (w 0xe4c40388030f7e 0x242406284c51812 0x225c47a89bd1146 0x1a7c3f08c69175e) (w 0x2274087869d0d36 0x1b2c45282210d9a 0x17dc1e189a68fc3 0x31417f89ec9213)) (q (w 0x2de40f482e098d3 0x294c39988a90bea 0x1efc3ae8c69112a 0x228c0628c09100e) (w 0x1a7c35f86bd1132 0xbe407a82f50d3a 0x242444b84c70442 0x2294366889d0fc2)))))) (q (q (q (q (q (w 0x1cbc4554c738d96 0x22846398c6498ef 0x27365bb89cc98cb 0x2522639ca870015) (w 0x226445184c518c6 0x1a7434f86bf0d7a 0x227417f8909112e 0x1b2c45287e10d9a)) (q (w 0x7cc4c64c6396e6 0x1314604888f100e 0x226445182ad018a 0x1a7434f86bf0d7a) (w 0x1b3444e8909112e 0x88417a835b11d2 0x31943f086cb114a 0x2a484cc63112a))) (q (q (w 0x21924c4ca871312 0x1cb437d88a90a0e 0x132c36188a30c66 0x2636366889d0d32) (w 0x90c63cc989111d 0x1f1443b8303131a 0x1a6434f87b5117e 0x1b3444e88f50d62)) (q (w 0x229411082f5068a 0x1cb44544c7b8d96 0x22ac5fd85f518fb 0x884366889d11ea) (w 0x121a63fc6cb114a 0x20c429585ab071a 0x2cc05f88771116 0x2f3c4c6863303e6)))) (q (q (q (w 0x132c63d8c7f111e 0x22ac4e688a30d92 0x24bc44988e91212 0x2254602835b14a6) (w 0xbd45ec8c6518c6 0x227411087e111ea 0x1a7c36586cd114a 0xfd23f0c2d10d36)) (q (w 0x10e02183a30872 0x5ac0ba84f90299 0x14ac22f8c6c8873 0x242630d81e689f3) (w 0x26363728339120d 0x288a1e9c3d30b4d 0x13146044a238d3e 0x318e5c2830e979f))) (q (q (w 0x227e45386cf113d 0x229e3dd861f1545 0x241a551c8f3179d 0x20145e749079236) (w 0x31ee0d78a8a98cb 0x1f23f4c7e91279 0x1c942b28c7f8cf2 0x1002640ca4f0e4e)) (q (w 0x14cc2908c8390b2 0x31b622f8c6d190b 0x121a643c6f10d75 0x17cc2ed4c89874e) (w 0x322e19288928bb7 0x323633a85f30d1d 0x12a2647c51d0801 0x227460c855b0996))))) (q (q (q (q (w 0x22941e386cf1923 0x1afc4c64c939132 0x29c0af80ea931b 0x12ac63887090afe) (w 0x117c26585290cba 0x3ae35f86e50ab6 0x3232532c4d114c9 0x10d42be4c8d8882)) (q (w 0x325633a8b4e886b 0x1c2462785210801 0x19cc2004c978d7e 0x326e29985211933) (w 0xb16162844514b1 0x222a64ec5970d75 0x14443848c9f8662 0x328635e8a490a0e))) (q (q (w 0x328e455850f144d 0x329634e869f0dca 0x14cc653c64f1299 0x145c5134ca98d86) (w 0x32b622f86ba9957 0x329e35e852d194d 0x32aa657c4d10b05 0x25e2655c69d0d3e)) (q (w 0x2caa4bcc52709ae 0x1aea658c4cb1362 0x1f844564cb388ce 0x32de39f8894996b) (w 0x164c35d4cb99142 0x32f639f88a09977 0xdbc2f089a30789 0x1a445ba85610442)))) (q (q (q (w 0x252c5a687231352 0x32e445485f50cea 0x32e665a88ab0dca 0x1004005856102e5) (w 0xeac35d88590b2e 0x23442d543ab8762 0xe3444787bb03e6 0xfd44ad82dd0c3e)) (q (w 0x111445183590d2e 0x31b426685ff009a 0xd66161869b0d3e 0x1a442de86130801) (w 0xeac2fd8ca91856 0x320416186bf0c86 0x109c55b43ab8dca 0x14dc2b88157039e))) (q (q (w 0x2dd44a68507158e 0x3d425885410ac2 0x1e1c3ac88270232 0xb7450e87bd0066) (w 0xb0c0d4810f0d3e 0xd6444b84c7078e 0x306465e88a91902 0x227423588950d7e)) (q (w 0x1b9465c88a50d9e 0x2ade45088ab196a 0xe34447861f1325 0x2b1c512898d129a) (w 0x2adc05980bf1116 0xf1c1d588a30bd2 0x22a46408359112e 0x1b3c44e8c19197a))))))))) (q (q (q (q (q (q (q (q (w 0x1b9435f8cb9114a 0x43c34d869f1156 0x22542358cb50fc2 0xeae08482fc86b3) (w 0x263637686ef0801 0x2254450873d06b1 0x264e1b482fc86b3 0xf7624483dd0919)) (q (w 0x2b5a512c6ed10b1 0x31b665a8ab78442 0x1b3c4524cb986b2 0x32a46414cbf913a) (w 0x320e3728cbf08be 0x2dd433988cd1299 0x228c466cbeb1152 0xb743dd88d11906))) (q (q (w 0x222c4478561017e 0x25cc515893d0e4e 0x32fc34f86e50d7e 0x22a24b9c8a506be) (w 0x33064558ca98e72 0x32d41ac8cb912e6 0x19142004cc39142 0x1a5c3398561198b)) (q (w 0x17ec49e87270132 0x330c1608c811512 0x32e465a835f197e 0x17ec6544cc386b2) (w 0xbdc084800b135e 0x228465f8cc30d6a 0x25cc455835f13ae 0x32a61ac8cb9196a)))) (q (q (q (w 0xfd413d839f0cb5 0x111434b8c110ce6 0x2dc42ff893d009a 0x133466082c11902) (w 0x100416289d49987 0x1bb43778bc317e6 0xb166608cc30bfe 0xf3c17d82170b9d)) (q (w 0x209c08c857101ea 0x1ed43de88390f0e 0x2fc2898c6b05ba 0x197c0de85411116) (w 0x1a7c49e8c810e4e 0x66c263835f0d36 0xa020dec2c11512 0x22c326800b0412))) (q (q (w 0xd0c13084010212 0xbdc5e18bf3172e 0x6f437886ed0dde 0x33041608a8916e2) (w 0x228c16288970bd2 0x275c4b988ab1952 0xb4445088a506be 0x32e465f8359196a)) (q (w 0xb1631f85c4837b 0x17bc1acc73f1151 0x1ef440289dd071a 0x1a7c39e88ab1292) (w 0x328a1e7c4c30d3a 0x1a7c1e788951942 0x3142618ca50d3a 0x26a41b789a2879f))))) (q (q (q (q (w 0x1cfc454894b169a 0x1ef44028bcf112e 0x329434e869f1292 0xf3c45180c50986) (w 0x226444a873d1156 0xf3e65a88a1037a 0x222c413c33117c5 0x292428785111156)) (q (w 0x228426183cf12e7 0xf3e0de8899018a 0x31a44eac0f505ed 0x1a7c4a487bd0f0e) (w 0x2dc645081bd1132 0x224c182817b0f15 0x31a45b8834506d2 0x144428487c50f0e))) (q (q (w 0x252452487b50f7a 0x228426186990d3e 0x32d40de8899018a 0xf3e1e78cbf0922) (w 0x130c1e789731129 0x6f44508899018a 0xf3e37287e8837b 0x225c26b804d07e9)) (q (w 0x23442d385e50bda 0x223c0f982db0f76 0x105c4aa86551146 0x19f42008aa100fa) (w 0x2dfc454855f0cf6 0x1a7c4a587270e4a 0x230430f86bf0d36 0x314446542db8dca)))) (q (q (q (w 0xfd40df855712aa 0x1342218a8b0afa 0x1c2446084d70bee 0xdbc37285290d7e) (w 0x16642f14509949e 0x19d4454478b8cf6 0x1fa62f285ed0bc2 0x19541b380d31195)) (q (w 0x1ae42cd85570802 0x1c2446085e30e46 0x1e2c37285290d7e 0x196420b858092e7) (w 0x8da5b8c339035e 0x288c13b827b0066 0x1c845b8888b1196 0x287c3c589730cea))) (q (q (w 0x142444b83c5097e 0x230438482db06de 0x88416885290d7e 0x9de44e81bd0dca) (w 0xfbc1de8aa90929 0xe4c44b85f7009a 0x1f4653843d1146 0x157c33d867d0802)) (q (w 0x1c9c3928b7f0a82 0x20240de86e50442 0x20144ee838d0f6a 0x12e434f89490f7a) (w 0x32d444a82771132 0x2e0a16dc69d113a 0x223a284c67b0b32 0x3dc32a824d1882)))))) (q (q (q (q (q (w 0x1254200839b01f2 0x164c2a085571146 0x1b9434e8b830e46 0x8ea4b9c5090972) (w 0x6fc49a88cb04f6 0xef44b987210b02 0x13422183ef07ea 0x224c1c682210bee)) (q (w 0x1c14527807f06d2 0x228a4b9c6e50e12 0x225c1e28bcf143e 0xa9c4474a238d3a) (w 0x10041bf84250caa 0x1604282819b0116 0x14242ee88a90e42 0xfd435886b3146a))) (q (q (w 0x17dc026844312e6 0xc1409984f11446 0xda452788930606 0x27741c682db068a) (w 0x202440287d70812 0x1ef445f85070f8a 0x12e44a48a490f6a 0x227413b8899018a)) (q (w 0xb4434e86990d3e 0x6f465a86e50442 0x4d428c4277912a 0xc1420484f1049a) (w 0x29243e288050606 0x1fc26287b50f7a 0x206406289491126 0xd141b48a4f112e)))) (q (q (q (w 0x262c5d786d11132 0x1a7c13b849101d6 0x43c168869d0d32 0x1bdc2e4856d0fc2) (w 0x9de0de8cb50dca 0x164c2e18cb316ed 0x19ec20042db8be2 0x22f44c8807c8a13)) (q (w 0x22a433a8441169a 0x206639d86d18bee 0x100438d85270869 0x1ad437686ef0bba) (w 0x6f42fb881909ae 0x1cec45444358442 0x17844b9c6751033 0x17d440c4a359156))) (q (q (w 0x10d41e28a351493 0x2d3a21ac2211156 0x1cec45486751502 0x10d40de8a490442) (w 0x25cc2ee44359156 0x1b4433a8a8092e7 0x288c2fb873b1152 0x25243de8805037a)) (q (w 0xeac5bb46d18d3e 0xb6c2e185dd0e3a 0x228c1c685f10b26 0x225c2628bcf13ba) (w 0x6f434e86d1175e 0x25243de88050442 0x17c44b942db8d3e 0x226416d86b10d92))))) (q (q (q (q (w 0xb4444a88ab086a 0x9de65a82770442 0xb6e2fa86750bc1 0xeae2f1899d0bb9) (w 0x257221ac6e50e45 0x177633f84010a3a 0x11cc44b838d17e9 0x16544a6850718de)) (q (w 0x1ef440285dd0c7e 0x22641b780c51292 0x329c35e84351316 0x1a7434f86e501d6) (w 0x32fc2ad810f05a2 0x9dc0de87e1115a 0x178e45e8a4e8bbb 0x22a42fd86d18e52))) (q (q (w 0x22b465f855b0e76 0x9dc44a81bd0fc2 0x22a24b9c5dd1156 0x1cec293851b1932) (w 0x132c22f8c93108e 0x22aa511ccbf08d6 0x22542ee8a358e76 0x2bfc11886969493)) (q (w 0x1bec1c6861f0b82 0x11042be850708e6 0x17ec34e869909a2 0x2a065bf84008463) (w 0x23742c08a4f0876 0x32ac283888b035e 0x8c444b84c518de 0x292445486730cf2)))) (q (q (q (w 0x1ef445f880510ee 0x288c44c80c51292 0x1a7c2ee88ab12e6 0x1f844568cbf0ab6) (w 0x8c613b8895037a 0x4e41cc86031219 0x11cc200828715d2 0x14b428e837f1116)) (q (w 0x15f40cd81af0a0e 0x225c26884430b06 0x1f5c1828303179e 0x22fc3e28759100a) (w 0x224c03f87b50f7a 0xdbc52780c51292 0x262c44c834506d2 0x1a6434f86e501d6))) (q (q (w 0x156c08782d10d3a 0x6f43f088ad197e 0x8c44518277112a 0x25ce40c88aa8bbb) (w 0x25cc4d485ff16a5 0x117c64984ab0216 0x32fc2ad846b0996 0x22540de87e1115a)) (q (w 0x1b42511c5dd04ee 0x1cec44b88a90bfe 0x25243de8805179e 0x1a7434f8a231132) (w 0x1f844568cbf0ab6 0x228c13b8895037a 0x1b462ee88ab0462 0x1f460d851b0af9))))))) (q (q (q (q (q (q (w 0x42c33c85ff0882 0x117c64984ab12e6 0x32fc2ad846b0996 0x22540de87e1115a) (w 0x1b4636885dd04ee 0x18cc34b82b9111d 0x15f428386fb0c3e 0x22a426885ff0882)) (q (w 0x21dc5e7873b112e 0x25243de88bf100a 0x177445586d11132 0x1a7c44a82311146) (w 0x32fc2ad869d0d32 0x6f43f08277115a 0x2a2213bcc6d0463 0x2f0c5f988e9057e))) (q (q (w 0x1f844568277197e 0x22520dec231037a 0x6f445682ff156e 0x29fc00542318fc2) (w 0xbd410f8c1284ef 0x17764eb82770422 0x1b9464185610e4d 0x17ec52846d1997e)) (q (w 0x1c9c35a89af1786 0x26be39c88a09293 0x22a42fd8be91901 0x275c13b8211135e) (w 0x194c1a149af86be 0x1bb44148b970802 0xe144d786b50de2 0x25242b08565125e)))) (q (q (q (w 0x8441d886d11156 0xd7c65f89d704ee 0xbfc44a87e1115a 0x194e11881bd05a2) (w 0x73403180410061 0x25341c4853b0832 0x15842b28aa1125e 0xcc435e872701de)) (q (w 0x9dc10886e5079e 0x1f2368c35f13ae 0x17ec46c8bb31262 0x187c45482c11512) (w 0x22ac28788010e72 0x194c44c80c50da2 0x8442ee8897098e 0x9dc087869d0d32))) (q (q (w 0xd7c4eb8231197e 0x1f8445682ff112a 0x17760de88a105a2 0xb843dd88d11199) (w 0x222c2b081f3017e 0xcc4393893d111e 0x1b941e786bf1456 0x229465f835f0d3e)) (q (w 0x22542ee88a30462 0x6f43f088ad05fe 0x17fc02184008ca7 0x15846608c810ce6) (w 0x275c13b8727127a 0x2f4c1c2404386be 0x9401582bf083e 0x39463882610802))))) (q (q (q (q (w 0x1bbc40f8bc317e6 0x10c35786f10dda 0x275c13b84cd074e 0x1aea012c45f06be) (w 0xc434584250906 0xeb4020845f17d2 0x223c31987508087 0x10c0f4820905c2)) (q (w 0x167c44580bf0a26 0x6b404580990802 0xd8464085610ce6 0x9dc34f8727127a) (w 0x17a4455835f13ae 0x33041608a891146 0x17743298025112e 0x22b465f88a51142))) (q (q (w 0x225416882310fc2 0xa02012c1bd05fe 0x100404582090c9a 0x2fcc5cb82610686) (w 0x1bc437686ef1786 0xb045448385004a 0x32fc13b86531982 0x22541af89d70462)) (q (w 0xb443f088ad05fe 0x2e62012c1bd1142 0xcc4447888b03e6 0x1a7434f83cf1456) (w 0x22b417f889506be 0x177445188a10fc2 0x6f40128899018a 0x17409c8aac8087)))) (q (q (q (w 0x224c492815500fe 0xcb418b888b039a 0x223c1c2819b1766 0x18cc3cc82c11512) (w 0x201c31486310c4a 0x22ac2878a131002 0x226406284c30086 0x22842ee88a3004a)) (q (w 0x34087869d0d32 0x275c1188cbf04ee 0x22b417f889506be 0x26fa012c1bd0fc2) (w 0x945e18bf311d2 0x22541af8231197e 0x1f840de82ff115a 0x1b2c366889a804b))) (q (q (w 0x134c4504043913e 0x6f611089ce81cb 0x1b3445281cd913a 0x9445688870d96) (w 0xd860db81308463 0xfc098404b8096 0x120e42c89b0807f 0x1776108805f0061)) (q (w 0x2972329c21d12c1 0x293c53d46d1949e 0x88c2ef475180fa 0x207e37789b08fc3) (w 0x20a6347809b0d21 0x2a44dc537167d 0x261c005489f8412 0x16a466ca87056e)))))) (q (q (q (q (q (w 0xd1c1a4840d002e 0x234418282730b56 0x1ed43dd87c50f56 0x23a634d86990d3e) (w 0x1eac2d58399155d 0x1a6c3e487cb1062 0xd2412387688f97 0x1f2c1828307068e)) (q (w 0x23a417080c90176 0xc94449883309d2 0x22c40b681750266 0x1da634c869f029e) (w 0xe9c23e8a2d0015 0x25121d3c6e50d7e 0xb8444c87bd096a 0x4c41c680b3074e))) (q (q (w 0x8fc4a3809707ea 0x1a7434f85f7009e 0xbe436880ff113a 0x944438cbf0442) (w 0x232c4aa889a874f 0x2bec23082f50802 0x1b9435f8c97119e 0x2cc1b0888a88fb)) (q (w 0x1efc40282e113d6 0xe4c2d48837106a 0x228c3f4847d1132 0x225c1e28a1f0f16) (w 0x1b441d38049119a 0x1a6c34f82f901fe 0x884012888705a2 0x2ec465f4361997e)))) (q (q (q (w 0x1f2e4d488b4874f 0x40c092873f1152 0x221c65f8361074e 0x7cc4514361804a) (w 0x2de444785f10fd3 0x3fc3688049119a 0x88417c81e90442 0x226c1b0897c9137)) (q (w 0xd860128887197e 0x2ccc298852901e1 0x2262078c5f71516 0x1e2c451847d115e) (w 0x3c444b83c5143e 0x2cc17087bb11a2 0x226c168869f0262 0x233444781c500f2))) (q (q (w 0x1f2c454822101fe 0xe9c08186d10092 0x3c60128887197e 0x31c02987691115) (w 0x18b41c98a170f52 0x287c3c588a30bda 0x47c44c8897078a 0xa9c07884d909ba)) (q (w 0x23343e5888f1152 0x1b4403f8049038a 0x1a6c1d3810301fe 0x32fc44d8221113a) (w 0xd844508025110e 0x1243e5881881e3 0x22ac1d381030da2 0x944438cbf01e2))))) (q (q (q (q (w 0x1994562876c81e3 0x22a42e78139026a 0x17942ff83bd02aa 0x9041f688a30a22) (w 0xac01689f51132 0xd86059804f01be 0x1d1c125824f1219 0x92e2068017049a)) (q (w 0x4e409a847302ae 0x226418283030a22 0x9dc04f80cf068a 0x201446883610016) (w 0x1eec3e288390eb2 0x1a7c17087b50f7a 0x85c34e869b0d32 0x66c09680b3043a))) (q (q (w 0x222c04b809900fe 0x414027812f036e 0xd62127c025110e 0x93c0f482410bfe) (w 0x22944bd8893012e 0x414027812f037a 0x93e012888701e2 0x22a41b0cb750d25)) (q (w 0x119417b87210e7e 0x93c1e389f1095e 0x4bc04b8099037a 0x3c436881050092) (w 0x2282127c025110e 0x4bc12783a7838a 0x3c408286d10092 0x2a127c025110e)))) (q (q (q (w 0x4a423ec0d70196 0x10443a44699836e 0x228c4f981f303de 0x22a44d482410bf6) (w 0x55c39f81e9002a 0x1ef441a879905c2 0x14442378805100e 0x1a6444581a5018e)) (q (w 0x1a7c03f80770092 0x1b4401288870d3a 0x134c44c88971142 0x224c25984cf09aa) (w 0x6f4452810512f6 0x874012888701e2 0xbdc38f84aa8d37 0x1cf4450469f8d6e))) (q (q (w 0x22ac09781c50e3f 0x1a6c368824f0092 0x9444380f1020a 0x2254078810505f2) (w 0x3c61188025110e 0x257a0e2c1b700f9 0x1c8a118c6bd0416 0x25b2127c6ef0ac2)) (q (w 0x2340b6469b820a 0x70c0d8807c8ed3 0x1ea611082fa8363 0x9444386cd0399) (w 0x226e4f0889c839b 0x2782474c04914a5 0x2da411f492586be 0x249445649318442)))))))) (q (q (q (q (q (q (q (w 0x249665f88a50d96 0x70c4a2ca5305ed 0x1ea4081892e9293 0x1a224afc35f0712) (w 0x1bb4427485590aa 0x25861108b68909f 0x3c24b6c10312ad 0x22b4012888712be)) (q (w 0x111453441cd839a 0x7340e1822492bf 0x736012888701e2 0x24924c3c9c100f9) (w 0x940788887039a 0x3c621383d4804b 0xea0e6c06702e9 0x22b2492c3d9010a))) (q (q (w 0xbc1f749af9566 0x166c3f040218042 0x26fe3738b268fc3 0x24ac17587eb05d1) (w 0x166c0fe82968fd7 0x4943e5492b8442 0x278611082f917b2 0x228444a87371159)) (q (w 0x33406e800a9427 0x29263608b9e9447 0x190c1da802f1119 0x15a4258488d8bde) (w 0x223620c888c950f 0x241e35f8339120d 0x297e28880c714bd 0xbe407f86c11791)))) (q (q (q (w 0x309c0054a8b8442 0x10e40c8816a9553 0x5be292816e82d7 0x10e632185f90b7d) (w 0x29e645d88c714f1 0x16a2556cb0b1341 0x2ace2c483931622 0x2a55bc0450015)) (q (w 0x25ac17d4ac5843a 0x7160d581c492d7 0x2c4602481b70251 0x2c4409481ab00f9) (w 0x22aa06bc04501ae 0x1e9410d41ab970e 0x31d445047a58e8a 0x2d4e10f8236967f))) (q (q (w 0x114c1c98b3d1661 0x7ec43082369663 0x116c0508498967b 0x2da634a88a88143) (w 0x2dc637586bf0d75 0x4b409580911265 0xc7c1744b83820a 0x11141f94b998d82)) (q (w 0x12ec1df87ae973f 0xb2455644bb8576 0x17ec39988a88f5f 0x2f2606f800a955b) (w 0x2f4e49f812d123e 0x2a4a5cfc5ff173d 0x228c2fe83f10ca6 0x17c45bb89528ca7))))) (q (q (q (q (w 0x40c4998b5e92a7 0x4b2549c9a90586 0x9025f1c0cd01fe 0x21a260dca93116e) (w 0x83c2fd82ed01ba 0x310625a889890d3 0x1b1c1768c291601 0x1cdc4504b0181c2)) (q (w 0x83c62c8bc498a3 0x38436382ed03fa 0x2c02070c04f008a 0x122a070c0e117c6) (w 0x5ba580cbc5005e 0xa41db4145828a 0x5be06e8ac08053 0x17022a5c3390a95))) (q (q (w 0xc940a24ac18752 0x2ee05d8ae6828b 0xe6c4b480c90025 0x1b1c5e540138192) (w 0x1afc2308b2492d3 0xb162ca82c495cf 0xf2592c0cd05d9 0x30245e5c7450ec2)) (q (w 0x302635582cb059a 0xaa262cc97d1141 0x14940b842a98f12 0x190412b827e82e3) (w 0x2b5444685ee8f13 0x22362598b808bdf 0x1176422845d1099 0x217a422c6eb12fd)))) (q (q (q (w 0x21f43f5485f8a4a 0x21bc63388b090fb 0x25fe4a8888e90df 0x1b0452480a90fd5) (w 0x2c414d8bde9703 0x9dc084846711ea 0xbb410681fd116e 0x2f644d482368537)) (q (w 0x206e40d8a1097bf 0x260a633c5f50d05 0x1e4c3c14c6b84a6 0x31be2fd88a298db) (w 0x31d623381090955 0x2292323c6470d2d 0x31ac4454c838bea 0x260c4454c6b911e))) (q (q (w 0x2a5654a87829927 0x2bfa3b6c1a70ed9 0x174a57fc01f005a 0x12dc1df8a4b160e) (w 0x30b62f48c2c960f 0x26a403e829d0d29 0xf02650c2f517b2 0x316a651c6430f72)) (q (w 0x21a262dc453096e 0xbb44548a230b2e 0x306a434c20f0d8a 0x137402785ff17c6) (w 0x246260dc8971152 0x253c45949198bfe 0x288a459c6c1066a 0x134c0828b83127e)))))) (q (q (q (q (q (w 0x1c1c28e8b74929f 0x1b7c449831f03a6 0xa5a652c6c10da6 0x8040054ca99732) (w 0xb4c42d42018426 0x2df2109cbef05ae 0x119c005821f11de 0x4144f882f9127e)) (q (w 0x12dc1c9821285a7 0x20e45078a908427 0x190c3dc85bc90b7 0x2c7a507c6bd0bf6) (w 0x28f41da83fd0876 0x2a463218a0f0f72 0x17a42f588a31152 0x2df645283cb0bca))) (q (q (w 0x17d43e587e1156d 0x32ae0248130956f 0x9a64f982690b51 0x2c5a5b6cb6d08e5) (w 0x14b428e840116ea 0x166c6544b1783a6 0x88e51182e50446 0x86c41c828b0b95)) (q (w 0x279c61681d50ffa 0x12dc1df80b31446 0x199c305421b8b12 0x20c43a182490c4e) (w 0x2acc2d485150a1a 0xe4c10d82ed03d2 0x12dc43488a30b12 0x229460d83cb16fa)))) (q (q (q (w 0x3294360870f08d6 0x223c06c888b1152 0x253c44e84531166 0x86e1118a8a81b3) (w 0x1f0c3e087a701b2 0x2c5c18f88930602 0x221c38782d10d82 0x1c542e540d99152)) (q (w 0x88e404883918b6 0x22741df89e70ffa 0x221c62884b309a6 0x2c843fe43018b12) (w 0x84c25b89e70e22 0xc04169889d077e 0x11ac1e58b7d078e 0x36444888870e1e))) (q (q (w 0x314439a87311156 0x84e452858906ea 0x2bfc4ad8a931259 0x13c2ff84410603) (w 0x228c109889709ba 0x22ac06c88a9110e 0xdd462887350e62 0x23ec19d460b8166)) (q (w 0x7fc00580ab0196 0x328c01787b90416 0x271c50786430d7a 0x22a4443860b0bf6) (w 0x1cd439888ab01b2 0x1ab2305c37518a2 0x1ab62298c5b0e26 0x1ab444e84d305a5))))) (q (q (q (q (w 0x16a441688d11012 0x84c1e382d705aa 0x1c3c1e58b7d0726 0x364448846b110e) (w 0x314439a87311156 0x366452858906ea 0x246409681050791 0x2a42109c4dd009e)) (q (w 0x225c06c88a30bf6 0x1c3c235860b0426 0x1cc445588a9110e 0x1f2a06ccc510e6a) (w 0x88417c8bd9023a 0x40c1e28ab685ab 0x88417c810501fe 0x13740278b5c85af))) (q (q (w 0x314406c82d505ae 0x36639a88a9110e 0x100416bc52d0e09 0x9a4181460b96ea) (w 0xe4c2c487c7105e 0x1ab61078ca284d3 0x442388cb3317e1 0x43c44e8a9d042e)) (q (w 0x1c4e4eb82768223 0x17fc4d48b8900f9 0x41c09e80b08f4f 0x1e9c10f8238827b) (w 0x8da3e0c5ff1352 0xdcc0768291003e 0x22dc3f58b99066e 0xbd417c8bd9014e)))) (q (q (q (w 0x1dbc61242918d82 0x265a3e1c58903da 0xc41d87f30cce 0x1434355845704d2) (w 0x1f0c23a84710a2a 0x230a134c393042e 0x55c0a9850d026e 0x16a4333863504de)) (q (w 0x1e64468899713e6 0x1ff440388031072 0x85c3e1858904d2 0x7455242698726) (w 0x7602b81f5006e 0x162400e82690521 0x1c3c23588a516fa 0x13144a8888f021e))) (q (q (w 0xa420fac0c10726 0x1c3c23581f50442 0x279c44e41f5821e 0x9a441a88f5100a) (w 0x2df42c4801d0b52 0x1314387846b114a 0xdca134c0c10726 0xbd45ec87cb1686)) (q (w 0x22dc10682690442 0x6840fa82ed03d2 0xcdc18f888b1126 0x1ab458b88a30356) (w 0xf2c39a88a9194a 0x43c628870f06ea 0x254444786c10dee 0x36417f889116e6))))))) (q (q (q (q (q (q (w 0x7d639a88a88357 0x2bfc1f784d10791 0x11e22085ff008e 0x100435d86130d1d) (w 0x14b428e86ff0e06 0xbdc4998199159e 0x1dc22080a70156 0x11e016804684d3)) (q (w 0x1a5434b863b0d05 0xeee4aa83ba84df 0x1f04023826901d9 0x11ac2ff810f05ca) (w 0x11e3608b17066e 0x9a610f822704dd 0x9a437fca391941 0x17fc387804705da))) (q (q (w 0x1bfa023c6c10882 0x1104023c0470442 0x6ac44b81f50bfe 0x36417f889116e6) (w 0x14bc0ba41ab98a2 0x1bfe298884482eb 0x1f0e29686550e15 0x1db2434c4b713cd)) (q (w 0x28bc42d476d833e 0x1ff442dc3bf1012 0x167a459c45313ce 0x2c344f348fb8c1e) (w 0x246626281a10182 0x1b7440dc6a31035 0x1ac0ba46db8db6 0x95c00581af0802)))) (q (q (q (w 0x30d41868b0504a2 0x2b24486406b84a6 0x30408c41759596 0x42c03e42518342) (w 0x1b76024823684af 0xa2118c5930461 0xc9c4a14029883a 0xb1635e82c4883b)) (q (w 0x2e72101c5970405 0x1b9438449438386 0xaee36782ba92ab 0x2e7a21cc6bd0871) (w 0x1b3c62d4997809a 0x1e261918788938f 0x30b20b8c32502e1 0x1042ee49e78d9e))) (q (q (w 0x2a2e3618cb08bbb 0xc42437c33910dd 0x1b3c25d43118bd2 0x2a4618f8b808977) (w 0x2bea549c6cf160d 0x12dc5984aa58d7e 0x1ebe01287ae9567 0x9a200ec3970039)) (q (w 0xc8403542698442 0x168e01285a280d7 0x80a36dc6d50db5 0x12d452f42038d86) (w 0xc463678310896b 0x7252fc6c31975 0x8ac134401d817a 0xc941918888817b))))) (q (q (q (q (w 0x1ad44e783aa84d3 0x17c41184ab78442 0xe643158b6c8463 0x26bc0de88a48c57) (w 0x217e2aa885e837b 0xd2c4498a91174d 0xcdc43e4a91868a 0xf1a57dc6c11597)) (q (w 0x7942cf4aff89a2 0x224230cc619160f 0x28c6184b0d85fe 0x18c42d24b3182f6) (w 0x2cce28f84008b4b 0x202c2e587151659 0x2f0443447159076 0xe4c38a88c7105e))) (q (q (w 0x228c25b83bf0b12 0x306c356889d16fa 0x3144387846b129e 0x22ac36087351152) (w 0x253e44385c90e62 0x221c38783750435 0x1cd445486c1162e 0x229439888ab18a2)) (q (w 0x221a10dc891129e 0x1c3c10d86cb037a 0x38426c8b3e837b 0x6f41ba88871132) (w 0x219c46041bd85a2 0x86e573852916ea 0x5b201fc0df007d 0x26c424248678052)))) (q (q (q (w 0x1bd635b86f30dea 0x6ec62a814516e9 0x224c05980c71116 0x1eba0a2c9a105c6) (w 0x9411141bb8dbe 0x28ca111c3bf0b12 0x307c2d4803b03de 0x20b41ec80850176)) (q (w 0xefc11187e30ffa 0x225c44e8b7d0726 0x284c25984dd09a6 0x2264448870f06ea) (w 0x221c2c485c9037a 0x249405d8a32810b 0x7dc0f787e30ffa 0x2fbc25b83bf0446))) (q (q (w 0x2df41c982d3113a 0xdd45098897078e 0x6f444c88910e1e 0x88e04288870b92) (w 0x17fc22083010425 0x17240428223009e 0x284c39888ab1146 0x6f43878375110e)) (q (w 0x1c2a042c7351152 0x323c38542138646 0x187419187c30447 0x23bc462858485a7) (w 0x2a180c6710cee 0x41407f83c50fc2 0x27845ae812b008a 0x187645285f505aa)))))) (q (q (q (q (q (w 0x18745ae812105f1 0x13c45282d50442 0x229416a89e116ba 0x22a404288870243) (w 0x134c1e240858e6a 0x2c7c1138301143e 0xff421d86970d1e 0x328c5078a3d076a)) (q (w 0x284c32187b90bf6 0x22a43878375110e 0x1cc445580850e6a 0x55c02a874e85ab) (w 0xde41a7834d102a 0x1a8c22987190992 0x222c063847308ea 0x160c28385310a82))) (q (q (w 0x197c477888f12e2 0x1a3c1c6829304ea 0x110421c85bd0d2e 0xb541e584dd0bf2) (w 0x1ef443d8759100a 0x3642b681450f6a 0x190c3dc86bd162e 0x1c3c1ba88871426)) (q (w 0x22a40de8891004a 0x22ac04288990e6a 0x7a465140d98e62 0x21439888ab01b2) (w 0xdd450987351152 0xbc00540858e1e 0x51655383c681b3 0xb5633185eb0b95)))) (q (q (q (w 0xf1a180c0df090d 0x11845ba434d9762 0xd3e2948aa51182 0x3222180c3b10601) (w 0x7ec14b447381be 0x1bac005833b043a 0xd3c06d80df0d6a 0x1afc478821b162e)) (q (w 0x7d4509852909b2 0x221c0de870f06ea 0x7d206fcb73010a 0xc0400581ff1946) (w 0x14a426c86bf11e2 0x221c50980df010a 0x37e5b9870f06ea 0x25ba0dec1b316bd))) (q (q (w 0x6f40fa85ff1352 0x37c239804f0016 0x14a426c86bf11e2 0x1c3c1ba8a1316e6) (w 0x2f22042c887010a 0x17fc4ad40df819e 0x31c44e841bd911e 0x26b442c8a8a852f)) (q (w 0x22f403e430188be 0x121e2c785ca88e7 0xc02264c6450b79 0x50c10043018dea) (w 0x1004177852f00de 0xc840358c350d5e 0x1d6c3fa843280d7 0x222c635806a80df))))) (w 0x29c4447406b911e 0x6b80d6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,224852409729028),(8,1785062519713071088108514704564229),(9,250090487439994155861417541637),(14,257522057164194992526507319301),(16,8560226109437932511365),(17,1026937276964839561),(18,974901),(20,125357748953229),(31,7969952794534355280005),(33,139653413519479),(35,42041724001884632513675697715797467161),(37,7969898749689559416977),(45,22971287808256118655918084),(53,68009087958343547363885084),(54,66498483964537087903080581),(55,33853465088905123471802384),(58,201763470950416),(66,8523358232),(80,103367511405016790553763859),(82,130869245464505973024653331),(91,12544200349672429264915),(93,12544182333623511719955),(94,9372085532655288115365),(105,117108861280405),(107,783712657094131845),(108,108312969625746),(111,117108861247637),(112,118761551470745),(114,119311441272928),(117,77078356066362034874646680),(119,954862087519273109),(120,99139628415845147576156228),(121,9408920472909785120959),(136,529883373101407592074258620441),(144,16174489702),(158,945843343459516563),(160,75566055071195379098968221),(162,604183958033697352957560398011),(181,472949921383446610264605212812),(183,846776247359053957),(184,9335038892430503157900),(185,122060220711059),(186,31060032041904991241058489980255164786707058032656),(190,6369374850604339645513806182055954),(194,126940679326662691903455254),(201,1004422574141300882),(213,572022029566877753),(214,106114550341789),(215,123706736386205),(216,106114550341785),(221,38387010703930532164968484),(222,1139543210836172844),(226,95668317429913),(230,66498484090639526938181777),(231,1008911880453062808),(233,1139544862318362812),(237,130869835760325128897200163),(250,16107167809),(256,99517413499026),(257,1031441426414936227),(265,1139540462862295213),(269,9335137992516784791700),(273,9335115479467054170300),(274,127006546272400),(280,139103724937389),(293,222850063218666273810692571149),(294,119686976898087566174306320),(295,140203706245335),(296,693273021504083733080027897878),(297,102815948365981),(298,8670987623278172209315),(299,118209178165392),(302,128654404575399),(308,1139514622123278364),(311,628950013407439410043406385326),(315,118210251997316),(318,4888526236156368524870305942093964),(321,584378427639960483573290868876),(324,33854018603831622046941233),(326,129359121261711106125414438),(327,1053944579265757355),(328,628950012337348082842303922325),(330,7261360160768445546277880891457540),(331,73752592536779443454517410),(333,76775792525016408339685524),(340,4132291374184401190928),(342,139101174341792),(343,132503030833310),(349,13208332683068834390054),(350,1085498365838729361),(354,1139539913710534820),(355,72544109330914749225156772),(361,76473450484245344057516205),(362,886403455877045606088843010118),(363,9335178535360133865677),(364,1318510145729147019393652547125268),(365,1148550411634393254),(367,29319587364910404303265800),(377,12752019606),(384,4949474987839195181220087700439227),(389,8855504637148823593123),(392,32644797613785568709779494),(422,13423403158),(423,626473226634485921374975729864),(425,4648863265240255807504),(427,106115691405456),(428,16106922049),(432,9335137999663744549040),(433,9408965483613398614160),(434,1532079),(435,9003078578194030895252),(437,140200551866512),(438,134155788001428),(455,262470492295717240674705457168),(467,88520954880096),(469,1071983720075542694),(477,76473782561665817708634244),(480,1139543212245663908),(487,140204712665276),(489,881445952695004046505510469641),(494,73752592523266994701131924),(496,8597182655677521797270),(508,33853944816854227697106988),(516,12544182333624451440660),(526,106115020202132),(532,38387305919409498815537198),(534,812122821726079750339444654148),(535,115759001083088888255889478),(536,500951473975629049350865408352281589841936),(538,140204713033950),(540,9335137994716479037604),(558,562212435567427323208466226216521846374404),(569,8892402627797767798942),(574,89070979195029),(577,9224403481030506987717),(579,108203214782565496453390406),(583,869294244891959444),(592,122610110881982),(593,8560329705974532858022),(602,12544222867120810532893),(605,255046177048825342514161827862),(608,108858161438793),(612,73753367372096930460573892),(635,140202565394622),(636,8449622213886928822429),(644,1148549312122929356),(670,1135030266232471708),(671,9003096601389707141321),(673,103367511445551387431854150),(674,38387305919409498479771664),(677,1139543211641249949),(678,38387305910397901178519568),(679,15237780787494740516914),(698,68010305578557651431817352),(699,309521886043736399437541646361),(721,20771662138204466030724841440358580244),(722,107599010100150317097787460),(731,604185167217784900915444359316),(736,1062977070777794724),(739,59155351866309772061865675979248910372),(749,9408924972110828871878),(750,8449491577607535337605),(753,9408924975959522418879),(759,626473226745224935911796146376),(772,13134581738870691110980),(773,76473782561672966010839258),(780,126459139874987),(784,462802796568949510136939906520152126201860),(788,138554573095021),(789,7221379652282700511306904238661652),(795,130857454854307),(796,9408924974310053511344),(803,8892375604549595300013),(809,7969898772229077925988),(811,1135039063399366828),(814,1139534415213011092),(835,279805582444985181619504750612),(844,5977452229146098933896),(845,118210453528729),(847,1148555908186038422),(854,1139543212245655733),(872,17114013840),(877,841837614647162787488694763540),(878,792724804889419921),(895,1139544861244350621),(901,139104060407996),(902,3449173),(904,8560190061397178253461),(905,14429962372),(906,69122431939020574296272214002227650630),(911,15033409601),(928,3689546993468761587716),(929,213862125879372),(930,216056316706820),(931,218255339962372),(932,386576056485746841128533113405176614617092),(933,37480611550193828399513628),(934,129659803073003585993244677),(935,224853215133712),(936,140202162372752),(937,128450877253388956818538501),(938,73753035317191153861034117),(939,217706389553168),(940,3514653),(941,213858098855952),(942,3547417),(945,3350793),(947,3219725),(948,66497450946868960168149137),(949,126033542186047456325828627),(950,1765446791144415257),(951,124825391170226766032961571),(952,220455168622608),(953,128452426897000134244384806),(954,2656538328690782707716),(955,15052948535398095282194),(956,126035018195834416413818922),(958,1787976333079535634),(962,3449113),(963,3514649),(964,9335110950025614958756),(965,1148547113099509926),(967,28682973269609544426875216748132517466371440918544),(968,3350811),(969,3416349),(971,1126002722790940816),(972,3547421),(973,129359564199774646644260906),(974,15385134061506068627506),(975,15532708014095745040434),(976,2535571103424877847793002120101892),(977,3252517),(978,207187025617633284),(979,1085478022793167006),(980,15503704214),(981,3481901),(982,3547437),(983,36875853429412245696585764),(984,15790962431127678763058),(985,14362632344),(987,93392766444406249623830548),(988,1139540463466602721),(991,3547445),(992,132504641372318),(993,1139534414541717677),(994,3383611),(995,3416379),(997,132506654589064),(998,3547451),(999,1098984424501321892),(1000,950371684984594581),(1005,3547457),(1006,3219805),(1008,127558852591779),(1010,3481929),(1011,3514697),(1012,125347882704933),(1013,134153036538002),(1014,217710416576588),(1015,117110941851805),(1016,3481959),(1017,224307486343244),(1020,3481969),(1021,3514711),(1023,2793753),(1024,309521886043754414385807376404),(1026,3514709),(1028,3383639),(1030,3449175),(1032,216061149134924),(1035,1139532766214004890),(1036,16107151425),(1037,56494705144215067146147939322301743124),(1039,9408970009756571443397),(1043,16980123805),(1044,1085498367919587473),(1047,3416421),(1048,3449189),(1049,119859250946199),(1052,3383655),(1054,3449191),(1055,7674638256168252833925),(1058,1139544860908806301),(1059,8449599696438547857609),(1060,140200283291802),(1061,3726688208735562776580),(1062,15237560108916392214578),(1063,140203505017022),(1064,8707709976289488380037),(1066,107900798860221651819823152),(1067,1126034063033671890),(1068,1126029114828562642),(1069,1022574139561886929758213259337),(1070,75566165751659821692240026),(1071,9335065931624144658589),(1072,11879686302),(1073,8892393620598513074321),(1074,8892344074404938121361),(1075,564567156213797136540489695380),(1076,12544240881519320178708),(1077,146090526637718666236546646020),(1078,9335119983066211024940),(1079,139104596893853),(1081,3416445),(1082,8634076144375032283286),(1085,3383679),(1086,134153036538013),(1088,12544222866021097381913),(1094,693312008919003913056170483717),(1101,12751937622),(1103,95118830092434),(1107,11401155247845573148708),(1111,107598567364772951415431204),(1112,139103926198429),(1113,292184982837843489068440690708),(1114,132506654736520),(1115,12148056210),(1116,77077913394048259457540272),(1117,3416373),(1118,1085498367651094673),(1119,3449141),(1120,1139548160517742805),(1121,3911115109376611991556),(1122,139103926231261),(1123,3416405),(1124,11843224074871466770452),(1125,9408699769036628918428),(1126,779214004799283336),(1127,139103926198485),(1128,3481957),(1129,2924853),(1130,47189459978138878384724701075998933008),(1131,1053968771944571045),(1132,1085497267937640593),(1133,2941285),(1134,8892344075504718184593),(1135,1085497267937779857),(1136,1387141124581662740),(1137,37782916774040687840886804),(1138,1085495064686436497),(1139,12544673227633303633940),(1140,106115691126921),(1141,11363649243757330972717),(1142,9408924968811891450057),(1145,2793781),(1146,14429765779),(1147,999917878962200774),(1148,130857387729062),(1149,1067479570826682530),(1150,11585253403306211369010),(1151,117110606307475),(1152,972895731307823254),(1153,11363577191111498047513),(1154,9408979022453853921461),(1155,1139527815324213374),(1156,9261323995170582331555),(1157,117658885488786),(1158,3911115109377417396240),(1159,9224471045471620341970),(1160,959351393092796563),(1161,8892344074404737130656),(1162,119310501748820),(1163,119310501748832),(1164,2048738797228021553196900435566614),(1165,16980598910),(1166,1031421083302281352),(1167,7859218283048077516936),(1168,959366236768223379),(1169,12544177830023884120084),(1170,6653284013773808845578436851466244),(1171,139105067049173),(1172,574473094970082794893887996036),(1173,9371986426523974803619),(1174,70126110063690805182267524),(1175,12953460894),(1176,1044962120096227464),(1177,10805756048),(1178,12819243169),(1179,12953444502),(1180,2924885),(1181,11400556267445663858724),(1182,140204511707329),(1183,1335446),(1184,2793757),(1185,869278850789572753),(1186,12953239696),(1187,127557375934609),(1188,106113677861014),(1189,1148557009375518910),(1190,1148557009576886492),(1192,16980025517),(1193,127008962134152),(1194,1148557009576755388),(1195,17114062998),(1196,557139516568430222437820596368),(1197,1139543212446843053),(1198,1139543212245614718),(1199,9408924972109150945425),(1200,127006546469017),(1201,105014837387408),(1202,1535756613347213332),(1203,132506520494216),(1204,117112149811348),(1205,104464209068176),(1206,17114063001),(1207,127555161317512),(1209,16913399873),(1210,860289793879400594),(1211,16980598988),(1212,1013427027905683616),(1213,17114292374),(1214,16912228417),(1215,16980025388),(1216,16443154556),(1217,99516675235989),(1218,9408852905719020109974),(1219,869299193365381273),(1220,8338707537521882054801),(1221,1148555359034204350),(1222,17114816716),(1223,94905178124557991190831139),(1224,1148550411701584047),(1225,140200283259030),(1226,11585127269531094761514),(1227,1085486270942593169),(1228,126033652970117782038814745),(1229,103367511432038939215175702),(1230,15638118599),(1231,3136320309993406652420),(1232,1387141124581662756),(1233,77078245457963981942948014),(1234,73752592536779443454714057),(1235,134705745551558),(1236,16174686366),(1237,95667780509840),(1238,1013430327178879174),(1239,17047404663),(1240,1053968221517553861),(1241,1139548709803696325),(1242,76473819455154515420578005),(1243,1139531116543770772),(1244,97318457319579),(1245,122607426191521),(1246,73752998423688710441861266),(1247,1139544861915799762),(1248,106115624018065),(1249,1126006022332702874),(1250,11363577186163292930073),(1251,12618036868861838139465),(1252,57430913249733199866814610),(1253,102762089264516544363667481),(1254,1040457419816485010),(1255,14429765785),(1257,128655344099495),(1258,1556503),(1259,1556643),(1260,1085497266528657584),(1261,6494001601654664929431),(1262,102761941677051505598177305),(1263,9003074084491283415204),(1265,1130533264211648676),(1266,102762421346442267177754649),(1267,31133566489239492302782484),(1268,7221379649562506678158901750562836),(1269,102762421346442267177951261),(1270,693275741587177865995402526740),(1271,107598567396306945705582628),(1272,972895731106496665),(1273,13134568225872584286281),(1274,125907571703941),(1275,9003042556543501631629),(1276,139103590424757),(1277,1892542),(1278,9261278953679904940192),(1279,544759510679549847462653173900),(1280,117110606307485),(1281,1607814207385141268),(1282,886400735498763035597402202185),(1283,8892393620597171069104),(1284,93392766444406249623814152),(1285,12544200349672429477908),(1286,11363487112520337137684),(1287,1139543212245655748),(1288,12544339963460102823956),(1290,3800475185030400983044),(1291,267426484283635823224025587732),(1292,1139543211641413805),(1293,1764750391690348047077743024848916),(1294,217894373831281602579136675848),(1296,138665304511891020929669693448),(1297,99516675203221),(1298,1148547112965415122),(1299,227807566732857310913233305620),(1300,109961968525449),(1301,139101174481069),(1302,1126034062765080739),(1303,103368729025234195102449734),(1304,1044945626281066649),(1306,16912359489),(1307,1387141124380196884),(1308,132504641388689),(1309,83568588398613),(1311,131403183644834),(1312,1144045712361414830),(1313,7674638256168789745804),(1314,1148550411634647238),(1315,1148555360108077278),(1316,139100771754132),(1317,103367511405016791560798230),(1318,972895727750684808),(1319,17114325136),(1320,1148549861274534062),(1321,12953575568),(1322,7822230225905956069522),(1323,131407546106060),(1324,8892375600152220139696),(1325,1556655),(1326,12751937680),(1327,1126026915805307090),(1328,94905178327221624293965869),(1329,999917878961709203),(1330,8523409194030192017609),(1331,9408924974308643963053),(1332,9408924972109620912304),(1333,26295833830209098598187012),(1334,1085498366912733360),(1335,140203907702971),(1336,1058450378587480221),(1337,972888031169290388),(1338,999917878962077849),(1339,140203840487614),(1340,126033911292098154231930900),(1341,14429962399),(1342,4482947375374627096552869110947985),(1343,14429962387),(1344,1148546562941092030),(1345,1031417784297619619),(1346,11400637310795862392858),(1347,628941247846620404401797578902),(1348,140200685994144),(1350,16980549732),(1351,1126034061355425955),(1352,1139510220050407487),(1353,272378244514514779922241994774),(1354,10367484548974702526484),(1355,19608019702233996458672799008914849812),(1356,19608080564318087995829644182501376020),(1357,963857191877664917),(1358,117658885488789),(1359,1080995318115123374),(1360,139104127590618),(1361,93393246190384046278090777),(1362,626473226154834541713504747720),(1364,1098977825753563282),(1365,12751003671),(1366,128108473606241),(1367,408356786708674301568382375699105685045252),(1368,1139548159443640477),(1369,314470925933374893679555715092),(1370,4787228084364564846807963481251985),(1371,138004683088025),(1372,12544222869320035377172),(1373,129662865466726794953695252),(1374,13134590746069945851940),(1375,604178818918165180290887204996),(1376,8707908163812029923461),(1377,115759001155155279460712518),(1378,11208376452),(1379,121504357056540),(1380,12544213862120780636180),(1381,139104596959389),(1382,56494705102122083458993476406652141588),(1383,8892344075504718520480),(1384,1139541013557977306),(1385,8892344075504718553248),(1386,1139548160853319900),(1387,17114341542),(1388,123322977940653436698058772),(1389,124826092412243085021896739),(1390,9003074083389556687011),(1391,1148552060566462679),(1392,17114341526),(1393,140203907703006),(1394,59489889687644719326815724927050891286),(1395,1139531116745236628),(1396,85837127659277656353087508),(1397,12544200349122673451028),(1398,1040450275608436883),(1399,2535603290470878943056946906439748),(1400,13134568225872584187940),(1401,3911101602428839280644),(1402,1130522268021661844),(1403,9408852907919050186912),(1404,8892344072205713907872),(1405,16980025501),(1406,76472970819351034809909448),(1407,1035951623917723847),(1408,604183655912936430039031128212),(1409,210471872083772570854572105750),(1410,9224227824150619857043),(1411,1053968771944571051),(1412,117110136389781),(1413,11400637341584805478450),(1414,98960409042969),(1415,2535519103596072255525511036608534),(1416,707149264204234897),(1417,2810197),(1418,292182262422707962826025648148),(1419,1139544862318403772),(1420,106115489833105),(1421,4949492321115697447297210518143141),(1422,76473782561657020810305701),(1424,124825944802264998271008838),(1425,107900983327660189825146950),(1426,1098977825887821971),(1427,1126034063033688274),(1428,1022571721747150195846537592854),(1429,9003002018649968648388),(1430,103367511432038939215175750),(1431,886400735498763035596462563366),(1432,387334858533429264),(1433,1053966022695551133),(1434,38387305887873854989656080),(1435,562204792506451561453354285825415146782724),(1436,12752003231),(1437,26598766346961997491544072),(1438,779214005940240520),(1439,15033958527),(1440,102761941677051505933451269),(1442,106115624206369),(1443,127554355789863),(1444,1085498367650693201),(1445,631422266597888873911945658542),(1446,1148555360108077215),(1447,1148555359906701527),(1448,869298093987963033),(1449,96768768639112),(1450,1085496718383702182),(1451,9335115478367811158212),(1452,14647169687227289714692),(1453,332152148266247925844697762570082240077860),(1455,972865491113812104),(1456,1044931881580167207),(1457,118211795796121),(1458,959377231817367688),(1459,104464746012825),(1460,1071984268623085680),(1461,96768030212135),(1463,7221379650771543236786418746949652),(1464,1139534964834582715),(1465,16912474177),(1466,139104396091610),(1467,15369281682),(1468,127554490237073),(1469,102763306745121806009704468),(1470,76776124633981873208238153),(1471,140202833830078),(1473,118761685459092),(1474,117658147291287),(1475,1139514621721305151),(1477,1044945626281050265),(1478,106114550227088),(1479,108203214796077944535818278),(1480,1144045712898310318),(1481,1085495067505197165),(1482,13134590746619634556964),(1483,140200685994141),(1485,106115490078896),(1488,1067478470241067140),(1489,4807505549160268381303404256886916),(1490,9408915940718694121626),(1491,1139515171880214682),(1492,1044961019443609733),(1493,1031438677367636101),(1494,17114062995),(1495,127008694264009),(1496,1892502),(1497,17114079391),(1498,9224448526371085836442),(1499,9003002016999425630355),(1500,1044931882184147077),(1501,127554959843461),(1502,1126034063302156498),(1503,127555161342085),(1505,2089135),(1506,604183655912936430039030988932),(1507,64382863798220936614838405),(1509,2656484278898184495108),(1510,75566165760667020611002522),(1511,102762421292397422382063641),(1512,262473817026202119246169915396),(1513,7969952817074343690376),(1514,34155954888285161131450388),(1515,2924887),(1516,1360031),(1517,107598235323386772274618404),(1518,32040260867454665727688722),(1519,132502292562056),(1520,124825944730198607066185798),(1521,972877035583201416),(1522,4787228080737344612061461460828300),(1523,1044931881580241029),(1524,1044941227429077125),(1525,13134590743870720876589),(1526,1139540461855711389),(1527,534836342184368728903346888740),(1529,118210453422224),(1530,9003074083391570256068),(1531,2892085),(1532,95118829961348),(1533,1044931882184392850),(1534,1044945627422122150),(1535,127556839284902),(1536,12953239610),(1537,1228902),(1538,12953542822),(1539,102762421305909871135760404),(1540,56494238562132031960602927125680431108),(1541,1556582),(1542,76473007546184552854880396),(1543,8486502191232042803337),(1544,1044945627421900945),(1545,8449577170192731324580),(1546,15504023750),(1547,15369551974),(1548,14160674900),(1550,1080978822957408400),(1551,107598235323386771469148165),(1552,128657961754837),(1553,9335178535360066453677),(1555,134152566505605),(1556,134152566546565),(1557,1139540462795399294),(1559,29319661241960341157855261),(1560,3173047162755119988752),(1561,9335178535360469491900),(1562,986392784616775837),(1563,37782658519623655907237908),(1564,2535603290470878943056946906439753),(1565,2535603289261842402443279603408941),(1566,1148550411903025342),(1567,1139543212648267964),(1568,116554742833239),(1569,8892393607402091839663),(1570,11363649245406598373396),(1571,9408924974860211978416),(1572,8486502191235264479382),(1573,1085498367650930864),(1574,9335151503313787396222),(1575,1139548161054449852),(1576,15033425985),(1577,1032474637598514423531754258452),(1578,1139540463197839517),(1579,11141324947),(1580,16913268801),(1582,1842001386934575125),(1583,12544763301824874299460),(1584,8560226109437932273733),(1585,75565759788165166951235735),(1586,129661020778822921519276057),(1587,9372031488361993412782),(1588,84628386424216047893815318),(1590,2335001),(1591,16175145060),(1592,9003002018649834406021),(1593,779214005873033361),(1594,122060287959187),(1595,16912474209),(1596,8338694024522634502188),(1597,77077323026176457953362077),(1598,16107167869),(1599,1148550412170936464),(1600,1148555360107946128),(1601,16175145062),(1602,9335178527112789926098),(1603,1148552060566388923),(1605,139100905775162),(1606,9408924974859943682249),(1608,9408852904619306303572),(1609,99516675170332),(1610,9408965510005369086167),(1611,1139548160383426748),(1612,1148550412171428044),(1613,9408979020804788035797),(1614,1126034062630863011),(1615,139101174472732),(1617,1139543212245655716),(1619,1148557008570163405),(1620,628950012853856916906171465891),(1621,972865490711117969),(1622,1126034062429577429),(1623,8302034750498034753696),(1627,12885827681),(1630,15033311297),(1631,15436791927),(1632,16913399905),(1634,1085497818029531354)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1453876,get4 s1453876 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1453876 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x42412b88b716f1 0x50e5d882210bea 0xc845388c350801 0xacc45b823885df) (w 0x8842fa81430212 0x1b2c4d788a51762 0x1c3c17f81ab1122 0xace39a88a9010a)) (q (w 0x3a406a87b30015 0x1b1c47f87ea8867 0x16f636382ec89bb 0x1b0c59581450601) (w 0x21620a2c4cb08be 0x117c0a28c210de6 0xc0650482e2828b 0xc7c30ecb1703e9))) (q (q (w 0x1bce5b986c10ce3 0x2df42c483bf0e29 0x3d44638bb1114a 0x222c060891910d2) (w 0x6ac4548b17066e 0x1c3c4d788990e6a 0x225c042889d097e 0x1bd65b986c11146)) (q (w 0x2f644d48c4306e5 0x192421d80bd05ea 0xbb4246820d076e 0x14a4360843312d2) (w 0xdd437986f503ea 0x2dcc042810f0e1e 0x1e24111437398a2 0xae432583230f86)))) (q (q (q (w 0x27140f481f3111e 0x22a45e788070f7e 0x225c5b9873508a6 0x16aa111c08505fe) (w 0x11845b8858707a6 0x22a4460861f16ea 0xb8c3dd88d10e6a 0x222c0f980bf1676)) (q (w 0x12fc1918325111e 0x1bac04282ff112e 0x14a438443d396e6 0x226435f83d30dd6) (w 0x22741b988910446 0x240a111c8a316e6 0x2bca1e9c4531546 0x2bc43d78c1f0c6a))) (q (q (w 0x1eec46885890bd2 0x219a219c1f31342 0x19dc35c848d035e 0x1f842f085df01a6) (w 0x10cc45285f50442 0xc1412482470266 0x26843da87c50606 0xdd4447833b03e6)) (q (w 0x226416482ff078a 0x228c448889307a6 0x2812219c897113a 0x17942fa88a50cbe) (w 0x1ed44ad86931072 0x2fc20088e10876 0x230444586e70dd2 0x10cc15c864b0672))))) (q (q (q (q (w 0x1c3c4d787351152 0x1afc36f834b05fe 0x224c1e988990a52 0x228c1b988910446) (w 0x2dcc0428897113a 0xf4c44c86bf0c3a 0x225c5b982231126 0xdcc4488085113a)) (q (w 0x1372111cc511146 0x6ac4488899063e 0x6ae5b9808505fe 0x2dcc11186bd0ce1) (w 0x1aa45be871486e7 0x29e44528a27077e 0x141c44c85ef08a6 0x22a43218ad51182))) (q (q (w 0xc9444580bf0e6a 0x225c042889d097e 0x2dcc37582230d7a 0x224438789af0356) (w 0x88c35e861d06e6 0x22a20d5cc5116e6 0x2dcc11187350d5a 0x2014473437398a2)) (q (w 0x31445487bd141e 0x226439a84531206 0x21444e84bf16e6 0x6ac4498223112e) (w 0x283a219c3731122 0x1cd44548ad51366 0x14c41118b730866 0x2dcc1ba82630676)))) (q (q (q (w 0x10920d5c3730356 0x26c421d85c504f2 0x230437386e90802 0x1ee445484330a52) (w 0x6ac44786510e6a 0x18745b982230d7a 0x88c35e87371142 0xd3c30041ab96e6)) (q (w 0x24ac65487110d6a 0x132c1728297043a 0x226460c829b0a52 0x43c38783750566) (w 0x1b040d58491010a 0x1602111cb73063e 0xa740e589590942 0x17d4341807900f6))) (q (q (w 0x100421d86970d26 0x1c3c37386e90dfa 0x8742cf407b866e 0xa6c35d82910442) (w 0x2dd431d84650d82 0x1c3c14f807b0e0a 0x267a03dc31f0d82 0xc141818135048e)) (q (w 0x94408d86ab006e 0x1f14463878508e2 0xdfc3e987d50fae 0xe4c26281a10dbe) (w 0xb3c4c742918182 0x201c3e2879911aa 0x1ec28384750ffa 0x30414882a1054a)))))) (q (q (q (q (q (w 0xdd444c84c50726 0x22a436f81ab021e 0x68445182230e6a 0xcd444783371116) (w 0x2dcc5c3831f1126 0x1a4a03dc085112e 0x1e4161824118ce 0x10ec20d8a2912b2)) (q (w 0x121457c82e507fa 0x117c265865d15fa 0x1c3c1ba807b0a52 0xcdc36081ab021e) (w 0x1cd4454808516e6 0x2dcc39a88a90d5a 0x31445b986c10c3a 0xc0c167874480f7))) (q (q (w 0x30c407e82450ef6 0xa240ba87188447 0x189c59a82d90542 0x115428a85e90b56) (w 0x30244f486a30d4e 0x20144688bcf08ea 0x1ef43dd878310fe 0xb8c4cc80370072)) (q (w 0x940f983931676 0x314262873505fe 0x2c7465141758342 0x5d445186bd141e) (w 0xc8c192888f1116 0x22a444b80850dd6 0xdd459f88990e6a 0xa265b9807b1122)))) (q (q (q (w 0x11542d586350e95 0xe4c5e784750d4e 0xa4606284c503e6 0xed422a84030e95) (w 0xe3401789dd08ea 0xa444518a0f1946 0x98c124833b029e 0x31444b84c50dee)) (q (w 0x224c2b688911132 0xa6e14382a88523 0x4d450e837f0072 0x223c19c888b0342) (w 0x1f5c18283030522 0x22fc3e2880511a2 0x240c3da87bd0f76 0x224c1a586df0592))) (q (q (w 0x131406288a90512 0xdd444c8b3f0e6a 0x224417f889716e6 0xd3a01cc08500f6) (w 0x1cd44548c510996 0x2dcc37580390356 0x6ac0a280388513 0xaf20a2cc510512)) (q (w 0x21ec38c833b0cbe 0x15042ae815f0396 0xb742be8af90f6a 0x2bf439a84131152) (w 0xbfc012810f06ea 0xb2436f834b010a 0x1ec44881451126 0x14a435f84cb090a))))) (q (q (q (q (w 0x6ac32e80b308be 0x22920a2cb730072 0x2b540fa428994be 0x14a42658145136a) (w 0x6ac01c8b730d7e 0x217c5ba403998a2 0x15cc258414598aa 0x1c2c16983c7095a)) (q (w 0x5d407a888f0c96 0x6ac0a2888b04a2 0x26643c186b3098a 0x2c5c35e88a30726) (w 0x21417f88970072 0x2dcc44c87351152 0x1ec4488375167e 0x1c2c42e8b74828b))) (q (q (w 0xc1423a81330a0e 0x1ed43de87c5100a 0xd2c36f82c91206 0x228c1c981451126) (w 0x2c5c35786b30d7a 0x1cd426280c51152 0x2141ba8899167e 0x22440d5889716e6)) (q (w 0x187203dc03900f6 0x2dcc03d86bf0072 0x265c4ac403998a2 0x166c14b407b8882) (w 0xe7c20041458d72 0x1ac4454175890a 0x6ae18e888a80d7 0xfcc00583a30045)))) (q (q (q (w 0x2bb42f987e107d6 0x308442340238786 0x7d626b86b90b2a 0xc9462a8c3516e9) (w 0x228c0f981bc8523 0x2a445b941bd9122 0xe342ff83ee8553 0x201459689dd077a)) (q (w 0x1ed43de80331012 0x6f406289c50602 0xde438b82a91122 0x12cc1598b73010a) (w 0x26bc39a88a90882 0x134444e84530e1e 0x226401c87371142 0x2142ff804685a7))) (q (q (w 0x22a401c844116e6 0xa843ba40478e6a 0x192c10942d98106 0x6ec44982d9111e) (w 0xdfc07b80f91096 0x68459d82510a1a 0x22a45b980390796 0x22fc3eb87870e6a)) (q (w 0x272c28380c50812 0x1ef440289dd0736 0x84e2298085138a 0x4641bf80f905b1) (w 0x14c0b842d98602 0x315430f8b7504e6 0xc14278884a82e3 0x5c444982c90376))))))) (q (q (q (q (q (q (w 0x2b3c2a0849701ee 0x223c16c819b06fa 0x84c44586db0a96 0x277420485070736) (w 0x20143d587d71396 0x22fc3e288090f0e 0x27143da87bd0f76 0x11c44881bd018a)) (q (w 0x22744d7845305a6 0x1cdc450844109a2 0xf2c042870f0966 0x1cd44548b730072) (w 0x5c644c82b31146 0x1e1c44c89d504a1 0x187c2d541bb8f7a 0x26a41fa8697071a))) (q (q (w 0x162408a80330bfe 0xbdc45280f50216 0x6ec25c889d0046 0x1ef43dd878711a2) (w 0x222c0d082b31146 0x31422081bd0522 0x224c154889118a2 0x22a40b883450696)) (q (w 0xe45b988990e6a 0x11040de89c5010a 0x214154889118a2 0x1cd44548b730072) (w 0x27620ddc8990566 0x11c44c4291853e 0x84a154cc51008f 0x171a109c0850972)))) (q (q (q (w 0xcc148861f0bfe 0x155443a42d38b12 0xa445ba86490c76 0xb4c08a80f50882) (w 0x84c44e8023114a 0x5c445181a106fe 0x1ef43c380c50376 0x22fc3eb87bb11a2)) (q (w 0xe422081bd138a 0x2dcc62887351152 0x226415488910566 0x12e436d4023810a) (w 0x155432f889d0e32 0xa442ff8b750d2a 0x66c2a0837f053e 0x222c29885850afa))) (q (q (w 0x21ec40287d70046 0x27143da87bd117e 0x3142b68441037a 0xaa4448802518a2) (w 0x21415981710376 0x1cd44548b730072 0x4cc5da40239132 0xdfc0aa8401068a)) (q (w 0x1d643eb85070a3a 0x1bac3de88bf15aa 0x11c448833b138a 0x14fc14f81e904ea) (w 0x1ee434b868f0872 0x1af41ba8441162e 0x8c2fc8b730c86 0xacc01c87351152))))) (q (q (q (q (w 0x21406081a1029e 0x2b52023cc511132 0x1ee4298853f12ee 0x222c62886430d7a) (w 0x22a40118b73008e 0x25da011c0390e6a 0x14a435f86b7134a 0xa9c4bf404789ae)) (q (w 0x5c6026809c822b 0x6ee01c82e50f81 0x23442d5858716e1 0x6f419d8a0d0f76) (w 0x12141c681bb1122 0x2dd4325818d08c2 0x2304489857d0c3e 0x86c2208b170166))) (q (q (w 0x135c02387351152 0x1afc01c83750a52 0x53c4518b730046 0x1372042cc51010a) (w 0x57c48941bb866e 0x2dcc39a88a90436 0x1c2401c802309ae 0x222c35f8039008e)) (q (w 0x8c2358085158e 0x11e6288b730dee 0x1184042caa117e9 0x14a426b81f5108e) (w 0x31440afc3a50d7e 0xe45b98023008e 0x21b461a88888047 0x9a461f870b0c96)))) (q (q (q (w 0x1ba428e8ad48073 0xb2458588e0808f 0x84e58d85be83eb 0x9a616782471329) (w 0x22b2035c06b1141 0x28fc39242758de2 0x6ac13a830d0553 0xace4c5889c8357)) (q (w 0xb4e39385411335 0x262c0f18b851325 0x38c08788a10016 0xc74187830d160a) (w 0x1f429781cc83c7 0x96412d8401035e 0x30d40a788a10356 0xc74187813f061a))) (q (q (w 0x98c035413f83c6 0xd14011814f027e 0x5544a08aea80d7 0x228406085170566) (w 0xc3c099813f9116 0x264c537825c8357 0x12e41898b0f01ea 0x4fc159813308a6)) (q (w 0x4fe44588a11152 0x4fa0c9c4ff0325 0xd1403581ab0636 0xde41bb873b0e7a) (w 0x8c13a8023115a 0x14bc03389fe80d7 0x19cc0d7807d0802 0x324c173413f8cf2)))))) (q (q (q (q (q (w 0x5c20d5c8b70f66 0x26a40b841cd853e 0x4fa0f1c4e302e3 0x1c9c3928b7f0abe) (w 0x344173413f9152 0xccc0a781ab040e 0x1d441068be681a3 0x184c2cf41ab8e26)) (q (w 0x96e033816c84b3 0x2c3c44581af0a5e 0x43c07a8b851536 0x100417b825d80fa) (w 0x157c33c867304eb 0x1c9c39284530972 0xb765bf82d98566 0xddc45088a91316))) (q (q (w 0x22b41a2873d0e76 0x157c63f430d8046 0x272187c7270e4a 0x26a422381bf00ce) (w 0x100460788a91116 0x1bbc2ad8a7b04ae 0xbdc5e189d70dda 0xd0434582808627)) (q (w 0x1fac0a780630356 0x1c4c39489a9116e 0x29ec12b81090626 0xbdc4fd86af0ab6) (w 0x10044eb8bc304c2 0x6ae45486ef0dda 0xbb412e8107116d 0x100444e8c9308a6)))) (q (q (q (w 0x27407181ce820f 0x10fc031804105da 0x22a438988b71352 0x27b2071ca7b0802) (w 0x2614624425d8f06 0x2372189c55b0d6e 0x6ba199c1af0a5e 0xd2e39485810cf2)) (q (w 0x114c25c8b0f020d 0x2f0c17b889d01ea 0x1bdc1ba89d70356 0xd3e37686ef0d5e) (w 0x1ac18683451142 0x1ae1bb873b0e7a 0xc3621d852f0695 0xabc349434b8ab6))) (q (q (w 0xdce2af871b055f 0x1ae011806b1159 0xdf620084031219 0x5e60bc817f152d) (w 0x2192035c06b1121 0x6bc21d806703c6 0x43c200888b061e 0x157c4c58b7f08d6)) (q (w 0x1c9433986790e4e 0x21a458989c680cf 0x1b5c2c781f482ff 0xfec012837d06a6) (w 0x60c0bc41e387fa 0x222c1a5840082f3 0x1bb437788a9113a 0xb242858a268307))))) (q (q (q (q (w 0x224a0f1c35303c6 0x10040f1834712f6 0x19d4339807f114a 0x2dfc01188a9061e) (w 0x2a5c07a81790e4a 0x1cec15984b908a6 0x150401280c506f2 0x1ac17f83450e4e)) (q (w 0xd2e007877483c7 0x464510807f098a 0x19d418980f504ae 0x145c0ab87290cf2) (w 0x22a444e81830ab6 0x1cec06282ff068a 0xb241a4834706f2 0x240c3de87590f0e))) (q (q (w 0x1ac0f186f11126 0xe8e11088a486a7 0x3d407b82fd142a 0x4420481190a16) (w 0x114c25c8aeb03ea 0x1ef43c3880506a6 0x1bc444989030592 0x3141bc81e30da6)) (q (w 0xd14035802505fe 0x1ae01188ad0e3e 0x14440aa41e39156 0xde64c588a086a7) (w 0x38a1f5c0610501 0x19cc071c2f70212 0x320439387250ac2 0x262c1ba810f1152)))) (q (q (q (w 0x32f436080231236 0xd14011891b1316 0x2532219c1e31122 0x2dfc20086490a5a) (w 0x10ce219889c8873 0xd4a21fc3791139 0x6a4060825118da 0x1c1c30688b08943)) (q (w 0xcde36083371562 0x14fe6278a570e0d 0x3d454b89fb197d 0x222c0d080c105ee) (w 0x1c9c3928541066e 0x8c48d84b908a6 0x19fa19bc3450922 0x14fa14cc6170532))) (q (q (w 0x1556392870909ee 0x25322aec4fb0d75 0x224229cc6490a72 0xcde21981e3066e) (w 0x2dd2219c59f0d75 0x14960e987070a4a 0xbb435d820f04b1 0x157c0868a9b015e)) (q (w 0xde445087270e4a 0xddc19b42598d82 0x78c48d8378866f 0x4621bbc3450046) (w 0x25743f4411993aa 0x141c28888930072 0x22ec53c89c51206 0x1cfc45481190f06)))))))) (q (q (q (q (q (q (q (w 0xcdc06282ff068a 0x22741bb802303c6 0xdde261843e8073 0xddc01c81a91141) (w 0xd140f180231236 0x78c48d83450566 0x3d44bd40398046 0x15044ea8a9686f3)) (q (w 0x246c1a2843f8e4e 0x94229802303c6 0xbfc01c80c50972 0x4344bd4573866e) (w 0x12440878325160a 0x225c35e80848b2b 0x29ac00983951146 0x13c42c3830703b2))) (q (q (w 0x2b641c68519109a 0x20144cd89230812 0x289c3ee87c51012 0x1db43a787b50f7a) (w 0x224c1a389030592 0x1c9c2a0855f0b2a 0xd1444588a116fe 0x8c0f1891b00d6)) (q (w 0x12e4012845302f2 0xcdc06282ff0072 0x15cc0d481a70342 0x14b432a894c8073) (w 0x55c0408b3080d7 0x1d743cc825102aa 0x22b2040c0c10342 0x46a01cc0390046)))) (q (q (q (w 0x206060875d0102 0x2160d080c102a9 0x289a0bcc4511191 0x1e1412841d98592) (w 0x22744c58c5883c7 0x10042978ad2866f 0x22821a3c7230ce6 0x107c2c045198986)) (q (w 0x16562328bcc8ae7 0x15fa0c1c73b0305 0x22f22dfcacf09c6 0x1bb41a345c78bfe) (w 0x2374199851f0802 0x60c4c545df835e 0xdbc2ef8a4e8307 0x222c44e855b0306))) (q (q (w 0x1cec454873d1142 0x10ec32683728be7 0x17e643e888a86e7 0xd1e1a3851f11b9) (w 0x1c9417b8673020d 0x1ecc5e1834f16fe 0x1612083c685021e 0x8d4271809d02d2)) (q (w 0x111c39086950b8e 0xdc452789a90bbe 0x6bc18e846b020e 0x324c176888b1786) (w 0x12e440c810f0f66 0x1cf445085f30922 0xd3e11a809c820f 0x41e2fc81071155))))) (q (q (q (q (w 0xd1a2fcc36905e9 0x1c9c33c836b035e 0x1c8445e43478e46 0x293c376830e8c3b) (w 0x14bc20046558802 0xda45378b7f00ce 0x222c48188930de2 0xe5437c8b368cbb)) (q (w 0x1024564855301ee 0x124c24c89dd15d6 0x1ed43de8809100a 0x229444b83bf0cba) (w 0x12e4229856d0046 0x224401280c50be6 0x3e43db865c8aa7 0x17cc25c8553033e))) (q (q (w 0x154e40c8891018a 0x19c6220855b195d 0x19e378836900cd 0x60c33881bf149d) (w 0x4ea0c1c88b113a 0xe740008011033e 0x1fcc3a187910fbe 0x7d418285890b1e)) (q (w 0x1be403388930592 0x248c20485070a16 0x1ef43e2880515d6 0x114c25c865d0f6a) (w 0x9406288a50306 0x154c1e580391122 0x319445140119032 0xf1432e8a450f7a)))) (q (q (q (w 0x114c2488891112e 0x176a09dc0110be6 0x7d42498587077a 0x19c2c088930a82) (w 0xdfc28386f90336 0x20143eb829f15d6 0x1ef445f8a691012 0x12e432e84410f6a)) (q (w 0x3142f984530276 0x4401c8891004a 0x4638f81071032 0x22aa033c04d07dd) (w 0x222c56580118022 0x7cc4f741079122 0x155c0df88dc8277 0x14e42008439149e))) (q (q (w 0x60e298894d0c76 0x7d637086e31035 0x60e00881831151 0x10040fa88fd0b29) (w 0x160430684b3087a 0x156c52784350afe 0x14c42b686f71316 0x914278890c873b)) (q (w 0x7d418183050492 0x114c25c8aeb0812 0x67c0d3839d113a 0x223c153837f0336) (w 0x8c48d86f70072 0x1f1440287d70ada 0xb243da87bd117e 0x25340c188931206)))))) (q (q (q (q (q (w 0x313429886ff0672 0x41c06280230022 0x56c0e641839116 0x141425883c702b2) (w 0xdfc07a86750d1a 0x31a412784650ac2 0x22845ba8c810352 0x8c48d80391152)) (q (w 0x2534011891b0e12 0x1ef445f87d70f0e 0x4442288931206 0x1e3a1cec183020e) (w 0x20c07b80f90812 0x31a455c845306fe 0x228444e81a905be 0x1f141648039111e))) (q (q (w 0x3143c388bf0fae 0x1ed428c87bd100a 0x224c1ce82df9206 0x246c38488450672) (w 0x60c08380230022 0x15c4213809c8673 0xdfc2a08033053e 0x5840b48ae30236)) (q (w 0x14944588c810352 0xe7628388a91142 0x22a429282df1915 0x1e0c411839d10de) (w 0xce42838a790faa 0x41c06281830a32 0xe400880231236 0x41e1b885668023)))) (q (q (q (w 0xce619283690aa9 0x222c0c18cbd0021 0x218c21184008023 0x171c2ff81710ce6) (w 0x26a4223886509c6 0x16fc2ab855f00fa 0x156c2ef875082e3 0xb0c1a788bc8307)) (q (w 0x100432a8673088e 0x14bc28f816905da 0x60c3d981711926 0x20644458bc3035e) (w 0x43c448888b10fa 0x1c7c00882ff08d6 0x224457d888a82d3 0xbfc0b488ab0307))) (q (q (w 0x31bc43140118022 0x15ca0b4c61f0c66 0x312c394868f126a 0xd3e21d86750bea) (w 0xb5a1cecaff0955 0xa841bf42d78c92 0x11d440387db0102 0x1094141838d111e)) (q (w 0x10e606081a10072 0x228c1c985e915dd 0xa02285c61f0c8a 0x147e10087fd0a9e) (w 0xe341a0833f08ea 0x5cc28584250872 0x225c1e389350116 0xe41ba88ed11ba))))) (q (q (q (q (w 0x124428b80c1029e 0x22941b7855b15c6 0x1b646408447192a 0x22ac4c583691126) (w 0xf1c0b987ea8873 0x1df412642918522 0x231c23780b708aa 0x1e141818ae904a2)) (q (w 0x1f543eb87c50f26 0x145c06080390fa6 0x30dc63740b78db2 0xa441418891111e) (w 0xa0e14f86971126 0xa4625883e1078d 0x80414081e504c1 0x79635d82910212))) (q (q (w 0x1144233851f08dd 0xa0c1a0833f03ca 0x2dc1bf829f0d2e 0xdd421c841f0842) (w 0x3040d0814f0072 0x2b8c24880110a2e 0x1fc1b78c950ab6 0x224c36c8c81088e)) (q (w 0x100c455898b06d2 0xf8600787488403 0xdfc08d81570542 0x1f6c3ae87990102) (w 0x1aac167846f100e 0x68401c84030402 0x4445585170182 0x224c640807f0922)))) (q (q (q (w 0x51a100c98b06d2 0x23b428283c702e6 0x10e62328c950ab6 0x55c07a81e30f29) (w 0xa0c34b80530522 0x145c06081a1053e 0x55c20886fa83c7 0x1f5405b879310e6)) (q (w 0x1b6428b80c10342 0x9e40308abe816f 0xcfc14881e50212 0x43c0f186970682) (w 0x22ac0a7846b06ea 0xa1c18141e5853e 0x21c443c87c50102 0xdfc0f2861f0df6))) (q (q (w 0x145c0d08039016e 0x224c36c807f0922 0xe7425841e59156 0x1aac58780f50507) (w 0x804200846503ca 0x156c57188ab0022 0x262c1b4836f192a 0x29620f2cc81088e)) (q (w 0x28e2100c3fb0bfe 0x147e255839d85e2 0x24d4100840108ca 0x13142c1857d112e) (w 0x320422381e50966 0x7962ad8ae31316 0x1bec143860706f9 0x21cc1bf830315d2))))))) (q (q (q (q (q (q (w 0x1fc05b87c50f26 0x1aac22a87810f06 0x19e4587825100fa 0xc4c39480f50216) (w 0x145c06081a10072 0x1b4c2ad8ae30922 0xc4e37888930dde 0x29b428588ed112d)) (q (w 0x1adc28b829f03c6 0x100421d86f10da6 0x22942ad8ae30dde 0x44189871d06de) (w 0x2dc4638a0a83c7 0xd040f1837f0faa 0x293c38e807f057a 0x53c01c83750626))) (q (q (w 0x22ac28b80c10342 0x1bc444984910022 0x156c57186ef0802 0x2b8c3778401069e) (w 0x25c10040b78ab6 0x12ac44b810b0396 0x12cc26285830afa 0x1bbc200843b016e)) (q (w 0xdd408781e50d6e 0x156c5718011029e 0x12e41bc8b0e816f 0x44455889d08a6) (w 0x1d22085c8a9016e 0x2854136884d059e 0x224c36c81391002 0x3dc3fe84030216)))) (q (q (q (w 0x20c0428453161e 0x3c01c87db06fe 0x55c25c875d0236 0x227457588070f32) (w 0x68445585170182 0x22a405b8cbf0022 0xda4540410b914a 0x285456d41cb94de)) (q (w 0x200413684110e92 0x72c44986d90272 0x1ff465f88a50216 0x2142298b0f01ee) (w 0xe43ed837f0106 0x12e43ae811b001e 0x2bac403879902ae 0x30445480b7113a))) (q (q (w 0x440d088ab0a2e 0x1a4c30f88008217 0x293c44984470db2 0x42c33a872506d2) (w 0xdfc14f84b908a6 0x227457588070fb6 0x145c06088a9016e 0xe400881a11156)) (q (w 0xc0c143875a8217 0x1d2402e82cf0eca 0x2004449826d0822 0x3c08586d30de2) (w 0xdfc08d81570106 0x1f143ed875d0f32 0x2c3c3fe880701f2 0x227422984b915d6))))) (q (q (q (q (w 0xe44558517016e 0x22a400880c10342 0x182c28e8438801f 0x156c4c58ae306e2) (w 0x1f02041c2d70396 0x138c1f783bb0042 0x1a2c34680910afa 0x16fc3918371149e)) (q (w 0x11c2ab8b7f129a 0xf24235810f0a3a 0x231c57540478106 0xa7c05bc37f0faa) (w 0x19cc22385070d26 0x2dd430586550e0a 0xb5c06081a10072 0x8c48d8083113a))) (q (q (w 0x11a041c011029e 0x246c0418557148e 0x53c01188a9001e 0x1794431400f8022) (w 0x42e527830e8107 0x51c0b985d915bd 0x1c920f1c4650a0a 0x79603e8a4f0cfa)) (q (w 0x80649a8091047d 0xa9c1bf81790d75 0xa8c5984179911e 0x1d641bf8251010a) (w 0x29e43de87d50f06 0x3040d080391206 0x224419a81788547 0x14fc38285070546)))) (q (q (q (w 0x1fc1ff860d0c26 0xda4527867f1126 0x156c4c5872306de 0x3040d080390922) (w 0x3c51a891b0d0a 0x10fa151c0230022 0x28d448d80c10342 0x32fc0118011001e)) (q (w 0xc4e151889d08a6 0x46c1cd81ed1795 0x20bc3c28923172a 0x1f543eb80f7118e) (w 0xa9c2a0837f152e 0x228c44787230d0e 0xff4653806b0cfe 0x1a1406081a10072))) (q (q (w 0x440078a351236 0x114c65f88a50046 0x1fc1b782a3113a 0x10c21bcc313149e) (w 0x1f6433287f70ff2 0x14541bf890d1022 0x223c0bc82a70a1a 0x190430785e70d0e)) (q (w 0x100407c88a30c06 0x15042ab8a971542 0x4406081a10072 0x114c011891b0ada) (w 0x10c630f8a4f00fe 0xde42188a9f0e45 0x246c342894d0c3e 0x2294011800f146a)))))) (q (q (q (q (q (w 0xdbc1518cbf113a 0x45405b43798626 0xde428381d91122 0x114c18983691126) (w 0x68401c82a3113a 0x440078a350182 0xa041048bf88547 0xc4e1ba81150676)) (q (w 0xde612282190ee5 0x16402b890d1186 0x4e44488335111e 0x2140ab8903026e) (w 0x1f643c988bb15d2 0x1c1c189837f0faa 0x24d404585070c06 0x197c33f860d0c2e))) (q (q (w 0x1fc39185830afa 0x110c2ad8c751126 0x22741b78369149e 0x131425c8377112e) (w 0xe445282a30966 0x1a1406081a1029e 0x440078a351236 0xe4c62942a38046)) (q (w 0xdfc44b87d50bda 0x223c2be82a709a2 0x329c035843d1146 0xc4e4a6861f0ab6) (w 0xdc418981e30801 0x19ec4c58a4f06d2 0x19ec462855b0e46 0x2ec20f1c55b0e46)))) (q (q (q (w 0x1f5c3c2825101ea 0x223c153831386fe 0xe40d082a300d6 0x10c6008800f146a) (w 0x21a408d839b0079 0x1f5c46387851246 0x20441bf87610faa 0x223c2868515054e)) (q (w 0x180c2cc864102f2 0x228c03f84310802 0x155c2af8aa103ca 0x30415181e3113a) (w 0x246c01c814f0342 0x3c51a894d0046 0x17dc44b41798022 0xcc451823b07a6))) (q (q (w 0x287413d82310442 0x454448833b0592 0x6840a78375053e 0xda418988930182) (w 0x1c244a681790e4e 0x246c15181e3113a 0x3040078a350046 0xe4008814f0342)) (q (w 0x454464837e82f3 0xda444981d91122 0x14b428e8401109e 0x227422981790a0e) (w 0x6840a7803903c6 0x3c51a891b0182 0x5e615180230022 0x15f4391852d0a11))))) (q (q (q (q (w 0xf0c221855b135a 0xddc44b889d149e 0x5e425984c50972 0x3c51a891b0546) (w 0x167c56f400f8046 0x1c9c18489750012 0x2dd423285610a0a 0x1c244a6895d0c76)) (q (w 0x29e4071889082f3 0x1c84019811b0f06 0x10542108a6d013a 0x11ac2b0853b07fa) (w 0x73c28c80c10342 0x14441ba814f021e 0x246c4548c811142 0x8c008800f18b2))) (q (q (w 0x1e6c48641e3853e 0x223c150826d04ca 0x5c19a8a150463 0x11d44488139026e) (w 0xd4c0ab8ae91422 0x1e1c3c988c714f2 0x274019811b0f06 0x68420184150842)) (q (w 0xa7c03f85110182 0x139c1ef86968477 0x99625584b10522 0x224420683350461) (w 0x29e40ab8a1108ea 0x4d42c38793118e 0x128456f87830f0e 0x119413280f504a2)))) (q (q (q (w 0x1c1c11d840109d2 0x146406081a108d6 0x14441ba810f039e 0x320403f88a51142) (w 0x2b8c14f814f02f2 0xda444987230cbe 0x3c62c891b0e4e 0x1752118c0230022)) (q (w 0x1c41de802716c2 0x225c02681cd07de 0x22044f2838d0d3a 0x204403884308ea) (w 0x223c45182a10b12 0x1924321868d0d16 0x1c8c32f82310c96 0x3040d0829f03c6))) (q (q (w 0xdd408781cf0a32 0x124445288a10a22 0x246c45481791902 0x440a7800f18b2) (w 0xda45d340818046 0x1d9c02e82231126 0x103400b80fd0ef6 0x944099817b0146)) (q (w 0x55c50884751122 0x231c53c878506a6 0x1f543eb87c50f26 0x1fc040837f0fa6) (w 0x68401c84911902 0x228428885190182 0x440078c591236 0xd2a00bc8a90046))))))))) (q (q (q (q (q (q (q (w 0x46c0ab89f301f2 0x1d743cc88d104a2 0xa8415288071006 0x192c451888f15d6) (w 0x8c4a6895d0c3e 0x144428c80c10342 0x440078c591142 0xdc40cb82f680bb)) (q (w 0x167a040c4f30ace 0x13d435d87b311be 0x76411d88910802 0xda4527865f1126) (w 0x20457187270e46 0x73c28c80c10e0e 0x14441ba814f021e 0x3c62c891b1142))) (q (q (w 0x17422980230022 0x22a44528017113a 0x23444f988968103 0x2bac5278803132e) (w 0x190c5ba88a309ee 0x30402e80810c3e 0x4462c88a10a22 0x43c27088a51152)) (q (w 0xf2444e800f08d6 0x5c44e80b7002e 0x144406081a10072 0x5e008800f1142) (w 0x20942fa8b490ae1 0x17bc45189e50e1a 0x144423589a3112e 0x1c8c2a089a90cea)))) (q (q (q (w 0x252c33a8b4d06de 0x14640d088a9002e 0x3c62c891b1142 0x228439f80230022) (w 0x1ffc128400f801e 0x13cc536853a802f 0x1bc40d5405d8e42 0x2a4c08880818566)) (q (w 0x8ac44b88a305da 0x1a5c2f285ff0bf6 0x197c33984010876 0xbdc5a5821701ea) (w 0x1a145e18b7f05ea 0xba437883408147 0xb0c11382b90216 0xa32051c2f50146))) (q (q (w 0x543d081d70432 0x16a409b8139121a 0x2344042815715d2 0x5a431886250f32) (w 0x2bbc4038803100a 0x228c2c4839308ea 0x17fc2fd865f112e 0x218c36c86930bca)) (q (w 0x26a4449807f088e 0x28c1b88369149e 0x53c01c837506f6 0xbfc44880c10342) (w 0x4400788ab0a2e 0x206040889c8147 0x1ff4369880905a5 0x114c3678aeb1002))))) (q (q (q (q (w 0x20617b80f50102 0x55c574824b08e9 0x1f143cc870d0606 0x21dc355845508ae) (w 0x1bec400887110f2 0x293c449807f0db2 0x28c30f808106d2 0xe41ba88ab0a2e)) (q (w 0x224400880c10342 0x206342800f05fe 0xb0c5ba8c470c15 0x246c0858047088e) (w 0x53c01188a50102 0x17d42f140478022 0x11e023867513f6 0x22444eb825905ed))) (q (q (w 0x1aec30984348103 0x11bc44e84510ab6 0x14b4200850715d6 0x19941bc40a38a3a) (w 0x15c02c890d1186 0x55c57481370272 0x201c4018799010a 0x28c06081a10072)) (q (w 0x14b428e84010c06 0x229406087050a0e 0x254444788a9022a 0x293c03f83691126) (w 0x22ac011891b0102 0x4444880471032 0x3c08782ff0ada 0xbe411583ee8147)))) (q (q (q (w 0x2ac05783bb05da 0x11a4221804d000a 0x23ec34386bb112e 0xf243d98aa11146) (w 0x1c8c2ad8557113a 0x20452780a3153e 0x229440c88ab1236 0x304011846b021e)) (q (w 0xbfc4488bc30022 0x3c02388a90ada 0x1c8c25283aa8103 0x19ec2cc89bf0f16) (w 0x1aec24e857c8147 0xb1c32c85d7087a 0x23d421a88b7137a 0x2ec45e1855b175e))) (q (q (w 0x25344a889fb149e 0x2de11080a3118a 0x924122818506f9 0x1eb4139827102a2) (w 0x225a07ec813101a 0x4462f285f7142e 0x231c575850d01f9 0x15041de84951016)) (q (w 0x114c06087230bc2 0x44410085810e42 0x19642c383fb087a 0x7a410786bb1146) (w 0x2a7448582ed015e 0x253430f80b7113a 0x45444780a3118a 0x2064455891b12a2)))))) (q (q (q (q (q (w 0x293c07a889300fe 0x8844fd8bb106d2 0x43c02388a90102 0x68401c802306ea) (w 0xbfc44880110182 0x20662c8047801e 0x19cc03e80e30acd 0xbdc3938725032e)) (q (w 0x28e3428bc309ee 0x1ae45ef81e7181d 0x12bc25488b705e2 0x38e27383c718ea) (w 0x2c8207ec44513b1 0x227465f87fd077e 0x225c07185e913ca 0x237c451858901fa))) (q (q (w 0x1c8c571865f04be 0xdc452789a900ba 0x1c1c382831f0146 0x2f0c0a7846b021e) (w 0x1764a888a51142 0x275c39388fb0ab9 0x1ecc47d86ba8223 0x1f0208ac56109f6)) (q (w 0xdc40718adf11ae 0x17a450b40e3949e 0x22741e48997112e 0x97c08a80e309c2) (w 0x16240888369149e 0x190c31d8b751146 0x11ac087805d0c3e 0x25444528bc30182)))) (q (q (q (w 0xdd4040891b06b2 0x228417f88910046 0x176008800f008e 0x17d44d489470d29) (w 0x293c1ac80818cea 0x17411089fb17b2 0x2f42023c0471142 0x18ac5ca81370272)) (q (w 0x231c417862d010a 0x210c41d888f0f32 0x2a7c2e786030502 0x1c8c32f867f0c2e) (w 0xfb434f8589077a 0xbc42f288931146 0x344fa802d042e 0x3b411b824106d2))) (q (q (w 0x22c28388a914a2 0x15f43d382ed012e 0x13445288b70b06 0x2ebc63a80770886) (w 0x225c44e855b0ea2 0x12cc26284b90a32 0xbfc4488bc3008e 0x53c235810f001e)) (q (w 0x2dea007c0110182 0x1acc53240118182 0xccc59988dc808f 0x5c23a405d835e) (w 0x225c258839301ea 0x5e06086b3078e 0x1acc00b84d10a3d 0x222c28b8c951316))))) (q (q (q (q (w 0x2d3c33c8c8100ba 0x5e2ad8ae30d5e 0x1314255839d112d 0x228c64080170966) (w 0x262c2ad86c50d66 0x206438f800f0d5e 0x5e00786c11156 0x1abc445805d0215)) (q (w 0xa0a042c00f15c6 0x104448640e38d66 0x1bec09c82870c0e 0xc0c0ab8ae906fe) (w 0x1d643eb8877060a 0x1ed43de88bf0f8a 0x224c36c89030592 0x145c03e807f06d2))) (q (q (w 0x224406280850342 0x19e407181950072 0x156c64a8b4f1316 0x1c7c00b800f0d5e) (w 0xe4c58140859032 0x222c45188ed112e 0x22ac02e86bd118a 0x1f407a8ae31122)) (q (w 0x262c0ca8b4f0cf2 0x156c3578c9501c6 0x3d44cc825c8223 0xf1c44b84ad0726) (w 0x1acc235810f09ce 0x22e208ac0c51142 0x2b620a8c56116ea 0x4cc01e83050ec6)))) (q (q (q (w 0xb242d585050736 0x224c30f870116ea 0xda414f815104ca 0x31a408c837f01ea) (w 0x1e1c40288d10fae 0x1ef43dd88bf0f8a 0x6f418089c50f6a 0x162408a83cb088a)) (q (w 0x1acc235810f114a 0x1fc35e88a30352 0x44428c88a11902 0x22ac00b8891018a) (w 0x3c3578039010a 0xa7c2fa8690822b 0x240c45f87d706fe 0x93c1b48b751126))) (q (q (w 0x6a408a86751296 0xe444888ab1142 0x3c00b80850222 0x45654688aa8223) (w 0x1eec4688beb18f1 0x19fc44986171206 0xda417888a9114a 0x262c21a8a4f06de)) (q (w 0x1ac407181091156 0x156c08a88910d5e 0x7bc0fb862082a3 0x2f3c4f48b6f08aa) (w 0x1ef43dd880511a2 0x13141c985ed1206 0xda445488971126 0x156c0a880471316))))))) (q (q (q (q (q (q (w 0x224406281110d5e 0x2140078115002e 0x11e65e88a8802f 0x42a00bc111002e) (w 0x5fc44b86af0b8e 0x1b1445188a50a82 0x2160078017113a 0x214339872104e9)) (q (w 0x227425c84530aae 0x1abc085807700f2 0x55a042c00f002e 0x1e64167811b07c2) (w 0x18cc318884d0eba 0x1b6440087fd100e 0x224c0d085170022 0x1c9c02e83691116))) (q (q (w 0x12e4229808515c6 0x42c03c807f113a 0x162400b8cbf0d5e 0x3c36288a3114a) (w 0x21635782d88023 0x225a088c5e51179 0x171c0b485071872 0x34444789a902e2)) (q (w 0x6fc03b807908d6 0xda444986d90222 0x43c2ab80850e42 0x227425c86c51146) (w 0x222c00b86af0216 0x177c00780110182 0x1e400880c11116 0x4600786af0216)))) (q (q (q (w 0x4433a88bd0215 0x442fa800f0d5e 0x4640c871f1122 0x44042c9811121) (w 0x6fc0b84011801e 0x76428385171116 0x1e416e83691126 0x227408584530972)) (q (w 0x3c357846b021e 0x34600880c5002e 0x20e424b8aab0b99 0x34438f41119012) (w 0x5fc44b40d19032 0x1c9c5ba854101fa 0x248a0a8c2c316fe 0x201402685ff18c2))) (q (q (w 0x240c1e987bd112e 0x3140a883691126 0x4420a8c10b088e 0x1c9c39285410cbe) (w 0x54445241118d5e 0x4408a86af0792 0x227406888ab001e 0x323444b4151802e)) (q (w 0x155c4498b7507a6 0x19d44a5843506d2 0x3c008811502a2 0x5c44e80d11156) (w 0x15044ea8a9882a3 0x152c16f41718e4e 0x76461785071116 0x22ac00880c50592))))) (q (q (q (q (w 0x227425c845301a2 0x5ee0a888a1002e 0x5ec449836902e1 0x1abc44e81511142) (w 0x5c00880c5004a 0xc8c6314151801e 0x2fac449888f12f6 0x4443da882d1206)) (q (w 0x9408785890bce 0x1abc44e84b908a6 0x68412d888a8223 0x2e1454d8a970336) (w 0x5c644e810f01ea 0x79446284010f52 0x157c08888a5109e 0x1abc5bf87270a82))) (q (q (w 0x12e422980c5004a 0xf408d4111913a 0x2b640fa87630342 0x4dc566899a807b) (w 0x162c27888c301ee 0xf442683050b1a 0x20243c388050812 0x1ed43de80130f8a)) (q (w 0x240c16483d303b2 0xda4527889300fe 0x314012856d0222 0xe40078011022a) (w 0x54445480d11156 0x5c44e84b908a6 0x228a008c151008e 0x2a5408b40138d8a)))) (q (q (q (w 0x225c01984c50726 0x6840608517046e 0xbc444588b71472 0x2b8c02e80f50212) (w 0x22742ad8c9501c6 0x2f0c00980850566 0x5e357810b0586 0x3f42ff820d1745)) (q (w 0xb0c03b87a7009a 0x44c3f183d88073 0x17a41c988b310b6 0xf2401c8897077e) (w 0x124423585c90d9e 0x20201cc4b908a6 0x5c01c88a50442 0x1abc0858077088e))) (q (q (w 0x2f0c00986c505fe 0xbfc042871f161a 0x21440c8011001e 0x3e007801105fe) (w 0x22b2008c4fd0ad5 0xc2007c023001e 0x2a00bc0410412 0x1e5c58282b710a2)) (q (w 0x2b43d4403984a6 0x1c9c39281930cfe 0xdbc17e403d86d2 0x158c0a04047843e) (w 0x3460fb8b588103 0x2bc2071c99118f5 0x7cc475811191a6 0x225c45288a30c66)))))) (q (q (q (q (q (w 0x44e2ff85f50bf6 0xb0c08dccc510c5 0x1c945bf830f0ce6 0x5461c685aa8283) (w 0xd1c0a0861d06d5 0x7cc578417b8de2 0x2b520c2c63302ff 0x8d443141958dca)) (q (w 0xedc01483670aea 0x22844d485df09ae 0x1224246873d1032 0x14ac38f41ab80fa) (w 0x3c44c81ab037b 0x22dc107820d027a 0x39c5e182ed12d2 0x6ae00788990d8e))) (q (q (w 0x22ac40c85fb02f5 0xf1c47b417b9142 0x132c2ad84f914be 0x1c8446e41cf88be) (w 0x4fc0ecc1bf117a 0x2064342810b0bf6 0x6ac1ba817b067a 0x22ac39e88a11156)) (q (w 0x22640de88aa82f7 0x17ec40c41e3801e 0x123406981ff0b86 0x1adc37786ed1362) (w 0x1b0c0f1817b0d6a 0x5ee455800f1132 0xefc07a8b291059 0x225c17b85e915e2)))) (q (q (q (w 0x2be44bc88a50966 0x72c32f8675037e 0x206419b87250216 0x18cc007889906d2) (w 0x22ac0d5889103e6 0x7620f1c8a1111e 0x206409f810b0226 0x224c19e82c90e76)) (q (w 0x22441ba88a103c6 0x1cf444788ab0356 0x4fe455817b1146 0x5ee00781bd1131) (w 0x16042af871b08e5 0x44c21d8991035e 0xb2439e88a11032 0x1bbc37688930802))) (q (q (w 0x22440bd813f0de2 0x4fe44788ab0356 0x2dfc60a80f30869 0x2a8431f83c50aae) (w 0x1b9446081cf02be 0x22a465e8537032a 0x3c44c8537032a 0x1e42ab805c81e7)) (q (w 0x1b940858b750c76 0x1614446889680bb 0x105c4bc807f00b6 0x10040d7807d0806) (w 0x2dfc427867d0abe 0xd141a487250e4e 0x3c44c814f06fe 0x10141cb805a82bf))))) (q (q (w 0x16e2f685ad0d12 0x31ec200836f109d 0x225c26b897915ee 0x1d3c429866f00b6) (w 0x57c0cd819f034e 0x9c44528249048a 0x22a41538b9504e6 0x23443fc87d700ba)) (q (w 0x1eec45f87870f56 0x187c44989a10f7a 0x53c38788c10672 0x226429b86bf0dca) (w 0x2dc1f3001e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,224852409729028),(7,5704785945),(8,1144052309028421790),(9,16443154532),(11,7231902881003271716997),(14,257522057164194992526507319301),(16,8560226109437932511365),(17,1040449),(18,974901),(20,125357748953229),(28,75566571444904410171678877),(30,631424986754760955031377379483),(31,7969952794534355280005),(33,139653413519479),(35,17114194070),(37,7969898749689559416977),(45,42374274372394389064802174255715688473),(51,8560226109437932765329),(53,9408979022453115822253),(54,66498483964537087903080581),(55,33853465088905123471802384),(58,201763470950416),(61,4888617853996620970871828939767960),(64,77078245363381793302241437),(65,8892393616746933788777),(66,16442687540),(80,103367511405016790553763859),(81,42374213572232691583448938523202592920),(82,130869245464505973024653331),(91,347130056165930518893284140107579375657112),(93,12544182333623511719955),(94,9372085532655288115365),(104,1787984580960362514),(105,117108861280405),(107,783712657094131845),(108,108312969625746),(111,117108861247637),(112,118761551470745),(113,5172611206156111074791391124594845),(114,119311441272928),(117,77078356066362034874646680),(119,954862087519273109),(120,99139628415845147576156228),(121,9408979014202214064153),(126,1085497266058690705),(131,9408848406518580297919),(133,1148555360108028048),(136,11400574282943886336036),(137,72846377377500499731169325),(138,16442687588),(140,84631817532119607540916244),(141,596757829656321446533687279761),(144,16174489702),(157,881447464110546499220133027885),(158,945843343459516563),(159,77078318934151211434573849),(160,77078245457964533578211518),(161,1085494518219186350),(162,73752998414692509659340981),(168,13134969048988199436324),(180,72846082459327834473996333),(181,472949921383446610264605212812),(183,846776247359053957),(184,164643094299393671930396600973198543695593227849768980),(185,122060220711059),(186,604185469449262325870014120137),(188,42374274434317690331479330933238366334),(190,6369374850604339645513806182055954),(191,107598382906348209667743789),(193,16978968604),(194,107599010095646715792498733),(201,122606016749714),(214,106114550341789),(215,123706736386205),(216,106114550341785),(221,139102516584605),(226,95668317429913),(229,1148550411231789243),(230,7674750846158937096241),(233,1139544862318362812),(237,130869835760325128897200163),(256,1044940128051798161),(257,1031441426414936227),(265,604186074354943536047022768328),(269,9335137992516784791700),(274,127006546272400),(294,119686976898087566174306320),(295,140203706245335),(298,8670987623278172209315),(299,118209178165392),(308,11585127269531094720547),(311,628950013407439410043406385326),(315,118210251997316),(318,4888526236156368524870305942093964),(324,1126025815219912806),(327,1053944579265757355),(328,8597218688323167076502),(330,7261360160768445546277880891457540),(331,73752592536779443454517410),(332,131957436235947),(333,4132291373084822454288),(340,9408965481963862712482),(342,139101174341792),(343,8892402629995650195614),(349,13208332683068834390054),(350,1085498365838729361),(354,1139539913710534820),(355,72544109330914749225156772),(362,886403455877045606088843010118),(363,9335178535360469409997),(365,1148550411634393254),(375,918838790138994845),(377,12752019606),(384,217894373831218552184353488904),(389,8855504637148823593123),(390,77077913344508113599316125),(392,32644797613785568709779494),(422,13423403158),(423,9408924972110761935053),(425,85837312243812533516058644),(427,106115691405456),(428,16106922049),(432,9335137999663744549040),(433,9408965483613398614160),(434,1532079),(435,9003078578194030895252),(438,134155788001428),(441,77078282351448832303800493),(446,70730203705302985696591888),(455,262470492295717240674705457168),(465,1368166),(467,88520954880096),(469,1071983720075542694),(477,76473782561665817708634244),(480,1139543212245663908),(487,140204712665276),(494,73752592523266994701131924),(501,71333117390393272100331653),(508,33853944816854227697106988),(516,12544182333624451440660),(526,106115020202132),(532,38387305919409498815537198),(534,812122821726079750339444654148),(535,115759001083088888255889478),(537,75566866790991065624756386),(538,140204713033950),(558,562212435567427323208466226216521846374404),(574,89070979195029),(577,9224403481030506987717),(579,108203214782565496453390406),(583,869294244891959444),(593,8560329705974532858022),(602,12544222867120810532893),(605,255046177048825342514161827862),(608,108858161438793),(612,73753367372096930460573892),(622,14295728309),(658,9335178535360469106845),(670,1135030266232471708),(673,103367511445551387431854150),(674,38387305919409498479771664),(678,38387305910397901178519568),(699,309521886043736399437541646361),(721,20771662138204466030724841440358580244),(722,107599010100150317097787460),(731,604185167217784900915444359316),(734,117110136406164),(736,1062977070777794724),(739,1085498367181136017),(750,8449491577607535337605),(764,17114292390),(772,13134581738870691110980),(780,126459139874987),(788,138554573095021),(789,7221379652282700511306904238661652),(795,130857454854307),(796,9408924974310053511344),(803,8892375604549595300013),(809,7969898772229077925988),(811,1135039063399366828),(844,5977452229146098933896),(845,118210453528729),(847,1148555908186038422),(872,17114013840),(878,792724804889419921),(901,139104060407996),(902,3449173),(905,14429962372),(911,15033409601),(928,3689546993468761587716),(929,213862125879372),(930,216056316706820),(931,218255339962372),(932,386576056485746841128533113405176614617092),(933,37480611550193828399513628),(934,129659803073003585993244677),(935,224853215133712),(937,128450877253388956818538501),(938,73753035317191153861034117),(939,217706389553168),(940,3514653),(942,3547417),(948,66497450946868960168149137),(949,126033542186047456325828627),(951,124825391170226766032961571),(952,220455168622608),(955,15052948535398095282194),(956,126035018195834416413818922),(963,3514649),(965,1148547113099509926),(972,3547421),(974,15385134061506068627506),(975,15532708014095745040434),(977,3252517),(978,207187025617633284),(979,1085478022793167006),(981,3481901),(982,3547437),(984,15790962431127678763058),(985,14362632344),(991,3547445),(992,132504641372318),(994,3383611),(995,3416379),(997,132506654589064),(998,3547451),(999,1098984424501321892),(1000,950371684984594581),(1008,127558852591779),(1010,3481929),(1011,3514697),(1013,134153036538002),(1014,217710416576588),(1015,117110941851805),(1016,3481959),(1017,224307486343244),(1021,3514711),(1024,309521886043754414385807376404),(1026,3514709),(1028,3383639),(1032,216061149134924),(1035,1139532766214004890),(1036,16107151425),(1039,9408970009756571443397),(1043,16980123805),(1044,1085498367919587473),(1047,3416421),(1048,3449189),(1049,119859250946199),(1052,3383655),(1054,3449191),(1055,7674638256168252833925),(1060,140200283291802),(1062,15237560108916392214578),(1066,107900798860221651819823152),(1067,1126034063033671890),(1072,11879686302),(1073,8892393620598513074321),(1076,12544240881519320178708),(1077,146090526637718666236546646020),(1081,3416445),(1085,3383679),(1101,12751937622),(1103,95118830092434),(1107,11401155247845573148708),(1111,107598567364772951415431204),(1112,139103926198429),(1114,132506654736520),(1115,12148056210),(1117,3416373),(1119,3449141),(1120,1139548160517742805),(1121,3911115109376611991556),(1123,3416405),(1125,9408699769036628918428),(1126,779214004799283336),(1127,139103926198485),(1128,3481957),(1131,1053968771944571045),(1132,1085497267937640593),(1133,2941285),(1134,8892344075504718184593),(1136,1387141124581662740),(1137,37782916774040687840886804),(1138,1085495064686436497),(1140,106115691126921),(1142,9408924968811891450057),(1145,2793781),(1146,14429765779),(1148,130857387729062),(1149,1067479570826682530),(1152,972895731307823254),(1154,9408979022453853921461),(1155,1139527815324213374),(1156,9261323995170582331555),(1157,117658885488786),(1159,9224471045471620341970),(1160,959351393092796563),(1162,119310501748820),(1163,119310501748832),(1165,16980598910),(1166,1031421083302281352),(1167,7859218283048077516936),(1168,959366236768223379),(1170,6653284013773808845578436851466244),(1171,139105067049173),(1172,574473094970082794893887996036),(1174,70126110063690805182267524),(1175,12953460894),(1176,1044962120096227464),(1177,10805756048),(1178,12819243169),(1179,12953444502),(1180,2924885),(1181,11400556267445663858724),(1182,140204511707329),(1183,1335446),(1185,869278850789572753),(1186,12953239696),(1187,127557375934609),(1188,106113677861014),(1189,1148557009375518910),(1190,1148557009576886492),(1192,16980025517),(1193,127008962134152),(1194,1148557009576755388),(1195,17114062998),(1196,557139516568430222437820596368),(1198,1139543212245614718),(1199,9408924972109150945425),(1200,127006546469017),(1201,105014837387408),(1202,1535756613347213332),(1203,132506520494216),(1204,117112149811348),(1205,104464209068176),(1206,17114063001),(1207,127555161317512),(1209,16913399873),(1210,860289793879400594),(1211,16980598988),(1213,17114292374),(1214,16912228417),(1217,99516675235989),(1219,869299193365381273),(1220,8338707537521882054801),(1222,17114816716),(1224,1148550411701584047),(1226,11585127269531094761514),(1227,1085486270942593169),(1229,103367511432038939215175702),(1230,15638118599),(1232,1387141124581662756),(1233,77078245457963981942948014),(1235,134705745551558),(1236,16174686366),(1237,95667780509840),(1240,1053968221517553861),(1243,1139531116543770772),(1244,97318457319579),(1245,122607426191521),(1247,1139544861915799762),(1248,106115624018065),(1249,1126006022332702874),(1251,12618036868861838139465),(1252,57430913249733199866814610),(1253,102762089264516544363667481),(1254,1040457419816485010),(1255,14429765785),(1257,128655344099495),(1259,1556643),(1261,6494001601654664929431),(1262,102761941677051505598177305),(1263,9003074084491283415204),(1265,1130533264211648676),(1267,31133566489239492302782484),(1269,102762421346442267177951261),(1271,107598567396306945705582628),(1272,972895731106496665),(1273,13134568225872584286281),(1274,125907571703941),(1275,9003042556543501631629),(1276,139103590424757),(1278,9261278953679904940192),(1280,117110606307485),(1281,1607814207385141268),(1283,8892393620597171069104),(1288,12544339963460102823956),(1290,3800475185030400983044),(1292,1139543211641413805),(1293,1764750391690348047077743024848916),(1297,99516675203221),(1298,1148547112965415122),(1301,139101174481069),(1302,1126034062765080739),(1303,103368729025234195102449734),(1304,1044945626281066649),(1307,1387141124380196884),(1308,132504641388689),(1309,83568588398613),(1312,1144045712361414830),(1313,7674638256168789745804),(1316,139100771754132),(1317,103367511405016791560798230),(1318,972895727750684808),(1319,17114325136),(1320,1148549861274534062),(1321,12953575568),(1322,7822230225905956069522),(1325,1556655),(1326,12751937680),(1328,94905178327221624293965869),(1329,999917878961709203),(1331,9408924974308643963053),(1335,140203907702971),(1337,972888031169290388),(1338,999917878962077849),(1339,140203840487614),(1341,14429962399),(1342,4482947375374627096552869110947985),(1343,14429962387),(1345,1031417784297619619),(1346,11400637310795862392858),(1347,628941247846620404401797578902),(1348,140200685994144),(1351,1126034061355425955),(1353,272378244514514779922241994774),(1357,963857191877664917),(1358,117658885488789),(1359,1080995318115123374),(1360,139104127590618),(1362,626473226154834541713504747720),(1364,1098977825753563282),(1366,128108473606241),(1367,408356786708674301568382375699105685045252),(1369,314470925933374893679555715092),(1370,4787228084364564846807963481251985),(1371,138004683088025),(1373,129662865466726794953695252),(1374,13134590746069945851940),(1376,8707908163812029923461),(1377,115759001155155279460712518),(1378,11208376452),(1380,12544213862120780636180),(1384,1139541013557977306),(1386,1139548160853319900),(1387,17114341542),(1390,9003074083389556687011),(1391,1148552060566462679),(1392,17114341526),(1393,140203907703006),(1394,59489889687644719326815724927050891286),(1395,1139531116745236628),(1399,2535603290470878943056946906439748),(1400,13134568225872584187940),(1401,3911101602428839280644),(1402,1130522268021661844),(1408,604183655912936430039031128212),(1411,1053968771944571051),(1412,117110136389781),(1416,707149264204234897),(1417,2810197),(1418,292182262422707962826025648148),(1420,106115489833105),(1425,107900983327660189825146950),(1426,1098977825887821971),(1427,1126034063033688274),(1428,1022571721747150195846537592854),(1431,886400735498763035596462563366),(1436,12752003231),(1438,779214005940240520),(1440,102761941677051505933451269),(1442,106115624206369),(1443,127554355789863),(1448,869298093987963033),(1449,96768768639112),(1450,1085496718383702182),(1451,9335115478367811158212),(1453,332152148266247925844697762570082240077860),(1455,972865491113812104),(1457,118211795796121),(1458,959377231817367688),(1459,104464746012825),(1460,1071984268623085680),(1461,96768030212135),(1466,139104396091610),(1467,15369281682),(1468,127554490237073),(1471,140202833830078),(1473,118761685459092),(1474,117658147291287),(1477,1044945626281050265),(1478,106114550227088),(1479,108203214796077944535818278),(1480,1144045712898310318),(1481,1085495067505197165),(1483,140200685994141),(1485,106115490078896),(1488,1067478470241067140),(1490,9408915940718694121626),(1492,1044961019443609733),(1493,1031438677367636101),(1494,17114062995),(1497,17114079391),(1499,9003002016999425630355),(1500,1044931882184147077),(1501,127554959843461),(1502,1126034063302156498),(1503,127555161342085),(1505,2089135),(1506,604183655912936430039030988932),(1507,64382863798220936614838405),(1512,262473817026202119246169915396),(1513,7969952817074343690376),(1514,34155954888285161131450388),(1515,2924887),(1516,1360031),(1517,107598235323386772274618404),(1518,32040260867454665727688722),(1519,132502292562056),(1520,124825944730198607066185798),(1521,972877035583201416),(1522,4787228080737344612061461460828300),(1524,1044941227429077125),(1525,13134590743870720876589),(1526,1139540461855711389),(1527,534836342184368728903346888740),(1529,118210453422224),(1530,9003074083391570256068),(1531,2892085),(1533,1044931882184392850),(1534,1044945627422122150),(1535,127556839284902),(1536,12953239610),(1537,1228902),(1538,12953542822),(1539,102762421305909871135760404),(1541,1556582),(1542,76473007546184552854880396),(1544,1044945627421900945),(1545,8449577170192731324580),(1547,15369551974),(1548,14160674900),(1550,1080978822957408400),(1551,107598235323386771469148165),(1552,128657961754837),(1553,9335178535360066453677),(1555,134152566505605),(1556,134152566546565),(1557,1139540462795399294),(1561,9335178535360469491900),(1563,37782658519623655907237908),(1565,2535603289261842402443279603408941),(1566,1148550411903025342),(1568,116554742833239),(1570,11363649245406598373396),(1579,11141324947),(1582,1842001386934575125),(1583,12544763301824874299460),(1592,9003002018649834406021),(1593,779214005873033361),(1595,16912474209),(1598,16107167869),(1600,1148555360107946128),(1601,16175145062),(1602,9335178527112789926098),(1603,1148552060566388923),(1608,9408852904619306303572),(1609,99516675170332),(1611,1139548160383426748),(1612,1148550412171428044),(1613,9408979020804788035797),(1614,1126034062630863011),(1615,139101174472732),(1621,972865490711117969),(1622,1126034062429577429),(1627,12885827681),(1630,15033311297),(1631,15436791927),(1632,16913399905)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1453876 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14dc35f832512a9 0x19a02ec00f1132 0x2bc42d58897071a 0x22941e4807d0b12) (w 0x19e4346868b0ac2 0x1b9439287271296 0x73444b415f96ea 0x22940ad815915e2)) (q (w 0x158433a868d102e 0x1c145ba8525049e 0x5ee37285370d7e 0xfba0cac4e51549) (w 0x22941e4858902a2 0x17fc4d1804d088a 0x2dd423088a3032a 0x54637286bf0e0a))) (q (q (w 0x293c0a8817b06fd 0x26a40af834506de 0x1c145ba84610102 0x23443eb873f1152) (w 0x224c4d087bb117e 0x1afc372810f00ba 0x22840d481f30a6e 0x224407988a300b6)) (q (w 0x16e00788990376 0x14dc02d861f1299 0x2264447813f0d7e 0x324444c405b801e) (w 0x23b45718c2080bb 0xd3c20040818ab6 0x19d42ad824f15c6 0x1afc6198c9681e7)))) (q (q (q (w 0x5460ff8238827f 0x17404080f3078d 0x1c7c02ec4911132 0x22ac00788a90103) (w 0x23d2079c8ab0e76 0x2c2417688b70456 0x1c0c339859d0d22 0x1aec0a18179119e)) (q (w 0x4fc35f845f0e1e 0x1b9464082c300f2 0x1c9464d81788287 0x4fc0a188cb1296) (w 0x50e35f86e50e1e 0x230405b8a9f0869 0x2f0c35f86e50ab6 0x22a41ba810f197a))) (q (q (w 0x3c44c80f30286 0x3ac65e40b780b6 0x43c0a188a9016e 0x16c079800f1132) (w 0x1c945c28ba4816f 0xd04378836912f6 0x2d6a075c4dd0f66 0xedc0f9841b0106)) (q (w 0x1aec2c384831146 0x15f42428c710aae 0x228a041c10b088e 0x29bc31c8893186e) (w 0x171a079c5071842 0x20c2ab839f1932 0x111c079857d090a 0x218a041c10b0586))))) (q (q (q (q (w 0x25644c8857d1376 0x10ec4fe841b0226 0x308420082c9090a 0x1bc437786ed1126) (w 0x17d44d340838106 0x225c1e28af1114a 0x265c4af83c88287 0x1eec468814302bf)) (q (w 0xb0c31981f305c6 0x1abc361810b1146 0x17ec31c811a8287 0x16b208dc4470586) (w 0xc0424983cd07a2 0x1ed44048025097e 0x5e617187bb11a2 0x7cc0bc815f112d))) (q (q (w 0x15f42a0811b1146 0xb0c223816901e6 0x114435b84610216 0x227408781430106) (w 0x2382041c88b017e 0x224c36c82c9150a 0x14141a283690266 0x17ec08d81410aae)) (q (w 0x88416d41338216 0x7cc08882e28283 0x3cc09981119146 0x42c161844702d2) (w 0x4ce4d884c881e7 0x234409981851145 0xb2447081130f76 0x1bbc37688930802)))) (q (q (q (w 0x44e35a86af0de2 0x11840b4811b0221 0x44c08580f30586 0x225c1e28141114a) (w 0x22641ba808309ae 0x222c05f81a1001e 0x224439e88a11032 0x22641ba810f01d6)) (q (w 0x2dc02d888f001e 0x135c1db40839156 0xb5c10d848d01d7 0x2b8a079c6bf0a52) (w 0x28e46780a3020e 0x834079848915ce 0x25a435f82ed041e 0x41e37287b31612))) (q (q (w 0x25341ee814111f5 0x148405141118d7e 0x3cc08384e50222 0x83410789690d76) (w 0x1b943d98b0905da 0xd9c07540a38d7e 0x14a44608297091a 0x28c4548cbd0d7e)) (q (w 0x25a4176820f041a 0xdd408787b31612 0x3c44c86bf0dca 0x212433e803c8147) (w 0x9c45f58243114a 0xb8c3dd87ab11a2 0x22a445182a703e6 0x1c945ba8aa10c1a)))))) (q (q (q (q (q (w 0x187c465833b16fe 0xdd429488c10e12 0x224435f86e5111e 0x321c5838848807b) (w 0x25745ba846109fe 0x252c33988cf129a 0x232c19d87270e4a 0x1afc372870f027e)) (q (w 0x2fc01e88a106b2 0x22641ba80a31122 0x2dc041888b001e 0x299c610403d80b6) (w 0xae422084d700f6 0x135c29580e280b7 0x16e02d85ff0882 0x1ee35f8c23192d))) (q (q (w 0x1cf440c805d1141 0x3a406a800b0f66 0x43c363820705da 0xe202ec00f1132) (w 0x1bc419082ef0c9a 0x3c040403986d2 0x5b441982f68107 0x14ac0d78b7f00ca)) (q (w 0x19639286790216 0x12fc242839f112d 0x2a6c17940a38966 0x1c9c032855f01a6) (w 0xaf420040398072 0x237453387210aae 0xe408581bf088e 0xc3201cc52b0572)))) (q (q (q (w 0xdcc21d86930e3a 0x1bbc37684010c9a 0x20c38f82b90072 0x3c44c810f1116) (w 0x1aac50d4039807a 0x12fc17b80f502e2 0x42c2af81cb112e 0xdd4087805b1842)) (q (w 0x2244012800f1132 0x1504339889d00ba 0x1c9433a83c90e4e 0x10043268ab480b7) (w 0x16c3398679067e 0x1741ba87250216 0x16e5bf82b91156 0x28c3de8abb05ed))) (q (q (w 0x224c610840111c2 0x1abc35b86f10dda 0x1cf44508b7f00b6 0x22740a78899068a) (w 0xe40d080bf0102 0xf4455805d1122 0x4d414d4065801e 0x1f5c181830506fe)) (q (w 0x23843da88bf0f8a 0xda444986d90592 0x98c085805b00fe 0x2fc040814f0d0a) (w 0x17444880390342 0x1cf4450800f007a 0x46202dc8ab00ca 0x1ef434987870e3a))))) (q (q (q (q (w 0x2384326843b0146 0x1bb444984011842 0x1abc35b86f10dde 0x227439e88a100b6) (w 0xe40d080bf0102 0x224400788990572 0x206401e88ab00ba 0x2fdc47040399156)) (q (w 0x17fc44b84c70ae2 0x2b8c21386910a82 0x233c4508a670ce6 0xae44a688c10a0e) (w 0x2fc0d086bf0c96 0x224c38789071116 0x2264372807b0646 0x3ac4db405b801e))) (q (q (w 0x25d400280a90912 0x11842ab8b7f102e 0x230432886410802 0x241c35f852900d6) (w 0x1b9403d83230e1e 0x19610483ea80bb 0x3c44c805d1979 0x2544448805b1152)) (q (w 0x205a01cc03d0072 0x75c3a0403d8ac2 0x1bc4154884880b7 0x1ae03a866c80bb) (w 0x90203ac1dd05e9 0x1aea03dc20f0bf6 0x8a404e40818b66 0xbdc17c8a4f044e)))) (q (q (q (w 0x10ca041c16d1066 0x28e2b384fd07fe 0x1002054c6ef0a09 0x28c52880a9187a) (w 0xe7c11f82f10442 0x139404b809107ca 0x244409e810903a2 0x7f4244848d0016)) (q (w 0x7140d78969041a 0x2f0c176815902c2 0x39c3f786c705d6 0x34e3768b26816f) (w 0x432071c13d0015 0x159c39140eb8312 0x184c295848b099a 0x148c20086ed0d76))) (q (q (w 0x1b1c231848d0a6a 0x3fc27240f381ce 0x14ac073815d1222 0x41e07386c705d6) (w 0x424488815d05d5 0x123424580f3020e 0xdc407386c708c6 0x41e4c68a8e81e7)) (q (w 0x1aec05186130e45 0x100448886ed0212 0x41c01780e30016 0x57429a85230a56) (w 0x1b1c073848b1402 0x148c512840081c7 0x1674554410b8a6a 0x1b1c20086ed0d76))))))) (q (q (q (q (q (q (w 0x3cc23f80e28223 0x1aec05186130e56 0x1bb4069810905da 0x2409e84011222) (w 0x39c363810b0222 0x57429a85230a56 0x34e07389691402 0x1234512881f0d75)) (q (w 0x104c05b808281c7 0x34c01483b707f6 0xbb401782eb063a 0x432014c0e70d8e) (w 0xbe422f84790096 0x7740838371149e 0x1b1c176800900ea 0x1da2041c39f01ce))) (q (q (w 0x3ce17c823f170a 0xbc42008c3d14a1 0x2740ad89110152 0x3cc11082270146) (w 0x136c1f384d707c6 0x12242db807d099a 0x2f0c05b8969027a 0xa41cf808301b2)) (q (w 0x1b1c17682eb01a6 0x118c071402981ce 0xa410285b301b2 0x39c36382ed01a6) (w 0xa44b4848c8053 0xa607386c701a6 0x2cf2041c5fb0c8d 0x24e443440a3843a)))) (q (q (q (w 0xfec1ff865a8153 0xbd451c8a4e816f 0x38e330848681a7 0x126a073c1370e8d) (w 0x97c0f340f38a8e 0x42649d82e0820f 0x42e2288a2f05f1 0x43635c859d02e9)) (q (w 0x1c92088c1dd0755 0x2f82089c6ed177a 0xe441cb87b515e6 0x4660f9810905c2) (w 0x2bc208dcac30e31 0x1692099c2bb11b6 0x116c22c8af317ba 0x50e417879d183e))) (q (q (w 0x265409a813710d5 0x10ba0acc6df060a 0x46e08d87190d4e 0xe2c1c281c306ad) (w 0x74c493813e82b7 0x404256413f8d7e 0x8445f4410188ce 0xb2436f884c82bb)) (q (w 0x17f4560415f804a 0x133c0828bd282c3 0x164c4ef4169809e 0x13c2fb823c82e3) (w 0x3fc58886d082eb 0x87436e86d082f3 0xe1c1ae892e82f7 0x2a445741958716))))) (q (q (q (q (w 0xd601a87528153 0x5420cfc02508b9 0x1145d44151843a 0x69e18c8b9a8343) (w 0x3f20d4c9c10da1 0x1e42ff86951722 0xcc45a841ab888a 0x6ee26a8a4c835f)) (q (w 0x24da0dec0d10fd9 0x1c9a091c1b10246 0x6ea0dfc6e506be 0x6ee02781051292) (w 0x2a20e5c29d0d05 0x1b0448241cd83e6 0x74645a88a4839f 0x18020e9c5c9078d))) (q (q (w 0x172434141d78b92 0x78e2e483c883b3 0x235a0f2c5991149 0x19d445241f58b92) (w 0x8662f088a4840b 0x229210dc5c90cfd 0x17c445242218bee 0x8c62cd88a48447)) (q (w 0x229211ac67b1149 0x28b4452423b934e 0x92e31b88a48487 0x2292112c2251149) (w 0x128c452425196aa 0x9664e688a484a7 0x229212dc3ab1149 0x1f84452425d9262)))) (q (q (q (w 0x9b63c588a484cb 0x2292021c5c90085 0x23e445242758f96 0xa1e2e48cbe8507) (w 0x2292146c9611149 0x254c452429b937e 0xa7e2e488fa853b 0x9ba150cab71149)) (q (w 0x514452426f8b92 0x5060a088a4828b 0x2a7a148c5c90521 0x5d445242a38b92) (w 0x5c60b888a482eb 0xa62088c1111149 0x172430c42998b92 0x6ae2e481aa854b))) (q (q (w 0x20020e5c5c90395 0x1bea154c6a50d56 0x201443b82b39422 0xaa417087bd117e) (w 0xe2a167c517018e 0x111403342d38656 0x134c54340678bfe 0x290a16bc9f1020a)) (q (w 0x20e457242d9857e 0x19a408d42db9012 0x27ca08dc6df06a2 0xefc3678a4b17ae) (w 0xb7e1d1817485bb 0xe220d4c35f0351 0x23a460542e394a6 0x5a40e98b6285df)))))) (q (q (q (q (q (w 0x70c1ad8a5c82d3 0x294c52e42fd8362 0x4c4184c0490603 0x11dc23d830d85fa) (w 0xc4e1348158861f 0xe8c144846304b1 0xe1c15889b884b3 0xc640d383551386)) (q (w 0x145c61d41a78dd6 0xc7e0dc8388863b 0xe8c51c8a531815 0x884027825c8643) (w 0xc8e4a1894484bb 0x1d52192c1c31955 0x1b1c07643338bfa 0x1c00482e705d2))) (q (q (w 0x1ca40e98204866b 0x145c15942058952 0x76a159c873118e 0x21e414a824703da) (w 0x1bec154883b0736 0xacc5778c3b1002 0x162431986d90a2e 0xaa64e98280852b)) (q (w 0x1b42159c5ff1715 0x3fc4bd43378092 0xad419383848673 0x74617781d0868f) (w 0x6c410f89db126d 0x6f60de83f88693 0x56a1a5c2c11461 0x22820adc3190582)))) (q (q (q (w 0x704450434f89ae 0xd4629488a08383 0x22821abc4d91141 0x14ac450436b8a62) (w 0xdc629688a086df 0x22821b9c52f1141 0x10ec45043758a4e 0xde62ad88a086ef)) (q (w 0x22821bdc5571141 0x1104450437f8ab2 0xe6e22188a08717 0x22821cec4471141) (w 0x15ec450439f887a 0xf0e2bc88a08757 0x22821e3c4cb1141 0x146c45041c7838e))) (q (q (w 0xf3628e88a08793 0x22820dac1b51141 0x72445041b38366 0xf462c288a08393) (w 0x22821e9c57d1141 0x160445043dd8afe 0xf862c188a087bf 0x159a1f1c56d0a79)) (q (w 0x15b42b443e58ada 0xfae2b6844887cf 0x112a1fcc56d089d 0x15b4272440d8ada) (w 0x10be2b6853a882f 0x139a218c56d09c1 0x15b426f44338ada 0x10e636588ac886b))))) (q (q (q (q (w 0x2ce216cc1c305b1 0x17fc1a5443b8316 0xb5636582d48697 0x4ea02ec36900b9) (w 0x1b34079413b8c5a 0x46e367811a81e7 0x8da1b8c3710e15 0x2f64529892f009a)) (q (w 0x10f60fe821d13ae 0x1ca221fc1b500f9 0xb0415889bb0546 0xcac0e78385070e) (w 0xe1e1608384839f 0x110628085030d75 0x2a82221c39b07d9 0x2a842e244478dd2))) (q (q (w 0x112e5508b568893 0x123400580a705f1 0x1b9c37489b10d6e 0x8ac37388cf0d7a) (w 0x1712227c21103fe 0x1ad435e844f15a2 0x112c37386e91362 0x1b9c37489b10d6a)) (q (w 0xb6616c83008897 0x2252174c32b05d1 0x246c011889113f2 0x246c01188948603) (w 0x9243118778889f 0x7ac35384551186 0xb8405d89dd03e2 0x117616488bb118e)))) (q (q (q (w 0x1c5c38989c71139 0x1c4c2714473868a 0x15041ef83d30706 0x202c43f84730e32) (w 0x221c262873308ba 0x225c01286d305b2 0x223c44c80c70cc6 0x2fb4385888b065e)) (q (w 0xe342098419075e 0x278c0b8840313ee 0x2a844bb88a90b8a 0x1ad435e83c1089e) (w 0x224c225891b0dd2 0x15320b8c3010dd6 0x5c216cc4530812 0x10643854301841e))) (q (q (w 0x2ab422386b516ae 0xdc6223891b06e2 0xf12141c3a30505 0xebe60b83a311ea) (w 0x17ec1608a0716ad 0x2fd21e0c4470d6a 0xe5401a43a18742 0x9241be88c300aa)) (q (w 0x9a409a8139048a 0x2cba01ac3050606 0x85c44e85eb0cc6 0xd1417a8277075e) (w 0x1eec3e28839006a 0x9406382e10f6a 0x222c45488970592 0x224c44c888f1122)))))))) (q (q (q (q (q (q (q (w 0x2c04f83c10742 0x1ad435e821103fe 0x1ba437386eb0da6 0x111c0b881e91236) (w 0xcbc19884030896 0xd6180897706e2 0x246a02aca3b1131 0xd4227409f8046)) (q (w 0x114c25b846e806b 0x5160a28cac82e3 0x215a13bc089046d 0x13fc1f343018dda) (w 0xbc0038be486e3 0xe8603484250772 0xeae1ce83ab05c5 0x2b521c5c38b07e5))) (q (q (w 0x72403e43b9806a 0x22c4b143c1836a 0x8e213fc28504fe 0x81c1d18c830572) (w 0x4dc09c88c2850b 0x100e3e2831287a7 0x104e52981c90329 0xa7220cc2c30355)) (q (w 0x1c1214ecc0301fe 0x1f2212c6bf06a2 0x3fc0658b11027a 0x33407f8322827b) (w 0x320c1d182508647 0xba636082e884a3 0x111e31a862717a1 0x9d61d18bd904e9)))) (q (q (q (w 0x197c1df8b2315e1 0x112e34b86931906 0x113e5298a5b17e5 0xa5c246834f076d) (w 0x1b1c002800901aa 0x21845bb82c6852f 0x2f6423182931352 0xa24141822304b2)) (q (w 0x108c03842598746 0x3012141c09d0d2e 0x1d0c3af42898746 0x4740818b3c8527) (w 0x81c19a821d127e 0xe1208ec327083a 0xe12211c2c10826 0x65420981b5125e))) (q (q (w 0x13c26d813088bb 0x111e00c844688e7 0x6c2199c2110665 0x245c53944798562) (w 0xf7c0cc856a88f7 0x42a1bbc3fb06ee 0x42e12c821d077e 0x11fe1d381b300f9)) (q (w 0x101e205840707a9 0x7943068cad04b5 0xd2402482e28907 0x1ccc4564487846e) (w 0x22a224ac8a90917 0x226224ec28d03a2 0x123421a44a186ae 0x1ae43588415073e))))) (q (q (q (q (w 0x129639688ac8947 0x127624e84a99156 0x1272256c72d1155 0x19641f583c30e0a) (w 0x96c35881e50946 0x7441d1825d0542 0x70c098829d051a 0x222c06380a883cb)) (q (w 0x225c44e8899111e 0x22a4054c8a31122 0x20cc1ab83c302da 0x1a041fe83ff07d6) (w 0x82441f813103ca 0x364005802b004e 0xa340e8828904ba 0x70c03c829d03d2))) (q (q (w 0xd7c17c80ff044a 0x3661d189cf1816 0x1b2445481af0151 0x74412e84690486) (w 0xc3c382416d851a 0xd5a0d7c6bf0536 0xd0c06d8131092a 0xa340e88289032a)) (q (w 0x183430a816d035e 0x8c4088868107fe 0xd7c07f80d903f6 0xe8c60589cf05f2) (w 0xa740f4828d03a2 0x1e611281c300f2 0xbbc03c8323116d 0x1e4177823680f3)))) (q (q (q (w 0x226203cc3a3051a 0x26ac09540d981be 0x24ba088c1b1064a 0x6a4245412b96be) (w 0x4ae095838882db 0xb8a0d7c4790691 0x2c07f82c11286 0x70e0b681af1152)) (q (w 0x74608182f1130d 0x37c0e180450252 0x70e0d7821f043a 0x121c497838116cd) (w 0x7420f2c1af032a 0x7920e8c1e5043e 0x10d45af41c38386 0x27041c4896b045a))) (q (q (w 0x8960e881e5035e 0x294c0248435025d 0x7440d781c3044a 0x6ac45441c38922) (w 0x22a2112ca530702 0x70c11283890582 0x6bc0ca81a902da 0x245c097416d80f2)) (q (w 0x279c44b41c3809e 0x163c00d83d2844b 0xc1423884090b22 0x1f34463879d05c2) (w 0xb24421883b0f7e 0x224444586df0ba6 0x1a644498663077e 0x114c45688971446)))))) (q (q (q (q (q (w 0x1b3c059821d042e 0x17941aa8a53068a 0x70c17b83810482 0x4a409784b302da) (w 0x1e40d481e503a2 0x226418481af032a 0x744097816d06ae 0x128200dc309035e)) (q (w 0x6bc0e8812f02da 0x10841bb425d8612 0x279c451428d80e2 0x97445488970bf6) (w 0xbdc1c082410036 0x65403c816d0386 0x4a405981e5042e 0x6e0d781d10612))) (q (q (w 0x223c397832f1155 0xe4c164810903e6 0x228c44880e50b12 0x225c5118893113a) (w 0x17ec05988ad01b2 0xacc12083550bca 0x6a403c82c10712 0x4bc0f2821d032a)) (q (w 0x6bc0e883090252 0x1254072416d8036 0xc24097816d0352 0x6c44e81d1035e) (w 0x12452982fa8037 0x37a0b6c01b0452 0x4a41e58435127e 0x6be49b81b102da)))) (q (q (q (w 0x290c13c81630519 0x4a401584230756 0x6c49b81b102da 0xc4a0b1ca53057e) (w 0x1ef43e288051682 0xb2444582e10f6a 0x7fc448888f0d32 0x2acc451820f0416)) (q (w 0x1fc44981631152 0x1e41a28a5306aa 0x22b425980b303d2 0x6c40b6812915c2) (w 0x2264229801b126e 0x58e44e81af06ae 0x58c17d82270711 0x4bc00d89370362))) (q (q (w 0x58e49b81b102da 0x1e400581ff03ad 0xac0b180ff0796 0x59c53e41af8036) (w 0x108c1ce88cd07a2 0x4ac178823f035e 0x58c081892f01fe 0xb343d241678262)) (q (w 0x172c30286690232 0x20bc3f885a7183e 0x202c40785890976 0x3cc44788a30bca) (w 0x7ec0ff896f0a8e 0x22b41df889103aa 0x227426088b70016 0x3d41e581d303d2))))) (q (q (q (q (w 0x58c081892f01fe 0x10c00d802b0166 0x40c4978a8900f2 0x10e0b3813102c6) (w 0xbf40218a530255 0x17a45ed40438612 0x292c5eb81198b12 0x1fc1894167877e)) (q (w 0x224c1a28a530592 0x209c0ad83891116 0x1f3441781851156 0x3cc45488131016) (w 0x48c081892f0e66 0xd5c45b8891077e 0x2ddc45181671132 0x12cc143889d01fe))) (q (q (w 0x1e40f4816301ea 0x824447800d0086 0x6a445641af8036 0x1daa0d7c1af0353) (w 0x224c16680b9026e 0x209c0ad87a51116 0x189c455866915e6 0x61460f84070b96)) (q (w 0x20bc3f287f10b4e 0x3cc25d880b101e 0x75c54488ad0a8e 0x7540fd896f111e) (w 0x22641ab81af0016 0x228c2c485e902ce 0x22dc1df889116ee 0x48c092889d050e)))) (q (q (q (w 0x40c49780430966 0x1e40b180f501fe 0x10e1e5801b03d2 0x4d43338669071d) (w 0x2014182871908ea 0x1ed43de87c510f6 0x150417086df09d2 0x1444456807f05ae)) (q (w 0xd141ae80250592 0x2b8422780ab02e6 0x2c38988911116 0xac44c8a2308fa) (w 0x4a425980e50166 0x24fc44981b1025e 0x41434d893702da 0xf2c0e9804302d2))) (q (q (w 0x10e00d81e900f2 0x201c3df8a371801 0x2cc065888b096a 0x24dc0d881c30252) (w 0x2d9407f88911132 0x13c00d81e90646 0x10c44b81bb113a 0x2e625488a88157)) (q (w 0x27241a585f90632 0x225c0ef81dd05e6 0xd5400d80ab0086 0x71c48b812a8197) (w 0x125a091c04f01e7 0x31042a384b51626 0x1e414380f50246 0x6c05588b71122))))))) (q (q (q (q (q (q (w 0x6ec44e889908a6 0x4a2091c043112e 0x6a2092c9370362 0x13c52a81250246) (w 0x222c45b8043112e 0x48e00d80ab06aa 0xac26d83650221 0x6c065800b0246)) (q (w 0x32e0558043112e 0x10c44b84db0619 0x223c5ea88a88223 0x3640ee81fb0696) (w 0x1e423581110166 0x2ddc4518043112e 0x2ac45b88910592 0xd7c07941118036))) (q (q (w 0x57c40288ad096a 0x31c51b87b50f7a 0x224c088889908a6 0x13c0f4888b0196) (w 0x10c44b81bb113a 0x2ddc45180790b12 0x6c05588b71122 0xbc451c84948197)) (q (w 0xc7c079ca5306be 0x49423d8103125e 0x6e40218897009e 0x275c23e41118196) (w 0x224a091c0cb0222 0xd7c1aa88ad02be 0x22a45f5882d0246 0x7740fd834b111e)))) (q (q (q (w 0x2264229811108fa 0x10c44b81bb113a 0x2ddc45180790b12 0x6c05588b71122) (w 0x36c239401b8196 0x225c06581b90036 0x1ff425a401b8086 0x1e653e83d08087)) (q (w 0x20fa055c2c917a9 0xe740eb40cb804e 0x5445ec89a881b7 0x1145dc4111843a) (w 0x4963638c268247 0x309a095c2ab16a5 0x4f20a8c0dd0d8a 0x56e4e78467043e))) (q (q (w 0x2eaa0afc5fb0341 0x1a5a0b1c9f50136 0x18400b416d8b72 0x1a4154418581ba) (w 0x30a2034c3fd0836 0x6c44a41a98d82 0xdc44bd814a835f 0x2c40b9819109fe)) (q (w 0x3940828467027a 0x1a41d940b19706 0xfd42dd808080d3 0x1d22040c5fd0482) (w 0x20bc170862b03de 0x4f63df8799118e 0x5ce02483a7025d 0x6460cc81d314e9))))) (q (q (q (q (w 0x5cc499807d0386 0x3944e7821f0746 0x39644d889d020a 0x87c1d1819100f9) (w 0x4bc0278049139e 0x64644d889d020a 0x20ec16480ab0279 0x14442e888931086)) (q (w 0x4f62c4802512f6 0x2264456888b1152 0x27d401188a31122 0x6bc1de81d30f82) (w 0x85c0c5819b01ca 0x24cc0db807f0166 0x273c1d18169020a 0x9042f280dd001a))) (q (q (w 0x22745c181270056 0x6c644d8191126a 0x22a40dcc3611155 0xf9c390873f0e7a) (w 0x6bc0d889f108ca 0x24cc04c818b01ca 0x64449a889d020a 0x4f445141b19136)) (q (w 0x2244456888b1152 0x1f044fa80231832 0x29d414883bd03a6 0xac12085e50362) (w 0x3940d7800d01ba 0x226c0c589350336 0x2e0c09380b3042e 0x41449981b700fe)))) (q (q (q (w 0x22744e783a30322 0x1d2431588a8827b 0x7cc0f781f70f82 0x231c41782e103d2) (w 0x210c41d87bf0f32 0x940e983bd0ba2 0x2da20d8c5890592 0x228c0d885e50bce)) (q (w 0x1c8428888930102 0x22b4445897b0d3e 0x8c0e988911132 0x24d40cd80e5035e) (w 0x2cc10b889b0316 0x24cc04c81b700fe 0x119c4e783a302d2 0x6445c1812717c6))) (q (q (w 0x41449f800b14c6 0x2a040c89d027a 0x24fc09e80810202 0x6f2040c89d020a) (w 0x7cc2e686090822 0x228c2c4839313e6 0x26a412085e50bf6 0x7a409c81371152)) (q (w 0x28dc0ab83530e7e 0x20e43df879911a2 0x11bc3fe88071006 0x31c0d285111126) (w 0x222c012897b12ae 0x306444b8891115a 0x11461480d70046 0x2c10b821f0746)))))) (q (q (q (q (q (w 0x1acc2288467139e 0x3940d78105127e 0x227404084d50966 0x109c4d481b881af) (w 0x1cfc2b888a90e7a 0x16a080c511034a 0xd4c09b830304ce 0x1f343cc8a3702ae)) (q (w 0x31c16485110f7e 0x224406389eb1422 0x21202dc8990a22 0x16c1688c290e7a) (w 0x40441188c71056 0x224c34c888b034a 0x25ec52787210ac2 0x8c44b8899115a))) (q (q (w 0xd140d78105127e 0x133c26a84b301ca 0x6642a0889d0102 0x12c4022800d1136) (w 0x2c44e810501ae 0x49e44e8105127e 0x28dc0ab801500b5 0x208c3df8799118e)) (q (w 0x144444981011056 0x25ec3908561034a 0x2264456888b1122 0x2cc0668023112e) (w 0x23d40ad821f0162 0x12c42a08199024e 0x226c1a281af020a 0x133c26a84b301ca)))) (q (q (q (w 0xd3406b889d0102 0x2274082808109aa 0x1aa43508304802b 0x11144d4816c80b7) (w 0x1e9a040c0670f4e 0x1b42058c067005e 0xe2a06bc1ff16f2 0xa62072c04f122e)) (q (w 0x40610e81e717be 0xf4206dc39b01b5 0x274098807902ca 0x27203cc3a70092) (w 0x4165dd806101b6 0x2fbc4f381e916d5 0x41615b8104824f 0x3fc03b80a30016))) (q (q (w 0xe8c639413782e6 0x3fc03b80a3026e 0x1434149413782e6 0xf6c0b884090076) (w 0xb6c21387e30ffa 0xefc25b8661013a 0x2a4c00680611116 0x11f444b88a908a6)) (q (w 0x17f406f88990016 0x8dc12082170bca 0x4dc4b3820b053a 0x4c407a80ff0166) (w 0x9400a810f02e6 0x28c15b807f1122 0xe34078403b80ee 0x2c0308017013a))))) (q (q (q (q (w 0x28c15b80ff023e 0x29200bc4b300ee 0xe542868a1507a6 0x222c23881710812) (w 0x25ec34c80b31126 0x1aa42c880170252 0x1f8c3fe87f10ba2 0xb6c409880f0cc2)) (q (w 0x1dc0518a4b1526 0x541df84530966 0x85c4b388a90bd6 0x29615b820b046e) (w 0x45404f86510e09 0x168428385171156 0x3ec00081f8813f 0x1dc43ab877f0f46))) (q (q (w 0x174c51b85910cca 0x201c41c87bf0ba2 0x2c540b881810ffa 0x2cc449888b013e) (w 0x3d4094897b0d32 0x8dc2f58217014a 0x16844b3820b1152 0x1fc1318025021e)) (q (w 0x12cc03b80a3056e 0x8c45683571132 0x245c44b8015077e 0x85c05989e68003) (w 0x2c07f8c570252 0x5400081051146 0xd5c44c80770146 0x2332000c917112e)))) (q (q (q (w 0xec00083a318ae 0x227c09540019122 0x3fc081807d0146 0x8c36888ac8077) (w 0x293c45640018002 0x6cc011803b12d6 0xf7a000c001074e 0x1b4201dc37b079a)) (q (w 0x27e004821d119a 0x58c3d383590209 0x4ac00d889500ee 0x82416f81e3008a) (w 0x22b436880150922 0x28e00d88950046 0x3d400b82db0fc5 0x11401f80df0252))) (q (q (w 0x12441438bbb0bca 0x222a00bc015077e 0x3d423e82db0086 0x226421a812f0262) (w 0x224400084c1002e 0x2eec2f283c5008a 0x225401188ad0da2 0xefc24882870036)) (q (w 0x1a200bc897002a 0x5440c2831b024a 0xe8c00b816f1446 0x1b4446682b7042e) (w 0x6c44a8023115a 0x28c0058209008a 0xcdc04f40178016 0x6c44a8023115a))))))))) (q (q (q (q (q (q (q (q (w 0x9041f48a428087 0x28dc0ab81e900a6 0x144440387bf0f32 0x421a84b5034a) (w 0x33406780d91122 0x4a4097888b0166 0x224c02482b70d32 0x5c07f83390da2)) (q (w 0x8c45680150922 0x5e021801b112a 0xe9c4ab87a706b1 0x1b4400b80ff008e) (w 0x6c44a8023115a 0x31c4798a3680a7 0x7a41038891096a 0x5448f889900a6))) (q (q (w 0xe9c02483391126 0x11c0e2888b0da2 0x6c44a8023115a 0xd62029c01701fe) (w 0x2cc09388a312ce 0x12444c8435025a 0xe9c44b80ff056e 0x315c1d180170da2)) (q (w 0x6c44a8023115a 0xa02034c0150922 0x82c3618241121e 0xedc4db897c813f) (w 0xffc3778261013e 0x118c488814b07f6 0x22c029806901be 0x71402482b7074e)))) (q (q (q (w 0xce402386d112ae 0x8c456800501fe 0x5c021801b112a 0x299c6158400808f) (w 0x9f41d6833f0c96 0x1b4404c80610062 0x8dc09183a303ae 0x114104812b038a)) (q (w 0xadc3684053824a 0x22b406f805300c3 0x10c00d88950046 0x22b2029c5a1002e) (w 0x6c44a802300c2 0x254428b88aa80c3 0x31c463889108da 0xe8c15d89e71076))) (q (q (w 0xe4c0308237042e 0x5444c8453096e 0x5c09581c51116 0x12ec2a0872680c3) (w 0x3d410b83a300d3 0x1bc42fc83690002 0x37c029812512f6 0x8c456801500c2)) (q (w 0x114021801b112a 0x2029c8970412 0x228c0a8896706b2 0x11400d889500a6) (w 0x14e00d8cb68003 0x22a2030c2b90565 0x423f806100a6 0x2c02282090256))))) (q (q (q (q (w 0x60218017008e 0xe9c221802d0261 0x78c02989170da2 0x22b400a849105be) (w 0x11400d88950046 0x25341bd8aa0802f 0x145c455811507ba 0x301c0b888a30a0e)) (q (w 0x3d4525880b118e 0xefc248828702e6 0xb625b8453074e 0x141c28b89551155) (w 0x199407387568087 0x174c0c0859100b6 0x1f1441c82db0ba2 0x114c2378b150ffa))) (q (q (w 0x145c08a8042808f 0xd1410b80ab008e 0xbdc17c88930676 0x12dc016811f12f6) (w 0x11f406c88911116 0x8c45680b301ba 0x1c447801b112a 0x1244143807f001a)) (q (w 0xb62f58015077e 0x23c031803b0801 0xe344558031058a 0x31c0b884710a2e) (w 0x16443d8403b88a6 0x20443a284ef0596 0xf54492842b0ec2 0x17741c6846d0176)))) (q (q (q (w 0x2fac451803b1116 0xefc2488287001a 0xb72006c4530bd6 0x5440d488a30c52) (w 0x34448403b802a 0x1f943f880e30076 0x203c3fd88c7105e 0x3d444c8a4b1016)) (q (w 0x4c409484b306ae 0x8c456810f005a 0x1a14447801b112a 0xefc2488287008a) (w 0x5c44b85eb002a 0x3602983a70002 0x6c44a81a912e5 0xdcc036402d8d0a))) (q (q (w 0xb444881f30152 0x8dc04b846b00a6 0x223c60b88a3008a 0x5c1e2826d0802) (w 0x53400a84910002 0x22b400683a30bf2 0x1dc00d88950046 0x3645e3403b800a)) (q (w 0x1c200803b1132 0x124400b83c504da 0x225401188ad002a 0xe8c11b808d0036) (w 0xd5a01dc045001a 0x226401f80438e7e 0x73201fc01b112a 0xb401888910166)))))) (q (q (q (q (q (w 0xfec01f846b0766 0x228c04b808d0076 0x341d18c17046e 0xf1444b8045111e) (w 0x542488001002e 0x18b45a38310801b 0x225c34288a303ae 0x22b400686d0802f)) (q (w 0x3600d88950046 0x36407f80430259 0x1b44024821d0016 0x6c44a8023115a) (w 0x1f94216402d9132 0x42c2e2880f071a 0xa3c3768a250c22 0x2a0c3618287077e))) (q (q (w 0x17e411b829d0b2e 0x12411e899d0982 0xee00a84910da2 0xfe118826d020d) (w 0x184409887d10b89 0xa3c1ab83fd144a 0x165c54186c30076 0x25c342889703ae)) (q (w 0x8f44ce803f046e 0x5424886d10092 0x8c4568bc30bf2 0x224201dc01b112a) (w 0x194c07080b30156 0xfc01d891508e6 0x267404b800b1126 0x8f411b8c570bf2)))) (q (q (q (w 0x542488899005a 0x1b440248bc3111e 0x6c44a8023115a 0x103c62f804a805b) (w 0x1b8c557888b0732 0x213405980c9018e 0x162403f82c90156 0x9cc41a8805105a)) (q (w 0x7cc5f588370f5a 0x2b142fc403b8c5a 0x225401188ad0672 0x1b041a040438036) (w 0x288c0bc8b2505ce 0x225401188ad0016 0xf92023c0430036 0x404147872307fe))) (q (q (w 0x11ec35886af03ce 0x1dc00a849105da 0x5ec04b821d0092 0x1b941dd404b8da2) (w 0xfb439d88ab010a 0x5ec04d804b023e 0xec4488047127e 0x12415385a1002e)) (q (w 0x11ac01188ad0da2 0x10c449802d08a6 0xa1c447801b112a 0x12e00a849103c6) (w 0xed456e88190229 0x17f414783fd0c22 0x8740bd80d71506 0x6c44a8023115a))))) (q (q (q (q (w 0x10c016846b0d0a 0x2a82016c04b1146 0x1b943848707079a 0x206445581150e7e) (w 0x3fc34c805b8676 0x228c016800b008e 0x1b4402486850096 0x22540218023115a)) (q (w 0xfc005402d8036 0xe8c0ba8c57078a 0x345e18043005a 0x8c45680150922) (w 0x36000801b112a 0xb619d8c970151 0xf7c382839f0615 0x7a4342802d06d6))) (q (q (w 0x11e3428818807f 0x2264213885513dd 0xfc1b586bf07be 0x18b444a82a7074e) (w 0x228c44b85ed111e 0x22ac39f81e9005a 0x12d2016c895008e 0x31c23d82e111e6)) (q (w 0xcec64b889914aa 0x224c16481e91116 0x22c439f83de807f 0x8841008947007e) (w 0x1c7411a8721005a 0x224412d865f13ae 0x5424886d116ee 0x225401188ad043a)))) (q (q (q (w 0x1a144b981e10036 0x1282016c01b112a 0x12cc31682dd0e7e 0x2454229803a807f) (w 0x94153803f112e 0xfe39f83a68077 0x2ac059803b0262 0x5449f80f5005a)) (q (w 0x22b436880491126 0x6c44a88910046 0xb64478b771146 0x8c456803f0da1) (w 0x1d2a023c01b112a 0x11b42758249081e 0x1bdc4cd827104e6 0xcf440487ad100a))) (q (q (w 0x5ac4168837106a 0x114c4f78393029e 0xd5c44b88990152 0xec605805308f6) (w 0x4a409880f50966 0x2c013802b008e 0x228c012862d005a 0x124445b8b771122)) (q (w 0x340f482a7002a 0x124000888f1126 0x225401188ad0da2 0xfc09440278036) (w 0x142d082151446 0x16a015c00901fe 0x1a6401588a3041e 0x124013800901fe))))))) (q (q (q (q (q (q (w 0x1a1401188ad0da2 0x400d8895001a 0xfc439f8916804f 0x78c3168133112e) (w 0x8a4115802f1146 0x10c5bb82170746 0x7a401383390bf2 0x22b400a8491001a)) (q (w 0x223c00d88950046 0x1114010400d8002 0x8c03488ac8043 0x27402f8192804f) (w 0xe741d3872700ba 0x22b41b486f11152 0x9c0af88a28057 0x78c05888970056))) (q (q (w 0x8741d180450586 0x1b4407a8103042e 0xce42fc83690086 0x12444bd83650de2) (w 0x225401188ad002a 0x902013c8a90036 0x12416180ff16ee 0x8c45686d105ee)) (q (w 0xae2fd801b112a 0x187c32188e31155 0x2cc06c86970a22 0x222c097812d0132) (w 0x16c434b402d8d32 0x4a40a580990882 0x10d406f89110d86 0x22440f48b77005a)))) (q (q (q (w 0xbc403d82410d32 0xac03b80490586 0x22b400a84910da2 0x224c00d88950046) (w 0x2f7a016c5fb0222 0x315c5bb800b008a 0x20201dc5fb0222 0x8c45686d100ee)) (q (w 0x87c2fd801b112a 0x1914038403f8076 0x68434b809d0d32 0x124161839d05e2) (w 0x8c45686d10056 0x17ec088801b112a 0xb401d821f08fe 0x230a015c03b007e))) (q (q (w 0x28400c81ed09d6 0x271c31a862708da 0xc441c988690232 0x12cc1ab889908a6) (w 0x1b44161839d00f2 0x2104463882f0ff6 0x22b41df82bb1076 0x223c00d88950046)) (q (w 0x228c00a8491050e 0x17fc0724019842e 0x22b447286d0805b 0xee00d88950046) (w 0x12cc1ab81671131 0x3d45ef807903d2 0xbe402482c3073a 0xb444b80190da2))))) (q (q (q (q (w 0x6c44a8023115a 0x78c01588a3050e 0x22a401380150922 0x1524530806a8033) (w 0x126424d828b0d46 0x20b43e288091652 0x17a41df813302fe 0x232c09f402d8592)) (q (w 0x22ac35f894d0a6e 0x2264016861f0c66 0x7a445b81671122 0x12407a834517be) (w 0x1b4417c82f500fe 0x228c143888f1126 0x130445480270056 0x78c000800d0032))) (q (q (w 0x22b462b80150922 0xb600d88950046 0x1fcc001824703b5 0xb8431a86270142) (w 0x7cc164817f183e 0x1efc2f483bf0b12 0x1fec41d882f1086 0x7d2001c2bb1082)) (q (w 0x1b940a586bb07fe 0x2c1a080ff1222 0x137436389690b7a 0x25b406f8029024a) (w 0x6c44a8023115a 0x4640508446807f 0x226421a81270622 0x26a403e803f0092)))) (q (q (q (w 0x150c001889112da 0x20ec420882f0ff6 0x85c10f821d0576 0xf2c26083bf005a) (w 0x22544498023115a 0x228c143888f0036 0x5424881e30056 0x3400c88a9004e)) (q (w 0x2e8434b40038002 0x1f4106844500ce 0x25b43e0803f1352 0x6c44a8023115a) (w 0x5424881e30056 0x87410f8001004e 0xc44b85ff0076 0x24b200cc00d1152))) (q (q (w 0x26a43d3807d0042 0x31c4b240218bfe 0x25b4010402d896a 0x17fc01d821f0032) (w 0xac0018897009e 0x22b400a849103c6 0x3401388a90046 0x484000801b112a)) (q (w 0x1542000c00d1152 0x1c6416c8ac90ade 0x1d3c41088530cd6 0x45c0bb82450492) (w 0x1e1c40283050606 0x1ef436f87c510f6 0xb8403f88ad0f6a 0x1441a2835f01ea)))))) (q (q (q (q (q (w 0x131417c803303d2 0x8e45df8c0b0592 0xb044498897047e 0x3c44a82890642) (w 0xe8c443889900aa 0x224401288a91906 0x251c25383e08007 0x2c17c844f04ca)) (q (w 0x23d45df8c0b0706 0x320c1d182c10846 0xbfc01c88ac801b 0xf1c00640158046) (w 0xf1460b8214801b 0xe441eb40198f66 0x91412485450852 0x21ec3f389950e32))) (q (q (w 0x1b7c3da87bd0f8a 0x2c0435f8c768037 0x197c00d82e10166 0x9941258253077a) (w 0x2c26388a303c2 0x117c47a800d16ee 0x1fc456801903d2 0xcc028834506be)) (q (w 0x8e45df8c0b0592 0xb044498897047e 0x5444a82890642 0x221c44880250006) (w 0x22a464183a30002 0x107c1bb4003911e 0x22ac34b872f0cb6 0x22b411d82eb0656)))) (q (q (q (w 0xd7c1e28091128e 0x9d4128832114a6 0x26a411c820f1816 0x361d18c8317b2) (w 0x22b40a080d30789 0x23d400688950046 0x26a411c88b7014e 0xe8c0018c0317b2)) (q (w 0x1a5a001c8a91906 0x3615c842304f6 0x226402a88c710d1 0x105c38c8b0110fe) (w 0x1b7c32f800d0a8e 0x2bc45682190476 0x227454e83c51146 0xbe41a2835f128e))) (q (q (w 0x225c02888f5075e 0x8e45df8c0b1126 0xa241908bfb047e 0x22440128015112a) (w 0x320c00182850572 0xe8c00088871152 0xcbc24a845c8007 0xd7c2548685001b)) (q (w 0x4ea00cc3a305ea 0xb240f980551406 0xba4256401b9132 0x1faa013c8af03d2) (w 0x22ac04288f50656 0x2014434872d113a 0x9e4488027106a 0x9c06081830951))))) (q (q (q (q (w 0x6c605835f115a 0x223c14488930746 0x221c44c80030032 0x2ddc5bc401b8002) (w 0x302c11183af14a6 0x327c22e40278746 0xb241708733017e 0xf4c445402b9122)) (q (w 0x16b44138391072e 0x23441348305157a 0xac3da87bb0f8a 0x18b444882c90952) (w 0x1b7c1a288a30bda 0xa24449835f115a 0x137419584a88073 0x223c443835f0072))) (q (q (w 0x228c00d80030032 0x7a400083cb004e 0xe4605403b9816 0x228c443889103e6) (w 0x6444783cb004e 0x90c30d825e8073 0x2c22f823103ce 0xd6c07480d5153a)) (q (w 0xe460585bd0d8e 0x9c451801b0076 0x6414483a30796 0x302a00cc0010006) (w 0x6e1d1822117fa 0x242a013cbd9125d 0x106c17c8039976e 0x195c35f88cf0cb2)))) (q (q (q (w 0x1834307825a8077 0x225a01dc3a30076 0x51200cc01b0032 0xd44212803b078e) (w 0x254437282590e7e 0x1b1c01188ad0d0a 0x221c44a800f1132 0xde41e383e08037)) (q (w 0x24404a8a9d0e72 0xd0410382370b7a 0x17e4014801b1156 0x22b46058a4f0746) (w 0x3c44c84dd0046 0xe200dc887112a 0x120c32c83790836 0x1cfc1a8842507be))) (q (q (w 0x26c1a086e504b2 0x293c00d8861126a 0x13743638bd90bf2 0x22440148c031816) (w 0x3c00a88ad1132 0x1a1400c88950046 0x444383a30006 0x10941b382968007)) (q (w 0x22dc1728351015e 0xf2c0eb82c70e7e 0xc3428bc30d8e 0x13741a086e505f2) (w 0x17e400788990052 0x444380151122 0x6644a8023115a 0x2a74584845f1939)))))))) (q (q (q (q (w 0xd04372801906da 0xa45ec85f910c2 0x1b1c26e8023115a 0x3c44c80151122) (w 0x660008887112a 0x89c00dcb090b79 0x26a44544039843a 0x224401c8bd90032)) (q (w 0x225400780151132 0x15da00cc001110e 0xbb44498c930db2 0x5c31786c50f9e) (w 0xe417488991156 0x2f6410e822d044e 0x221c53d889d097e 0xad444783cb0002))) (q (q (w 0xb04454892f06ba 0x294200bc0030032 0x22b4570803b832e 0xd7445488ab0e5a) (w 0x2b840cb81be807f 0xf7c1a888988087 0xbdc07a81971526 0x1702022ca7b113a)) (q (w 0x11460e844d0c9e 0x20ec4178beb1146 0x1ccc33181b50ba6 0xefc01f8043115a) (w 0xd741e58a7b113a 0x8bc01288a90bd6 0xac44978217044e 0xb0415a888f057e)))) (q (q (q (w 0x24bc00b889117b2 0x31f200bc0030032 0xbda00cc8ab0582 0xb0401dc35d0076) (w 0x64456892f0562 0x1efc01588928033 0x2fac0f98837034e 0x63c282402b85a2)) (q (w 0xfe41bf82f7079a 0xfbc3278aa10d72 0xea40b0833303c6 0xd7460980350d7a) (w 0x24f432f8b8e807f 0x22b441686e51072 0xae012802b17d6 0x228c01f8b8d0015))) (q (w 0x8bc17488910056 0x85c10e822d044e 0x22a44478019004e 0xad449782b1057e) (w 0xc00088870582 0xcc017112e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,153),(1,102),(6,1144053409680728237),(7,5704785945),(8,1144052309028421790),(9,16443154532),(10,4362510361),(11,1450057),(12,1581233),(13,117110136406178),(14,257522057164194992526507319301),(16,4888625275893794862608548554326152),(17,1040449),(18,974901),(20,140202028212381),(22,29319661241958691688972317),(26,16980599013),(28,117110136512679),(29,1148549859328245919),(30,9408979008708549451930),(42,116558433525781),(46,1148520720860725402),(50,8707655931444491067525),(51,1085478024404041873),(55,33853465088905123471802384),(58,12752036003),(61,1085493416425816200),(65,1085493418237755565),(85,34155954888288459867660308),(91,1135037413527871660),(92,17047716080),(94,9372085532655288115365),(101,7674638258918038577285),(104,1787984580960362514),(105,140203907424422),(109,8597209673972388257888),(117,963858841145106578),(119,954862087519273109),(121,905329640792580193),(126,1085497266058690705),(132,257522057164172478927826354196),(134,604183353829078000268958310563),(137,1148552061170368702),(138,16442687588),(141,2576123542325241742265639238066223),(142,869294245495988380),(146,117110136275077),(153,32644797613785567904186404),(159,139104395894972),(161,38091780385588968790178619658553629299943588380706),(172,52174774854100010145721826332565962756),(174,1044961020584534149),(179,2393579379407613862448666138411030),(190,6369374850604339645513806182055954),(191,107598382906348209667743789),(201,122606016749714),(202,12953551008),(207,68629447701095923240831981054618386436),(211,16980123835),(213,9372031467467379449959),(214,106114550341789),(222,2271899778577406276405672693506066),(223,140204712902849),(224,106113677893728),(228,106113677795424),(229,1144045712696664167),(231,9408978994413220307047),(233,13423403111),(235,1080992018976014439),(236,1144045712696524903),(241,14362927207),(250,1053967672365326439),(257,1031441426414936227),(258,631422266007502986064476831934),(265,604186074354943536047022768328),(269,1080995317913337959),(274,60450091464922039727734804),(294,119686976898087566174306320),(295,140203706245335),(298,8670987623278172209315),(299,118209178165392),(311,628950013407439397946630979687),(315,792724804889354381),(319,71333670860272776936456353),(321,40047699407084893283947404563070386308),(326,42207877456781628385698024719213690976),(330,170158465513752715301596997441256299929620),(331,564567156693471053442960220256),(335,1067478471247413351),(337,1080995318114664551),(338,125359560679527),(342,139101174341792),(343,8892402629995650195614),(349,13208332683068834390054),(350,1085498365838729361),(359,37782916756040582982565917),(361,1139516820744962208),(362,108203546837467422681276486),(372,139101174407332),(384,1148552061170524370),(393,6368991071057130144741433542836228),(398,2535603289261842384427231020949533),(410,6936791013418238967960),(419,106115624247469),(423,119311307448416),(424,139103053717600),(433,9408965483613398614160),(435,9003078578194030895252),(439,121510330343520),(442,121510330736736),(444,140202699579488),(446,70730203705302985696591888),(451,132504104714428),(461,114912455172192),(462,132505178087520),(464,21559758648193122828577755822030241312052639801489),(469,8892308039559061831776),(476,139104396026076),(480,106114550341728),(481,121510599204960),(483,119311441764448),(484,121510733455456),(487,140204712665276),(488,990910679237263456),(489,32039338390617948640468996),(495,999920077515260000),(496,999917878492004448),(497,1135028616360591457),(498,1004422578033639521),(513,8376949621818645516712211420151812),(518,941364485729419361),(521,106115691413600),(523,977398780306587745),(524,1144046809993322599),(526,106115020202132),(529,132504104697952),(530,1139548160517644384),(535,8154442781860312612961),(536,977398781111894113),(537,977397680794959969),(540,17046626407),(541,1319071),(542,110513872085155),(543,869290396399829088),(548,76473561133181839674474660),(549,328071418156837321917616329691669925011492),(551,14429986960),(558,12953550944),(581,17046577249),(583,869294244891959444),(586,17047617633),(594,17046675569),(596,17047715953),(605,255046177048825342514161827862),(622,14295728309),(699,309521886043736399437541646361),(721,20771662138204466030724841440358580244),(731,604185167217784900915444359316),(734,117110136406164),(764,17114292390),(902,3449173),(905,14429962372),(931,218255339962372),(934,129659803073003585993244677),(939,217706389553168),(940,3514653),(942,3547417),(951,124825391170226766032961571),(955,15052948535398095282194),(974,15385134061506068627506),(975,15532708014095745040434),(978,207187025617633284),(985,14362632344),(991,3547445),(992,132504641372318),(994,3383611),(995,3416379),(998,3547451),(1010,3481929),(1015,117110941851805),(1016,3481959),(1021,3514711),(1035,1139532766214004890),(1043,16980123805),(1044,1085498367919587473),(1048,3449189),(1052,3383655),(1054,3449191),(1060,140200283291802),(1062,15237560108916392214578),(1072,11879686302),(1107,11401155247845573148708),(1115,12148056210),(1127,139103926198485),(1128,3481957),(1132,1085497267937640593),(1146,14429765779),(1152,972895731307823254),(1156,9261323995170582331555),(1166,1031421083302281352),(1168,959366236768223379),(1172,574473094970082794893887996036),(1182,140204511707329),(1187,127557375934609),(1190,1148557009576886492),(1211,16980598988),(1213,17114292374),(1217,99516675235989),(1220,8338707537521882054801),(1226,11585127269531094761514),(1253,102762089264516544363667481),(1257,128655344099495),(1267,31133566489239492302782484),(1274,125907571703941),(1276,139103590424757),(1281,1607814207385141268),(1292,1139543211641413805),(1301,139101174481069),(1307,1387141124380196884),(1308,132504641388689),(1312,1144045712361414830),(1316,139100771754132),(1320,1148549861274534062),(1321,12953575568),(1339,140203840487614),(1343,14429962387),(1345,1031417784297619619),(1348,140200685994144),(1357,963857191877664917),(1358,117658885488789),(1360,139104127590618),(1387,17114341542),(1391,1148552060566462679),(1392,17114341526),(1393,140203907703006),(1399,2535603290470878943056946906439748),(1400,13134568225872584187940),(1402,1130522268021661844),(1412,117110136389781),(1420,106115489833105),(1442,106115624206369),(1466,139104396091610),(1478,106114550227088),(1481,1085495067505197165),(1483,140200685994141),(1494,17114062995),(1497,17114079391),(1502,1126034063302156498),(1503,127555161342085),(1505,2089135),(1506,604183655912936430039030988932),(1516,1360031),(1524,1044941227429077125),(1534,1044945627422122150),(1535,127556839284902),(1538,12953542822),(1542,76473007546184552854880396),(1544,1044945627421900945),(1548,14160674900),(1563,37782658519623655907237908),(1566,1148550411903025342),(1570,11363649245406598373396),(1582,1842001386934575125),(1595,16912474209),(1598,16107167869),(1602,9335178527112789926098),(1603,1148552060566388923),(1632,16913399905)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1453876 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1aec2ce88cf0219 0x51c266845f007a 0x1b1c06a8a9d1612 0x1b942fc8bd90052) (w 0xfcc39f834e804f 0x8cc45b88f503c6 0x24c04d802705da 0x22a4430807d0682)) (q (w 0x34c5e18bd90bf2 0x1b1c01c802909ba 0x5445688991122 0x6444a8023001e) (w 0x44438017112e 0xf9439140178006 0xffc30985b706a2 0x1b9435d81f507fa))) (q (q (w 0xb941a088f508c6 0x8fc103820f116e 0x2f6403e804d046e 0x1b1c00b80030bf2) (w 0x3c44c84dd0052 0x224401188ad1786 0x44438895002a 0x248417881128033)) (q (w 0x1aec0fa83ff0296 0xa436386e51492 0xa94424402788c6 0xd044bd8c87015a) (w 0x22dc1728463004e 0xa43638003041e 0x224426e8023115a 0x22540078899002a)))) (q (q (q (w 0x2eb41038001110e 0x2c2409282ed0016 0x1b1c01188ad043a 0x54448800f1132) (w 0x9e0008887112a 0x105c35d829f0849 0x23d42318bc50dca 0xb9410681fd0682)) (q (w 0xc103820f116e 0x226426e80290d8e 0x5444885f9001e 0x8c4568001110e) (w 0xae0138019112a 0x75c4678b751299 0xf435d85970b3a 0x100201cc45f0dca))) (q (q (w 0xa04326868b049e 0xaf201ec2a50b3a 0x2b7c12a84010e3a 0x8e40eb803d0d76) (w 0x100201ec2370112 0xc042cb820315be 0x117c01c8341007a 0x35454e8b09028e)) (q (w 0x1f401582390b7a 0x17e45ec82f50032 0xa426e8bc3004e 0x22b444c88910d8e) (w 0x2254011800f002a 0x5c0018001110e 0xc9c58c811c801f 0x6658c8334802b))))) (q (q (q (q (w 0x1aea011c4c50639 0xf1a013c59d1212 0x107c20d84850e5e 0x9c0e586930cb6) (w 0x8c44c8c190d8e 0x1b542f288a303ae 0x124444b88ab115a 0x117c0764029911e)) (q (w 0x1b1412f82ed004e 0xca444580291506 0xd6c04a80150032 0x301417a87b300a2) (w 0x8e456b8887087a 0x1c004823705d2 0x3c00b80030002 0x3b447a8a9c800f))) (q (q (w 0x5600d8983003e 0x8c529804d112d 0x223c009888b05ea 0x5420e82ed091e) (w 0x1b54003801b1132 0xba411b85e51156 0x5c00088870472 0x1e0078ad7115a)) (q (w 0x4e455832b08b9 0x28e407988a90e5a 0x294c07a8167112e 0x10e445682f505f2) (w 0x228c0f4800315ae 0x23d444e84b9041e 0x221c0078007116e 0x18cc2bb40158002)))) (q (q (q (w 0x17a422540198972 0xd3c1d5841b112e 0x144c244848d052e 0x222c23186c70a0e) (w 0x137419588ab0fde 0x17945ff401f9146 0x20c457885a7112e 0x22a400f86fb10ee)) (q (w 0x22ac36f86330e5a 0x2c2418a832b1126 0x227400a889909ba 0x223c45188f50b12) (w 0x81c10788b703fa 0x22b421c800703d2 0x3c00b800315ae 0xe140e08342800f))) (q (q (w 0x1f0402840158712 0x140048215046e 0xe2407581c90312 0x2dc2b5400585f6) (w 0xdbc2f483df0896 0x28e41ce8343112e 0xd7452983550706 0x1cb44548423000a)) (q (w 0x98c37b8025115a 0x7cc24886330b42 0x17e400a40059122 0x98c37b800506be) (w 0x2639788ac800b 0x1600282f506be 0x2efc5fe80750429 0x169c44b85e50472)))))) (q (q (q (q (q (w 0x16242d0826302fe 0x5f200ac89103e6 0x1ddc3c68c5d048e 0x30c05a84ed033e) (w 0x21dc62286fb017e 0x20c43e2884d0f7e 0x1b6400a882d106e 0x1460288930592)) (q (w 0x9444385890c66 0x72a002c89108d6 0xe7434a86970c1a 0x1cb445480158bf6) (w 0xd7c00fc8ad0e5e 0x1445182f514a6 0x674396806e800b 0xf6408b8087080a))) (q (q (w 0x1794019811b07b6 0xb840f48239046e 0x203c3df875d0fca 0x941df849b1026) (w 0x8e39780bf0592 0x18f415786151779 0xf0c200872d1152 0x11dc00483750792)) (q (w 0xd7c456835d0902 0x23d44c44027911e 0xabc2b586170c26 0x22a41ce863d07c2) (w 0x72420088ad0e5a 0x294c1ae83750792 0x223c013800906be 0x247406d402786be)))) (q (q (q (w 0x31f2014c947012a 0x28da015c27b055e 0x16240688693114e 0xce2f288a303ae) (w 0xca01cc6a705a9 0x179408d8757003e 0x3dc07c802b0472 0xffc1df802303b2)) (q (w 0xd3c44e856b112e 0xf442a084b3078e 0x222c01483df017e 0x240e48413065a) (w 0x1fc4568893004e 0x294c1af835b06aa 0x1444782f506ba 0x5c0018001110e))) (q (q (w 0x160038891001e 0x1fec3f880390925 0x198c38c88851106 0x280c0bf4023877e) (w 0x22a41dc88a303e6 0x44212861f0046 0x12cc1e38541113a 0x1341e883df112e)) (q (w 0xd444568025012a 0x32c1e3828c8023 0x8e1ce83d1013a 0x228c01a85b50849) (w 0x8fc01188a90156 0x223c05f8011046e 0xd44198832f1116 0xd741a2845d0392))))) (q (q (q (q (w 0xd7c45686df14a6 0x8e1aa88930592 0x1ed2013c35f0929 0x17a4170801d0806) (w 0x2fc164858903e6 0x190c4a386968053 0xa4451802b8bf6 0x225c445832f111e)) (q (w 0x9c51c8827027e 0x1fc45688930046 0xd14529835f06aa 0xe22011c8ab1122) (w 0x8c17a40278392 0xc0008887000a 0x16003800f002e 0x115c31286310379))) (q (q (w 0x168c577810908aa 0x162461b83930d0a 0x225c2f288a303ae 0x7cc08440238db2) (w 0xe6196888a8067 0x8c28785170846 0xcc4478a191156 0x228c0eb85890726)) (q (w 0xf4a01ec8970bca 0x28e405c403f80b2 0x8a021ca5306be 0x7a411c803d0a0e) (w 0x16242f483930212 0x225c262801f1146 0xd7c52988ab0086 0x22441aa88930592)))) (q (q (q (w 0x192c0f4827e807b 0x223c08482ad065e 0x16242f483930066 0xac51c88a3112e) (w 0xd5444982c914a6 0x2ac006888e8057 0x3032021c8a91122 0x1cc2a84045865e)) (q (w 0x115c3a387a5103a 0x1e7c2e6845308aa 0x1a9c4e54047907a 0x15041ef80470a0e) (w 0x1f1c386887f0e32 0xcc444583130f92 0x7c40f5849508ba 0x22404a8045111e))) (q (q (w 0x940f482370122 0x1b7c1648a5300fe 0x10c45188ad0cc6 0xd141af83551126) (w 0xac45485eb098a 0x15417a8887007a 0x224400288990002 0xc00b800f000e)) (q (w 0xe5401b874c808f 0x1f14445831300ae 0x11743da87bd0662 0xb24456849505c2) (w 0x9dc02240379122 0x11c01b40458416 0x228c022888f00fe 0xd54449802b0086))))))) (q (q (q (q (q (q (w 0x221c01e834506be 0x224402a82f514a6 0xc00380051132 0x11600b800f0002) (w 0x11444b85fd17f9 0xf401580431146 0xbd41af83551126 0x2244002889900aa)) (q (w 0xc0008887000e 0xdf2002c00f002e 0x4e409a82450492 0xc144ca83fb07fa) (w 0x2743e2888b00e2 0x7241cd87b50662 0x223c24a82e108ba 0x13460881e90416))) (q (q (w 0x22b436f82c900fe 0x10c45185fd13ea 0x2c5c68891018a 0x31402188a313ea) (w 0x10fc1c440079122 0xae24a8027804e 0x2274232838d0891 0x1a9c1df86bb08e2)) (q (w 0x20f42e685d30b0e 0x7ac0ac87c90e1a 0x223c01b81e903e2 0x1174198832f1116) (w 0xac529807f0916 0x1c44b84c50bd6 0x10c4518115006a 0x9410e821f042e)))) (q (q (q (w 0xb2437b8887018a 0x22a445686631122 0x1c1a2802a800f 0x4544a64007843e) (w 0xff41ff80ab085e 0x209c151821b111e 0x1b9449e80271456 0x11ac10f800706be)) (q (w 0x1bdc4438891018a 0x69c44940079152 0x26405e4007800e 0xab41e78a5304fe) (w 0xae1978a2b0c96 0x20a420a8a410425 0x17ec1dc864304de 0x225c01488a3022a))) (q (q (w 0xd14529807f0832 0x224c413888b0dee 0xca014c8ad034e 0x225c45185890726) (w 0xb242f285ff0bf6 0x26421d807c806f 0x87c014826f0712 0xac447803708d6)) (q (w 0xf606281a71126 0x7a42b0802d1139 0x24434b824116ea 0x6fc37283630132) (w 0xb2410f803d1512 0x223c01b88271116 0x3140d388930056 0x9c1af8028805b))))) (q (q (q (q (w 0x1c015888f005a 0x11ac448821f110e 0x8c5c98aee800f 0x225c1c985e90592) (w 0xe444740239146 0xe4c01180330a2e 0xb242c484c50bd2 0xe7444988a3112e)) (q (w 0x294c1aa80150832 0x31421183c10712 0x87c39788ad0daa 0x1c45588871122) (w 0x1741a14023915a 0xff420d81490742 0xc42fd83b307f6 0xd7c1c387c10482))) (q (q (w 0x2641e081ad07c6 0x2ecc03e80910116 0x2e4c16740299512 0x1c4a015c1e90456) (w 0x279c44e8a7f0052 0x90444b85fb1146 0x264048802b0f82 0x1f444580ef0986)) (q (w 0x2a245d981ad0782 0x87c10b802306be 0x2244062846b043a 0x8e00388ab110e) (w 0xa61c487390781 0x22ac10f835f1152 0x22a42548023000e 0x2402003c0070046)))) (q (q (q (w 0x12944544023878e 0x16bc2d882408057 0x1c1455084610d76 0x2ac00888a3006a) (w 0x224c05f82c90dbe 0xd141ae8a531116 0x9c1e083310632 0x22b410f845d06a2)) (q (w 0x221c44784950d7e 0x22ac45488991122 0xbda008c0070056 0xb6231845f01d6) (w 0xac455800d0021 0xc00b800f000a 0x1cbc211400d8002 0x226409f88ab115a))) (q (q (w 0xae20c8a528023 0xc60158009004d 0x7cc1e381331139 0xdbc44783d10c66) (w 0xfdc0a14037865a 0x7bc0688135049a 0xc144ca845908b6 0x1efc3e6879d146e)) (q (w 0x9415d88431076 0xb242f486d50b12 0xe4011889c8073 0x224c01b888b017e) (w 0x294c1aa807f073a 0xf041c4834505e2 0x225c0e9872f042e 0x22b444c821f0062)))))) (q (q (q (q (q (w 0xd145a281528047 0xf4c183830504d6 0x7401986270816 0xb242c485e902fe) (w 0x1ef43ac87b50f8a 0x7cc51b87bb11a2 0x15c01f401d817e 0x180c283815702aa)) (q (w 0x205c5ba84010e0a 0x68c0c6818712ee 0x9c1c4807d086e 0x17fc01581ab04de) (w 0x1dbc3ac801d112e 0x1b7c51b87b50f7a 0x223c44980bf03e6 0xcc419783191116))) (q (q (w 0x4401188ab0d7e 0x224410f82171146 0x2e32008c8ad1132 0x87c38981e300ce) (w 0x2c0038899074a 0x78a00ec21d13ea 0x111403383f5099a 0xe9400e8a53009a)) (q (w 0x762fd80071132 0xee200fc01f1155 0x118c00f8035190a 0x874529815d0016) (w 0x1c00885fb1132 0x264137400b910e 0x22b463b8389003f 0x1032011c0270bf6)))) (q (q (q (w 0x31dc1dc826f0a66 0x7400580270046 0x22b400680110bf6 0x1c44c821f110e) (w 0xc00b800f000a 0x321c1a1400b8002 0x1a5c12086430b62 0x3636185fb0106)) (q (w 0x24f439486ef07c9 0x3d4570401186be 0x7644e85410976 0x2b842008a9b15e9) (w 0x19cc00e87270dde 0x225c1af84170022 0x274c32680648023 0x1bc42008343003b))) (q (q (w 0x6fc3938ae30dde 0x1f40d6835f070e 0x8e10f8a891766 0x1c6c20082bd0685) (w 0xae37286ed0de2 0x224a00ec3170039 0x223c02e81f3146e 0x100442187bf003a)) (q (w 0x24f432f86730b9a 0x8c2b081930056 0x17a4008871314fe 0x9410e8217112e) (w 0x221c44580bf004e 0x24400688a30b12 0xb45d9807d0132 0xe1c10f8a89035a))))) (q (q (q (q (w 0x2244003889906be 0xfd424f81e28023 0x85401780210046 0x17fc07e87c104f6) (w 0x264048800d0022 0x6b40168bb300fa 0x87410f8a89070e 0x361af80071132)) (q (w 0x2a8410d86130b89 0x228c49e82110762 0xd0c05586bf0dca 0x222c02e80bf1126) (w 0xe242b081ad0292 0x1c4c454889114ee 0x87c447835f14fe 0xde2008c077043a))) (q (q (w 0xcbc4558a770e72 0xe141af88a90022 0x13340e9401186be 0x95c2b284b10956) (w 0x87c22f801100fa 0x5c006803a8023 0x2c03e80030002 0x76002800f043e)) (q (w 0xffc377821b1279 0x294403b821f07ca 0x34008801d004e 0x1c44c800b06be) (w 0x5c0018001110e 0x1e002821f001e 0x5c002821f0051 0xc1af81cf1156)))) (q (q (q (w 0x22a4005c00f000e 0x1f042198204801b 0x453f88b70036 0x87c0138007043a) (w 0x1adc03b8017000a 0x3c1af800d0e4e 0x225c1b380fc8023 0x12f42bb82bb1132)) (q (w 0x20e4008889d1536 0x228c31986fb10e2 0x1ec44784010a26 0x1adc36986ef1116) (w 0x6b404883470d5e 0x345448c3d0e4e 0x85c000888700ee 0x1410f802715c2))) (q (q (w 0xd7c0e788ab002e 0x3600780070006 0x2b8403e81890711 0xd7c00b8005043e) (w 0x3f444b4011801e 0x1ec45180b70976 0x2c4548a890122 0x227454d83e5083a)) (q (w 0xc0e782170002 0x1410f835f004e 0x1c57080f5002e 0x342a08077001e) (w 0x1ec451400b8022 0x224c0608cc1052a 0x2e5c44783151116 0x9c2618347070a)))))))) (q (q (q (q (w 0x73c455801b1132 0x1045f485e506be 0x2c53f8713116e 0x4443835f0022) (w 0x85c00780170006 0x1c002821d043e 0xb4a004c0090017 0xba41158495003e)) (q (w 0xc22780091156 0x1410f800f002e 0x892004c00b000e 0x226421880b31252) (w 0x8ac10684dd05d6 0xcac36088a30452 0x227410b89f905d2 0x40048c7703c6))) (q (q (w 0x1c002800f0006 0x2e2004c00b115a 0x294a006c2e90846 0x187c1c488a911b2) (w 0x642bb88a30e5a 0xc9c194888f1116 0x6c44c84b9001a 0x22b417488ab0daa)) (q (w 0x13142f4831c801b 0x543e088a3112e 0x1b5439683891152 0x1dc45682e91156) (w 0xca44458327111e 0x2274227801b1132 0x31f2006c3c1001a 0xba4455800d0846)))) (q (q (w 0x5c0018001110e 0x2c4568007043a 0x3c002821f0012 0xca41ce82828003) (w 0xe240ca88a914a6 0x8ac10680130e5a 0xf0400082070452 0x1c00588ad0012)) (w 0x5c0078005043e 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h20 h30 h58 h60 h64 h89 h91 h92 h123 h124
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u84 := (R (R (R Z3996 u20 20) u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s1453876 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3710,(R u1 Z5 1),(R u1 Z5 1)⟩,Z895,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R Z2694 u124 124)⟩,⟨⟨(R u7 Z335 7),Z3883,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1125,Z2155,(R Z2856 u103 103)⟩,⟨Z523,(R (R (R Z1418 u20 20) u27 27) u60 60),(R u101 Z2320 101),Z3201⟩,⟨(R u7 Z723 7),Z1634,(R Z2485 u128 128),Z3432⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3757,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u91 (R u84 Z952 84) 91),(R u101 Z1940 101),Z2754⟩,⟨⟨(R u1 Z389 1),(R (R Z4150 u60 60) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1184,Z2203,(R u57 Z2923 57)⟩,⟨Z577,Z1534,Z2361,Z3257⟩,⟨Z770,Z1750,Z2541,Z3488⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3791,(R u84 Z179 84),(R u84 Z179 84)⟩,(R (R u84 Z1022 84) u92 92),Z2054,Z2788⟩,⟨Z453,(R u84 Z1226 84),Z2234,(R u121 Z2979 121)⟩,⟨Z629,Z1550,Z2382,Z3317⟩,⟨Z800,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2590,Z3581⟩⟩,⟨⟨⟨Z285,Z3839,Z285,Z285⟩,(R Z1075 u69 69),(R u121 Z2096 121),Z2807⟩,⟨Z482,(R (R Z1313 u30 30) u58 58),(R Z2272 u124 124),(R u57 Z3123 57)⟩,⟨Z694,Z1588,Z2420,Z3352⟩,⟨(R u65 Z847 65),Z1852,(R Z2645 u123 123),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3716,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u84 Z902 84),(R u37 Z1910 37),(R u37 Z2712 37)⟩,⟨⟨(R u71 Z361 71),Z3961,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u7 Z1139 7),Z2166,Z2882⟩,⟨(R u91 Z535 91),Z1476,Z2330,(R Z3207 u128 128)⟩,⟨(R u71 Z736 71),(R (R Z1657 u92 92) u128 128),(R u57 Z2490 57),Z3439⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3763,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z999 84),Z2022,Z2764⟩,⟨⟨(R u65 Z418 65),(R (R Z4162 u60 60) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1205 u20 20),(R Z2217 u123 123),(R u57 Z2927 57)⟩,⟨(R Z593 u92 92),Z1538,Z2367,(R (R Z3262 u123 123) u128 128)⟩,⟨Z777,Z1754,(R Z2565 u58 58),Z3530⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3808,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1032,(R Z2058 u103 103),Z2793⟩,⟨Z460,(R u57 Z1242 57),(R Z2248 u60 60),(R Z2998 u124 124)⟩,⟨(R Z647 u69 69),Z1556,Z2389,Z3322⟩,⟨Z804,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2594,Z3593⟩⟩,⟨⟨⟨Z289,Z3854,Z289,Z289⟩,Z1083,(R Z2112 u97 97),Z2824⟩,⟨Z486,(R (R Z1336 u89 89) u92 92),Z2276,(R u121 Z3137 121)⟩,⟨Z698,(R u91 Z1592 91),(R Z2432 u103 103),Z3375⟩,⟨Z864,Z1861,Z2650,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3722,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u84 Z906 84),(R u37 Z1915 37),(R u101 Z2736 101)⟩,⟨⟨(R u71 Z365 71),(R (R Z4031 u60 60) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1163 71),Z2170,(R Z2907 u128 128)⟩,⟨Z549,(R Z1498 u89 89),Z2342,(R u64 Z3213 64)⟩,⟨(R u71 Z745 71),Z1724,(R u57 Z2503 57),Z3449⟩⟩,⟨⟨⟨Z87,Z3778,Z87,Z87⟩,(R u84 Z1008 84),(R Z2033 u39 39),Z2770⟩,⟨(R Z436 u89 89),(R u84 Z1213 84),(R Z2222 u123 123),(R u121 Z2932 121)⟩,⟨(R Z598 u92 92),Z1542,Z2371,(R u64 Z3268 64)⟩,⟨Z790,Z1758,Z2574,Z3542⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3824,(R Z189 u67 67),(R Z189 u67 67)⟩,Z1051,Z2064,Z2797⟩,⟨Z472,Z1288,Z2254,(R (R Z3024 u27 27) u60 60)⟩,⟨Z661,Z1568,(R Z2404 u39 39),Z3333⟩,⟨Z809,Z1828,Z2618,Z3613⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3873,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1098 u30 30),(R Z2141 u58 58),Z2833⟩,⟨Z491,(R u91 Z1384 91),(R u37 Z2285 37),(R u121 Z3144 121)⟩,⟨Z702,(R u91 Z1598 91),Z2457,Z3386⟩,⟨Z881,Z1868,(R u84 Z2677 84),Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3745,(R u1 Z43 1),(R u1 Z43 1)⟩,Z930,(R u101 Z1936 101),(R u101 Z2745 101)⟩,⟨⟨(R u71 Z369 71),(R (R Z4137 u60 60) u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1171 71),Z2194,(R u57 Z2919 57)⟩,⟨Z569,Z1530,Z2353,Z3237⟩,⟨(R u71 Z751 71),Z1729,(R u121 Z2525 121),Z3458⟩⟩,⟨⟨⟨Z159,Z3784,Z159,Z159⟩,(R (R u84 Z1018 84) u92 92),Z2050,Z2780⟩,⟨Z446,(R u84 Z1221 84),Z2227,(R u121 Z2942 121)⟩,⟨Z609,Z1546,Z2375,(R u64 Z3278 64)⟩,⟨Z796,(R Z1762 u97 97),Z2586,Z3566⟩⟩,⟨⟨⟨Z267,Z3830,Z267,Z267⟩,Z1060,(R u57 Z2076 57),Z2802⟩,⟨Z478,(R Z1309 u30 30),Z2262,(R u57 Z3112 57)⟩,⟨Z681,Z1582,Z2412,Z3337⟩,⟨(R u1 Z830 1),Z1842,Z2632,Z3617⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3879,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1119,Z2145,Z2841⟩,⟨Z500,(R (R (R u91 (R Z1391 u89 89) 91) u92 92) u123 123),(R u101 Z2311 101),(R u64 Z3161 64)⟩,⟨(R u7 Z713 7),(R u64 Z1616 64),Z2472,Z3410⟩,⟨(R Z887 u20 20),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2685,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3712,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z897,Z1905,Z2700⟩,⟨⟨(R u7 Z340 7),Z3884,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1126,Z2162,(R Z2858 u103 103)⟩,⟨(R u91 Z525 91),(R Z1469 u30 30),(R u101 Z2322 101),Z3204⟩,⟨(R u7 Z725 7),Z1635,(R Z2486 u128 128),Z3433⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3759,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u91 Z958 91),(R u101 Z1941 101),Z2757⟩,⟨⟨(R u1 Z398 1),(R (R Z4155 u60 60) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1191,Z2205,(R u57 Z2924 57)⟩,⟨Z579,Z1535,Z2362,(R (R Z3258 u123 123) u128 128)⟩,⟨Z771,Z1751,Z2560,Z3491⟩⟩,⟨⟨⟨Z180,Z3792,Z180,Z180⟩,Z1023,Z2055,Z2790⟩,⟨Z454,(R u84 Z1227 84),Z2236,(R u121 Z2980 121)⟩,⟨Z631,Z1551,Z2383,Z3318⟩,⟨Z801,Z1799,Z2591,Z3585⟩⟩,⟨⟨⟨Z286,Z3840,Z286,Z286⟩,Z1076,(R u121 Z2100 121),Z2811⟩,⟨Z483,(R (R Z1314 u30 30) u58 58),(R Z2273 u124 124),(R u57 Z3124 57)⟩,⟨Z695,Z1589,Z2424,Z3359⟩,⟨(R u65 Z849 65),Z1855,(R Z2646 u123 123),Z3652⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3718,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,(R u84 Z903 84),(R u37 Z1911 37),Z2722⟩,⟨⟨(R u71 Z362 71),(R (R Z3977 u60 60) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1148 7),Z2167,Z2886⟩,⟨(R u91 Z538 91),(R Z1494 u89 89),Z2335,(R Z3208 u128 128)⟩,⟨(R u71 Z739 71),(R (R Z1658 u92 92) u128 128),(R u57 Z2493 57),Z3443⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3764,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u84 Z1000 84),Z2023,Z2765⟩,⟨⟨(R u65 Z422 65),(R (R Z4165 u60 60) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u84 Z1209 84),(R Z2219 u123 123),(R u57 Z2928 57)⟩,⟨(R Z595 u92 92),Z1539,Z2368,(R Z3263 u123 123)⟩,⟨Z785,Z1755,(R Z2566 u58 58),Z3531⟩⟩,⟨⟨⟨Z185,Z3816,Z185,Z185⟩,Z1034,(R Z2059 u103 103),Z2794⟩,⟨Z467,(R u57 Z1244 57),Z2250,(R u57 Z3010 57)⟩,⟨(R Z649 u69 69),Z1557,Z2392,Z3324⟩,⟨Z805,Z1818,Z2615,Z3594⟩⟩,⟨⟨⟨Z290,Z3861,Z290,Z290⟩,Z1086,Z2117,(R Z2829 u39 39)⟩,⟨Z487,(R (R Z1337 u89 89) u92 92),(R u37 Z2278 37),(R u121 Z3138 121)⟩,⟨Z699,Z1594,(R Z2434 u103 103),Z3382⟩,⟨Z869,Z1865,Z2653,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3724,(R u1 Z39 1),(R u1 Z39 1)⟩,Z907,(R u101 Z1932 101),(R u101 Z2738 101)⟩,⟨⟨(R u71 Z366 71),(R (R Z4062 u60 60) u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1165 71),Z2191,(R Z2909 u128 128)⟩,⟨Z560,(R Z1499 u89 89),Z2345,(R u64 Z3214 64)⟩,⟨(R u71 Z746 71),Z1726,(R u121 Z2516 121),Z3452⟩⟩,⟨⟨⟨Z141,Z3780,Z141,Z141⟩,(R u84 Z1009 84),(R Z2035 u39 39),Z2771⟩,⟨Z440,(R u84 Z1215 84),Z2223,(R u121 Z2933 121)⟩,⟨Z599,Z1543,Z2372,(R u64 Z3272 64)⟩,⟨Z791,(R Z1759 u97 97),Z2577,Z3545⟩⟩,⟨⟨⟨Z247,Z3825,Z247,Z247⟩,Z1054,(R u57 Z2067 57),Z2798⟩,⟨Z473,Z1290,Z2256,Z3105⟩,⟨(R Z673 u30 30),(R Z1579 u27 27),(R Z2406 u39 39),Z3334⟩,⟨Z810,Z1834,Z2619,Z3614⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3874,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1102 u30 30),(R Z2142 u58 58),Z2834⟩,⟨Z492,(R (R u91 (R Z1388 u89 89) 91) u92 92),(R u101 Z2304 101),(R u121 Z3149 121)⟩,⟨Z703,Z1603,Z2462,Z3388⟩,⟨Z882,Z1869,Z2679,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3746,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R (R Z938 u3 3) u20 20) u27 27),(R u101 Z1937 101),(R u101 Z2746 101)⟩,⟨⟨(R u71 Z370 71),Z4142,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1172 71),Z2195,(R u57 Z2920 57)⟩,⟨Z572,Z1531,Z2356,Z3251⟩,⟨Z758,Z1732,(R u121 Z2529 121),Z3463⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z3786,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,(R u84 Z1019 84),Z2051,Z2781⟩,⟨Z450,Z1222,Z2228,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨(R Z621 u5 5),Z1547,Z2377,(R u64 Z3279 64)⟩,⟨Z797,(R Z1763 u97 97),Z2587,Z3568⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3833,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1067,(R u57 Z2080 57),Z2804⟩,⟨Z479,(R (R Z1310 u30 30) u58 58),Z2264,(R u57 Z3116 57)⟩,⟨Z686,(R u91 Z1584 91),Z2414,Z3338⟩,⟨Z833,Z1843,(R Z2641 u123 123),Z3619⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3880,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1120,Z2150,Z2843⟩,⟨(R (R Z514 u3 3) u27 27),(R (R (R u91 Z1392 91) u92 92) u123 123),(R u101 Z2313 101),(R (R Z3183 u30 30) u58 58)⟩,⟨(R u7 Z716 7),(R u64 Z1624 64),Z2479,Z3424⟩,⟨(R u84 Z891 84),(R u101 Z1891 101),(R u84 Z2686 84),Z3706⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3713,(R u65 Z21 65),(R u65 Z21 65)⟩,Z899,(R u37 Z1906 37),(R u37 Z2703 37)⟩,⟨⟨(R u7 Z341 7),Z3885,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1128,Z2164,Z2859⟩,⟨(R u91 Z529 91),(R Z1470 u30 30),Z2325,(R Z3205 u128 128)⟩,⟨Z728,(R (R Z1654 u92 92) u128 128),(R Z2487 u128 128),Z3434⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3760,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u91 Z961 91),Z1957,Z2758⟩,⟨⟨Z410,(R (R Z4159 u60 60) u124 124),Z410,Z410⟩,Z1196,Z2207,(R u57 Z2925 57)⟩,⟨Z581,Z1536,Z2365,(R (R Z3259 u123 123) u128 128)⟩,⟨Z774,Z1752,(R Z2562 u58 58),Z3500⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3803,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1025,Z2056,Z2791⟩,⟨Z456,Z1228,Z2238,(R u121 Z2981 121)⟩,⟨Z635,Z1553,Z2385,Z3319⟩,⟨Z802,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2592,Z3589⟩⟩,⟨⟨⟨Z287,Z3841,Z287,Z287⟩,Z1079,(R u121 Z2102 121),Z2813⟩,⟨Z484,Z1331,(R Z2274 u124 124),(R u121 Z3132 121)⟩,⟨Z696,(R u91 Z1590 91),Z2427,Z3372⟩,⟨(R u65 Z856 65),Z1858,Z2647,Z3656⟩⟩⟩,⟨⟨⟨⟨Z35,Z3719,Z35,Z35⟩,(R u84 Z904 84),(R u37 Z1912 37),(R u101 Z2729 101)⟩,⟨⟨(R u71 Z363 71),Z4013,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1151,Z2168,Z2888⟩,⟨(R Z541 u67 67),(R Z1495 u89 89),Z2336,(R Z3210 u128 128)⟩,⟨(R u71 Z740 71),Z1712,(R u57 Z2497 57),Z3445⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3775,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u84 Z1002 84),Z2028,Z2766⟩,⟨⟨(R u65 Z424 65),(R (R Z4166 u60 60) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1210,(R Z2220 u123 123),(R (R u57 Z2929 57) u58 58)⟩,⟨(R Z596 u92 92),Z1540,Z2369,(R u64 Z3266 64)⟩,⟨Z787,Z1756,(R Z2567 u58 58),Z3534⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3820,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1038,(R Z2060 u103 103),Z2795⟩,⟨Z469,(R u57 Z1245 57),Z2251,(R u57 Z3011 57)⟩,⟨(R Z651 u69 69),Z1562,Z2394,Z3327⟩,⟨Z806,Z1822,Z2616,Z3596⟩⟩,⟨⟨⟨Z291,Z3866,Z291,Z291⟩,Z1092,(R Z2138 u58 58),(R Z2830 u39 39)⟩,⟨Z488,(R (R Z1338 u89 89) u92 92),(R u37 Z2281 37),(R u121 Z3142 121)⟩,⟨Z700,Z1595,Z2435,Z3384⟩,⟨Z871,Z1866,Z2659,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3732,(R u1 Z41 1),(R u1 Z41 1)⟩,Z915,(R u101 Z1933 101),(R u101 Z2740 101)⟩,⟨⟨(R u71 Z367 71),(R (R Z4076 u60 60) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1167 71),Z2192,(R Z2910 u128 128)⟩,⟨Z567,Z1527,Z2347,(R u64 Z3219 64)⟩,⟨(R u71 Z748 71),Z1727,(R u121 Z2519 121),Z3454⟩⟩,⟨⟨⟨Z154,Z3782,Z154,Z154⟩,(R u84 Z1012 84),Z2048,Z2772⟩,⟨Z443,(R u84 Z1219 84),Z2224,(R u121 Z2939 121)⟩,⟨Z602,Z1544,Z2373,(R u64 Z3273 64)⟩,⟨Z794,(R Z1760 u97 97),Z2580,Z3563⟩⟩,⟨⟨⟨Z261,Z3827,Z261,Z261⟩,Z1056,(R u57 Z2070 57),Z2799⟩,⟨Z476,Z1291,Z2258,(R u57 Z3106 57)⟩,⟨(R Z675 u30 30),(R u91 Z1580 91),Z2409,Z3335⟩,⟨Z811,Z1839,Z2620,Z3615⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3875,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z1113,(R Z2143 u58 58),Z2837⟩,⟨Z493,(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123),(R u101 Z2307 101),(R u121 Z3150 121)⟩,⟨Z704,Z1606,Z2466,Z3390⟩,⟨Z883,Z1870,(R u84 Z2680 84),Z3689⟩⟩⟩,⟨⟨⟨⟨Z61,Z3753,Z61,Z61⟩,(R u91 (R u84 Z945 84) 91),(R u101 Z1938 101),Z2748⟩,⟨⟨Z386,(R (R Z4144 u60 60) u124 124),Z386,Z386⟩,(R u71 Z1175 71),Z2200,(R u57 Z2921 57)⟩,⟨Z574,Z1532,Z2358,Z3252⟩,⟨Z759,(R Z1735 u33 33),(R u121 Z2532 121),Z3477⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z3787,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,(R (R u84 Z1020 84) u92 92),Z2052,Z2783⟩,⟨Z451,Z1224,Z2230,(R u121 Z2977 121)⟩,⟨Z626,Z1548,Z2378,(R u64 Z3280 64)⟩,⟨Z798,Z1765,Z2588,Z3569⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3835,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1072 u69 69),(R Z2086 u33 33),Z2805⟩,⟨Z480,(R (R Z1311 u30 30) u58 58),Z2267,(R u57 Z3117 57)⟩,⟨Z688,(R u91 Z1585 91),Z2415,Z3339⟩,⟨(R u65 Z840 65),Z1846,(R Z2642 u123 123),Z3620⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3881,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1123,Z2152,Z2850⟩,⟨(R (R Z519 u3 3) u27 27),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R u101 Z2316 101),Z3193⟩,⟨(R u7 Z719 7),(R u64 Z1626 64),(R Z2482 u128 128),Z3425⟩,⟨(R u84 Z892 84),(R u101 Z1892 101),(R u84 Z2689 84),Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3715,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u84 Z901 84),(R u37 Z1908 37),(R u37 Z2710 37)⟩,⟨⟨(R u7 Z343 7),(R (R Z3957 u60 60) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1132 7),Z2165,Z2862⟩,⟨(R u91 Z531 91),(R Z1472 u30 30),Z2329,(R Z3206 u128 128)⟩,⟨(R u71 Z733 71),(R (R Z1655 u92 92) u128 128),Z2488,Z3437⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3762,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u84 Z997 84),Z2011,Z2760⟩,⟨⟨(R u65 Z415 65),Z4161,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1197,Z2214,(R u57 Z2926 57)⟩,⟨Z583,Z1537,Z2366,(R (R Z3260 u123 123) u128 128)⟩,⟨Z775,Z1753,(R Z2563 u58 58),Z3503⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3805,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1028,Z2057,Z2792⟩,⟨Z459,Z1232,Z2241,(R u121 Z2982 121)⟩,⟨(R Z646 u69 69),Z1555,Z2388,Z3321⟩,⟨Z803,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2593,Z3591⟩⟩,⟨⟨⟨Z288,Z3853,Z288,Z288⟩,Z1082,(R u121 Z2106 121),Z2817⟩,⟨Z485,(R (R Z1335 u89 89) u92 92),(R Z2275 u124 124),(R u121 Z3136 121)⟩,⟨Z697,(R u91 Z1591 91),(R Z2430 u103 103),Z3373⟩,⟨(R Z859 u89 89),Z1859,Z2648,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3721,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u84 Z905 84),(R u37 Z1914 37),(R u101 Z2732 101)⟩,⟨⟨(R u71 Z364 71),(R (R Z4014 u60 60) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1158 71),Z2169,(R Z2906 u128 128)⟩,⟨Z546,(R Z1496 u89 89),Z2341,Z3211⟩,⟨(R u71 Z742 71),Z1723,(R u57 Z2499 57),Z3446⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3776,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z1003 84),Z2029,Z2768⟩,⟨(R u65 Z428 65),Z1212,(R Z2221 u123 123),(R u121 Z2931 121)⟩,⟨(R Z597 u92 92),Z1541,Z2370,(R u64 Z3267 64)⟩,⟨Z788,Z1757,Z2568,Z3540⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3823,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1041,(R Z2061 u103 103),Z2796⟩,⟨Z470,(R u57 Z1253 57),Z2253,(R u57 Z3013 57)⟩,⟨Z652,Z1563,Z2401,Z3328⟩,⟨Z807,Z1825,Z2617,Z3610⟩⟩,⟨⟨⟨Z293,Z3868,Z293,Z293⟩,Z1095,(R Z2140 u58 58),(R Z2832 u39 39)⟩,⟨Z489,(R Z1339 u89 89),(R u37 Z2284 37),(R u121 Z3143 121)⟩,⟨Z701,(R u91 Z1597 91),(R u64 Z2445 64),Z3385⟩,⟨Z873,Z1867,Z2674,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3743,(R u1 Z42 1),(R u1 Z42 1)⟩,Z917,(R u101 Z1934 101),(R u101 Z2742 101)⟩,⟨⟨(R u71 Z368 71),(R (R Z4111 u60 60) u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1169 71),Z2193,(R Z2911 u128 128)⟩,⟨Z568,Z1528,Z2348,(R u64 Z3221 64)⟩,⟨(R u71 Z749 71),Z1728,(R u121 Z2523 121),Z3456⟩⟩,⟨⟨⟨Z156,Z3783,Z156,Z156⟩,(R (R u84 Z1017 84) u92 92),Z2049,Z2776⟩,⟨Z444,(R u84 Z1220 84),Z2225,(R u121 Z2940 121)⟩,⟨Z605,Z1545,Z2374,(R u64 Z3274 64)⟩,⟨Z795,(R Z1761 u97 97),Z2583,Z3564⟩⟩,⟨⟨⟨Z264,Z3829,Z264,Z264⟩,Z1058,(R u57 Z2074 57),Z2801⟩,⟨Z477,Z1302,Z2260,(R u57 Z3110 57)⟩,⟨(R Z678 u30 30),Z1581,Z2411,Z3336⟩,⟨(R u1 Z817 1),Z1840,Z2621,Z3616⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3876,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1117,Z2144,Z2839⟩,⟨Z497,(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u123 123),(R u101 Z2310 101),Z3158⟩,⟨(R u7 Z707 7),(R u64 Z1613 64),Z2468,Z3403⟩,⟨Z884,(R u37 Z1876 37),(R u84 Z2683 84),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3756,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u91 (R u84 Z948 84) 91),(R u101 Z1939 101),Z2753⟩,⟨⟨Z387,Z4146,Z387,Z387⟩,Z1182,Z2201,(R u57 Z2922 57)⟩,⟨Z576,Z1533,Z2359,Z3253⟩,⟨Z764,Z1749,(R Z2537 u97 97),Z3486⟩⟩,⟨⟨⟨Z178,Z3789,Z178,Z178⟩,(R (R u84 Z1021 84) u92 92),Z2053,Z2784⟩,⟨Z452,(R u84 Z1225 84),Z2232,(R u121 Z2978 121)⟩,⟨Z628,Z1549,Z2381,(R u64 Z3284 64)⟩,⟨Z799,Z1773,Z2589,Z3570⟩⟩,⟨⟨⟨Z284,Z3837,Z284,Z284⟩,(R Z1073 u69 69),(R u121 Z2093 121),Z2806⟩,⟨Z481,(R Z1312 u58 58),(R Z2270 u124 124),(R u57 Z3118 57)⟩,⟨Z690,(R u91 Z1586 91),Z2418,Z3351⟩,⟨(R u65 Z843 65),Z1849,(R Z2644 u123 123),Z3632⟩⟩,⟨⟨⟨Z334,Z3882,Z334,Z334⟩,Z1124,Z2154,(R Z2855 u103 103)⟩,⟨(R u91 Z522 91),Z1406,(R u101 Z2317 101),Z3194⟩,⟨(R u7 Z722 7),(R Z1627 u30 30),(R Z2484 u128 128),Z3427⟩,⟨(R u84 Z894 84),(R u101 Z1901 101),(R u84 Z2692 84),Z3708⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
