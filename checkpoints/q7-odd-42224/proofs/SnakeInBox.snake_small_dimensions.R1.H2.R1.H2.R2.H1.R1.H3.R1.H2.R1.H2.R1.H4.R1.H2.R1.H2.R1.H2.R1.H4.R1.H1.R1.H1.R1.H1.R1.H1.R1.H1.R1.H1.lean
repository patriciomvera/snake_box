import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1794878 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16644276252) (lf 155653) (lf 155653)) (lf 134152566636692) (lf 6376104027) (lf 16846250171)) (node (node (lf 29139004465157) (lf 13893173320) (lf 29139004465157) (lf 29139004465157)) (lf 2089135) (lf 53332690018337) (lf 3326211)) (node (lf 53330676293663) (lf 745551) (lf 15638257865) (lf 3522881)) (node (lf 59926672416805) (lf 46734814781461) (lf 17248919785) (lf 3359091))) (node (node (node (lf 10268844169) (lf 102266661453876) (lf 10268844169) (lf 10268844169)) (lf 33539064504349) (lf 53332555767837) (lf 9445872513899808129212)) (node (node (lf 31338296188937) (lf 15302516836) (lf 31338296188937) (lf 31338296188937)) (lf 1153027620096835744) (lf 1859683) (lf 3293455)) (node (lf 123705863905425) (lf 5167947789) (lf 109412288176133265261609002) (lf 3211601)) (node (lf 1450159) (lf 1761367) (lf 811059) (lf 3539325))) (node (node (node (lf 13825851536) (lf 109963645616186) (lf 13825851536) (lf 13825851536)) (lf 106115557187741) (lf 123709890928845) (lf 17114718431)) (node (node (lf 50031738724379) (lf 125358687682646) (lf 50031738724379) (lf 50031738724379)) (lf 125908377215173) (lf 13134550210374361710628) (lf 3522847)) (node (lf 1876133) (lf 909391) (lf 16980484331) (lf 3539287)) (node (lf 11879686289) (lf 48934106505241) (lf 16980549813) (lf 15033171975))) (node (node (node (lf 14027202705) (lf 117660629778496) (lf 14027202705) (lf 14027202705)) (lf 139100905971869) (lf 53332690001951) (lf 141304224751809)) (node (node (lf 103914654638229) (lf 139653412798566) (lf 103914654638229) (lf 103914654638229)) (lf 99135754527527676485877828) (lf 1071984270166999238) (lf 3506485)) (node (lf 1400875) (lf 15101206673) (lf 69826438324327) (lf 3506533)) (node (lf 29140480991253) (lf 136904298930389) (lf 2056315) (lf 125354526933016)))) (node (node (node (node (lf 2483134469) (lf 102266124582956) (lf 2483134469) (lf 2483134469)) (lf 1531963) (lf 14967087323) (lf 70926889607261)) (node (node (lf 117108525703317) (lf 125357748158536) (lf 117108525703317) (lf 117108525703317)) (lf 35738222010401) (lf 106389051217826615441096736) (lf 3482023)) (node (lf 53328528777233) (lf 1794253) (lf 136904835899593) (lf 3375433)) (node (lf 6936768500368374268044) (lf 12544200349672429731860) (lf 1071986469257216176) (lf 3506547))) (node (node (node (lf 109961364504713) (lf 12080242740) (lf 109961364504713) (lf 109961364504713)) (lf 68723570860061) (lf 68725718556749) (lf 70927023825007)) (node (node (lf 10330573028832560971784) (lf 16912449615) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 811075) (lf 15504023779) (lf 3375385)) (node (lf 1400997) (lf 14832771277) (lf 16846250155) (lf 3342675)) (node (lf 1450033) (lf 12618104422856315822150) (lf 2007267) (lf 3441023))) (node (node (node (lf 3288473609) (lf 117660227125306) (lf 3288473609) (lf 3288473609)) (lf 139100906021045) (lf 123709890863261) (lf 70927023841345)) (node (node (lf 10404369013426501148690) (lf 139652339056726) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 125358554316997) (lf 9003074085041039229092) (lf 3227943)) (node (lf 12148121765) (lf 1958095) (lf 16980484325) (lf 3318163)) (node (lf 11879686289) (lf 53332287234073) (lf 9298276040562678857908) (lf 85772107743256))) (node (node (node (lf 10109185075051814354963) (lf 16644571200) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 9298023808194401697948) (lf 105784551419033653416149022) (lf 17249018081)) (node (lf 121508719730829) (lf 99135754527527676485861384) (lf 130857387704518) (lf 3277113)) (node (lf 1342130966160048171) (lf 6107603027) (lf 13503584176538449985582) (lf 3424615)) (node (lf 93089501971846011145191444) (lf 136903762026649) (lf 8389615675) (lf 139648178307096)))) (node (node (node (node (lf 73735) (lf 13892943916) (lf 73735) (lf 73735)) (lf 12685107355) (lf 53332555817045) (lf 14020088513050138345532)) (node (node (lf 116558702772373) (lf 139651399532616) (lf 116558702772373) (lf 116558702772373)) (lf 11806208974138999439392) (lf 106390194929469984315408416) (lf 3383707)) (node (lf 53330676293649) (lf 128657491869900) (lf 2040041) (lf 3490121)) (node (lf 8707709974640019669132) (lf 121510599237829) (lf 1007735) (lf 3187075))) (node (node (node (lf 112711552966797) (lf 123157382692916) (lf 112711552966797) (lf 112711552966797)) (lf 35738221912093) (lf 105180088500219139439820828) (lf 14093889002893577470062)) (node (node (lf 14563877013) (lf 117661971955796) (lf 14563877013) (lf 14563877013)) (lf 55531042054213) (lf 1892579) (lf 3522841)) (node (lf 1351717) (lf 13758931085) (lf 59930565189677) (lf 3473749)) (node (lf 1369121227842879504) (lf 14967038151) (lf 1859795) (lf 10200743943))) (node (node (node (lf 5436219409) (lf 16644522042) (lf 5436219409) (lf 5436219409)) (lf 106115557138605) (lf 139103053717661) (lf 17249067261)) (node (node (lf 18143888236565) (lf 138553498501216) (lf 18143888236565) (lf 18143888236565)) (lf 127008023060679) (lf 9003074085041038983332) (lf 3211569)) (node (lf 161631296610310) (lf 12396576851988690042896) (lf 16980484269) (lf 3440993)) (node (lf 12953460881) (lf 119311441764505) (lf 141303956283609) (lf 105563317338136))) (node (node (node (lf 29139004465171) (lf 647235) (lf 29139004465171) (lf 29139004465171)) (lf 12953542831) (lf 140202833862871) (lf 9482770506747171569856)) (node (lf 2214846491) (lf 128107668906181) (lf 136904835916005) (lf 3440955)) (node (lf 129205167038635) (lf 6107586579) (lf 16040911023) (lf 3441003)) (node (lf 11363464594523139899412) (lf 136903761928345) (lf 8255266875) (lf 105563585773596)))) (node (node (node (node (lf 40133852209157) (lf 125355869110316) (lf 40133852209157) (lf 40133852209157)) (lf 35738222026797) (lf 51133398294557) (lf 139104127525053)) (node (node (lf 1253401) (lf 14362992726) (lf 1253401) (lf 1253401)) (lf 11806492703664302850080) (lf 9445746397716005191840) (lf 3162383)) (node (lf 106113677893777) (lf 7315529805) (lf 7449976939) (lf 3260747)) (node (lf 3288719399) (lf 9003002018649834406036) (lf 1007715) (lf 3416479))) (node (node (node (lf 647199) (lf 138550545711156) (lf 647199) (lf 647199)) (lf 68723570810925) (lf 123709890977949) (lf 14093884496544902529118)) (node (node (lf 1269787) (lf 16644735060) (lf 1269787) (lf 1269787)) (lf 55531042021381) (lf 59930162520101) (lf 3391773)) (node (lf 55528894275589) (lf 8707854109071898083468) (lf 59930162339885) (lf 3408215)) (node (lf 106114751783085) (lf 48934106603593) (lf 16712114389) (lf 13422362631))) (node (node (node (lf 11879456905) (lf 109964048269376) (lf 11879456905) (lf 11879456905)) (lf 139101174472877) (lf 53332690034775) (lf 141304358969537)) (node (node (lf 85837127663781805736280084) (lf 138553766936676) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1646665) (lf 108203214782563847118798886) (lf 3375413)) (node (lf 127555161325704) (lf 14027432081) (lf 130307497500845) (lf 3375461)) (node (lf 1482805) (lf 136903762043081) (lf 140754200461528) (lf 13892780056))) (node (node (node (lf 46731190542357) (lf 2031683) (lf 46731190542357) (lf 46731190542357)) (lf 17114341551) (lf 1144037465621446862) (lf 3227907)) (node (lf 1318945) (lf 8560262138234951729288) (lf 15638257865) (lf 3408193)) (node (lf 26941055131661) (lf 14698602707) (lf 16040960233) (lf 3285391)) (node (lf 134702322458773) (lf 9150562459341049888920) (lf 16980598971) (lf 117658213859356))))) (node (node (node (node (node (lf 1161964988953313284) (lf 138548935098396) (lf 1161964988953313284) (lf 1161964988953313284)) (lf 1098981675319459988) (lf 6241869907) (lf 16846119099)) (node (node (lf 46732801187861) (lf 116561655005256) (lf 46732801187861) (lf 46732801187861)) (lf 139650863153326) (lf 53332689952801) (lf 3350935)) (node (lf 35736342732825) (lf 876623) (lf 16712016101) (lf 3547567)) (node (lf 59926672416781) (lf 48933972254741) (lf 17248919729) (lf 3391859))) (node (node (node (lf 110511187435657) (lf 105565196386356) (lf 110511187435657) (lf 110511187435657)) (lf 68723570860085) (lf 68725987057741) (lf 9335178535360133824700)) (node (node (lf 10330428900450345582600) (lf 15436734566) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 565315) (lf 6913040483) (lf 3326223)) (node (lf 123708011454609) (lf 7315628109) (lf 16040960235) (lf 3244369)) (node (lf 16040468655) (lf 103367511432038939215151174) (lf 679987) (lf 3359103))) (node (node (node (lf 1187857) (lf 12482895930) (lf 1187857) (lf 1187857)) (lf 139101174472891) (lf 139103322218709) (lf 1153061709118554334)) (node (node (lf 50029859659795) (lf 126458199326806) (lf 50029859659795) (lf 50029859659795)) (lf 125908377247941) (lf 13134568224772871192612) (lf 3178785)) (node (lf 12148121765) (lf 1712335) (lf 15906726061) (lf 3277149)) (node (lf 1450157) (lf 53332287332425) (lf 16443547861) (lf 2031623))) (node (node (node (lf 7674638256168252833928) (lf 123158187999296) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 139100905906333) (lf 69825498701855) (lf 17249050849)) (node (node (lf 121508719763613) (lf 16913465468) (lf 121508719763613) (lf 121508719763613)) (lf 99135164195684672269221896) (lf 130857454854370) (lf 3522869)) (node (lf 32438747504683) (lf 8265082710607389065360) (lf 69826438324271) (lf 3539301)) (node (lf 33538930286629) (lf 123709622493337) (lf 8523849851) (lf 126454038577176)))) (node (node (node (node (lf 4630618117) (lf 105564659515436) (lf 4630618117) (lf 4630618117)) (lf 11585104750433446281258) (lf 16846151899) (lf 14020102025499227553884)) (node (node (lf 117110136316053) (lf 126457259802696) (lf 117110136316053) (lf 117110136316053)) (lf 35738221944865) (lf 106390194929471084095537184) (lf 3514795)) (node (lf 53330676293661) (lf 1925325) (lf 16712016101) (lf 3408201)) (node (lf 8707709976289488486564) (lf 12544182333624451366932) (lf 1153052362329948336) (lf 3539315))) (node (node (node (lf 1155085) (lf 13893009460) (lf 1155085) (lf 1155085)) (lf 35738221977645) (lf 51132995575837) (lf 70927023824991)) (node (node (lf 10330573028833030774792) (lf 16913129596) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 1613893) (lf 15772459235) (lf 3408153)) (node (lf 1859749) (lf 15906513101) (lf 9224444023324234498218) (lf 3375445)) (node (lf 35737416622125) (lf 122610110881991) (lf 2007251) (lf 3473791))) (node (node (node (lf 5435957257) (lf 123157785346106) (lf 5435957257) (lf 5435957257)) (lf 103916399599773) (lf 139103322218653) (lf 70927023611969)) (node (node (lf 120409073885339) (lf 125359358771296) (lf 120409073885339) (lf 120409073885339)) (lf 1630279) (lf 8707908163813707907236) (lf 3260711)) (node (lf 15369347237) (lf 1712209) (lf 15906676941) (lf 3342687)) (node (lf 12953460881) (lf 123709622509781) (lf 8523800679) (lf 94568200896536))) (node (node (node (lf 1220629) (lf 138551351017536) (lf 1220629) (lf 1220629)) (lf 9298023808194401632412) (lf 105785658223678075989245982) (lf 17249018049)) (node (lf 8117414157133615939732) (lf 110514274869385) (lf 1908841) (lf 3309881)) (node (lf 11745468587) (lf 5704933395) (lf 16040943847) (lf 3457383)) (node (lf 11363464596172608782372) (lf 136904298930377) (lf 8523833451) (lf 94568469331996)))) (node (node (node (node (lf 319495) (lf 116559775957036) (lf 319495) (lf 319495)) (lf 1126003273486385306) (lf 68725987057755) (lf 14020102025498287898684)) (node (node (lf 116560313417877) (lf 14227767375) (lf 116560313417877) (lf 116560313417877)) (lf 11806492703664571351088) (lf 123709890961617) (lf 3178761)) (node (lf 87046200935750735069642768) (lf 1679437) (lf 1908937) (lf 3162443)) (node (lf 8707709976289488437388) (lf 119311307415701) (lf 974947) (lf 3219847))) (node (node (node (lf 112160656195725) (lf 125356405981236) (lf 112160656195725) (lf 112160656195725)) (lf 68723839311917) (lf 105181121531399715726917660) (lf 14093889002893577470046)) (node (node (lf 14563877001) (lf 123159530176596) (lf 14563877001) (lf 14563877001)) (lf 46734143692805) (lf 1925347) (lf 3244315)) (node (lf 29140078338053) (lf 15906611405) (lf 68726792478765) (lf 3490133)) (node (lf 1369129474381430800) (lf 999917878962176198) (lf 137455329886418) (lf 12080021511))) (node (node (node (lf 9731940489) (lf 138550948364346) (lf 9731940489) (lf 9731940489)) (lf 106115557138589) (lf 139103053652125) (lf 141304359002337)) (node (node (lf 51129237069845) (lf 139653010145376) (lf 51129237069845) (lf 51129237069845)) (lf 117661570236615) (lf 1892455) (lf 3244337)) (node (lf 11879620745) (lf 12396644407632502292496) (lf 15906480301) (lf 3490145)) (node (lf 3959857203) (lf 123709622509769) (lf 136905641238745) (lf 10201096216))) (node (node (node (lf 46732801122323) (lf 14227767363) (lf 46732801122323) (lf 46732801122323)) (lf 17114341563) (lf 140202699612375) (lf 3162371)) (node (lf 6375612447) (lf 128107668971721) (lf 128108608659657) (lf 3522875)) (node (lf 15772115115) (lf 102157552558725185994768402) (lf 17114718383) (lf 3506539)) (node (lf 11363464596172608667668) (lf 9150593986187843240136) (lf 17114833147) (lf 109961632350236)))) (node (node (node (node (lf 40133852274697) (lf 16644407340) (lf 40133852274697) (lf 40133852274697)) (lf 35738222026781) (lf 68725718605853) (lf 9445872513900345131228)) (node (node (lf 31338296188949) (lf 15033172047) (lf 31338296188949) (lf 31338296188949)) (lf 96718788228420168508112928) (lf 9445746397716005126304) (lf 3211535)) (node (lf 123705863938193) (lf 5436448781) (lf 7315742819) (lf 3293515)) (node (lf 7449485359) (lf 9002984002601856041108) (lf 1007699) (lf 3441021))) (node (node (node (lf 647215) (lf 139650057355316) (lf 647215) (lf 647215)) (lf 68723570810909) (lf 139103053766869) (lf 17249067259)) (node (node (lf 17044376608787) (lf 138552693194836) (lf 17044376608787) (lf 17044376608787)) (lf 97926681079912863791333380) (lf 59930162274341) (lf 3440925)) (node (lf 1315106069726666756) (lf 663631) (lf 68726792233005) (lf 3424599)) (node (lf 12953460911) (lf 48934106603545) (lf 16712114357) (lf 647175))) (node (node (node (lf 14026940553) (lf 12885549120) (lf 14026940553) (lf 14026940553)) (lf 139101174472861) (lf 69825498701915) (lf 17249067233)) (node (node (lf 85837127663781805736230924) (lf 139653278580836) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 44535120453701) (lf 108203214755541699262988326) (lf 3391797)) (node (lf 15570600072) (lf 15101206729) (lf 139104127393965) (lf 3391845)) (node (lf 33538930286643) (lf 119311441666201) (lf 136905574121688) (lf 116558433779736))) (node (node (node (lf 29138736029701) (lf 16912449603) (lf 29138736029701) (lf 29138736029701)) (lf 1532079) (lf 1144036915530088654) (lf 3252619)) (node (lf 18144022470681) (lf 8560262142083443769480) (lf 1908967) (lf 3440961)) (node (lf 59926672416811) (lf 1744981) (lf 17248936173) (lf 3309935)) (node (lf 103366241058964) (lf 9150593986187843141784) (lf 17114816747) (lf 123155772080156))))) (node (node (node (node (node (lf 2483101701) (lf 139648446742556) (lf 2483101701) (lf 2483101701)) (lf 35737953542169) (lf 6241869851) (lf 2072701)) (node (node (lf 46732801122309) (lf 117661166649416) (lf 46732801122309) (lf 46732801122309)) (lf 1581121) (lf 70925010329633) (lf 3416479)) (node (lf 53328528777241) (lf 12175328519692063703106) (lf 15638241481) (lf 3178821)) (node (lf 103915460010125) (lf 51132995510293) (lf 1153052362330144976) (lf 3424627))) (node (node (node (lf 13490069641) (lf 12080144436) (lf 13490069641) (lf 13490069641)) (lf 33539064438813) (lf 53332555702301) (lf 9445872510601273245884)) (node (node (lf 10330573015638421438472) (lf 2031695) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 581699) (lf 7181475939) (lf 3391763)) (node (lf 864779649611399312) (lf 7315496973) (lf 16040943843) (lf 3260753)) (node (lf 1433771) (lf 12618104422856315822162) (lf 13651140118577370775602) (lf 3383707))) (node (node (node (lf 3288473613) (lf 13893058618) (lf 3288473613) (lf 3288473613)) (lf 103916399665325) (lf 123709890928797) (lf 2105473)) (node (node (lf 50031738740763) (lf 16644751446) (lf 50031738740763) (lf 50031738740763)) (lf 116561924391109) (lf 130307766132933) (lf 3178789)) (node (lf 15369347237) (lf 1695943) (lf 139104127639781) (lf 3211615)) (node (lf 106114751766673) (lf 53332287332377) (lf 16443547829) (lf 16912449543))) (node (node (node (lf 1812111379) (lf 125357211287616) (lf 1812111379) (lf 1812111379)) (lf 7084401006900703232156) (lf 69825364451415) (lf 17249050817)) (node (node (lf 121506572181645) (lf 17047683198) (lf 121506572181645) (lf 121506572181645)) (lf 99135754527523827993837576) (lf 127558852821190) (lf 3178809)) (node (lf 58827831877675) (lf 1728595) (lf 69826438291503) (lf 3359079)) (node (lf 33538930286613) (lf 136903762026697) (lf 8389615723) (lf 16644243480)))) (node (node (node (node (lf 4630814725) (lf 109962706092076) (lf 4630814725) (lf 4630814725)) (lf 11585104750433446281242) (lf 9224371956933029675162) (lf 14020102025499227553852)) (node (node (lf 117110136348821) (lf 16644636744) (lf 117110136348821) (lf 117110136348821)) (lf 35737953509409) (lf 106390194929471084095471648) (lf 3522821)) (node (lf 35736342700049) (lf 1925327) (lf 15638241481) (lf 3424585)) (node (lf 8707655931444491223180) (lf 12544200348022960848916) (lf 1153052362061512880) (lf 3252619))) (node (node (node (lf 24740957888517) (lf 116560312827956) (lf 24740957888517) (lf 24740957888517)) (lf 35738221977629) (lf 68725718556701) (lf 70927023726687)) (node (node (lf 84628054252200188107194376) (lf 17046683727) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 46734412161093) (lf 1876195) (lf 3424537)) (node (lf 1859755) (lf 14832738501) (lf 1941613) (lf 3391829)) (node (lf 35737416605713) (lf 14564384967) (lf 2056419) (lf 3506559))) (node (node (node (lf 3288604689) (lf 125356808634426) (lf 3288604689) (lf 3288604689)) (lf 139100906021037) (lf 139103053717709) (lf 70926889394241)) (node (node (lf 12483526811) (lf 126458870415456) (lf 12483526811) (lf 12483526811)) (lf 56630687899719) (lf 9003056068993060733092) (lf 3309867)) (node (lf 15369412773) (lf 53331750395977) (lf 15906676909) (lf 3375457)) (node (lf 1581233) (lf 119311441764553) (lf 8523800663) (lf 98966247473176))) (node (node (node (lf 29138736029715) (lf 139650862661696) (lf 29138736029715) (lf 29138736029715)) (lf 9298010295745849426076) (lf 123710025195735) (lf 141303956119745)) (node (lf 8117414157133615939724) (lf 114912455614601) (lf 57731273498697) (lf 3359035)) (node (lf 12550774955) (lf 6107619411) (lf 17114718443) (lf 3506535)) (node (lf 11363464596172608782356) (lf 123709622395033) (lf 8523833435) (lf 98966515908636)))) (node (node (node (node (lf 581639) (lf 117659287601196) (lf 581639) (lf 581639)) (lf 1548349) (lf 53332555816989) (lf 141304224768237)) (node (node (lf 1761433) (lf 14228774996) (lf 1761433) (lf 1761433)) (lf 11806492703664571351072) (lf 9445746397716005191888) (lf 3211529)) (node (lf 88521223381137) (lf 5436448837) (lf 16712016073) (lf 3195211)) (node (lf 1433647) (lf 9003002018649834406084) (lf 974931) (lf 3375485))) (node (node (node (lf 112161730035853) (lf 126455917625396) (lf 112161730035853) (lf 112161730035853)) (lf 68723839311901) (lf 123709890978005) (lf 14093889002893577404510)) (node (node (lf 119307280490633) (lf 125358553464916) (lf 119307280490633) (lf 119307280490633)) (lf 55530236715013) (lf 1876069) (lf 3277083)) (node (lf 55528894341157) (lf 14832738445) (lf 68726792429645) (lf 3539285)) (node (lf 1369129474381414416) (lf 1777753) (lf 16980582645) (lf 12482723847))) (node (node (node (lf 10805715085) (lf 139650460008506) (lf 10805715085) (lf 10805715085)) (lf 139101174472885) (lf 8265136760400524181660) (lf 17249067257)) (node (node (lf 51129505521685) (lf 126459138850916) (lf 51129505521685) (lf 51129505521685)) (lf 126457663258823) (lf 61029942616135) (lf 3309873)) (node (lf 11812503688) (lf 14027432137) (lf 139104127590605) (lf 3514795)) (node (lf 3557187603) (lf 136904298930391) (lf 1153058410180968664) (lf 109961363914776))) (node (node (node (lf 15944596496389) (lf 14362001475) (lf 15944596496389) (lf 15944596496389)) (lf 1581231) (lf 1008928926708973774) (lf 3187075)) (node (lf 6375596059) (lf 119311039013001) (lf 15638257893) (lf 3350935)) (node (lf 1053944579064430763) (lf 14430150867) (lf 140203773452463) (lf 3178861)) (node (lf 103915996881045) (lf 8265118743802991411352) (lf 16980599019) (lf 10469629980)))) (node (node (node (node (lf 9739988966106397196292) (lf 138550008840236) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 68723839311931) (lf 53332555767885) (lf 9445872513900345131196)) (node (node (lf 48930482233365) (lf 15034081376) (lf 48930482233365) (lf 48930482233365)) (lf 12953559201) (lf 9445746397715736690848) (lf 3244303)) (node (lf 123708011454621) (lf 6241755205) (lf 7315742763) (lf 3342667)) (node (lf 7449468971) (lf 9003002017000365523092) (lf 1007667) (lf 3473789))) (node (node (node (lf 9961593105864873607174) (lf 105565599039546) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 68723570745373) (lf 121510733455517) (lf 17249067247)) (node (node (lf 32437673631771) (lf 139652204838996) (lf 32437673631771) (lf 32437673631771)) (lf 117111747322053) (lf 13134568226422340206660) (lf 3490077)) (node (lf 1417381) (lf 647239) (lf 13429720636300764741676) (lf 3473751)) (node (lf 1450159) (lf 53332287348809) (lf 16980549861) (lf 14227767303))) (node (node (node (lf 11879587985) (lf 13893107776) (lf 11879587985) (lf 11879587985)) (lf 103915996946589) (lf 53332690034719) (lf 17249050873)) (node (node (lf 103914654638235) (lf 16644882534) (lf 103914654638235) (lf 103914654638235)) (lf 44535120453641) (lf 108203214782563297027211302) (lf 3424565)) (node (lf 15570698376) (lf 123709085524113) (lf 9298226494919463764140) (lf 3424613)) (node (lf 31339638579237) (lf 136903762043033) (lf 140754200363224) (lf 117657945423896))) (node (node (node (lf 46730922074117) (lf 17046683715) (lf 46730922074117) (lf 46730922074117)) (lf 2089147) (lf 1843297) (lf 3285391)) (node (lf 35736342749213) (lf 8560262142083443753096) (lf 136904835915977) (lf 3473729)) (node (lf 59926403964965) (lf 48933972369477) (lf 16040960209) (lf 3342703)) (node (lf 134153036538020) (lf 9150593986187708924056) (lf 17114816731) (lf 125354795368476))))) (node (node (node (node (node (lf 4630585349) (lf 98967589650476) (lf 4630585349) (lf 4630585349)) (lf 171527639564312) (lf 6376087579) (lf 70926889607277)) (node (node (lf 99516339658901) (lf 123158724870216) (lf 99516339658901) (lf 99516339658901)) (lf 35738222010417) (lf 106390194929471084095537232) (lf 3449251)) (node (lf 35736342732817) (lf 1695949) (lf 1908965) (lf 3227975)) (node (lf 130304812884133) (lf 12544200349672429731908) (lf 1153052362330144944) (lf 3473779))) (node (node (node (lf 13490135177) (lf 109963242962996) (lf 13490135177) (lf 13490135177)) (lf 68723570860077) (lf 68725987057693) (lf 2089087)) (node (node (lf 10330573028833030774804) (lf 2031823) (lf 10330573028833030774804) (lf 10330573028833030774804)) (lf 680003) (lf 7181492323) (lf 3490067)) (node (lf 1008911880453062808) (lf 14027432133) (lf 16040943787) (lf 3342673)) (node (lf 1958063) (lf 12618104419557713788998) (lf 2056437) (lf 3408255))) (node (node (node (lf 5435957261) (lf 116560715481146) (lf 5435957261) (lf 5435957261)) (lf 103916399665309) (lf 139103322218701) (lf 70927023841377)) (node (node (lf 10404368998033204142098) (lf 138552827412566) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 125358017413317) (lf 9003074085041039229124) (lf 3211559)) (node (lf 15369412773) (lf 1827023) (lf 139104127639725) (lf 3277151)) (node (lf 12953460909) (lf 48933972287513) (lf 16443416757) (lf 17046683655))) (node (node (node (lf 3422724115) (lf 126456722931776) (lf 3422724115) (lf 3422724115)) (lf 9298023808194401697964) (lf 69825364418591) (lf 141304224555201)) (node (node (lf 121508719730837) (lf 139654889193596) (lf 121508719730837) (lf 121508719730837)) (lf 99135754527527676485877768) (lf 130857454854342) (lf 3211577)) (node (lf 58827831894059) (lf 5839167571) (lf 13503516619794991923246) (lf 3408231)) (node (lf 31339638464533) (lf 119311307448473) (lf 8389615707) (lf 138548666662936)))) (node (node (node (node (lf 78582687194285503361908741) (lf 11543371820) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 12685107371) (lf 1810525) (lf 14020102025499227422780)) (node (node (lf 98966516727957) (lf 138551887888456) (lf 98966516727957) (lf 98966516727957)) (lf 70922862534705) (lf 106390194929471083827036192) (lf 3547567)) (node (lf 53330676293657) (lf 1925339) (lf 16712016073) (lf 3457353)) (node (lf 8707709976289488486540) (lf 12544200349672429617172) (lf 1153051262549885104) (lf 3449251))) (node (node (node (lf 95118293082253) (lf 117659824472116) (lf 95118293082253) (lf 95118293082253)) (lf 68723839311925) (lf 68725718491165) (lf 115457138711704186634747998)) (node (node (lf 10268876937) (lf 17047347326) (lf 10268876937) (lf 10268876937)) (lf 55530505183301) (lf 15772475619) (lf 3490073)) (node (lf 15167996068) (lf 15906480325) (lf 68726792478821) (lf 3424597)) (node (lf 1369129474381430828) (lf 14430134471) (lf 2056403) (lf 3539327))) (node (node (node (lf 5436088337) (lf 126456320278586) (lf 5436088337) (lf 5436088337)) (lf 139100906021021) (lf 121510330736797) (lf 141304359002361)) (node (node (lf 1286173) (lf 16644833376) (lf 1286173) (lf 1286173)) (lf 98531217785703672605851654) (lf 9003074083391570215076) (lf 3178801)) (node (lf 125906229502117) (lf 53331750363153) (lf 16980484301) (lf 3408225)) (node (lf 1450129) (lf 136903762043093) (lf 7986798679) (lf 102264782405656))) (node (node (node (lf 46730922074131) (lf 13422362691) (lf 46730922074131) (lf 46730922074131)) (lf 1581243) (lf 140202833862875) (lf 17248821441)) (node (lf 8117414157133615890572) (lf 119310502125705) (lf 15638257893) (lf 3391803)) (node (lf 15772000427) (lf 5839151123) (lf 17114718439) (lf 3539303)) (node (lf 11363446580124630417428) (lf 136904298930329) (lf 8523833403) (lf 102265050841116)))) (node (node (node (node (lf 1122313) (lf 123156845821996) (lf 1122313) (lf 1122313)) (lf 35738222026805) (lf 68725718605909) (lf 139104664527037)) (node (node (lf 1753240) (lf 14362001487) (lf 1753240) (lf 1753240)) (lf 11806492703664571285536) (lf 8302034753247350751392) (lf 3227913)) (node (lf 123705863938201) (lf 6241787981) (lf 1925227) (lf 3244363)) (node (lf 3288719403) (lf 8117540287063797563540) (lf 974899) (lf 3391869))) (node (node (node (lf 647185) (lf 16644472884) (lf 647185) (lf 647185)) (lf 33538661785629) (lf 139103322218715) (lf 14093889002893308969054)) (node (node (lf 972865490711117960) (lf 126458065109076) (lf 972865490711117960) (lf 972865490711117960)) (lf 55531042086981) (lf 57731139264581) (lf 3326235)) (node (lf 55528357404677) (lf 15906480269) (lf 68726792429613) (lf 3359063)) (node (lf 11879702701) (lf 53332287348821) (lf 16712114405) (lf 12885426183))) (node (node (node (lf 10805715081) (lf 12885450816) (lf 10805715081) (lf 10805715081)) (lf 106115557073053) (lf 1826911) (lf 141304358969569)) (node (node (lf 51131384602653) (lf 16644866148) (lf 51131384602653) (lf 51131384602653)) (lf 126458200178887) (lf 108203214782563847118798918) (lf 3326257)) (node (lf 15570698404) (lf 15101206733) (lf 139104127590573) (lf 3539297)) (node (lf 3959840787) (lf 123709622509721) (lf 140754200461544) (lf 10201194520))) (node (node (node (lf 29139004497941) (lf 15033172035) (lf 29139004497941) (lf 29139004497941)) (lf 2089153) (lf 1144037465621479630) (lf 3195139)) (node (lf 1288081172622204954) (lf 8560226109437932765320) (lf 16712016103) (lf 3375425)) (node (lf 1417261) (lf 14698586323) (lf 9372022478413690945710) (lf 3211631)) (node (lf 134702859460757) (lf 9150593986187843240088) (lf 16980599003) (lf 116558702215196)))) (node (node (node (node (lf 9740205138888510980100) (lf 139649520484396) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 33539064504365) (lf 68725987057749) (lf 9445872513900345000124)) (node (node (lf 31337759285257) (lf 15301640271) (lf 31337759285257) (lf 31337759285257)) (lf 17248559293) (lf 9445746396616225063072) (lf 3260687)) (node (lf 106113677861009) (lf 7315497029) (lf 7449960491) (lf 3178833)) (node (lf 7449468967) (lf 9003002018649834291348) (lf 811091) (lf 3506557))) (node (node (node (lf 1433745) (lf 12482797626) (lf 1433745) (lf 1433745)) (lf 106115557187757) (lf 139103053766813) (lf 17114816751)) (node (node (lf 32437539397651) (lf 123159664394326) (lf 32437539397651) (lf 32437539397651)) (lf 125907840344261) (lf 13134568226422340206628) (lf 3522845)) (node (lf 1482917) (lf 778319) (lf 15906726117) (lf 3490135)) (node (lf 12953460909) (lf 53332287348761) (lf 16980549845) (lf 14362001415))) (node (node (node (lf 14027071633) (lf 116561118134336) (lf 14027071633) (lf 14027071633)) (lf 139100905971885) (lf 69825498701911) (lf 141304224751841)) (node (node (lf 103914386186381) (lf 138553901154406) (lf 103914386186381) (lf 103914386186381)) (lf 44535120437257) (lf 131407143526599) (lf 3473717)) (node (lf 127555161325704) (lf 14027399313) (lf 1957999) (lf 3457381)) (node (lf 31339638579221) (lf 123709622493385) (lf 1153058410180968664) (lf 123155503644696))) (node (node (node (lf 46732801155093) (lf 13422420040) (lf 46732801155093) (lf 46732801155093)) (lf 17114292399) (lf 53332690051153) (lf 3293443)) (node (lf 35736342749209) (lf 647245) (lf 16712016103) (lf 3506497)) (node (lf 26941055082509) (lf 48933972369429) (lf 17248936113) (lf 3482023)) (node (lf 134153036538004) (lf 1794139) (lf 17114816699) (lf 126454307012636))))))
set_option maxRecDepth 524288 in
private def p1794878 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20ec4728a8d03a607b4370868b0e661b7434386bb153a236c55388d31206176417983ef0fd12aa628885d4954f169c2108aa11122143c2ea83b507b22a641c44aa187862a82552c357093d0bce2d385d90bae0ed417988d307d60f5444888c915470ac44d542f3876a1084082838f01b60aac158802b06720bcc4484aa185620e3a546c217151a19844364a9f8cba175a54ec5f311ca19742f988e50b4e264254dc3dd0bb12a661b388c8952f0fbc2ec4a9584b219843104a938a1a1322548c07f0715291609a8a4509792a3e2d684e4951b22bc10a8221043e201440f88ed0ab61892545c2c3099d1c663a1867d860a19f438c4a898eaa1aba543c5bd0b5a12ac481861a922324443564a858282055a4fac9f50c19250e12b894305412a0e27a8156950317342f1845f083e18cc4f9860e94ff12fc2cc860c94fb27fc30e832d140129ee2db850314f319ac2eb4a778c9a043c4bd860c94eb01fc0f947378f4a1cda539c23903d529c612a861e94df13cc4c54a6d8b7a152430d44af8ad612bc2704a6b88da0de41d947a38f461e9436c4a698956131a533c2d114cb12c42724a638ade138a530c5130b1d074615e8394837707440dd4a5f8a82296a52ec35f0081296e2a7831094b301740d180408ceb19d4389830494af074c10b81ea94ab0b5c28082d294a7178c3064a518f1e1e6a4ffc6210c3e15042a789fe949f0d9c1d24a4d85ca012c170463780fe0f1c0f685a3071518d631b85910c69292e2f7820a9493165c2ce8632948f1304522c90b03d5290e2b981bd0b19290620f89c8947f068c0ae4a3d8c1e24ac14b49c9939207c42ce85a30c1e0e3451dc79b0e5f1e3c39749c98dba1b84343868b0f361ccc4e446218c42169c3124a398b3a183a51bc2c1098d28d61b48417071928ce2e388e8946316b43114a2f829a1f82101c13f040528b625684c894571c541824a298b8223a235ec68b0d79289e327861e944b08644294a238b8209844744a21839a0a8213fc27f0081287e37181f0943b04f4097421382da084a50dc4510b7e0dd41cc427184e2010250cc45f0c6506de0db8040942f17044714a158a221772509c24f0c3d284613d8040941f14544f44a0d8a1e1752505c5b10731281e2e38a06941316ec4744a07811a2452502c9db0591280e09f81fa940317d44ffc5f7062127f62df845104b6187a4d9c50d136527ee1ad83ed093d27e628a89f78cd617724fac63313e725b43ca49f192b20e2a4f7c5b50c9e17524f6c22f0fcd27ae115822f103927a61f885dc93cf12a426346b98f321ae24f2c29b13c7268c0f949e18a5a16224efc549099127760e185510b1d276e197832d0c35177e1f785de93b317cc30d49d78b6e176a4eac5b50bb5274e2e0825f11d127462e3808b1229273e2f185370c1927362f4860e9397070c0af49c9871a271e2cd860e938b04fc41b49c3802e05723cec77f0f39177e2da85de866f242c26040338312062c19b8032938304f40aa499b8b6a266a4dfc75f0efe1cc24dec7550f3d26ee0de80409367170c4d949b987e2266a35fc68f0d7d262e2e182c1131506ee0dd80408eb71e643ad49b78a1a26d60a0815a93670b042568141099926c60dd815c935f154430e42f985f60be419382c8935b1a1c3a849ab86ce0e2a4d4c23b085a18424d3c4a30fc525d64ba872c934b070c0e6880a934314242ed41e9845a26840f489a391ee1be24d0c22d0521267e1b385a4933b0d6c17d45df8cbe177a4cdc6610bbd0f9e1f883e71171266644a8040932f0d6c24f475d8f1e1d724cac1cd02b9264e45988bd0cae22e21edc3f107b62312365c7790d9525962a289649323142c2eb498f8c5e26364b6874c931712b42664989879e17624c3c3a1012d261601e83050d361e4c38a4983888a0e624c0c4510c3d25fe221839892fb13c42eb497b92560a6a3a9c7550ea525e61f485da92ef122c3cbc79712eb1e643a74973828e07f24b0c9610f4525c628584c892df1084085848a92db1e943d147698ed21e3c3d4496b88be122a4b4c7a912cf1e3c39d49658aaa0c424b1c3770b6525863d286f68dc71a3c371495f86ea0eca36dc6db12bb1e64355495b8b4a183c3c087a50f29256649b86e092af12b44a9c4cd12a613224aac42d0c1d254e19782c492a30484020494f8f0216924a6c03d003e1a643c886929297023410146a3805e064a341c03d0d061a8a4a4c4270915251e11c8945826a07aa4a1c119008125060918040927f140c2db854d099124f60e7802102b924ee1ee8884927323f43cd49378d161cca49ac5bb122524ce0e981ec831f14442c74129832604a40c74931821e24b2497c92b052924b614a860f12571be4494c7990f2d249e2dc8912924b0fa42dc85d892470534100492186c2126a48fc13f02a92476066840c92371d643b2c7a50ec924660a68507039e057c48bc05b0b1d245609f8200922714442eb49118f1e1bea487c003007a19dc3c9869a8cf7000c33cc67b0cf1243625f890b8dbe24263bf875e8e031a3c380490784ee09f413249058f321cb2481c437088e0c42480c003060a19e43c6871691ff110c30d48fd8d0e1b7247dc5e90c1923e61b081cf0b1923de3cc86da91eb05240fe48f382360102478c4fb02b923be420884d108e0ac41c348ed887e114c18848eb85820e52474c13f03f9) (q (ReplayFast.packedGroup 6 0x1e3438347038f2628aa33bc7930ced1a363c8868c81ef1c0c07b400f8e06003a352c78f0d491c363c7870c8d431e6435046998f321a62377c7990ddd01a63aa80688e531d5439f47118eaa1c4238dc77f0ed51c3e3bf870e8b4b1e1c2d246c18f121692353c78b0b491a963c285a48d431e0c2d245218ee2148234ec7730a410dce3948372860b1c6c18240f78d8203da034c6a700d11a663528068807b1a8401e468d8d3200f233fc69d0079003e346800e800719fc00146818d02000a16dc3bd05b52cae4de8b2a8e2b0d0438a4ad185522b424a6c01112992a562208a949503191c5404b098a262c2256cc37715b10546009815086e70a9c1b94569868215a21a8c33b06a10aee15182ba8acf0d042b3446b867e11aa234c33f08d1007e008801e803b004400e42cf802a0b3a1a9c33b06a52d8e2dd85d692f316e44bc4b0b89f62c2a589c34916252b363348acc94b30d2452c4b618b7226221b1c34306c511de1a3847688f70d1c23d4475868e11d223cc34708f115de1a4857692fb16dc4be4b5f9596183a5aec47109312d6e16884e08d3f1a7c01e4b43885a2d0a33bc67700051e9637787990f4d1bce10687030de51bb63d286ec96b301744dd4b45968a21923bac4ad025d1c4e01081548a7b0c1438987910eea14f24a7c47106b60f4c24a46b38f4a253a0dbc1c9036d05be0b7812e8cf3031c00186790d651c5618285670e2a1e4c3bb449787da0d6c24b4b2396460cd401a4ac5958a07b25abc60f16ab24e40f94b539582183a295c5b10b5e14aa5a8c3290666162a5a7c54d09952d3611d82230fdd2d2e3d281610dda082a5a4c46708ca2612361c6c300790b6e24382db07451b0e34c87910d852d1e2a68b458296132a5a1c23b01062c625a0c5e30c1d1a7e3bc869e967f212c42a845f10912cf62a9858a9677178c3194b3989f215bc2c64b378ada2cd62a1858a9667166c3054b3182ca082a597c36707112cb61a4834509cd1b762f186dc932b144c0138994965716342c783330a460c42049c093016d2ca62af8630964f09d40204b2585020102591c02100c52c5658a84c2937b0d241a1858c8e671ccc4de861289a3183c2cd8386899713442d484ca96430d9c1d345758aea138a58fc4a909c12c7628284c69637165c2ca8aee96331b740f64b178ade190a528c4a915e91b7636e8a510c1d2c5615582fc962712a425585769623168c0ef838a831304f40b68188961f16a4586c13d02da04ba585c5a90ae2138a584c1cf160f00940ae4b0583a6088c0f84b038b521392580c36d08b20e8a57fc79b0c152bf62f186470c6519ce3c8867300052bee31e84e295f303e424846978f1a1a5a57bc3f10a2a009c17e4af58ade1382579c4b10b6526b617083a30e6e1c2239dc9ad0e752bc6296858e94830ac45204aef83da2bb64ac838893ab14444ea4aeb827e17041004ae98b7e11441cec39d072e0dd41fd4ae78bd22b96213860e95c708bc436471d8e3a0c1236dc6db01452b860568adf8db607b256ec1d3042e07b256dc5150bb52b6621d840c95af2b3c51dca3b0c1d0e7e11189cc872f0e5c2d5839e95ab1d7c25f4ad386ce0ee4158838b137e12f2568c4a712012b3e20f8388959b143c1f585dc9597166c1c449738b8a25ca499c22312652b2610281f28d0b0ac43424ac784ba07f2562c5a307112b0e3088ac194760e2255fc66d157b0f542ec4abb8cd6244a55cc2cd09b506e60e281b900812ade08284908f3b182c3afc79d0ebd1abe4de86ae8d5b1e3c3564ab581c2023a358c4fb09c91a3e34786b0955717cc472851115552ace102886c8d371a6c01e4ab18db602b2555c5f315562392556c08d03fd2a562d785a7093e0c9c1ca4a8f94462a360488200933f19842eb495d8cba23923c0c65d12691cb610d872c85e717cc17988e48e2f1c5c182472d82060a52179c65d05e51a2e4ae872c8d130d9c1c342f3926a0bca342c4a309790bce2f988af140217e442a85f50bc2169c41d81d311ca2a341798aad11222acc1da86850fd2081403f886d0cc2175c27f850b11c2236c158869111920f54469868b0ebe1a2436f873103e22a8409a840f103e156c54a468b89fe238428588db094613ac34584c10ab609640df8131152a0cd40c9469189460d9c2e7838b133e2ac43954685956617cc41d88e505e62ab445783dd05a61a1447084ff151d1a162f988e50b4e2a7c2f9883b11ca0bcc556889115660f7446483ef11a60ed42fc885503a6178427586850a16236a342c5cf059a0d9c15884a3133e1e043c186910d0a1c24395873905c20e1c23f83a2956717cc47285a70cba1762558c7a50f012ab62f985a7155a198443682050fd21454557c3f10bb52ab62d38aa78a2a175a179c5f3115e28042a785f311ca19741794a9d878a043c05348ed87ba176a312c42115410bce2f985a70bea17e442a88af140220ec4728a8d153a236c0e982f3010601fc40287e911da1894131881f026a07ac36f86890ebe283c44882b10bae1a2e40f813509d6130425184f711c10bce2f985a70bea17e442a88af140220ec4728a8d153a236c179880511da189413185a7103e2aa409a81d303da1b8434587330dbe1a243af85a7154e175a555c5a70bad2a9e1da84eb0d0e0ac4481c50f11211a1e260859f07150bce2d385f30bea17e442a88af1402) (ReplayFast.packedGroup 6 0x32742ed850f10820ef463d8848993b19a44258c9d0f9e16e442383b7012a212264fc66b107932761da866910960f141e488471082326e2dc8ada993323dc5644aaf8b762aba64bc2ab0979325661e85bb11e9324e11982929923070c0ab476d8eda0ea225dc6a70d661b8c395879503e20e3425d8610991f19746364c6b98d62f52646c2d507b20b3a645c3ad05a532261d684e4990f0d9c1d14c8585c2135c3b2870899070dd41ca4c81874631fe2cf84d698fb10ec1cc4c7b879231e604a87ce98ef167c2614c758eb2128c639c76509ad31c62c78585034615da5b3c50f16cd31be4ed82c498db16d44894c6b934607b2634c6610b6a1762633c51118c1319659381cb8232072c1504c638bea1872630c6610b6a175a62fc42118bb0d9c1c483a318b7241439c49bf937e0e1a62cc54706211a2e08183890d16029a62bc6b30db131561f085d8982b197c60a4c53879e025a628c105014d0e4e265839313ad29f62a4861d14fa16b4263476d8e521db2627c64f0bb1313627f8b6298970e6419682c69893276c1634c1d983a190a623c4a909c931165558a6c988717d42d949df8a0e277a620c6a50f3530fe0808294987b08bc10e882091eb087447a4c3b92b207b261cc41f0f361e7c3978753159e124403580f9016d2b0603c842d15822fca61bc205052a268c5e54bab9756085c41c49e5907a08a45f382270fe22ffc4054791879e257a1aac3550671001603d89e5053600143c8400780f6001c05686ab11ee24140f7800d152127c609c81ee800f001400389f092c716e44b149bb839e26ea61ac4f70a1e0b3a5eac64b17a930ce1e380790206081411680a70c6e1aaa618c3d508e20ecc2d58abc985f052412281fc8c6f23dc48286368dfb1c6c37e49f193e207ba616c4c11857242c53a4c299512029a613c35b05f930961638394954b11045524c2386da0dbc4804c2182e604ba59ec98508c2293a1acc1c906b22cf260fc5a90b620e6a4bdc97b0c2523d610a822f0466208447a8808983b157c26b4c1b8b9a117c3174c198c1a24e40f54b958b9a1cdc4b683a3172a18ba60bc3c3071e2e9c156898497f301e42168bf917e530561ea85d4982712f42cf83869823082c106851d018e1adc38e4c0f86d2105c5fb860e96bb195c1ea8b5c8a1316dc28483eb0bb5263e4c7848698070d9c1dd841f0c161e543cd87370e5e0e24601807f1075303640b82570ff5302e3f68257100d2afe4668abf118526ae1dd89aa98130f1420f8bf90c15301e387873097ff09745ff4b2f87762cba602c0bd01f60362601c3670b9a117c1d24c018cb2175a5ffc5bb11e92ff61e28ace9263107c4984bfb9252183a5fcc79b0e5e0e3a5fbc79b0e5e0e1a38cc89b0e312f6e32d8bda97eb0dac1c54bf197e20a525f9c5e9045225525f8c0f104192fbe0cd871497db158426b4beb8ada17ec3214be98962138a5f3c21d0446208a2b1c5630c611c663e08877130910c638c843097cb094c12887ea97c70cec19f848697c30a9c151838697bf2e745df898497bb0de42d94a718b8229c2351c6a3164d2f6e238892116492f66018833897af22ac1884bd5821e0a5252dc5f50bee152452d4bd38a9e2daa5e8c3570935296e4508a5a979f0d6c24d4bcd8bea17dc5c44bcb83a62da25e4c6c50e2d28063ec8a00978f0c742194bc5833618c2208c41109152f0e00880aa97830c5c18a838e8e870cec19f848e863b0e2418e838a886719f43a18432977f0a9c151838a977b03fc14a4bbb8aae16f43114bb981fe029a5dbc36908020e225dac07f15b92ece1a0833f0c5d0aa615382a90d652ec62f784630c6528c651884ce975f1eac38d84d69743085c5d04b9f85622e7c0f84bad84b206e25d5c5bb042a08640fe8143103913f627e83d90bb52ea628483d913ad2e9e1b4841107110afe15f8b1c93ff229c4ff4ba58b9a23125d1c2610c3d06e60dc82a097432e5c56e4b9f8dc224dc5484b9d802202a25cdcadd042e2e660878b9793460a525cac2cb0abe13825c9c3510cea1c7a5c8c75b0e152e3e398890909812e363b184c0971717bc50c4b8990560c425c3c10f02061fea354c7370d512e16482838e88ef11dc1d94b83878a01e4210838889e312a427884c8970318bc5bfc96907452df61a7834d16e528662e68a1896f7128c26d4b798b7a235a5bbc25916eb15443104a0b914e282a5b9c45b08c626125b8c3d9110d2dbe1b5838896db20ac4ff4b6b90ba0c425b4c07f03d92d9e1ec85d496cb2bd42b78ad98b5a190a366c77b0acd000e00181698d9a05a252ac65d145713dc2eb4a0b8c3e18842fa85f70ab60c424dcc163121d23ae395874d071e1244155834b05f91e662da85bb10711e4e3c987eb04321fba3c9c21b046220223c8c91101591e3e2da865d0f1b13dc2ea478b884e042c06c47898b4e16bc1cc478786c2196c24f478586c2196c2c7478384961a8a3bfc6830e951de62d48a0a8ee704f413d8041004207040aa47718c0610323b5c46d08191d562e184ab0b651d262e188ea8d8b075433d413b8ce619ec36287170a6a04ea39fc5b513711bd62fb8ad885af0d1452a42d5868a0b5a169c34505a50b3e1a282d4854b0cf415282ce8d031bd434046d78dea1b5a35bc6f50d6d0c163a48304807b1d2401e40038e92000a392c7790e491b263c686c88e0f))) (q (q (ReplayFast.packedGroup 6 0x1b6e2168b2e8413085c61b409389fe2cb465485a90b7216ec58184e3034e010402c81310412025401082d302ba0fc45ac809280b3055c02c815a841332a427f85a90b7616dc58184e3034e2cb40208cf90bba2bec2dc85b504120b6c1378b0f0c8a19a42bf8b0902ba005c36d87c90ff61fdc3f687f1100a1fac40182050456178c49846db8db620c441d8807106620b43e68827107214dc15880790bc6302236dcd011a0e3424520810519fe1b6c1e2885e94831f6c3ea87e114821f9a684c7df10c6040c36d4cf9875a025a104c209195213fc2d484e30cd618f2654ccf91951341e04180770fb532a627f85db1952137c68384e489bf137c6794ca99952341e16983f1012d34162f18d03884e25da67fcd01020a01dc05286ab0d5a24a437d8cfe9a0308ec116886a99ff041467e886d10d62b962f18ae499fb081414a4cfb875a32a267cc4ff19ef176c67ac3ad19e713fc5324cf191ee24a40f5859d0c2133be27f8b030bb530961ba83cb0b7e110c6124ba38b822e8a4b2c8a712c9297e4538a5e97bb17f45ee499787be265a676cacb0c15252e2e3825d129533ae2f2852f0c19105620a845b091530e656a89ce8837106c61c4ce9826a14dc539859d0c19339e4dd815c99cb16fc2218399072a01ac155833703e523fe2df88fe99c711c41d944d98336066426c4ce18cc6277266fc1eb0b421302277c4ef095216f42634cdd88a6153c3114cdb86b6163253ec5bd14f9297652e8b3894a313bc5284cd988e2196c3214a378b8628da428c2db10a11b1e33b86c702a1335e1a5858c99ab144c5954cd3879e176a668c1a902b9333e2f285330c190a6e087864d053533362dc8c54938f24a4482841f0c9a271c5fe4ccb807e00a2664c511172125864b08bd4998f19b42ee4cc5888a04741ca849f064e0b1a661c21503f933061e2841f09152636319898d091532fe046898280fb01bc03e8676997b02241cb4c1b92da306a5c8c6550bad2cf625e8b9105c12c062f38b01167a183a65dc655126927de28889f6997304c40ab4c7b8a16275a63cc4131873179c3074c298c1e183419184130e2d307628185dc96cb0ac44d64b3f8cb2249259ec9290e711cee39d848688b3118422c898491df1c6c39842db85b623bc49a882095631d94506c457183923be16d87b5124e211a36dc2050db62b22426c20500ee040c5588ac890932b240f5884580f61b12420c5b907ca283241fc69b0cfe19dc362806d03d91ed659f83b506f60b6c64788530f6a20fc42188450f9e0fc41ee83ef10822124169884b06ce107c4c8884d11de1cac39887370eca1c3c4848b3d109e2d3627b8b030bad2cf615884ed0946173c16686851602293426b84db0a6a14bc0cf8b3c932316dc4c84845969a2cfc1da82db191e214c2888b65108a20f41028aed185232e2576c07f15da1e843cd86e30e5e2b12576c07f1472183c5b4859b15d930a6102807f191e214c3da883f1086105c2148c2910820ac463d87350e5e1b8c3cd8ac903da04e42ce86c50c1a14bc38b4845969a2d9459f8c8f10a629ec4268845101214dc09a8c3914a631e261cc07f076a1e843cd86e30e5e07c463d85a305620e246148840908b29ec4268b4d16ca144403f8b3f05b6323c4298845038e2c9c13b88550bc630e40dc82570fde10b4307879b0e5e31ec59782b110920f644204c39991e214c2f1812300be212c2c78a810a5a212460483d9056221025a6c2db191e214c4228215192a2d3411c883d101206e408cc119164d2d9661c884100fe2cfc16d851116ca31ec1588cb9909a32de2db85d698f70ed4647885313560e3c424841f07aa212a5b2c7350dc61cac39b8c3910822cfc1da8c8f10a631ec41e82050c9a19245b4884b10aa165c2d183d510920b4c5b2845707460b344278cb58ade139a5b2c2db196a2d944274cb5967e0f544248737076a327e1668b2098f701fc59f83b505b6323c429884518f6212c1ea884906ce09dc42a85e3193e115c59381bb02460d842c789210a5a103c5614c9f8b9a1cdc1d24c7b8c8e31e613b885498732cfc647885307d6212c323864d10aa09dc41e4c29991e214c20f8acd10952cfe50a82db993e323c4298645192a2cfc2dc88470cd2212c20f865510aa178c307879b0e5e16dc42685bb1042174463d82db108230a44248367070e0aac61c4c2990aa178c04a87cf040a043c61442db9096107c42a85e30c1e1e6c39782db154201fc63c4c398f361cbc6478853083e0e2403f87cf004e2bdc1a58c3899671454658c3e50bb52b5e1b3841f15ad32be1b3807f159d25de4bb860e994725b457e4b3f967e261c6514ca989fe139a31ec63d194f069c1414ca3967e1f3c63d8645191e214c424866b0cd2195441e884b10aa325408785e3194621046538205104214442ed83cf108e107c30787a10f361e7c347872f0ea6124465480a5195b04fc655c06b040132a616f809f071d329e64788530caa21542f1866b107a2cfc3e78669109632544248645193a0f3c4988846994b0d344c24ca399422122614c41f00fe183c614879e980f301c1744ca187b22b6a59fc669193e323c4298c9d07d2211c1ee83f1108231ec3228c950caa0b6e42483671096107c42a8b3f0bc6173430787950f361e7c39b872f0ea60b6c1c3473b8e760e8a64ec5110bb531ee1da86691096) (ReplayFast.packedGroup 6 0xa5a5cac4a30b961d944c2867f0ac21b240a884dc9287172c2b286308aeb1d743978535056e130c0f3838e8707145417a87e917521f742db894d0f9a306c23e8d190bae1f6c68883670aea1cac3ca83830bc6107c5ca457588fa2ea468c8d110fb60bd43f487dd08be17344a143818a2a17745a682ef02b90bd668c87db18361f6428a8655199216a42da87e7083e26ec17a857514b90bd628a81570caa26443f087e3094614542ee83d90fba173c4a687d904f21f443e68cc90b6a1f9c1178d190fb60d9c1c0858f05ea05721c0c1310a2a19542ee83b50a5a184c3cd872f0712077c1c08cc78bd2310613e82da84f3145432a85dd07b2264468c827898371f6428a86450bba0f941ec8c1b0fd2175c2da85b70fce19343e8827984f207340208a5d004a0d7c16a82f70dae163a60dc5150c96191c3e88c610fcd2ff628a83eb198d2f8612381fe972701e4216873307112d6e03c842d16a52bee32e88d095e32b343ef4ad78466273a4bac1fd04020854046860f084e1f224a6c5bb1942025a024cd2b027e01224a1c737149d23ae17b86d7865e0b22176c65d1175079640e864f103d012656b81e5009234aa143c5a3104901261438205036a0124146c66b0cba21aa0dac66b0caa21b2024c287040a19a40d4828d036601240a081b4851b14540ae8d191a4219a469483c50c8a1b5c67782d105da0a3236bc6691a520f1432283d905ea0a3660d81ae836b19ac43241b38cd6219a024cd19040a3484694841f078a178c03f86450262145416c85cb009201340d9833f08b60a34395872f0f36182c30785370a5e14d40ed81b505521b5a146c5cb083e0f142f1807f17c22ff41c785a3056e0a344128239036a1b4438185610c61209657d81f0851b1ebc3d386e3125207c430582390a5e1b5c0da41b38b96107c2f181a9051a2f845d3838f056e06cc3d387ad12521d4c3058be3090e14bc5c941b38b962ecc317819b0ac206cc36bc6d70e390a362f1872b0e5e25b43cd87510c5e182c243855f0a5a0d2c2c440499a3208146908d29078a191402481af08be32bc4ba8cc0835f19ac43040499a3208146908d29083e0f1403f86450a2a0f6402487af12da1a3c47580170149012665085ab0b9634641028d210bc6191428a8bb30c62128c2e582051a52107c1e285e300fe19142af819b0ac2012466089770e9a1d3c0ed82390d660aa44828929035e0da467686d10a6a1c0a024c3d91a52107c1e285e300fe19140d482d908ae118c1d983450092182c307852d0cd627944a1858880931e843cd868f0e5e02941c7804905722532143cd190c8a04c40d48515104a1ecc414882d159a197432a866b106220e441d8823078a107c2f18287051a349c30789771a361e543cd879f08ae116c23183d9175232844b6875d0ea620cc2d5849107660d2c02882d11a5a20d2139c241039609cc13888af113222743238d2695af14542ee83d9012d0df6102885e83cb14541be87e903ca1f9c147c5b50c9e175a0f2c37d0fd219540f287d1050e0a3c56b89291a321f6c3ec81a90a2a17745b183eb0f9a1f7c20f839f0c260b6c296858f12870d7c50841e595ae24a4482837d0fd234643ed81a90a2a196460085dd16c616dc1da83eb07b21f343f087df0fba107c1b38acf010607943e482790cb21f64020894303961f2c120853705b617a43084ad786fa1fa468c87db0a2a1d3c5668cbb0caa1f7c2ee841f07b21f741b38ad704ee1f4256bc6550bba0f643ee89910fc20ed43e68acd0fbe06a41478287051a12441a5858f167209f429687e305b6184c25185cf0bd2074c62049c9829a05243f089cf0f950e06305879b0eba130c1c0895a86fb2b5c68c87db15e21f841be87cd0b76272456d4af19a321f6c56b851513ae2726578838286fb2b5c1be83838cba1f9a1becd2b1a321f6c56b81310a2a2bc42ed85ab0b52178c3228acd0cd61f7c3e8841f050e0a34540860f0fba1e544b68d2f06fa0dfe59d86350b96157c5ad87e286fb178c20f860f0f2a25b454087dd0fa61ec43eb845708b60ecc16887e30b96128c318856106fa27241bf81df0d650df61c1837d05720adc5e484ba9a5f178c307879f0ea61e6c3ae879512da1f4c3d887d7035225dc248845708b6118c1a5805107660b443f18d2d8b96128c318855f033615842c489850a5a0c542614af187d60f643ef87dd0cd61f441438a8095af06a428a85dd076a0f941f583d90fb61f7c3ee836708be2d8c4c885d70f9a1f842d485b50fce107c2f18647134f2bc44d381df03b62b5a578c74d0f2a121c305834b15e12e5656781e50c1d269e2e68b95134e1aca695c1a90a2a055a559cab31075306e2f18627180614b42c48caf0abe306c3954d298cd6218a693c5cd1a4b178c22f841f143226343d3809b1a4724145974d218cd6217a68fc5b50f323476102886a9a372184102882e9a3316e46594d179056081442e4d1586920d1c32146af8d5e0292689c5230aed34466888d1311660efc4584d13878a0eec45f4d118fb61f7c1db87dc9a1f16e42dd882c9a1b0a9c151838c808b0cfc33d820b052e065c022867e9a1700940af4d098222082c0cb890e99ff192c50c45f18d3e1ad44c280c70be20832654c07b003202b20b3c71702ce19fa4bfc3cb12fd30de20f860e95f71b8447e89370f362d7a520c9a319f9)) (q (ReplayFast.packedGroup 6 0x14442dd85db076a19743f385e30cd21f7c3ea87d30fae191450c87dd079e1f6c20f860f0f361cbc09f820100d62a841c78acf174e1f84156859509c21c0c31885610fc5138628885bb0bb6053427884a90af6152c26684e105a60f3c1624c8b855e0ad44804c1b85621302603c59b07452cf6014815a8137026c28883ad16c626ec51fcd170fb1026e28885dd0092026c050cc8b1699026e28880ed009202841a58991013502862c78a3f0b19026e28885dd01360f541f083b5075a03b40248b630142157c2c3852d180e1f543ed87e10fba2cf43f14c079a3609e41bf857506fa2cf615882cd09da128c59e40a1980e346c559827906fe15d4050837c980f1f543f487db0fc21f743f180a18562173416684ed0946321204dc5110bba0ed41d680ed00922d8c4c889130b7216d460d85870b1e157c1a58d1501361f9c3e6822f0fa1026e559882504f20dfc0ed857506fa191c158841f09da026c248874f0ea224143868aa1013e0ba204dc2b10142026c6034d159a2a2acc412827906fe076c2ba837d0c8e0ac420f84ed09a21c2c3a782e90142124268ac7d50fd21f6c3f387e10fbe1f8c2f186470562107c2e584d11a231e9c3184c1b809214440768a3f0b1a0cac68a8362875b19ac1d68912947f148c2bb803f005228fa57cc5e30c8e18ba1d6c0ed00920eb24dec21506962be4150405f8b0e1634195805f06c50eb6288866b0bba0eb41ea82d313790eb62dc85110cd617741fa83ad137b16a40e689bd04ea2c9c0ae84e500b6163c599cd130b1903b60768b33199209dc68f4b338caa03b413b85111976345c140804113762ccc2968b5d9a2a163a599c655132203b413b8c1b1976012466485a90b4e14442ee81870aea128c13c84ed0b720df41588d1103b6107c1da84bd0ec21d745ae89370f36208c1c3864d1665345602d815c9a2309dc07686551322012460d8cbb1a2e09e42888cc90bba16a42d385b9030e0f5414089bb06fa15d468d80410f0a13b425185cf059a23e4296855f0d0a312e48d84d6983732ec1bf46c1874e1ca43604c1386ce10b403c8ac2980f301c5504c0d880a08325d4c6110f361cbc3ae8c1296bb03b403f82050ec224dc4d5838f081e107c216827716b92e5611c813503e12d7632a85a71a2a16ec07688631a361fc414088f316b9061e57a856f05a60eac32140ed81da33242da85bb0caa0a043ec85111376010413b827d04ce055c0ae8187122d03b632a80490faa33242dc87db0b7616d43f387d90a220a0402082770fa21f3411789bb172a17744c887e1056209f416d8cf902ae05742f481d3169a04c4029805b0fc6163c27684a30a5a13043ac87630eba1bb4371879b041a2c1430880b90106103c07687c8972b1f64020851100ae0572578c41f15e21a125adc5bb192a08cc61787ca8f2f109c085879689a3241449484d095e31d7c309494d98960e6a412cd1d10711e5e24887970c250bd6260806b0262080213cc859040a209a0edc831040a218a024c515129a0bd40ed80490b6a31842eb864f156501260ed82f5129a1454024820504f2209451e827710c520965598bfd11a509e602482f5040a076c28a8279036a177213cc04905ea08140ed894d04f22acc0da827284f319541ec83b505ea01241028d19129a14542eb85a71a2a09dc13e828106fa346c16d804100fe0d9c4dd835f0b1e14b468f89e5083e17a456140499a32076c17a894d009214544158839107620b451e8831083e09e4411864d021e209251ec3eb0cae1772412c27d05b630f42f48a3c83b720944a6851503b6178c41c8799153d209617a81db0bc617bc16d82050a2a09bc68f828d0bad076e024894d05ea076c4128af11a320df45ad8d1713752d6e28a8b5b172a0b6a143c20500fe202c11c828716a52e5668b815d004a28425adcb5b172a197441c4b95840a0a325adc6450a2a107c5f3860f0f421c045ad8823197218f25adc10f052d2bc633588248c7b0f140e9863c934f088c1138806904b34640ed82f5129a14542ee85d7076a0f641398d1f1a36191c2e68d2506fb0df4416463d80fe107c412438182ba009459342738a2a07344de8b09164d076e17a894d0a2a34640ed86450bba26442eb83eb07b2232c2da88311166227445f88d1040a01fc1b385cd10c607341c088cd094609bc16d822303a61acc25d86d9085a07c43fd8135181a31920edcd1905ea25340ed8acd04e515d641a820510cd0e0e31e84e284e720c4466820510c634a40e6838083b70bd44a68acd106222cc102886303b629ec46541db8a2a08144318c6111a2172c251820510c601fc44e85151a5217741da83d9117e0d9c0ed86a50d661e6c3958b2f085a1fec6328215139e30320edc8bf06ce081443181d303b60b6c5ad82730ff50dfe419820510c90bd657882f5191e1f9a17acd190fb625343e683830fc20bd43f48c1b0a2a178c20f837f0fa2073433585dd0bae0ed41ec85a90fba117c1b389a686ff34643ed894d0f9a0bd43f48c1b08fa0124117837f076a34442ba87e305a233ba2bac41f0bc6183c3d087010f2a25b42e58b3b09020a5a1bfcd190fb6107c4a687cd07061f8460d82f50fd2178c117860f0f421c043ca896d0f361f4c3d887d70092145454087dd07b232842d485ab06fe115c22d846307660b2c16887e3094615d44a18b950222) (ReplayFast.packedGroup 6 0x359e3248a529acb021c0fd4a7f8dbe23f4484879b14fd0e161c2860e9ac708bc5404bd78b9a20ba545c6730d25084e03f87e48323084c0c88c5917ad0646125816d005e04f40c84559836e06220a2c1450ab22a2a6b0c5e31431357e14c810f052627b43e6402f805e284262cc55b18b135761ee83f105a5356e30e83330c3d35662c8860c9aaf239432d88ce9aab23dc4948a3903d9084e12580cb0c06084a6a9c07f071101be0378b6e8657163419585869aa304cc3624d4f8ada162a6a6c1d31729352e29d87168ef700f43bd4d4987de17726a3c53705622ea2676c905125233b26a2c2390a6e04d46a244c98a7e13226a2c5e9160a24e43084d438a821872651cbd519461bda424c22f1091350629a84230c250bb617688b4908b08bc47b8929159207ac42284f0933333f437b86f912da23dc318859703d50bb633488b309ee2fa42bf82ed1a4219142b788bd0ae223c409f813d105a204c4cc822f139e00843d087db0e02043c67e40a18142177269fc42d06ce0ee45a94d398cd234e269ec12f034a0a0a62ac08717c11b0e2dc866d18a9044e3618112961b12c45864d2d8a1e17725ebc5530a862f5a695c3ef19fd1dc60658770994b196c6524d0d80f234b23cbc64d0f2d2d6e27f8b5a976b08145da497f86ea25fa610c4b31841305e6868c1698d708146354ce789f6339a645c5cf1a55308e1518c8a96fb0cfc5be4af189da2bc222cc33f08b124c63268930800b08140024b49867e2d225c0c5cd17012dce19f8b72968b173c5a24797846a1e5a426c22d10990a9e1538c229a77170c1004ae784522b9a657c3c5195d30c632b8c30981f179c6074a318b7a28c23c5c2350f1529a62e18a688d0b13b4342497f8b7e25fa69cc5bb152d32562dd8ada93cb32544f249df8b7a277a15fc54b057d2e2e3258b8a975708745d54d298cd234a2277c54909dd34de2dd85da9a6b16ec6174c0b8b7608025f2cbe518152dde3328b769a6716ec0fe4d31914e0c42697c253141134b6216868a84e709cc46949af8cba26ba477c4a306ce0b341dc82b109b623bc1c54d2b8772349e1668367094613b415884c10eb2349639b83a69a3f1acc3ac4d1d8eb2130268dc1e70981345e2a3861c99ff144433485dc99f724e43094cf7856a04e42604cb187822b7e56f80a68f6b0f143268cf684e7145465887b504e621b408782090c8a19342eb85b511cd09ce65887b5078a0264024851518c2239c20f822315da19141394cf7883e08bc5764cb184f622bc5848040994b0d8424e849500ba2caa63fc8b906ea2312623c4a309da12fa5d3c3c9077a1f945bdc09511891a8e12b86a2968b1cdc3b28c7f074d2cf658988dc870314041c04a69858214345344b1389ea311a4d8c6e30ead25d601f802913612096229862089c316e465844838cc2096c63243ad80f218921bfc24911d10a1e04d809684f313b45bd41e389ce15fc0ab41db8e6e0e8a04dc483075a14440248d15013625d41be409b8906026c32e83ad0a2201240ed89751049076e24183ad0a2203b402481db12ea2aca0edc483075a144402481db12ea09e20edc483013619a41d685110092078c4ba81da83c7120c1e385e3013619141d68511083e0dfc3d389051252183c305852d09c22c4c411807f03c60e3c550828705562d12589c511040a08cc4038575827a3242270c215083e16ec0fe81ff029a05240358aa110ca08cc40c437f8a22107c270855f16b6120c2f1809b0c8a0eb4024857512ea0f1c51f89bb02ae04c40a0813d06fe0a1c40382b109da14dc4118233175115d624183ad0a2201242ba44e18906178c04d8645075a144402486310b9613845ad85758aea25d609f870d80b22cf2270c5cb0a2215fc27085750af704fc0ab44e18bc60f1c2ca85cb09c2191428881570af61c341e38141027a0dfc40382b104662fdc4e7470d8b7633da2bdc13f10451386322851103b201fc2ba8b5316b6078c2bf828709ab04f40ab4483813619a432e8645075a144407680490faa1fa43e887e70fbe178c27087cd12ea1e543cd879f12da1c34397875319fe33ec22f87dd1a2a1f6c24186310b962c4c3f1857b16b5120e3ea8ba708be1f7468a87db083e0d3c23184570bc61f4c3d887d70abe2d6c3f18ca512861584241868d130a305c34982ad010a007417184d505d134562dc8cd2962714445d3841f162532962f187d50fa61ec43eb87e3059e172c4a187910c621f6c2b0841f069e32942484cfb8a22026c33487df12ea1e544b680ed0fd219743f385e3075a1f443228cfa99ff144404d86690fbe25d43ca896d0cba1f9c1d687d101da1fa42f1864508b633ee31a855f19fe18cc3ee85cb16b61f8a5d3c3b50786176c2dc87da9627165458983870b6e0ac43f04b5b99f6138c2d485da869f0d3c0888490962714442ed87e90b2a172c1c387e305560ac467d85710fc22c4c2634ab9869e123a4bac09b0c8a19743f383ad0fa213843e68975157205043f04ab981da1fa411789cf027a1f2a4bac09b0cd21f7c07687e90cba1f9c32284e10f9a0eb43e8822f0bc6183c20f87db0c1a14b428889750fc2273c64887ca939313b42518ab892eb16e451644e181da1fa404d865d0fce178c33487df075a1f44322804903b216ec5ad82070dce13843d389291392183c4ba841f0fb513c66758c2889c3)))) (q (q (q (ReplayFast.packedGroup 6 0x107c1e28b5282fb0c1c04d83af11c6233c579885102fa21a411185cd118a172c46e8647013222e463f892d0f421b8c624806b039a0e042c48cf9129935ee0df8ce589f61352624cb05026213ec0e68156925b173463f88b9118a172c46e88e31682103c49688d7173f273c5cdc4fb039a135440d492d965a16220bec2230c8e026c3e18879114a16442cb8205021e24b43ec807b00da1bdc37c86ed11ee24a4105820d03d62d046b3851d02fa101409d4af3860e026c2e588dd075e238c467859704de21a45088205045e2f5437c88f703d604c427d805893b723f437d8bd4881712a416185b30c02180c69843af8136172c46e85cd118a02642ca8597081601fc1d78a67111a0f1c2c488d710561cd43718af310d2199c1378851173607c409a881b04b2276a5cdc215043e276c40d4af38b2a102c04d85cb11ba173446283af14ce22341e380990b12235c41587350dc601fc2cb820516d22b7457988508b1313d42c44af38bf20854115822d1036200422586230a8e156c698846d15ed299e2808a66875f0c1c205807f0136172c46e80990b2a165c46783c509f60ebc428892d10d207341c084d502ae22342c4881b0262235c10f8b9e92b32564415492d8c962e6a1d7c09b0b96237427d85cd118a2bcc2d883af09c9102e302809b0b9623742e688c50c4e02640ec8593117231fc20582d918920f2c2218395096216cc2fa85f70bf234c442882c311ae24b4333838310d234f42758205042e04c46724c498b96173404d88dd118a312467cc4fb09623222579c09b0b962bcc46e4c498136233c31385cb0b9a181445c840b05b231fc46e809903b22bcc4288cf90c8a192c43484fb189133e62e6809b118a172c46e88b91886189c302840b05b231fc04c81d9173621a427d8665189307342c488f10052253402b808f04b60a825cdc20517352bce2fc8af2988701ac03b8a1b1001156621d844d1a610bb662483948137026c1da85cd0b960bb446183cf07aa22dc466807f1886237c2da85589887172c2ca85910c8e107c5a9822f0446266443345598b960bb44088a9e85db026c17685590cd22d32176c09b013213fc1768cf916050bb61768a55013628ac3228cf500fe0dec04d83b50b9a02642ca859107ea22fc4638049083e1ed45a9886104462666137885085db13fc04d85cd05da16a42dc8c8911610bb627f809b013228ac4cc83cf07b22d6c2bf858905da055a4ccca551456191427f85cd0b2222c445f81af118e24ac102810f045e078c27381310abe266252ac5b514a9305626f8c888b13050438641ef8b6a305204dccff013506ce2da85888137172c0f78c43116e17344618099119a204404d89d50bba237c3da81b283df33fc1838099012e310c45785b719de2d6c27f85dd034e010402c813105a213fc5ad80990b2e026c2bf815d002e0bb403f81ef0dc22a240548d75878a0f1c4434d3b8b2a0f1c6a94cd180b601840ae4c438b72172c62188110bb5310e2dc88af89fe176a205c8e30b7e0dec63f88c511ba22341e6840b088622bc1ca4bbb8b2e1b7636e81ea965b0f343a44b0d8bea17dc6984af786f21dc251fc95916d1276e5058447086e34c44afc5f51a2d24b64bf8c25065e276c54a808f01c21882457c5bf05a20af45358d310962310a455c215042e08ac428881b0bf22eea205c8dd118a31fc45c88e3111a16fc16884b112be11dc20585b2914f192c2c8822f1259228e45c880108a2238a450c48b062e123a44ec8b911c6206c2df85f9113315443114895961a206a440c68f0e0202ac14c801719a121762de85c311c61ed445c482b85622a42408c51111b91f6610b82948b13197c2ec458380da01ec3404393883e2bb21a4c2cd07450d1e31b87a68687022c0a38d3a861b01ac6054307914e0d241a1830d060e217433585110b090c1e18388a1114e0c341a18349068e14442c485850352070c322865d0caa2044455824b115d0d1e4538511050a0c1c45088a7061a0d0c1a485890b0a191432e8655115622bc1a3882b147e070c4088b2d0a6e04d456b88a30f36128c3ae84c3188e0aac57b8880868f229c1a48343061a161432a88af0cd2227432e88ab0b1216ec0e18287102208cc1a388ed11310d1e540897911290d162b0853c860f229c1a48343061a140c2c2866b10ba19a444e865d115616240d485b7060e070c40882331aea0d14415814d1af61f6414d82010df201ac1c989c711290d166ba88a706920d0c18685030b0a19ac42e865d115616240e18811046619544578669113a35f444a8345068e1e4444c845f0466160c45185cb13ae0fa465187d89afb1ed454087d911320f744eb4d75914e0d241a1830d0a061614335885d0cba22ac2c481c3102208cc32a88af0cd2227414389d707d235d26bdc14d09962abc4bc82c4955b171c5564d798896093c3104d77829207ea6bac3dd112a2a0444c4d738dc6295a6b8c41f0f3b1e743424d67845e359a186c30d114e070c28884d49adf06b44c24b1f811634ea2c1c34506922c7a186c30d060e35bc2ae8141061a0c1c2ae85070b06229a6b7cc8f114d0dfe2e0837e8b0716dc489858302ad2cb627d8b2c9adb14440ab4971895a25c26b5c241039609c24b8c14112e124ae68a84e105a515661f583d505a5092e1198c931256273a017c24b005e15626b4c9110145) (ReplayFast.packedGroup 6 0x3062226c54117a50b463288a6c84e7181411688a31155078e1ba8b2d089a10ec3aa8d308373026414382d104ee0b4414281e30b7216dc2da809b0b2a165c46d88bd04e6224460687350dc619ac0dc8b6884e72ff413942d1813602640ec8d810cce078c2dc85b51b060b3c6c283b505a222545558be7186209f443189e516352aae33381e30b7216dc2ca8597045e2aac23e83d51a02308a555c22f03c6199c2dc85b70b6a164c2c8859719f21ed4555864d021e224c43987bd116a22dc276827d19fa214437b86f90dda23dc3ad8929108a08340f6894719ee3564675860f080a01b409d489585a2361433381e30b72026c45e886d0f6a3312168c1e31b0616d404d88e705a222526c2cd851b1314446c34d839b060f646c285151b0f19542ee4d8583c616e42da809b11ce22f443687b519fe234a6c1c5150cce078c2dc85b501362f9c6738c49164e1ed451e8b9a99c70f546714d7f859e0eca333cd7d09fe199c6bf85dc8ccf19ac04d809903b2199c6c0c0ed1565199e27f8d7d03c6199c2e88d7f87b20282333c4ff03c616e42da809b0bba19a432a81b511a6199c4734cf983c616e42db8cf9110d22560f185b90b6e16d42ca859711b222ec44a888e9afb026404b4d7b926e30326b5c25710252c6e4358b1b10bd2aae1da8aab1ad60f644478b1b110535ae6248b27163701fc20f8b1a95570f941e78b9e8373085443688e7075e08ec4028119823206e24c0caab13013406624889516b133e62ca8597116628fc67c4c239846221c1ea8b9e99f322cc60688ca998b234c47083d51989078e0f1891298cb103c63241e39992078a5edc2ab17b5078e04d81e30369339e66288e083c7339c04d820503c622f43da866911a5078e673822f040a026c456887d0f8e19142c885110cd224ac68a88d31192043c2e788e103c62c4c09888db108a1be467e42d184fa0b42673c09b1992339632e88e6998b173c4644c658a5a276262cc64d0529312645b85cf1161308e1ec83eb173530361e3882a97cf21842e7886697b7103c1cb4bad8a3a14f25cfc88b0b9e22121c8c391099604ac2634b9b919a173c45f4b599182173c46a4b27918e173c46f4b258be6098c4c04b0f826620fa294c529025d2bce1ba8b2c860f0c1c6b5402f860e00ba571c30718b11a8e18386a283230c1c0c84483860e120a543c30718c90466183811894bb0c1c52e4a83860e339a0dcc307037129f61838a7c93770c1c4dd4a1f860e2f6a508c30717591dce183877286230c1c18849db860e2c9a4acc30716b125461838b2484ff0c1c13f41b7860e06da0ddc307037525061838a86921b0c1c4a848f3860e2842138c30704e101061838040914f0c1c47946678f6a22f22e4c90d03d51626428821717ce21aa1d7c81f0472239a1c0c9eb10d608e440542d190a2279410b886a82fb3404401822f0fe1031657188e681370c1c0ec85930b2e172c2e6809b11ba23140be80c5070221a41378275164e06ec428894105a2238c579858911ae17241e58667114e206c5ca83af0a6e04d403580770f3620043ae8445098624b61558396914f172c67288dc8ccf16a42c885970db223f4376879b04160ebc0b08a1d10350ebe2e688c50b220f2c2e188d7139e14dc3228611081e0d8424f42d1860e026c1c08869018a05f42e588dd04ea25040dd85cd118a0b4444685950b2e16fc2de86671172235c1508bad00fe0f1c415821510361cd409a8a1e870305f404d85cb11ba165c10283af114e238c1c08b691172170c46b8947103613ec2ba438191c619242e588dd075e076447e86fb052606a41c085890b910e0614285cb11ba189c1c08b0b0505229e04d85cb11ba05f42e688c5075e0814168888d0b2a165c2df85bd1172235c44ac3c712b22da21d7c22b042e0eba062c3070136172c46e88cf112a21a40dd80c511ae16260a08a82818b0c1c0be809b0b962374467889510d22c9c021826f10a216244718af30b9a2314168888d0f8621e445285930b22165c45387950f421e6c37686e30eba082c1068c4900f601b46bd881b0a6e04d40b18165098619dc34d80c51845229e46788e30c8e2e7a44ac09b0b12238c579864702fa1f0c43c88a50b22165c102810f10ba31ac5ea88a711ae01ec03686f90826276c4948845128e359c675813a8b130c1c04d85cb11ba1734462817d05a222341e485950b2e16fc2de88b911ae01fc41587350dc61a3c280886904de2c9c0dd885109f6135402c881b0262087c0f8450180fe081454e43818b86235c4718649045e23f43cd89cf07010ebe4288381961e206a168c50105a22c0a0bec09b0b9623742e688c5013216542cb83af11c6299c446858911ae2bcc0be807f078e20ac39a86e316d22e54102881b1af621a20bec09b0b9623741d788e315e602642e688c502fa299c2c488d703b2165c45c8c7f079622541c08869181a24b43d086e3172a2e6a606c645198a023c4a64381813605f445c85cd18fe23141e588950b9623741d788e315e60264533858911ae11f443c88a50b22165c102864903da1b6447e83810dda1bec3cd88510e5a2d046b38ceb064630342184af3845e088c4cc8868912b01ac03b898310010e064718649045e172c46e88fd0f362d0420783950816235c56b889482fb026c1d788e30b2a1644467864715e62144111817d00fe)) (q (ReplayFast.packedGroup 6 0x291e1ee85dc897b16443268c36835f06bc04d84bd0fca025452341678642002c0b34a4781361f9456f895100422a0a4e0c0b3150507060e089c09477114465e40618b0a01842c34597822e200228bc4411a6112f60d78b27012a2c9c32a8b611322026c2cb87d101da1f843ed8b5909d6145461a87d518620ac43ef8a3b07861f9c2da85f30a2e12f452381ed026a341c3e587c904c6187c30e843f15c52d665b0809b0fb60a3c2ee87e707aa0f643ef8a3b0fa92c9e04d8c43183e34ac04d8c43183e2f9c5cd8655132224945078b5918922e7c51d8b270b2716d466444bd8b2a164c37086df126e24241c38c65097928ee2c8822f0c9a107c51d8b969887025c27f8655141e028260fc7dd0b9e1f8a60ac5b5189d291e2c98597148d2f4e5e983b7078622125e9c8b1077a220a5ddc1011a11008e0118040972f165415883c3070d06be04d81af163323942bfc7e50b9a2dea0d7c09b035e1f4426fc86d0b9a025443041af835e34ac0d7809b0a8a0d761ea8cfe835f026c26f80950136137c3ef87e902a6192c27f8b5b182a026c26f815309fe34543ed8b5b0fd21f7c45785dd0b6a0a1c2bf81af0fce055c20f835c89bf056427f85451616357427284df09cd2c2e4578cef16160b4c5848040956b1bb45254a458cd227b627b85dc8a8b1fa42e687dc8a2f08b411582170f921f2c01787ce87372fdc5a0435d82622eea0d7c09b018a17340dc8095118e08bc0d741b993da1f420accce70b96173446141538fd2172c3f1409b813606e40a988e5040a307a0a9ca4502b2026c0dc839b11ca2b7c2388b9708fa16542c8859702a6235c1ae88e30a2e22e45b486e111fa24dc3cd8c0d111a355c1e9851306b6125420786110a5a14dc2c781c31035145e28b81b90736056404d88e515be11c41bd83cb1632196c2b9851306b6010465284350929145e0dc815311ae056404d88e5172e11f42ca85970a2e22e45b486e1126e30344468d570a26155228bc1b90736056404d88e506f62c6432d89bb0a26336a1aec1b902a6235c1cd88690f8621e445281590136239456f8471172e02640ec85950b22165c3298ab5117209f4140895100fe2da442880430db21b8447e86ed0d7a24dc37d820d0416303444683d306ba127424a80f9114e103c2238437052220041c68d31032e301406082b70a2e26120a9c1b90736056404d88e515be11c45cb847d0b2e15144718c4317a622e403f8b690dc223f449b879b1aae15cc0a9888d078e34ec662840f1002229c490895082a7141c2ca859107a60d6c24a840f071a1844155852d0996309c0a9858e97a72b7c1bd83cb06ea2c643a48441086a2f4a621c1b902b2026c472847d1aae141c2aac8f912a115160dc839b02b2026c4728adf172e02640ec85950b2e194c55a85550b7a22e403f8b690dc224dc6218545095627642078d3b071a22341558b1c988734c421b8c4489d313a416b84e287370e6c6c041678cf6059a5cbc1b9172d16260ec8588972f21a41178b968fdf310c11682170fdd2e5e5cb88689b0b22ec11188469b07217c11788ba988720f411087f082b336040dc8159183f09dc43441598372056445c88cf0b2e1ed45cb8b6917331b845448500972f08b411582171002206c0c8c19110a12c6e12d8a8695d310fc2298d30899f15142674adf918a173c46e415982b2291613b8d80912b005c172485d864614f22adc90b09850e6e27d856f17d1078e328861e82b336040dc85910b2e229443c87c310d2233c08781e3045e19340ac839b111a225403d806d15be07ac098855b148a235a2adc8cf10ba141c2ad4adf8372233c326822f173122561e4822f1b090e6e0dc864d045e043c3e18879114a16441cd88d7112a01ec0368a458cf624bc27848958c9a08bc0878597172e07b22adc2ef0b5a17ec2fe82c309990bbe1ba8c1882b31934117810f03721f0c43c88a50b2e23142e783bf11ba13ec2b784e709c60b4c25488d715be01ac03d806d0ab607ac4a381311036070c0ac82ef05d6307a2adc59111fa1e6c44a41e3837221a41bd8d810132164c2cb88e30be616fc6c188dd0b9e231463f855b0ca225440f1888d1886235c2768d8b00d601dc40088a315d22c6c4ec82ab103614b45224d8b8372233c4718d810be6360c46e85cf118a0dec43485bf18fe156c328895103c622341e48d85821e2b7e2cb8ade988717cc2df8c1883c7073c0dc85930b2e078c1e68513004a0d7c46b8c430b1e0bf44ee81ed0a5a0aac40d86df026a24242614d839b0206e447185f309f619442b786431376161c52f84730502139c52e82d28ab7238c2f98215045a08ac10b88011146206c42886230ab6151c69884730ee136060dc809b11c935660a089de9a030f2c1618c82998b16542cb8cc499f30f4c24e45558b7a111c2aa4cc5885a08ec5774c238696162a161c2c3062115562aa89d8983312b42d94bd38ada34c2596c5bf0c3e356c21d8d30964b15bc66c4ab58ca62ad253fca7f03d52ad62df85f308e20f2c221897f0c3e2ad424c4b1b8b7e2c9258cc8b911ba0b3c2e78aab918a31fc23883cb076529be22384371a6128de10b88ab84fa214244ac67b09e1199e27c8af489e717fc2d9439b86f616442cb85c3058213cc46e85cf118a31fc1e68b2d0736103c0358b1889e716442cb84f3095229bc51b81310a5a) (ReplayFast.packedGroup 6 0x2dbe0398b6e96eb1cac1c34b6d84c62dd2075c0eb16d92c2e04381fe8f1f1e3c41a4aef8b6a197466e861f0c3a10fc2a08b888513178c3258b3b131a1e9c1448bfa953f021c2dd8be094fb0dac5774a4f8cba293a52cc0510dab00f436a81b08097012c2484a4f8a0629f2481c235125e2d02075c4531799032e06580ea914304c42604819809a228208ac81905622032058c0b105d604520dec13d1a7902c605d80b1022a06f40cc883a837b02ec05888bd022a06f44708c7b11b6240c00b80271122293c04a88c8920702c405d8115037a31ec04a82d514b2224448182f894b302ec45e80b1022a06f404a88c911c231ec46d8c8b026204d4246881e93ab17a46c5411591ca02ee05880bb022a06662888d36822b21a405d8115004227440cc88f3186d066608a8095119e009c0108bd3118a23744798198923f05342838952822b045405d42d7895a083e69e820f025d04564dd891e817702c405d8c7b037a0454433882310ca0bac42f82d7002e009c42c8095149e218216bc1bd18f6025416a82d7037a0254430885f18f621944338859191604c409a848d1015045605880bb037a31ec08a88cb119a025445f89d5002e009c4438a4f05d622ca527c2cd09da0ee415882e50e12286639b8b2093ab02c405d81bd022a20c417581bd012a0b5463d88b313aa0b5c44349d5837a025445f8c7b119623346458131026a205c246c511139506f604a8b0a822b02ec17580b101760454013809500422f4c020827b05b617bc3258c7b13aa14440de8157091a04f4527448d918623044588885118e04f46b8853710290bae288897885af145417c411587e602ee4678869017602c4325883711c6178c1178115012a23146b18a1911721e9c4948b4115ca103c4008089072e1de427486b105ae0b4c175815d14b202da08ac8e3045e192c46e809505aa231422f81151002042c5728427197a1e7c1de8753111a12340138a9e822b04541de8d80822b238c6b188b90112117c3258115016e009c44682cd075225a46b0411588be0454020827b10a22e2c3d6872907520b346c0cd99111902ee05d88689a3b009c54140bb81760254684ca83004201042588d80994b12c42744a9f8696144c17d40bb9b3202ea51dc513194902ee04a8837147602ec4624a3b9b2e025441b8d9d016228ec1558a9f11ba2234462881b09462e9c27682cd08be04d46848d1c9b3b20dc5e988dd111a231445c81991916366e13d8131026a26ec40d80410aa21e0a6cbcd971b36025446288370177229443c87c311ba22344008ba70175365e6cb8d9b91ae26de01389b69b2f235c05880951b26365c04484510ef235626cbc8dd118a2f4c0ccc88d117206644284d938a0e363e13d893d00810c36098830c9b17074c6c945c98b3a16642e44d098e6e0ea23b6c9c9077a0b343b64a49852a1bdc37c896d11ee29240f54ca586be0bea54fc0890aa22a7a632c21b1b15317e2e0824903f92a7e2df845104c61e2431149c18bf216fc2d948a180a2123a378c8a10e2d120624082948823116c20846a58d4a1bc2059cca50fb102c64e080b111c2025446480b3153d056e3268c8f11cd02ce1f88891059a0fa445e83b501662c8439c875b0a2226d446d84a309da0ac40ad84c0953f02c4472448b827a06dc0aa40b18162105605983f38a22365a1f3c5b5153d0f460418c5e83332e2c16687ad0e523422058c0b1119d04264dd81548163042404a80b1118a04fc10081fb0b82171c10a88e3150222e2084c86913820ed41f98837114a21e43e188dd11720f9c1e8888d1b1e0b3422f83a912ce1ea45c58851017620046328afd11c502ee166845f0752259c3d480ba81ef066426e40bb8216117c166864b07521d0439b874d082a042424588a10dc61c041168633149218d414b85eb0aca0c144c287170daa03dc05d81b101a607c4099867a87e736641f9415b8262056a6ccc0270a26365e4dd815c9b2b192c31889430ac22dca1f9c37b012a0fca4dfc4a3056226fc2604d11894e15843508d10989f10b46274d9398ae295a6adcd5b0a8210fc1884cbd845e192c65e4d9190020fa43fb4ac591ee241456249af8b6a26ba632c24f18ca0fca6c7c8c507d222c26c6c5bd0a92188a549c5491525362e3f7882081d710fc0754d81834e13a269dc10b046a340a55cc6310c6a178c22f88c6930316fc13189808213042455c40fd81fa041c33f4d0988be321a679c01516421efa66dc32d19b5214e4638b8b10a527ae4f588390466201a080c1010915339e61e85891071336e16284ee949f117c5c587a70f5a24a43948a4f1176204c56b88b4998b35746794cbd82163412652c9a314ad319622885bf0bf2188c23c8a5f06ee1dc2627c0830bc62d0c2d18b5280cf178c117864b083e183c3d086e30f2a25b40f581f300ce021433b869b08c62bf2624ca5f0c45311627b8d36988716444984c37896204fc69e4a1b811a286a61ac8bd0b9a22c25ebc8910b9a22125d2cba511c927b604d8bd7107515fe1728a4d003906be08f89da813727b404d88e504ee06ba04dc9ed013615fa56acad50c19307e01089da964f047c02049ed835e2c9c04d89ed04ee2e6e0a9809502b10ba61a582e893db09dc5cd89ed07b22e7e27b80a09737026c2a289ed1aba2d325acc8e70b96237a593c66b035d2b8e2fe84730c85))) (q (q (ReplayFast.packedGroup 6 0xe3c2d182ad149636540ce851f0e290446325841f11ea2d043d086bf0e0204c410081fd00d6091412387cb0f92042c06d817f052d012e313828506f6158c08880b11452019c3d982870fce16ec56382db0bde012c40189e1103a08645ea86f70df625b435688531942223c57b841d0c9618c42af8633078a043c43d87c516b6237c6ca801b01552bde2f7864b17aa1bdc4b686310abe043c1e286ff0ea618cc43d87c509220d3c1a68d9516b6237a563c627050a0dec2b18111016228a403387b3050e1f9c69a881d158e0a8c4014ac78b76091c47449e182922b1a491c5bb124504460888627050a0dec514848181620a1a088c41f0bc6189c142837b1452019c2b187b30b76192c05889e10f621f5c47a8a810c1e1f743ca87a10f361e7c2408ca112da1c0439787530faa18c40888293187e157c0cd8b5b0fc6158409f8cab182d27862f18627050a0dec51480670ac61ecc2dd8d9f126126362f1858d0b1e157c2968af70c6123d611a87c9046623d401787ca8f6702c414388390bc602c43e683c5083e24c46738299100e040641487b30a22178c325810f131a118c13d81010e9a1d5c4b687010c62357c0cd86d500860102080c1c30bc6192c08784910696278408088810f5d27862f186f70df225b449486310c16157c4f04a298ac6019c41b86710c9631240c883c5021e229443c87c311c6178c20f8233131a2d0423187950f421e7c4b687010ea618c414b84910abe06a40d581ad069628a45e4858c9893192c0c883c5021e22943e188e30bc6107c4c68463197a31244284cbd878a192c471841f021e178c4c68463103605243e188a5048a07ec0358cbd0df21e9c318802f100208d414b819b0e9e337265ec8e3083e0f144e38ced046a14b40e48800989308745a087950f421e7c4b687010ea618c46b182969793141c46b4bc78d721aaa5e2c21d1787206c4288aff805e200257bc9f30c1528a63418727083e178c2088491145226141a8852f15df0ac46b8860a945314d457b8afe8533178c11989308203192c08082988eff1dfc2344635978e2b2a025c42100f2043c1e2864b00961cb22b1caef145209842e080b101222452151c42100f2043c1e2864b197a012e02586ff0ea6043c1e2864b0ac60a8a025c6fb0dfe1ab43a9804b0159158e3258463020226343a7890515950a8e1e2849108221bdc37c86fb12da241435683c5178618d4056838f17820a8c2b14b8983361b52505c9d31035158e16f856292bf282c4af8ae8945328a45774b878bf2284c6244b6f978a1b5257bc315063231da2b1c3510e421c7c381868d0bd6158a577cc8f00ce20da509c43f15ed03ae2da865d01d62bba367c2870fc916262e088e904c202420c8c0b10fc9019e033885f032202c443187ef0fa20f144358647083e2bb40be86cf0b11209625483828fdf0a1c434444d842a284c2fc85f70bea1fbc226882516d5284e10a85b50c3e26bc30e880b171211321bec5f91425064603388690b6a1814146891280cf0764058882b00ce1f6c459837d1b06064445d4681999e35ba0c8c5e30c96224c43987bd17aa328c37b86f908b625b447b89290c62359c5a0851906461c7438b884916de04cc0c8868096df1c5c29e8719827204ec0c8c6c500da31aa033c82b0322019c5b7871911a11f064948ccf17911c6611785e30c921f0443b889b00fe08144818719176a29d416d8131170e205c0e18cfb119a336c67e8293021a03fc36a89430f4e24a46b3852d0391336e11785e30c921bdc37c896d125235543188d67082e10a42b0853d02722f225c3c22f040a01fc38c8a750bc619243e08877113604d46a88133119631ec1da8aed082e10a438b8ccf0f2a1e844b687010d1e18c467e82931772066c086883e8e3308bc2f18649040a1b6447e896d0df61e6c3188cfd0526359c5a0819b021a03fc1918519082e1c62481c6490ff62e1c3c1c42d1205072647981c90f052dbe0c8882b00ce368c415817d0322192c033810f04120b6c367c02f0701019e05887df0fce06e4325841f16821e7c3a9879b0e5e1e84380879512da178c3d887d30fae2cec3188463050e12041498b6f0222066c033869b0d1a1b3c6cb81b0979323dc6aa81ed082e2f22277ca6d19b613ba57dcafb18d935465b48d5114e936962a381710315368e087807f040a192c67e8d9b8df61ab454e42b7856e0e3a67dc4ff02ad20ae64781919172064405888cf0fca08143da88e2832302c43f288cf1172043c325820910a217e467d840f084220041278d8d11ae06446cd88cf00fe081456486e115122a7234ac5a303aa20ac33b8695003d33ee05887e5119e22e41e2807f040a064456286f917a929f60ea8a7c832308b4400822b0322206a14cc2990c6106463028217032130ee4a3853719f501ce0398c3b17e91e963d28a4a899f12ac2674da1928e24e44e74c7d8b7e0ddc63e4d9f842a23a26cec5111a2936661638c829b2f04cc33b44818c9612026b8cc770f3512063ca87a112da1c042408b3a98ef1d743978c77070d3596400883702923592080c46302010a6614c8d638922066c52c4a7d80e629f2088c111053201442484bf580e62fd231ac341067e18d266eca590921032e12780ca997b042c118829497f7042c11a829497c3042c325842712052f3640e821d10112e2621f82370fe1) (ReplayFast.packedGroup 6 0x81c46b859703ee0874284c235178507de0ee8207040a20dc46b8649078e0ac42cb881b0716178c0fb85a90292189c14289030a5a062c0b68d3c871705240fe8c2f054709744288bf91001081e0ee8099050d079e0a686b083bf297c69884470c35077628487e500960e2c284804b0546191432488e30fca189c1bd89e1111a077446b85070d2d0776151850911ba128c142804b0c8a19244718207106e0dec3f286270e460ac40ee81e703be13043ac89090e6e2dec1b383490c56169220cc1410d610776151850911ba128c142804b0c8a19244718207106e1f94313837b0e46025446282cd03ba0ee4551862918e61caa103c7e50c4e07642e086c10492214410386e90dca1b2c20c84e989d22baa20cc095118a0d9c4e9881b1446200451685c1114a21e4313837b11ba247c16c872307721bac46b84a305621b3c1008131137e130421584190eba19d40b285310ac21482367c4a307720b340358aa30ebe1cac0a88765033e135a274c1f509d11b064ff8447086e34c452f8c628d63198c43d459795ae14dc3cd875d0d090a8e367804b05460e2e695838b1a3a22321c5c2d9062f025416986b085471b3c02582a31a562234013804b07da2672151c6cf0096189c1bd850911ba1b044718723062e025446283b9054620dc3678af711ae0b341dc836700962964384872b16220b941c5801700d6020c2cb80b6967b31bc57e4af794b21cac3ac8af6862f0c5c471472391ba0b6427584ed11ae198c34bc54915fa0b14185835718e10c5e151804b0d9e0f5c46282cd06ce0ed441b847d14b21c24395875915ee235c58882e1149a0b941c58387010a0c5c00e86970e460d4a588c2ab15fb16f433185070a9225042634af789460ac468d8aa294b30b3450c46c18a121f0c45288dd054620dc11786cf012a23141dc85e303ba235c28382cd06ce1b0416683b9143107761dc82b103b903be13380ee8d831cac3ca8d670c1e14b421484170282132c155838b16222fd40428ad10d8114263678d2b0095077664581e703ba1a42151c6cf05460c1404a8d090096025444582d514b1083e28485c5028e083a284c8dd0a12222a563c3ed121a008c05b420f83fa12c410746b189621ac2182c2d9009602541698305167a2a3e1f78c7a860b0a143138095151e237446b82b1027e0c1447184e998be30da182c13f118a0ee41b38627050a178c3738305100212c40fd8247194e13a2547c2d9012a0b4c1f785bb0bb633bc40848ef8262302a182c06b010e0c1440046e7885a2fdc4774305846a34fa151c6cf05460c1448f41078462041c3734a5987da009c4c64a2d8cc617042f085ef10a209244ff861d086e297a373c1ad052d0c1616c830505460764367837b11c6081c2e08a230dce1ba447488010d96092442885ef012a23143758a2991ae0ac427684a3114a21e41b383b9059a28a41008131098226fc3ac842b08321d945f6870294530ee40358aa30ebe1cac0a8896d12850c1615186cf060a247a4f0c3ed13bf009c4cec09505aa2636289899c923f22340138513027e26ec0af430586f60b6418286eb8b8a12b448f43058bc60a8c0ec86cf11ae081c375830511de2b5c400881b12ab09746b24305914a21e42f187950f3625b43ae8b3b0c621a142b08535012a0c1423288c4920718343cd875d0d0a235a477c23512a90a8e15186ce86930d9c1dc834890f715244a089de8f8b26ec2bd47b3882e183a3c0c66918991d7e27688ee8e2b2374446881b11ae273c29b875f188d1bbe3b98850854734e402540af815e122a025c04b0c4e0a141bd806710620a8c4688781119d0a8e02582a3119d158e2f186ef1252292c0bd860c8547012c313828506f6019c41880b10fbe158c33886490546205c38a86f912522b5c465814d05ad1c56313828506f6019c02588310ac602c43ef86710c920a8c40b8c93035214442bd4671850e233a2b1c04b119e189c142837b00ce012c5048830855b043434d42a384be097448188d08203051c516404b8c4e0a141bd8067009620dc142862706f6019c0258101191e20e2088c287106d012e080804b0c4e0a14058811102620dec47185c1151d0a66511837b01210a265c286aa8223012c098810102220b6c15682850c4e02c4144878118162eac0358d9b17a90a263c087e6822316ec080804b02620a1431380b118be07f43f38245048e2074401828705450406142862706f6019c0888101106d05fe01787ec82030444313828506f6019c20f85e301621f341e28605050e24c44f58c3d05320402088c5e302220a240bf8be112620a645e2448195fe206a144c6270c0a0a140888671083e012c0bf83c510f21f0c452828908c612042e288d70ac608cc10e8cbd10a1158e1e2810f083e178c3258b410f2a1e843cd879f12da1c0439787530c620a5c03784910336014452c869b026e19da240c41f078a0a243e18879021e178c098864b0402367c0358b41138e1e6c37c874f0f4e1cbc248834b17820a5c0d48051131a36540c8c4fb102105fe08882850c4e0642088c5e3009604c42dd82ad0222330c49841118b76107c02581310c96189c14280b10f621f4c47a8a8116821f743ca8ca112da1f54605806b02220b6c0bf8afc855b0a14313848082ff192c20f8b410f2a25b42f1863108b60f0c3cf8753069e1e6c39786ed159e)) (q (ReplayFast.packedGroup 6 0x1f0c43c888d0e460ac404a88c519160ee416684db02721c24395857f17ea2a2a00ec1530fca128c2698023117220dc04d8627050a02c43e18879076a0fb41eb888d118a1c8c15882cd09b61c24395875905ca29345fa8cf71516007226dc09b14b112f60a984d31172008c41b809b0c4e0a143f280b1097a277c0a987e50bc6008c41b822f0c92235c04d81dd114a1f0c43c888d0562240c2cb80950a5e231464583b9027201cc607813a897b054c3f288d70bc6008c41b822f0c9222e404d8627050a02c423e88a510f20ed41f683d7111a231427682b1120629641668c0f0a6a14bc38482e1149a1c0c37444978bde3192065c66314ae07cc428806b0106200408b8d790196297a233c5af0c02180c182c2c30729054e011815306090546324822f0bc60b245a0840f1ace14d467589cf03a6128c04d841b0e2e1b240a8875919ee119c09d82a7017e1bcc35344678eb21b6458284c100d624b20a8c76512da27244a181508593074c251809b0f2a1e6c3b2896d0d661d744e4894306de33dc3634153850a189c164862702a50cb61ee83ef13da02c2182c0230f9a0c1404d8aa30fb616e464e43058f9a026c5518c530fb50bd663e84430cc6297c3c488fe8333153c500402383b2008c0cc82f513a222e217ac1d90046343c0cc89d10c4e0a1427e88b70b960b2669580b08333076401187db0fca314c0cc420f864630420f3c669199903f61238a02802b005400984da8047189c0118b190046189c07e8a55173503f6011862701fa1f340a9c09513d903f62dd80230c4e2e6c27b86cb1a6e2d8c1da864509fa16ec2ca85910fce1f7c0a988f5083e12f45a9879b00d61cbc6058b97145d008e551883700462a8c07e88dd0c92238c02585c10d82189c14284e881fb2a8c3f284d31546192447185c10096189c1bd8095123e079c462872311ae0ee416684a3056203f4482875b05ea1e0a07ec7670e72135c3168c8681e710e4698402395461f9441b802310a20b241078793170a03cc04a85c1154623742f787e50096231448f81e701fa18cc4b4834881fb0b341dc85ef08ce03f450c86f681fb2a8c45287c3005a0a4c14a8107035603f434d86c914510b265518627050a134c182888d09f20a0c0d38be8841f2a8c3f28b7b15462374471802310a217bc3f2883700960dec107891f0c6a27842cb86ea841f2a8c42287e480472a8c41b804b0046238c2e082490d81008e55187e5106e012c313837b050a09ec48686e709a60c14107888d09f20fb40118095184e0b24184832d08f6125a373caa30fca012c41b827b11ba1b9c400808718aa2b1c2e2888d11ae165c31a46e795461f940258095118a178c373484580961b9e1b3891f0772247c1bd86e713c20ac4375c6eb11ad1f062368a128a8b0fbc0d944fd998a22ba0a9c09b02a615143f287cd0faa16ec27e47939002288c41b46358c6a206a079c0cf0f26274c422404d852a0a4c02680f28d0306ac340469584721f0203ac64d0d29003e03a800e9777191c65345eb8bd631ba4eac09b13a926fe27689be970f08e467443d181360f420adc64b02b521161428c16828b170c0a2468184661a02145c28b17751a5610288448023004434a45ed8bc617b225dc09b0975003e15a800e9603093c5c3482588262c0227ac4f51049329e11d8d0498df172c6884c658136362a176c5bf05d92126102884883ef19240fb4c6387e2325261dc2391875313e11d8c4e87a30edc1e8476d8b9e1db262fc64d1a75092e324824a8c7b088c31e46c18cc61b024afc26312bd01ce0ea807297f719345fd4ae58c8e2b92624c5c31a011d7e2e7875e961716ec5854c37849a36921a4c5cf069128ee0128a3a952716f454949c98b9e272260bc0cf18c9078e2f981e295af192456b4bed8cd628823dac2050f692f7e3238d60828b12b40a241018b8a04025e2c28519cd133e2de84ce975b09446bb49718b6e25c25c6c66d1a910cc619882c6970b206c4e9883696d307540f64b5b820601e4053495597722edc5ef46359002255441b45ed8bd617b42cd863496af10a429a860a868f18c41558346962319a44c84af78a16053438648a186ce0ac42518a45133a01ac3ac88a118152bae11785e30c92333c38187171aa21b6447e896d0df6250c15682949547012c6958cff07aa025a522c36715462674395487b845e19244e7813510f61e82516c5110cd22d8c0508834933b0b3469240a18a2219a456680a0922319a4489487b8dc62b22156c0ff05591e0e1dc8aa28dd31c841a946e592221cb2367c7950f421cdc4b687010692250c3188cfd0ac204345a44113912e0d9c19e8341067e2e02079c0f302251b2e3c087cd07de291214cc07f082e2d5c03f84170c1e1e843cd86e30e5e2da451a800d0d89081e2f1820b175a294a0fbc1030f0504de2e089150b82198c360826106f60264048402d83ba081c102883703ee170448a80990531003e01681370032003c5c641f783ba081c10288370c4e07dc16bc14d0b8a07f414282d68d2f0534283809905b21c320fbc20703ba081441b81f70a4313ec3e241f783ee1482315c513054518a628989bb1a1601022d2c149192114860ee8207111a144c10287c5106d0a8e4dd815683ef077410388dd11ae238c3248205106e0f1c1588597103605240e181f703f6091415141f78c92) (ReplayFast.packedGroup 6 0xa1c0a28cf51886367c41a43319622008a18bc099058f367404b402380460b241e785b90c4e0b1c0b5c16b115e0b3a185cad7035a1e8433f86e310910b266be801c858f079c01142a3827204d41178649040a040c03b82950df223dc49481ed1ace33ac20d81d502750546117820501360542103c205020601dc4f1829482ff05fc4f541dd848e2ab20dec3cf02d63114167416b8b720f3c1ba879108ee0c242048d9882a3117c65140d187920f0445f40cb88020db41d14023850a008c04d8aa3117622d46c180cb116e026c31382850142019a065c09b1546220c065809b154604d440981c3026235b2065c09b1546192425184ed01a2204c0e185110c4e0a140338873112611f400e820519fe0ed40a887f7005e21440e9849714fe14d4065415193862132083c3570aa62f62065c5a314fe1b7429784030861008e00e8099020e008c41688331072209c4188aa30c920f1c158841f021e04442ca83870a22220439a4023820e007404c80230b96032c1fa815119ea22da0a8c5cb02a233d446f41518b9616ec04c8d9f028a0a1c621414599ea2332011c107003a2a8c44188bb116a22cc1e4810f0c92144400e8099050e2a8c0a28813029212345ff801700461fda0a2c64915ae22043d04107820e2a8c2e58a2c820f14443348b631059034629b8c38819716ec2ed88af102102062dd86690f022af40ac4023803a040c6998c0b048a01ac42886e50159007631382850046054c41b87e5013602c400e80810196034446b8107026a0d6c40d851319c1034622180d0820f0f8c33184430b7e04c441b88d701a604d42d785f50bee206c1ca8d3103862a540a2816b1219032e0408131003a032c08380cb02a6008c41b808102621f9446b81351036009c28989ca8197020409880cb0a0e0a8a08bc4ab0991032e08b885102a6235c44688e30fca008c41b809b0c4e0a14058801d07c622943e18879012a032c18b88c5100213b40a841a3886a145a0a2c331058e0cbc0c6411782a6008c41b808111ae04d440d87730fc9041e286898a81a303bc2fc81068103054c3f2801d004620dc04d8627050a02c41f18081004e0342040c1530fca008c41b809b0c4e0a1405880810832020400e81530fca008c3138285106e026c05883e30b7e0bd436080d3011216b42fc81bd04c9041e22183e30b7e0bd436080ef011209942fa85f7028a34c2077c66314d9034e221866305da23fc1bb8a5e810302040a987e5004e008c41b809b0c4e0a14058801d07c603464c6809515060b52040c02302a6007431382850fca020440080cb906e026c058844507c602241cb8779022e02dc01088f31a7a050409e833101dd02060a980cb0fca007401188370136189c14280b107c602541698b1311ba23142e184b511c6178c1178649114a1f0c43c80d11ace183c20d8323081e068c42881d3020e1b640f8806b00e20204069839915a208341b286a48347054c6c987e481a3054c3f285e3004620dc11786490f2a1e8437687010dc6141c6c7885103a6083458280d1052e06a454241078c920e7c217822f0836074c2f1809b0dda25b4106820b167618c44a180d30a3e081c5a48b051346041a065c1530fca007401188370136189c14280b107c6025446288d7111a238c1178649114a1f0c43c80cb139e206c18b84ed0345032e0a987e5004620dc04d8095118a235c44688e30bc619243e188790f2a25b4318855f03ba2144065831683bb054c3f28023106e0254471822f0c9209ec02080210382329438a41a382a21bba065c4ed0591013620582ce803b008c0a988370136189c14287e50162007402688e3019604c435840cb82a60134471801d1172008c41b809b0c4e0a143f280b10cc615244a085bd097a077406586d90dc225b449b830b07da14141ad84c70b1e161415581a30abe24344fd849d081e112c22b880101060e342cd86388617054c02688e3003a008c41b809b0c4e0a143f280b10cc615242838afd058a0c2c1ab858518e2136c58983d705a501360a987e5003a26dc02641e1804e26d2026c02302a620dc32488b9013607742f181e10b422d0c1c2888d003a189c14287e5016211f445287c310f2141c18b84a716f604c42f1822f0c9212d404d81dd077201346b3860f0a5a0c8c20b84cb0a7a1c5c155813300e619ea0f0c1530fca2dec0a987e5004620dc04d8627050a02c445c8385062e22342f1822f0c92007425a81dd08fa22943e1887906ce0ee462781e1082e10a40268d670736206c29e87730bd613e60e98850873708bc04d8133199e060438b8c930d8a1a8437c404d8f2a1e8439b896d0e020d244a1804c83c3026c4ad81e116a50e160a9888d004620dc11788b9013607743f283850b4207ac36c8737062e025446283b9193d0e160a9888d004620dc11786491172026c0ee87e5062e0254462836707720b341c28497181e0e6c42884291432008c0a98837045e192404d88b903ba1f9445287c310f21b643ca81f303d61dcc04286c51036333c38b4385859a178c04d8a190db21e541c281f2803b054c00e87e509d323745418027062f0c5c46e44db8cc615ac2b8890d14de127a25ec663042e08ac1168851103620042a88d78803b054c01188370136189c14287e5016212f447188d709a600744ef81530fca134c01188b9106e026c31382850162))))) (q (q (q (ReplayFast.packedGroup 6 0x1e9c49b8909181a0e3c00886870b36167c1b4842b09da130c29881e903562fbc4aa863885070a0c5198322866328cc20388b88507008c12485c1003a02643138285122a07d4141803f00520422191c01d004602642e0858912290c161158135149105ee0e982170bde00741028075111a22943e18023071a2004131881b026a02cc52b80ff021a1b6436f88fd0dda25b448486fb041618c4149816502c605ec01e8c470d99044604c820502210ace1598aa2819720b404d80ca8567026c2e5878e8553026c55141618b5e17d42fb830482a325845c540cb8c4e019c4164075991e008a026c5e31262192414a829301fe04340d5869f0d061d1c200846913e9008e01188e300ea03dc44688a50f86007406583a108ce20dc102804d1036052c0a888b918fe170c15988010552214410781d317aa233c1e58983095a01ac09781ed02c22ad436c42a9804600743e188a5111a238c03a80f708ce20dc026881b02a222e41598afe82a3052c102809b0bc619242838b4f055618dc37c87a719fa0a4c31880ff021a2e22026c02311c6119c41b801d00ea03dc06583a1111a054445c82b310020c8c428804d05520f2446743238b86192400e82050a0e026c1d080f7114a1f0c10781d3177a2f5467e8293119e04340d58563088a1a7c3d3874716760504234811707fe3122154c02300ea223447180f701960e84233883702a222e4324801d040a0acc40085c318fe026c45287c310f20264154804d119e043c5ea8ca30df21bec22b845b12521ab46b38b41199e32a4191840f0e2e1b143b88c6b058601ac1ce42b38046238c2338837003a081403a80f7019619241c68be110a201344674151803a081404d8649114a1f0c43c83c706622bb420b842905661be43d38cfd05262cec07f810d03561dfa07bc21d0815032e01188c5111a01d41698b1311ba0b3400e83c10c4e2e9425a88e30bc6192445287c310f20d1c2338837040a054420c8345083633f414980ff021a10bc3d387ad0f5624a4394871b1ace2d0419180cb0862146c28c80f70da910be4a186d48837178c32486f70df225b44948b3b0c62359c5a084650ac221721a2c2050bc61924081807719fa1bdc37c896d125235543188d67083610bc1a2441982a20814324848108321c043718cfd052603fc08681ab0cfe2c3c4244481840a1924081807719fa11de37d86ad014d0d1e00e83c1096a238c2f18649114a1f0c43c84070d2e141c41b8aed082e10a43678d6715d6206c29e814b0a320d1c5a744198e821e845a080cb0831119e03a801d0132119a159c07f0c6e0acc34a4467829a141c386441994a62d0466783230861102e1198508880314ec299871c809b0dd402681a3055318043aa404d87960dd42e18c83009a0aa21a9c41706d22d4a03ac02306a6233c47188d7114a1f0c43c801d00ea214410e83311172100423b8be1106e281c40044018046007404c8627050a081441b8a330b8e2454046840a8663178c00e8407126109ee50388b880eb00740118353119e043c47188d70bc6192444688a50f8621e413d8be110020cc445c81dd106e026c117830b19fa328c37c845b125201d42788ceb0e32294a198c01d0f6a0cc441b427b803a0f242f187c310f20814203827b106e22e45198041042a091c12280431002206c5728c5f0a6e1e543cb896d069a016446e85cb1b290d4e011801d10f21f0c45288e311ae0d4c428846708ee20dc23e840111720264313828508320b2223bc21d0bc6192404d820f03a60c2c0cdc7d9177a0a4c08686d50336065c3d2863088cf008c46b8285003a02641a9885108fa100445c8205106e189c04b84199466171c1ba83cb197e102e13582831996122a200c023111a0ac4471821d0bc6192445287c310f200742038401106e026c107830b041218dc5de8293021a1e9c5b744018046100416483a10046101c4718649111a00741e382b117f2200410e8c0f114a1f0c04c840b177a0a54149810d0352106446e8059199623c220cc5e30c92128c27685970daa250c3b484d88817178c32488a510f2007437b86f90df625b449486ad1676273c5ab8ceb103619f40a4825d0e8e07ec234806b1771101e00e8205005a20dc200c5cb0a4223721a9c02311ae238c45287c310f200741a98837054620041c2830b845e08143248ad7026a092c3d081ab06161c0407f8cfc870b00bc40d42a3845e1924151820686a7008c471888d003a0264164833111720f2c2e38c2f103604fc29b8ad718421c343cd81a309d613ec408875d1906128c64b433184f6192400e805911ba172c2cb802d03ee120202cc4fb008204fc02c41458d1a1c7c1a94023803a008c0a2833111a20e1442884010c4e0a144c88d9d09ea22ec5ac8aa28803026442987af0e020a1c5d58bd4870b35f428585b70bb633d43138b59154622ec1e783d68553119c1c24145803a0c5c0a2420f8c920e340e9809b0bc61bdc154820e87af0dd42db82cf08ee180c60c439b85860e66301896281a3034444380d1077e22121cbc60305850e36102810300ee2e82107c1d3045e081404d85e30c921bdc37c86ed12da23dc494820d167624cc6b3839f01ea101c036820e870b0dd45358755189105163138285066205141b6c09b00cd05161988023003a02640a28af71059051655185cb0a1616dc04c85db07ea) (q (ReplayFast.packedGroup 6 0x7400888b9009a20dc03e809b050a189c006882b097a000c331835b01a629d447e86fb0dbe24243708a8900fe006446b8103052202744628a6711ba028c2518017026e14b42898b14813b00741dd80fc809b004445c8003013a0134025409d8022027445c413783522982026c6270b9601345d24019802222e403e800d0006007431383b50032191432588cf06b60f4c4628ba506ce027441b80d300fe12f453a86d90dc21cdc54489371aa6103c05380f9179e115c1d240fd803a29d43708a8916b50276008800d026e007200cc01111720034001801d0132006410a80fd106e170404e40fd802200343138285013612f44154019876a004445c807d001a229443c8003003a189c1428019106e026c415807f08fa198c1ad80d3040e29d440086d90dc223f4225896d126e1bec2f68cfd0c6603e422b8bce81a720dc46b81351036144c4ee4019802222e40068003003a02642e080191002098404ec6c100960fdc2e5804d94ce237200cc3b500fa0074081807908ee0a52006c019001a26cc001402d87be16c425581a30e910066008801d10f21f0c45288d711c6006441b830b103608bc102809b0bc619241518801005e214410781d30335006600888d70022000c00c881b0292144c6484019801a281c519828502ee09ac00888e30c9200740068a33042a273c3d08701000607744008103052e06a4289857a801b004447180191172004407b8649114a1f0c00e807d009a214404e883700fe0034016404d8022007403e81f7100203dc04e8837001a206c0a5854d0391003600e807f0c92004445287c310f2003437c88f7125235546a88ccf082e10a438b400d803a004443c87c3114a19242f1800d013633f4149804d01fe04340d582990cfd003603f83bb06a62bb421480cb0df223dc482869514ea00344d540cb99fa0a4c07f810d03561a0433f87a10dc6354204ec62705ad01f600884068033004446b88b911c6006441b801100fa231445287c3003a01fc43d822f040a000c2f1864914ce23740fb8801019633f4149809d01fe0434428842f0f462b72065c01d00fe08bc102809b002222943e188790df2336c64c409d80220e1203ec011003a01fc43d881b114a1f0c11782050c920eec6278801005e2144016c209041e2b740e980ff021a0a4c36c86d50dda065c52540198022238c16480030742004445c88d7003a299c46e85cb094600b40fb88010a2601f442880190b4a206a00cc21d005a178c3248011114a1f0c43c801d139e092c0d587a10f361c043978295009a0ab420b836912b600640eb809d0cee0ae451a407d848e23a407e81f90c55006603e8b528023000c16483d919360b2400183d9192a14541428011056607bc065401180220b2400183d9192a0a1400c80cb055220e200cc01d050a032c551809b003230f4047c23502fd01d60a8885080472b9403b8b548033044441688311072310c5514011959a000e00e807510f21f0c452888d050620dc04d8205003221442f7821703a6000c467810f0c960f245ea86f70df61bfc376896d0d5a1d4c1068a4b176218c43198ca901a6147c0ce845b16fa124433c867b084a1c5a001c075004600442df80030d81006603a801d0132008c16482830006004400c808f103616fc2fc88990ab2151c41b860506f6228c1168171119e192c0e1818b017304c4103408f80ea008c00180110bf2023c6c6855909563562047c075050620dc115801d0132008c164800300220064467864b021e16fc1bd82050c0a235c09a8305040e115c40088a3160100662fc83750b7e110c1e5897f0c460e541978c2512ca11b4509808e8023000c03a8283106e026c164888d0046007431382851172019c1e3807f097a1b0433185a70b5616f446b82b1002221442f781d3176a1b6437086ed126e08341c780b9081e18843b58a5e802301d414188370136189c1428067004622e425e801d040a223400186c10b7a235c15886370d560f1c164801116b62002008c6631af21f0452f4003803a01d41418837040a026c44687c310f20a1410a801910a217bc0e98011119e043c32583c917aa1bdc37d86ed12da1ab41068a4b176218c43198ca90a3e067422d80d3000605dc13280cf0cf1034e03680a680230b2400880230b7e110c1e580d302c203ba069c02300220b244bf806b06ea110c2df83cb072a01d41418837003221440e985ef042a0074102809b01320a1446b8c2502f60c9c32281ed092a2a9436c845701c204944b6863904ca157c1ac40198032008c164801106ea12b44e0401980ea0a0c41b801d0046093c4008077049a206c2fc8011042a081416488d7026a07cc47e86fb00322f5446740198796034a008c215003a01d41418837040a026c44688a50f86008c31382851172019c1e3807f002221442f781d3176a1b6437086df11fa1bb449b89090df6083410580191036098c4008103017a2b84148801b03d3065c36a401990a211f441b88b900fe22341e388a510f218140bb816504ca033c00c88d715fa0aac548838f058a0da41898432803301fc1e38135056230341c7859f06d2130c29c8432802301d40118283106e026c313828500ce22e43318215111a229443c801d0bf20934127881b1002004446b85bd16790046081807f078e081404d8135056221340f986370032006c37086df0d56) (ReplayFast.packedGroup 6 0x2544237811b124103e620e82b68197000432880cb122620da065c10100021944130800305e62e8c6ad861c8003000466488e280030c2c0008206806317a401840c7831e20c4663893080030c2c0fb8000800f13dc65a40018002196c41b809b00fe001c17a8367018e0eec191835b0db21b8447e8b390e6e24dc37d81a9165e0a44207860901f209f424d885108ae00c41d184a10596199a063c001000e0bd41b383a1106e2234169832314a21b846bd88d6800f20dc065837b0132200444683c715da103c0f98a1f07f209fa000c19505b220dc04d807f0196229443c88dd05e20d9c1dd83230db21b843768937165e26ac18e84170c1209f442881d30062083425184a70e3a19d435b87050576000400380ff018d0bc640088c5064e07ce08d89508197032c37c88f70645041e32d894e819721e414a80f9064e01fc04d88c5077607cc576840f082e10a414a80f90cb62f3c237835b093e0a4c0d488a51002032c40d8b371a62041c2a982f10b1d0c9e32d835b08e233e20cac837013606541dd836711ba223416683231a4a1b62191cbb5115509fe3c38950832b2314238888d05ea21e413f829501fe065213fc65b0df223dc4008bb504fe21420cac7c3114a0a5408680f9052611c432d83c715da103c20b84291242032c36a819500810af632a878d09ee15bc27384e307562b6213fc5ff0c8615cc13f88a705790c2e65d88e911c6200412388510bd224c446782c981320a044c38801118a11c4020865b05910c16497860c857b0af421c892085eb193446786451002231423882810592254216bc0ff18210b26453892102fe10e469885fb05790b165e783f909310b06199849a857f0f1446742bd8c8615b4188844917a10ae647189c7119d0ace3568b5a855b257447340d9820601e406c42a9850e2392151c68f16b50a6609a899111950a0e116822b042e2f0a0fcc1f9106d09ce07688e284cb19444ff861d087e297a131c54f08a62762125c10f00f22d6c5e38208841f0da41c4420988420362103ccc9031d07e604c80ec82f70cfc0bd41f78cae244a0f9c3bb074233cc3548b9c83df195c0e48b9e83af355437c41d18f06316c1a441c98a2a28f20cdc4f715e9063e41b87b5119d054644b815082e326ec0c74081959a02043c08669132222444708b63157a236c1e384eb02e106660db858a82ff229c224892082fb1aac54e417b867a321c44b417191422322026c1a9009905861b383bb1a19054643a87bf1309053e0178804826f1c9435a4111848e2014080ccbb100103be65d88c481c304fc31440b9903e03b440d40b3938e1d3c660407d8bce1eca03acbb30bc622a2026c02500c5012e5e68233144900c60e98c57126500b62fb843701dd007609981f2803306643104011805e05f2001c01906f600340088003003a00c4160804d1036155c03a8837022209cc016804b14d21562016c011006200641bd800d00060b04026881b00ea20dc139801d005a0444467864b04c60934400885102a2081c462813115e6133c2ac40758aae097c0a784cf0ab228c2026c011003a000c0068019006201f441b811104560134025843b0ab22594534404d8022000c00680190062013457985590c3229a2026c01100fa20dc115801d0006003400c8031005a0444467864b058223140a88851049e200428685490172132a025c011003a000c0068019006200b44678af31b1a23142fc8074805b0b042df844307be00b43a4837712ca2c72018c00d003216fc1bd86050022000c02688011146012c40d826312be226430a8b0d057a00c41aa404b80220384467864b003a043c006860500320dec02688a31002235c2df8101009620dc0888135016621442fc862314be0ddc3b884570609012e00888d7009a20040708101119e0034302801906f6228c001801d0c4e0cc402588510432054446283cd1435012e04685bf0096297c1bb8c7d0ee20f3423c41018022233c325801d021e0034130824f106e04444288135016503860068011003216fc302837b009a228c40080e10d8103f62d084c281c3000c00c83df001a004417a866301c2265a026c01100320dec0068605003a040c02688cf0c9601f441b8111045a01dc5d08851020203f440d889d0ab2081c0db8131186d03f600888d7009a01f441b88cf0c96007411680fc8203004446b804d00fa20dc467864b003a040c03b811117422144116800d049a206c07ec135040d02761df896a80fb003400c85bf000628cc03e8914809b0074067801111ae003400c85bf00060a1422183df009a0bd4331835b0d8201ac47f82150a5a297c2a88377072a0aac04e883701a6099456486df1212130c25089c0813b000c03ec1f50c5501361ef84430b7e16bc0e88b0c809717e412486228033000c00888b9003214140068549009a200402585490b7a198c4a0844b057e2c34077404d8006004445c80190a0a00342a4804d0097012c04d8101106d013600888b9003a040c03e80030032141400685490b7a198c1ad86c11282163c10a8a93035204c4026883714ea23f437d82908033004445c800d114a21e4001801d0c4e0a1403e8019009a20dc04d882b00fe12f423e866306b6034c53a86d90dc223f44b689370df60274400844b093e125407c8457052206a409b851314be1634236855f118a18e41dd85ec813b))) (q (q (ReplayFast.packedGroup 6 0xda41b586ed1821002632a85110bba09f41ec82db0012221a070c0010b5213dc53140d9876a34b46ba40cb8df223dc5da8c408183232c3da8832817302cc00085ab0b4e11c45928cd90ae602e46718acd059d02e641b87c3114a21e403f80b9020610b4020804304fa21442f48bb503a61b6437088fd0dda1af437d879b041a082c06d8c050522184406081970a3a0c944c240b98cb62fac400805112a102ce00085bb0b82238c00085bb0166233c49885e9115502ce00085c50b76235c4a881430cb611c45f585a719b215cc4a88051100210b45848079111a0ac40744051914e05fc07989208003332400040358f6a031a016c1d7052900ae03c86da80131a144858bb480030024000802d0ca2233c21082bf005622943e1864500f2040c04c827305721be43a7829709220144455807917e617a456087950f42168c37686bf0416036c602819702f21b52016c65b001100ae322807902060a5437c86510cb60ae2004c02b040a20dc1408009078e0384446400980122544005c56f09f626ec668858c801300040158009040a20dc001800b05e6274c46e828100f20dec04c80350a5a15242a08a5f11ae128c13e895102ea02cc01683f7118a0b5451d888d09da2b4a016c02d17ba04ac31540b388e6025a01ac9d311ba233c14080cf06f6026430e861b049225444dd80350c862fac2af81751232235c2518045111a00b427683ad118a2b7c39582cd18e501161af8a60805b0ff416783b3027e16c4097400b800200ac00488cf08420264139864d020601e415c874f09220d2c37c8297035202cc46e8205106e21e43e18003005a163c2968b930c26168c2cd836b0f2a1e8460486ed0d7e1e2c06d827d01ea002c0228850805b02642898507111a235c1588af1071614dc05c4009801215bc27d855480130004067800311ba00241798951005a0d840e78a5f1a9e077a004c02b10f222943e1800100f2040c04c8273085a0024296827d12a2214402185e90c222b0c3ca87a10f36168c1b4836b0dda1afc397820b01b630140b3838e8013000404c802b04e610b443c88a50f8601e4081827d12a226ec42887850bd213ac2898507111a235c25182b1071e2ea439a8731019614bc35f890901b2036c26080bf0182002409d40358c8210245a884548057000c000802b02020bcc46782bf020600d42b782810c86115c4dd856f08420dec52e888d09de235c1d6872f0ea213ec66b8488806b35f4000802b057e040c0c280030002033c015810105e604944a888cf050a026409382bf0252190c0b085510a9e15242be88d705461cd41d6888d006a01320b0c003000200ac08082f304fa2144321855f17d6033c092895100862374467842110f222943e182850132049c15f8079020618740c18d3107fe2d6c1258bdd0d562a2405e84a10d72241456280db15960e3c41b832104be05820c1c1a90086108443c88a50f8601e4081831306520cd40318017015a1aac54486b9120a2b1410480db180a2b2c1c78837018202fc005825f15a2058640d81ab030605e434e8984825306a4000802b019e0dec23984550c822d42092c61f13b2297c1bc8473081a08440664101919e01e447182b90df22fea015c001019e000c01582f3020211bc58b802c82030004067800305e6040446280790206297c0ef89510c3615b41b0840f0b1606a41488d230df100b608082d506f6026421b802d08de2764162864312a215e42be8057092a0fe450282f6820309f42388beb03be10dc0f9402b805600044718161118900ae2388beb0002033c1428099020217f4698835700560ed41e3849d092a2234092805d025100ae2388beb0bfa34c4071847117d617f469885ff0002238c08180cf050a254431f835904d600ac0c2c1f7052100ae000863f11ba11c45f585fd1a620d5c2ff85e1085a06a40158b51032a041c446410192a204040a1c3c716122232094c30919a904064a8836104fa11c45f58001020234c41bc88e310a217a4216810303ee0a44094852d0c220a8c3d041298352238c067837b050a0264015826b04d2050c0c28a8c805710b403c8103025200ac06d82b30d7507ce1bc84711239040600088e3085a01e408085a30d150406471827d10a217a44a88361000210b403c8103019e0a140808333066a07dc14881a9025209ac134814306ca07cc1c441438b66050c096818c825306a42c7885111d204a441b881b1a8a2f220fbc2b30df50406471827d10a217a44a88361164a2374238842d020e24844468055032a04020f9c1430e562d2c0c641958a5a152c46b82b109da2ea2080c07906720aac074c38f05461cd2071c3570ade13ec195858512b20b02065c52d0a6e2f243c240018002081404c80cb04e603b43c940cb8002026407680cb0002000c04c818f057e20043e188a510f2233c474810f0c9a107c123825d10a202e42f489770c1e1e843cd879f0e021cbc3a9829700de12440d681ab195a17a4307879b0e5e1e54376835316a62f042d1820d01ea17c2065c001013203b41644001800219440ca89130202032c03f800300020bcc15f81f3081e2b1437c86ab0e9e103c467826515d2254408780e301d22fac056829108ae005c0d484890696018a0f9c101019600041be8851176a1b845448501119d0406080819592262002080c001089627642a082630622) (ReplayFast.packedGroup 6 0x206c11880011172189c1428d57084e02aa074c39f127224ca06ec80111c6000400f88cf084e193445c8103103608c414280ab81d220dc03b802c803f0e8445c801f0156037416740e9946609f413540e38a920e4407440df8b7e350c59640dd8ade11c45718beb01c634c2055c471020e2fac0d1401f955622e2005c00b0b26002c000801f0102204a00fc00b0002007c055808101b322ec29b88b4815714b44b8401f8016007c040c5b91991007e00580011176007c45a8051800221cc3de8893197620b409a8051116604444554051997620b404d85110caa17740f781c912a223e41ea88b71106157c45884a309da0b346258c46803f16dc664400b800222e440d800b0b7e114400f852d009b19444ec401f800222e400f88370156235c02888cf021e04d41158451013203644288a570dbe23f448486fb13760a044a88081009a0a42040c5f30b7e194430d8a5f06ee235c06e851314ba00941af88dd05aa128c04082f681bb0fec176404d8be611442df86510c36297c1328ae308e615bc2be86f511ba037c06e8c47009a223206cc001117211442df824f03c5014600088b90be6194c47f865312a2297c2a0803f08de0142055c00111721144074401f84c228ca005c81b11c603ac41b801f11ae002c09a85370466000445c840f088a33c446786f9021e193467e400b9036238c0758837003e235c119800b021e1934520864d021e08cc0558b868017206c47180eb106e04d429b8233119e09f442885e903a6295c47e879b0c1a19144a8800b01dd007e40d80011172170c00f80d90b5a17f42fd82c30282141c266401f800222e42e188e301d620dc2078445089e10f44678d310c9a007c4288507022e0e7c0988d730f41036640d88e301d620dc1198001117221e445287c301e6043c326801f10a217a40888533020223141df80d90536001437c88f71252032c61440d98a7614cc0e985e90c9a08cc0d681ab0302116452b89770db223f420986ed0df62fc44c2401f800222e43e188a510f2238c07588370c9a043c11980f7118a0efc00f85330a76036414d80050df223dc49480cb024f1c5c2f38c2881971b1406540d98a7614cc1df864d021e08cc0d681ab0302116452080d881c30b741a840d98c9a043c1198a731092167438b841312ed007e1df864d021e08cc00f80d90535007e326810f046606b40d580e11482007a070c64d021e167430680ab8f421c0467e401f813607b403d806d107e19cc2308693003e0384306401f877e1e543d0879f0e6e1a3c3a983a90156123c16e801e81ef170c1ba80f68223074c2f4864d0466183453b87950f4206b40d586ed0e021b8c5f889330d3601ec03686768203170c17740f7895a13ca079c6271aae233c4a8850701df046c47c8641124103ae000827a81d317cc16840e18bce034e667860d0c26167421180d281b31be44bd8a77000a23dc21184130b3a1794069c717019707b4036867a818f195455440c18a6e028609a8c4681030aac261400b8a2613ec283888d11ba235c29b8135128e242c62340018006002c0008081107608b41158217100a207c0178854813f04e433d408180160004001808110aa087410d88e714462012040c00b0002000c0408805046a08c447389d3103d0206001800b0102288c47340818006002c000823300b300bc40f400b800228dc00580590102000c1798001042a28243f68231135e201a040c00b0002085402c8a0901d5016600082830016000441b805910a208645054059906e0dfc005c001001609f45e2400b800232ec07b88e28003000c04c80010552000400188e50016234c02c80030b6a16ec47387b510750166001800111ca002c469810f02b6323c14a88e70df21ed449889c7107617a4035807910aa0444101400b8002000c1ae88c9122216dc46d83bb001620ec03f809b01422b344708a451121002e2dd8080800302640008096801314dc57840018002002406385bb050201640208205006a002c467864d083e043c15f85ab06f6026413e88510bd225dc22b8b0907fa35fa005c0c70b7603042e282050cb625441b080cb013e002c46e409f87760d9c1d0837b09a6173c16a80d3111a0b3427682b1148a267404f870905c9034e0e78025008a144c47540cb8b7625440e7865b0502030401a80ef08e22fac0288801027e2c240818079085a05544468017078e0ac414480a4818f08140fc40c18b76171446b40b98e2e02ce38382a5164100d601a8799142d02b64ce8758801300246be40a7814e16d45bc40a791c616dc46c40358f3220da004c009016600042d385a9006a029c3cc85b50b6e195450a807f11a223641da85d307b2043c44781870562237c31b84a309da1be43558291015a06a400b815f026230b2053c0010012238c0598837006a194446789510b7a235c053835f01a62e6453a40a780fe233c44682b10c6e05f201ac65b006a0f5450a403588e2169c32d8cd90ae601045f5883711c601442de8a6f1002235c083888d056230ca004c0b3000202e40c785b70caa030407080350c9a20c443b889b119a026c03f84a304fa002416d85350c0e2ed40e980310db21b841b4836b0dda2a2406c8b5b05ae029a01ac00101c202cc2db80c1006a031c065827d10ee226c466809b00fe33f416d84a30012040c07f85e9176a074c01885350db2)) (q (ReplayFast.packedGroup 6 0x17742eb8d5d0b52066a033c33703e1012e1b6886c8023012c32a828d002202743f8807d00ce208a03ec6690caa059c3e8828d1a5206d402580110c8a02743f8807d10be041421385e302f2346442c83c912ee117c075409d80962ffc41186690caa06d41b68167058d0236256893e802319744f2808d0022208a046cd3513c9012e046804b042a2822025c08d0cd219540b387d10096202c0da8d29051a191406e81dd1a321fc4213810502f2059c3e88865139e1e7c3a9809d01d706f443040dd811a19a432a81670fa2012c4058d29051a191442f80dd00fa091c3f8408d8cd219540da88231a5202341b685b902ce1f441da83c915b62162046c6690caa06d41b685b9196619a432a81670fa2012c0da8d2906da19741c0880b051a178c3228859011a2184169845f022221940778867059a12b40754129820a2eea075c5030b7204a407584c6825316e40b085b312c60d941618b810a7e05cc2af852a81df140c07784a9095e0e6a088c143139d02361b685b9079e05ac1ba83cf0b720f5c07784a902c216ca025c04b036a19a404640dd836a0a342f186551a5219a4322885f06da107c1e28111104621842dd8d33194204c442c812912e62192046c655062e0db450488228097197413582670096202c0da8d29051a191406e885f1a3205e4046885910ca302c29b89cf02621e6c3ae8c4710ce13dc68a814310c1037632e826701ea1f442dd804b101606d414685e31a5219141bd841f078a044406e88610f363284397885902fa2194550830d025105f62dd8503124607d44ab40dd8cba012c14680dd0c1e05e420f885e82f3140c07a8d15012d0586300839682871e544b68bde822334a454081b481eb03d442f81e701ea217c0b38627036a249207ac14301ea044443540f582862a3c0a1810710c6050c28180f510c22a042dd81b50bad050e631886510b2050c69c88590b76218c0b3862702c221ac0bc886709ee2e420bcc5bb02f221841ee81b50bb105e620f83c306ce23bc4df416182ce30541ee886106ce216443183c30b76288c10087f1026210844df8a5510cd050e432806b010e1fc469c88630c4a1cac398872f0eca1c3c484879b028621ac4e981610c4e059e26f80b082c3202c1e182b10f6e215c436828f182a13ac1ee886114aa219c5f384a30ebe1a1416681d10a6214e426b8a4d033e11620a1c0f515ca32ec43640f58b76085407a8c2f107a08a458587f081eb202c302823d00962a7c3f840e18bca14bc305407d820a0f14216807910b6215c0a187390d561d3c248894902ce208c0b087350e5e1afc3cd820901b62b9403e860f01ea011c18d85910b36179438187210e8a11ac05280e1074d059e04c87ef0235058603c83c5085a0e3c0a1802b10d2218408283c50e9e10b424886ab00f216ec05282df194221620a1c90512522d7a099c45f075104be10680f50c6504a629b8aee824b074c09a821f03d5046e1e28392822318141468990821b000c45e80010fd1041e1ee8c7a82070fa460a41018416067431840ff879e320a07bc309061e1572079cccf185103be28185b90952279c075c53f0a960e645b540678c8a026c43685111a5219a42138ae50162019c3cf87d10b721d4c082809d19a6218206ec86510d6202c41e853711f5012e025886b1016089c41e40d986821dec2b4401f819604cc424400b803e164c00540ab821e3162028c7410ede3202005c01f0102007c0058001013222ec028806b01b220b4683801f0132000400580d9105a1fdc0178851012e007c00088730f7a224c005817701d602ac45940d98292302a028c001117621cc3de8893003e002c0bb828500a2360c06e810f0c9a036206ec00101ba22c400f8051013621cc3de88930c4e22cc4c981ef0392264445b8883116a13b416684a301de03fc086827d10a224cc01886d90dbe0dbc3b289091392135c67b819f121d03be00080dd1162007c45981c91106014413e885103a632c206ec001003e03ac459864d021e002c02888730f7a224c06e406580ca2142075c1ef186207241674051800232ec416401f803e194402840a388e61bd2028c01f0c8a21e445287c3001605dc4718051106e08bc05188cf021e0194428802f005a2002051c65b003d014600088b91466171c0a4894b048a0804400885100d6040c245872d002e35a200fc00b003e274c41b8001117217cc028824d10a2189c4c0880100ee040c2df85510386276447f840f0ab2233c59b856d17d60d2c2c384570a2622341e4848913622b72016c0770059007e471800b003e20dc051810300ee08bc45287c302ee2544021827d10a217a40e989330db223f437686fb0416083414880bd03d103760bb80d980ca22aa016c4270059028e005801f106e000445c8879114a1f0c0bb8801005e214405188cf0157043c3268064814711140e1895102360d844908b370c8211bc1ac8d3080cb074c2f4822f052a1bdc37c86ed11ee24a4105820d1266295c1cf860d0a3a0194202807b0275007e00088b9013228cc2e3814904ba0804400806b0206025c245801701461ab437d8bfb003e233a028c5bf1a2e2cb2005c00b0caa002c493800b0b26002c32a80011176002c4098991116a0364028400b9afa002c0558651001602ac00088b90be616fc1ba85b3024a12cc2ac40ab81ba191447188010206) (ReplayFast.packedGroup 6 0x7dc0de85a9040501262c086a28063012401888cf04fe20c404d8083016206740db818e8107012409e8049119e00c460f848c8067307c0f340318ce200c446588cf04d22642018c0ad04ca066c3fd8153116610b4019884b0bd2026c0e980831686233c49986450a22024c37085dd094624dc1da8031071e0d9c1588b71117d054e4678269124d00ce467804902a6218c11f8189033604f40df816d006601540a98863009208fc5f6419b8092054c4318257150e09a446741538336233c0a988d30fbe067402481dd0919067609e80488337099c46740bb83f607f42e3809080930124056c83104fe233a024c8cf0092099404d881704d2264449280950532283c46588b3117e0b4c443853707720d9c05d88d3032a02b46234195843616a40cd40bb8532249445982651322232c29b8095117e283c44383b9032a1fec1b3809b0c4e178c05d83071096074c11b84a31a3e311a05cc5b707e22682024c817119e09a44c887df119e0a4414a82690532099411c809b113621dc4658537052e0b6442083d9116622fc03f8001032a01241b388630ff61b6437083070e6e24dc425825d033a0c7405c816a852f09944658537119e09a414c87df0472221c1438927046e22cc6158c46852b09a450a429184d20ed450a4289844623ea141c2b10d2109fe2dd82691225051e0a3895684d334a432a826884f716ec53c4273885a351a134c00311a5099e04c80030302234a132c8cf15f62342131c1f70c8502a60f3801701510986558872a84bf08840f8425d8002218c13b88d280931f7c0248a74844b2ca410841438bde15940a14189837e0622094c45f025102f611280bc83d7096c22889fd14b618820cbc07718a104ee6758179170e28e4307861303d6065c2f3813a832b10b4041823b032a07c437088fd126e1e6c5658610832b16742d18ac282fb134c0ca403f89a600fa022c17d0089001e0038044849f0af4022419b83360112126c78d0089092e52a80448493134c56f415989a60562123ca65008909166448044846f2e7c0224235989a0112114c3830089061e0c380448127024c022421d89a6323210dca2b008908465f48044841f2ce4022420789620112101c4e3008907e6272804483ef15bc02241f5895201120f9c4d305a907be269857683d3134c16741e791e201120dec4f70089069e4be8044833b105c107419780f627c20c2c657152d007611c801c808b011446681851a5623720cac1a70aed061646e81bd0fc606144338197116e0654137884e832f011436188cc832b067446f81970fc606f40c2886703ce01144668bfd1116065441a807f17961b8449b81e911aa1e0c1ae88c283d3065c4c841e7832a20d411d82230ffe0c1c4274197808a23343368657032d06760de87e3033a011446681e70d8622da0f3c045119a2ff444580450b6a2afc466865f0fc6065441a807f037a120c4c8826f0ffe2354427878303a6088451f41e3883e27320efc09b13de1cfc05841dd8042254204fc09f0e2d071615081c504e1076e330864f0161060e2fc82430cc2187a011c23b004501160c1886703b620440c18867039a09d413b80451666060c4338cd113b5011643389db039a2d7201fc35f007e144c02240f39612276a022c58d1a260112065c5071509007607980cb00f600720edc66b11b907261f485dc8307237400188e10caa065441a81c9109e060c45b80010fc620440ed88df0c9a107c1cf879b0e5e264450785dd11aa222c1da83dd05621a2446141db90222374001828f11c1060e46e800311c21954492818283af16d41be41c9800609f447041bd850e23720dac421156d06a625985290b65068e4a880210915065646e85bb157606520cec18510cd065e470800310cd06564338003197623820c7c71312a10616001800b11c1060e3f1818181da002a0bfc09f109105f627f82d3160505e60368b6882e7004443440b9894a128c05c416b8136074c2f786b281bf16fc4ff80df0bea156208fc2a1023e09c20a1c1430c72167c5bf40bd8bde083452580bd017e26e2088c6470221017e633805f0cd6249202fc2851a42283c0e685111a56017c195858d19a20d8a0b3c9c91236311a02fca0f039a1444695805f1166291c2af8277186a085445d88bd0c8e2ae43d38929157616dc5728a53116a1fdc29b8d6a82872ebc31c405f85422c9c0d3805e81df04d411b806703e20abc15a86d9054e076a075c5f30b6a289a06ec83904521fb2025ca7f0b92168456a40118022012a03ec2391b41012e28885dd076a01f40778b6107ba0f5442c89910bae0f9c5b1885f0fa2218c43285a90b4e21ac411807f0562107c0258aa1030e1cc4433870f121213b42518685098214b429b815f134a005c0a1407d8a2217741da886101ba216416989351046026c03e87d1124e26445a6885f10ca219c03f8a4480fb24d4411809b01ba216428885dd076a0fa41f7832d00fa217c431828f10ce0d9c4c8886b059a219420f82b109da0e1c4df873102be1c3c44a40dd8a22177456689e907ca1f4414380eb10be218c025807f051e21ac06e8cae82c31ce438583a308fe0b9a071c5b50a06038c60e415f826204d44d2815e81df143c1ec80ee82870ba42c740ef80221772075cb631045037600887350dc609f441e893317961134435409d971e1e0a03ec5110162)))) (q (q (q (ReplayFast.packedGroup 6 0x164507821b148e011202cc09b01a6195433580b080a3026c4528051015a216c00188ad00b222a406b8d8880b302b442d88a5000622b40288059113e026c2da8545018e01a40818a9b01fe00c2056c8a500a2016444f809b0215014602882871149016602888a5050e22942db809b00b2216c00188ad030a264463d81db01ae22a202cc8a50b6e0cfc19e809b020e142c44b8b8d00620164454899b07d2224c1e887f504b6293a02ccc01115a2e34018833f06822be433587ad141e0724394887f0692224a028c8a5013601440568117113e142c092885b0cd60162092c8a501ae275a08bc8a5015a014404d8d2b0a22042c42d800501ae361a085cd2b006214443358a0f148e072407fc87f17a6030c44940d7867e0cf419d83b507d20f741f78893112e00c420f83670c9a1cea056c7d7015a035c42d800b0009035e05687d700a200c4452851101ae21fc06a8d191125035619f8341067a0cec04d83c5083e01fc62e889707b21774322865901aa22b206bc8a501ae224c071c66b124d035e01883c9114a026c0618a7b113d03562f1898e815b1f5c452809b01a6035405685b90b6e224c44f800110b62ff443f83c7018503560698051114a0cfc19e809b076a0f541f083eb112e224c43f800100fe0d2442d8c5d0e8210b437187f512660c1c42840d3914a195c33680d3115902b62ec88a480a3229445485b500a202b443f80d50fae0f241e08031112e197c55e40d59152229406a8051076a06ca06ac0ad10fe014445288a9006201a41e18925112502b645288a9018e02b2069c00310b502b602883b5114a22a42da87d7015a197c2ea8515114902b602888a5115216d40188069077e2d9c44b4051914a22a42da8051112602b428a80c70fae00044cf885a818f14541f885df03bd02b645480511126229404d887f0186227c28580ad0fae000442d8661196d030e1a0833d0676128c27682b1190902b645288a90a16177c034805993222292028c0510c8a249c4524051914a22a42da805100620f8402c80c71159016645280030d86216a028c8a5115216d404d847d00d201443a687570e6e1d944b686e30d1e02b406180590c4e2ecc00e85ef0306214202cc8a510e200ec3dd833f06820cf404d88ad00b203ac1f483e5079e08543eb887f112e05e465483a30b3e1b1c26e40c380a21d5c347874d0eca2294454847d00d2026c20784510fea030c02c83e9032e1f5a02cc8ad0b6a175427580590946038c44f40c3914a22a423e80690b6a0cfc1a0833b0136263c2cc805909d6175a056c8a5115211f403485b5067e0d0419e833b013602b420784510fea042c082885b0fae2cfc54d88ad112e301c4c740ad914a22a423e80690b6a0cfc1a0833d0136030c02c85990b3e128c31783a3113e22b444b89d9079e03fc26285d480a32294454847d00d216d419f833b090e1d0c2078051015a074c42881d703061fd4085885a80a30cfc3a188a5115211f40348341067a026c36c86e30eca030c02c80510946225c44f83cf1839030e45288a908fa01a42da84eb0baa0fa41f287d710fe041408784ed0fea07ac42d40ad867e0cec2438743114a11f403480c3015a227a061c40f01861fd406b80d503d9030e45281d7108604945b6880e815b11f44c880698cc2193c00240658caa210202cc33d0682135a002c005040e026c05881730006239400281bd021a24ac0b9800311ca00140de81f8805b05e40bf401d82e6000c472809b016204342dc891302e6000c156400582e6000c47280ad000a08bc1158217045a079400dc14f10a100160b9800311ca0014448809b016234640864005815a05cc00188e519ca02b432281730006239404d80b10fd20764559810d003a207c08b88db000a05cc001809b016204343f481d9156623940568645003a13b404d80b102e6000c3f481d91566012c018810f10fa1f1c456802d100a01640324005824e00140b98003013602c408687e903b22acc47280ad0c8a007440f887d0f8e22b40188131011a236c27684a30272054c00d87570e9e1b8c494813b0846034a00dc3c9021e21f43e388ad003e006c0d886d50da61b44362867b0e0605e403680c306e201a4370415389b21bf4055401b821e0f2400f82d903d221f43e388ad0136006c40c834f08ae104c3c88901119205e41b782cd11ee0582016c10f0059049e0b98003013602c408687e903b22acc47280ad0c8a007440f8031024e04c40a9808d11b5054e2f2810f0a5e0c12093c1730006026c058810d0fd2076455988e5015a191400e881f022e236c276852f0095045e0b98003022e2392002c1730006026c058810d0fd2076455988e5015a191400e881f00620f24087829b000a1be437f88f712521d4c00f80d319d6236c08bc14b0119034e04d80b102e6000c3f481d9156605e440f810d11ca16e443e87c7115a00c409388490d8a05fc09881ed11b614445a38077022e0b0c40283ff005e027c1448850803f0d342118490803b1fa401883c9021e21f43e388ad02a60a6c00286f911ee24a400f8ccf003a179c6a580d282a716e443e87c70fd222b4018851102a6334c4644153835a06ac1e4810f01360b344128153003e19fc23083a90e721cdc494874d199e1bc20a9c8fd0df602aa056c1730006026c058810d124e239202cc53700b1027e04f853c8107) (ReplayFast.packedGroup 6 0x1f0c4628ba7027e23941668837027a05040ae845f0266206c46b84eb03a21ce439e84a30eda22e43ad871b011212fc67b84d7100214642b280ef03aa004a073c0b7037606cc092817b0382063c0738b2283930f6c49d888c835b06ec60f815483570c7c18c82e080a330fc33d8293035a06ac02841bf8f9a088c3f341b3824a02f2057c251175a052405780ba809714dc02541a78cd6086a00dc605044608ec00d83ae816b041c0db404b826a012a043c13f016a021c3f48001117a239468c85110e1902d605a886c829b163c2c581910abe0b3463a8c46816b069c47240398b8200e2043c8e50b7604fc043881f091a14442ed80b50401021e0d3886d029a318c0438934834f16ec55d414d829a069c58f88bc834f141c1bd814d0b8a12b40f08952834b143c0d9418b8dae0bf205ec9db02462882049c6ed017901560c9818b00aa069202fc16d05f5008e3358023037a086c2ee85a900be06240fc405f80be06fc3358277117a008c0d3824b1176024c3fb8307108e191c45a828703a601f40e44093819e024a011c05f04ee19ac0e68023007e276a011c66b050e06fc44180230fee0c1c42381d3157616dc2da88b51176361454382571026251448580c0804719ac48981bf0cd614440e687db04ee22f42db85b5116a22ec4ba80230b1a163c29181ee804719ac28885dd050e008c0ce81d782f6276a011c2850206276c011805b02bd072640981c584ae04620dfc51104f620b20d2c1a5008106de11f81c5024609c20c4c07502060b4a0a3c25301aa288204fc09f010f22442dd88db010e215454f8805028e274445e40878432191408f865d11ce14dc2f4860d0f36021c17588bc810f14dc15880870786107c0988c76810f16ec0a38805010e08020a3c2310562191408f865d0786108447385370c262bc43cd81bd0e5e176c1c383dd1531027e2dd83430a06051a006c00d013d02f600680bc82a300344804145801a0512089c00d09e1035e006828a81a7003415340ad801a1c0a045c00d0d0500f6006803c80b3003438b4051801a19fa022c213117100ee5df8367063a2d2201cc25503f900de3e580011015003600688a4803b04fc4ed81bb004a0552006c511015a21fc022801d105216ec02888a90116224c069800d083e0f0c5f1874f120a24a401b85910b2a183c567821500d607fa01bc0ad10fe022c44980d3001a0f0c02888a9083e011400e88290b760c0c18082ff007600e401b833f067a0cec02c80d70fae166c39d88ed02a1035e056887f008a007441485bb0116224c02888a9067e0d0419d800d00b2107c1e187d7131e22b432c85db01ae216a056c01d1052022c44980511152062428780ad00b22abc3eb40ad8a1e0624022801d105216ec04588930b222abc2ed87d7076a0f6400081130159034e00e81b6818701d469640458c8a007441485bb0116224c02888a906060c0417f803b007200dc19e833b0bb2175c1da84eb01a6227c0df887f0562011417081510e16040c482841f172e030c0de41bf8c8a062600e88290b762a9a022c01d105216ec0458893008a173c10d40d38c8a2642045c0511152034c452801d1052022c3238cbb1159022e0e4809701a6062443f81c9112e0ef40df88a5003a20a419f833d06760fa40458979068613ac0eb8365135a2f6c39d41d781160fa42dc894c8393367445241bf914a16e4181830105fe00ec01c8037037e172c45686550b9e26240a841bf831222940de88a5003a20a4181830105fe00ec01c8037037e05441e78d36837f22941d085cd05a6001c45641899a322292069c189001b0144452810701a600320c4c8a5027716e407f85d8801b216c00688ac816304ec0c44051914a1444452865d016201440dbcb63105106ce0b6858e816302c441481b3115a06dc4524045867e0cf419d8044836f193c11a41b3836602c441488a50006216c12a8d32836702c409f88288313062418840ef816203ba0d8c5cf1339050e2e78142820317bc080412f8bde04ba009c0130d8d04ce2e68132830302640c040058cca00120cec47d07e9066e23e8474806312740184197893600c20cac4950061063e24f8030824304840184123824600c20c4c4370061061e21a8030830b0f2c018418387da00c20bfc493006105ee1b0803082db0d6c018416188de00c20a9c4710061053e22080308277111c0184127888a00c2092c66f0061047e3348030823b0f8c018411787de00c2085c6630061041e336803082070f5401840ff87c200c206ac11d0061034e32b803081a30f7c01840058ca2198c00240c7848619940e6811e8067073401940b1803a229202cc0d300b200c203ac3eb006101a60de8655032a35742ee404586ce2d9200ec051037a011445485b5051e31842eb865f0039011602881bd013601143eb8069113e01d42ee821b076a16a42d385b9112601fc058803107d60f5443f889702f6316c3c140b18002216c03f85dd00a20cfc1a0809b083e035443f8aa10e56061c4b68af9115901d630280d3006201d44498059878a016203ac0d3037a0cfc19e84e11a2a225c06883a901a600c4322873712ce1d343d4874300ea043c056c8ad0cb2216a034c0450fae01440de809b03ea264463d83b500b2224c49581f880b3034c01886450c0a000420f885b17c619643a688ad12da01d2022c051037a)) (q (ReplayFast.packedGroup 6 0x206a007c00f103500a640d8029103a003e633800e8053206c00781070052205401dc103142900a640d800f020e1444061880d005208dc40d800f020e177407f8813076a173c64f40299036144400781070bba03fc409801701320a1c3a087390dc6241401587eb01aa0c1c5f68809042a2f2c5f2402181fe1752007c017001e202a00bc0170f950026004881a802f008440d8003103e195400b40218026202a00bc069002e025440a4017999216ec403809b0b6a20744c88a0f101a24944098115059a0ee41b385110bba045c20f83871a4a1caa007c81b0006060440f40098caa19ac40f80031015001602689bb007600843f28009106e003c45c8045002e09bc42881d313b600a40028b0911ae2c6c44684a309da0ac4400803d0442206c0338a1104b215440988054802f20dc137885103a609dc4ed88e3044603cc44683c70092235c25184ed0562019c09881570086103c00b40498a0e014c02d8157026218f2021c88d09d6235c25182b1007a206c5bb88e3002e107c21681b304ae200201ec21f026a019a00bc2230bd2223427587c310f2235c2518d45056212ec5d4806706d20dac29785350019003e004804d137600ec01087e5002e003a014c0050051003e47188370f8621e44ed827704de010c4728851000a2c2458d80df111a200410a82591036003c46b80298a0e15245ae400f80ee074c251813509da07c400780930db1005e0048837009a26ec01d80210fca1f0c014881b13b609dc13788e510a2013c01e8123024a02f412b880102f6065c0c78457076a061406888c5002e223201ec81b007a109c40082570232135409e8048807b010c01e404f84de09dc40d89db0086103c01e840f04ee23942f1826f10a2276c04d814f030e34c4027839f0f2a25b4318855f024a05ec59a404f8c8a05ec2a181990a4e149450e403d90a2088c0e988e50bc6026c3e18647073e1e54376896d025e082c08086310a3e00f40b4401780be01dc11181d301360b341d487410e7a1b8c347870f03e204c40ab815509d6005c0a182e705ca0294027831501f6051202fc3bf0251014e092805280b72394322864700a7141c0bd80398b1a163c291817c805300a406588d6805320dc11c837b01361f943e18879094614dc014826f10a2074c2f480390eb21d8c3ae86b30dc61e6c6a6861100da100c2c18372807320dc09a84a3014212fc44684eb00bd00a641b8239005209dc08888e4805309dc41b8135024a0e8429b84b502ee181404d81b313b609bc14e8b0902f609b4446812709da065c0a680f708f5002609f8008803b0eec29b8c12801301344dd803b0042055400b803911c6055c13b87e5003a09bc04b802910a209d4029805b00c6206c1138009053e094c400806b0eea17140ba820103520dd4048406b90360e8444688e311ca178c27588d700e222e463f85c7018e01ac0d4817d0b161574199832f072a0ed40c281050d5e2b92038c3c704e50026446803911c625cc05d81cb1466235c3228125001222e2031c251015e072c2c08192809b26ec01087e510d2000c000806311ca22e441b85c7140e28cc140827d008201c404b80cd06ea0134135815500a6055c03d85b317ba05bc188863f0c760d6203dc12d096606342a985810af22b8c698404d86ea17cc05185b30966156452f804c80e321a401087e500c6271202fc9db03762c1a01dc1910aea06443e2881b032200843f287c310f220dc04d803b00c621a413780f3039a2144446815d02ae074c00b802904ee010c47285ef012e087c098837500be05041e488d70256091c10882450596157c03881f100d601ec036894d0cf616fc4718647022627cc11240718bde1b6437086ed12da1c44525863902c605945b98b7d055e0b8a02fc18500bd018e00182050016239202fc191024a06cc14e89db048e33441d88030807720dc04d81910fca1f0c45c8045000221a413780f3039a2144446815d02ae087c0e983c7002e04c4014827703e2010c47286d90dc217bc376896d151224dc106820b014a03c40b1816501161d2c3be85670c6218e401d8bb7090a11a2010c4e91b02004c434800311ca02fc1d0807100be2e9c05b808911ae092440d885104321f0c4a8804300420424098813f1a4e056445c80630a5a14dc47185bf009a1144483865101bd018e0e984ed059a059c05087590dda1cdc5a283a70752067c2cd84611662036202fc0bf074207cc04488d70492004c434800311ca355c02f888d12a200840e7817b0212018c09883b5023a349c45c405f8a26017a05bc01310d2000c13e88e480e3004c434800303462392031c1210042018c05b807101ca063a02fc0270306017a044c5070111056641b8003107604ce4a8802107e503be3268bf703c5034e001883a817f025405f40c78b8e080205fc0bf0a22231205fc0bf127a254205fc01310c2000c464408993762a12038cb23031d004e60f83f300262654446403383a6097a009c095035a04c40198089076a03bc43c87c3118a092409f82cd106e050446b84a309da349c45c811d027a206c13b88e508be04cc3b687390e7a1d6c387871b097e030467b81ab09ae14c4471856501a6199458d80c70026364442881d500e202fc34c40ef882a0222073c4a309da306a044cc1f035e276c07380b704ee27dc0198159035a01ac0dd813110f2) (ReplayFast.packedGroup 6 0x2e0008013002201b4001887d010e056c28880bf191e0cb44bc83a111ce22f40f980151122009c17c400780be0232000c13304fa195449a802f010209dc00881810fb60a1c2c981b90016003400383c30002107c53e87d30f62006432688510bd2074c03d80e90f2a1e843cf80850dda1c043a98025012600c403b834b0922035c14940318a5a01c45788068804b19340284019800e0204005865501060934127819c8017002c1af89508017002c287865514860102005c50f051e01946c483f104ee009400883d900ce0ed428780070caa0004018803d012600bc107858f01da08bc10e852d05ee0aac0058018806309dc008800700ca36241f880010c9a00dc03483d900ce0ed465d802f012a03b409a8537009600c43ed801906ce12dc4ea8c4080031f9c00088ba806f19540b880251b1209dc00883d900ce1954003803707e20ed428780650a5a152c0388549062217f465d802f012a026c01887e70fb60064326841f0556184c17b8795059607cc39b8c8708ae098a018c2770302004200cc7e70fb6193420f83670e660e1a003c655000e143c03a816d1486010400c815302c200c40c781cf165500c602b805d05f607cc10740198caa001c03a816d0a1e290c0208c1d00ca00c44ac805703160692006c7d50002220a003c655142a09dc00881810312001c32a813b132209dc08b8069094632ec01780ed02060ed43e987b10faa00643ee87db09da1f9c0dc82b100e6244c2d38043015a013c29a85370a5e105c36c8759001a337a01bc30f006d00fe0b980450026073450a8927050e0ed4011841f04ee1fa43e3887d0036236c03f8ac50d5602a425189db007e224455087350e621b8c4848a75018202240508804808b29ec0b9403d807a24d200ac5cf002900f601e80af016100f604c8091007a01140018655010d02c60588655021902c6335801080d301a445a40af812202bc008803d807a34ca057c0030102021a056c36709460ac40278b7480d301a4432409d85620272052c13b0bb2045c0864009816a0022051c1b7001102860e2800880ab0154004408d811a002204ac17713d5024e0e1800881230524004408b84ae002201ec2510011005616683b706ce107c15884ed070e1cac398872f0e6e1d9438789090f360d2452682e10d0a038418c8014806717a4216838f0e6a1cbc371879b006600f425c89a88113266401ec72f0f361cac09c809b0bd2074c4d486b30a5e14d401e406181161c9a021c4a30125006608580430fd2000c3e8806101121f9404787d50b6a00643e682430f9e074c2f7825b0f92069c63483b5020603fc3ee87db1a0e29ec14187e0811f01d44fc408980861fa400181b30fa100665388255003101863f2806101621504085817080c3010c3f480030fa205fc63487e48087042c0448043016215042b6858700c206840204043808603ac3f24043821617cc53687e1011e153c2a0831102c2098c251852d0112185c04881950fca01d402180ff0faa1f743ed84ed01271a1402787588123153c2a0831102c217cc085857d0c85023e08589d90b6a1f92044c5110fc901ee32681e280ef1444001858f0caa1fa2038c54d001100862dc8107004101b646d800310c901ae2f18647020a117c1df8d0280d300043f0406785b207241f287dd000222c2031c3a10026025a02fc14b0011012602480e30fb501263238285083e19ac1438abb142a16ec2db83b5006a1f8462780490f92095c120800905b6074c61d40498fa2017c02487c880bf107c1bd85e31a0e08ec540860f0fba1e6c3978a7b0fc22a843ea805387b227e2024c66b150d011607a87d0806b144401a804d0bad010e08185d4806b00bc41d8003104616dc2da80351a1e20cc2f180530f9a010c413804907b201d42e8882f0c8e2a0460185370012071413780dd1041010e02987cd005e20ec01a8d0f0006208c16c8043020e2854022882f00be1fb4015872b046e0d9c1e381b080bf343c017883b0006208c0218107142a0114417836700a607343e683c705b200d42db8833019e003c5f28537046e06c43ac8684808700bc41d80030086208a027c5cf059a1cdc3b28a0d069100be32a8a15005e09dc411402f8caa018c02f802f05a6001a017c65500be209c031882f132220cc1da85cf09460b3427689130302169c01a8d0f0f9a0d9c1588117009e107c0178261070d017e1f28a0f00bd018e1e783dd00bf20b400087cc80b7071c004405380260564411404f806a343c1e1841f056216d44108bc501de0d9c04a882e805f16d401a8d0f000620ec1e1841f0c9a0ac404784d10e9e25bc3f6802f001214dc5788068809b19ac32a80d3104501264138adb0092208c001883b0caa01244118d0f00021f345078826809327e44134045820609dc021c0351076178c68785b7106619ac1e1841f05b2073400987cd046e13b42e58045038a1fb408280430759011600480451a8d010e32385e30e561cbc4b6879b0ea218c430584910abe14b4611400f820e003a01ec36b06d2054200ac4a3002a09e426b819f16e615a406c877708ba02b201bc19b17d500a614680030caa339200bc5e50bce0162007c0d505410026004800f103a00a400b80991036010c01b803d100e0a1c022811b0c8e09dc40f4045934e266201ec81b0b76144401e40439036249c409403d8bae))) (q (q (ReplayFast.packedGroup 5 0x8ec00c401d803a109c08286470bc601ac30788850f421e6c3cf8b610d7e1cbc3a98023078a01e407c806f198206d4208820901b6118c0238351026e032200ec427020a191c3dc802515ce01ac3ca87a10f361e7c44286ed12da1afc397875316c2008c1e28b8300f203e40da85a30b2a301406d804706a20404030401780060044335803b00060044335801f00060044442866b002e0d9c00d4017800600443358017003704ec01140178036128c00b800f00060044335830710a200045eb80071122178c00587d50042007401a4021800600443358147002d007603f81d318ae353200dc017001e000c008866b060e2144442800117ae21bc003889100161f540de81a70bba00842dd83b5004600d41b3807f03a62e546a286d90852105c39b816b094a02cc02c400f8006004402d808b001d005e442800117ae001c44885e300161f5400180110cd61fcc00b85bb0b7216dc01a8023111201fc11d8367077610b400d801d158606f402d852d004f075c2c740178fe622140008bd7000e22442f1800b0faa000c008866b034e005c07f80230036007e4c888888037001c015872b06ce128c359801b047a007200dc003002219ac01e80a309f200d200bc00313ee0042003c003002219ac0038a14802b13b42518cb90139001e0038103000600446478063118d004e001808f0021001e00180110cd6001c0538912800f000c008800701c6008a003c00700060044335800b191e144414381cd00c6231c02985d7111e1e6403f8013042a08dc4ed80150ec61d84371893703da168c60640158d0a039c296891702bd004e0038003002219ac647851100c6231c2eb879900a6223c0e68bed002a004c11b40158ec224dc1d68a871005004e34280e70a5a04c409a8054800f000c008866b001631b43f34003802600540008285000e01b4001800b021a16e43f4887d050e244c043815b005200d400d801f0df224a40898d41002d004e0008003001604343f480150b72004c1438913010e00a401a801f803602aa00ac001001604342dc811f0149004e37c88f700020a14003806d0006002c08685b90fd221f43e382871226021c6478029009a03140164007800e000400580030fd2264408f810f0a060f9c47389d7076a04343228d19112221f43e382850466005401a8ab301561be437d86ff11ee24a4356875302f231e46678ca9003e0542005c001001616dc28180130022000c2eb89d701720cb404f803c804b088c1138019807a00d2006c7fd060e0b6a005c00b023e045c50a400b8002002c0098011001a00560018086801b00040de800d065a176c2d48d8f045100362ee8b630659) (ReplayFast.packedGroup 4 0x64007c537056201fc09a800f181a168c2cf855b1729003e09a85370e6a1cc4371890901fa2e52004c01300020ac400180110cd614442ee8103078e001c00b800b007a003c01a800900fe214400e87830e6a1b8c1438bca803b1efc43a80330ff10006001801114f6007400f8003002219ac2888013000e002c00087fd060e2144143807f078e24cc3708a89039a02a40eb8038803f000c008866b0a2217740818013078e001c00b80150bc6007c4608c130a5a0734013401f8006011200ec003002219ac2888018802f001c0018011004a00a200ac5110006004433580170276008c0008a7b11b6002c3f4801305b217742eb81030b76232401a807f039a005411b401780060044003866b0a22007a009c0070006004433580170a1e004c00e801f8bae16ec01f8034803b001c0018011002e27e41f280230026007400f8021005309bc16d402180fe191c20f800b050e03a200fc1d9000600444fc83e50046004c02980070c0a19ac00587dd150206fc11d82db060e1f2200ec0030022005c287866b00332d8c01a40178006004400b8a7b1111005e0008891000e005c323800b0faa000c008866b00321fcc1838851003a00d40e9801f00fa028200fc00b050d00760038003002219ac00587d50002224400b80191a5e1fca00cc01d047a)) (q (ReplayFast.packedGroup 3 0x600180110cd600044938022800300340038009002a000432385e30026000c008866b083e003c01a803d0a6e1e72007c2b1083e191c2f1807f001e2a84604805b0e621cbc29689090f36039c5a08131042a0154150400d800e002400a80010c8e004c1e485e30006004433581bd034e16ec2dc8035004601fc007841f05622a8402d8c090e5e14b43cd87510b1e26f45a0400980060044000801305b219ac005851100121774493819c8013144400a80070002191c00983c900060044335800b16c229ec2eb80230b76107c143803500fe313c074800c8003000c008866b0036001c0098003002219ac28880010012) (ReplayFast.packedGroup 0 0x1400180110cd6002401d80010016000c008800700920052004c00b012d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1794878 : (runProg 6 (evenMask 217) (s1794878,get4 s1794878 0) p1794878).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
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
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h60 h81 h84 h91 h92 h120 h123
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u7 := Z300
  have u71 := Z301
  have u17 := (R u81 Z811 81)
  have u83 := (R u91 (R u84 (R u81 Z945 81) 84) 91)
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u81 Z1276 81) 91) 121)
  have u95 := (R (R (R u91 (R (R Z1389 u83 83) u89 89) 91) u92 92) u123 123)
  have u75 := (R (R (R u91 (R (R Z1391 u83 83) u89 89) 91) u92 92) u123 123)
  have u31 := (R u95 Z1553 95)
  have u11 := (R u75 Z493 75)
  have u79 := (R u95 (R u75 (R u71 Z748 71) 75) 95)
  have good : Claims4 f s1794878 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3977 u60 60),(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z1338 u89 89) u92 92),(R u37 Z2278 37),(R u121 Z3149 121)⟩,⟨⟨Z457,Z4104,Z457,Z457⟩,(R u95 (R u91 Z1597 91) 95),Z2442,Z3327⟩,⟨Z768,(R u37 Z1879 37),(R u84 Z2683 84),Z3619⟩,⟨Z1089,Z2126,(R u120 Z2896 120),Z3833⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4018,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1506,Z2342,Z3208⟩,⟨⟨Z563,Z4121,Z563,Z563⟩,(R Z1658 u92 92),Z2488,Z3388⟩,⟨Z802,(R u37 Z1912 37),Z2722,Z3690⟩,⟨(R u95 (R u71 Z1163 71) 95),Z2170,(R u57 Z2927 57),Z3879⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),Z4053,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,Z1529,Z2366,(R u95 Z3257 95)⟩,⟨⟨Z609,Z4141,Z609,Z609⟩,Z1752,(R Z2565 u58 58),Z3467⟩,⟨(R u84 (R u81 Z894 81) 84),(R u37 (R u7 Z1974 7) 37),(R u120 Z2781 120),Z3724⟩,⟨(R u84 Z1220 84),Z2232,(R u121 Z2979 121),Z3925⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4071,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1545,Z2389,Z3303⟩,⟨⟨Z690,Z4161,Z690,Z690⟩,Z1839,(R Z2641 u123 123),Z3569⟩,⟨Z1023,(R u120 Z2057 120),Z2817,Z3782⟩,⟨Z1296,Z2261,Z3105,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4001,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1447,(R u101 Z2304 101),Z3161⟩,⟨⟨Z479,Z4108,Z479,Z479⟩,Z1618,Z2457,Z3335⟩,⟨Z773,(R u101 Z1891 101),Z2687,Z3652⟩,⟨Z1123,(R Z2140 u58 58),(R u120 Z2908 120),Z3840⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4023,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,Z1510,Z2346,Z3213⟩,⟨⟨(R Z570 u11 11),Z4128,(R Z570 u11 11),(R Z570 u11 11)⟩,(R u37 (R u1 Z1678 1) 37),(R u121 Z2516 121),Z3432⟩,⟨(R u81 (R u65 Z843 65) 81),(R u101 Z1933 101),(R u101 Z2746 101),Z3706⟩,⟨Z1182,(R Z2195 u11 11),(R u121 Z2932 121),Z3883⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4057,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1533,Z2370,Z3268⟩,⟨⟨(R Z625 u5 5),Z4146,(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R Z1763 u66 66) u97 97),Z2589,Z3501⟩,⟨(R u84 Z901 84),(R u101 (R u71 Z2000 71) 101),(R u120 Z2790 120),Z3756⟩,⟨(R u120 Z1224 120),Z2241,Z2998,Z3939⟩⟩,⟨⟨⟨(R Z410 u11 11),(R Z4076 u60 60),(R Z410 u11 11),(R Z410 u11 11)⟩,Z1549,Z2404,(R u120 Z3307 120)⟩,⟨Z698,Z1844,(R (R Z2646 u83 83) u123 123),Z3585⟩,⟨(R (R Z1046 u5 5) u17 17),(R u57 Z2070 57),(R Z2830 u56 56),Z3787⟩,⟨Z1309,Z2265,(R u57 Z3112 57),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4007,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u95 Z1476 95),Z2330,(R Z3183 u58 58)⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z4113,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,(R Z1627 u31 31),Z2461,Z3341⟩,⟨Z778,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u120 (R u84 Z2691 84) 120),Z3658⟩,⟨Z1127,Z2154,(R u57 Z2919 57),Z3866⟩⟩,⟨⟨⟨Z293,Z4027,Z293,Z293⟩,Z1514,Z2351,(R Z3233 u31 31)⟩,⟨⟨(R u75 Z576 75),Z4132,(R u75 Z576 75),(R u75 Z576 75)⟩,Z1726,(R u121 (R u81 Z2529 81) 121),Z3439⟩,⟨Z864,(R u101 Z1938 101),Z2760,Z3712⟩,⟨(R (R Z1205 u20 20) u56 56),(R u75 Z2214 75),(R u121 Z2942 121),Z3895⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z4062 u60 60),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1537,Z2374,(R u120 Z3292 120)⟩,⟨⟨Z653,Z4151,Z653,Z653⟩,Z1799,Z2593,Z3546⟩,⟨(R (R (R Z938 u17 17) u20 20) u27 27),(R Z2034 u56 56),(R u120 Z2794 120),Z3760⟩,⟨(R u120 Z1228 120),Z2253,Z3090,Z3945⟩⟩,⟨⟨⟨Z446,Z4081,Z446,Z446⟩,(R u95 Z1581 95),Z2414,Z3313⟩,⟨(R u7 Z707 7),Z1858,Z2675,Z3593⟩,⟨Z1058,(R u57 Z2083 57),(R u120 Z2839 120),Z3805⟩,⟨(R Z1313 u58 58),Z2269,(R u57 Z3123 57),Z3965⟩⟩⟩,⟨⟨⟨⟨Z156,Z4011,Z156,Z156⟩,Z1502,Z2336,Z3204⟩,⟨⟨Z546,Z4117,Z546,Z546⟩,(R Z1631 u31 31),Z2484,Z3382⟩,⟨Z798,(R u37 Z1908 37),(R u37 Z2703 37),Z3666⟩,⟨(R u7 Z1135 7),Z2166,(R u57 Z2923 57),Z3875⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4032,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1518,Z2359,(R Z3237 u31 31)⟩,⟨⟨Z599,(R Z4137 u60 60),Z599,Z599⟩,Z1732,Z2548,Z3452⟩,⟨Z884,Z1957,Z2772,Z3718⟩,⟨Z1210,Z2225,(R u121 Z2975 121),Z3915⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4067,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1541,Z2383,Z3297⟩,⟨⟨Z675,Z4156,Z675,Z675⟩,Z1818,Z2616,Z3563⟩,⟨(R u84 (R Z1019 u83 83) 84),(R u120 Z2053 120),Z2798,Z3775⟩,⟨Z1288,Z2257,(R (R Z3101 u92 92) u123 123),Z3950⟩⟩,⟨⟨⟨Z453,(R Z4097 u60 60),Z453,Z453⟩,(R u95 Z1588 95),(R Z2433 u79 79),Z3321⟩,⟨Z758,Z1868,(R u120 Z2679 120),Z3615⟩,⟨Z1079,(R u121 Z2102 121),(R u120 Z2886 120),Z3823⟩,⟨Z1334,Z2273,(R u121 Z3138 121),Z3972⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z3978,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,(R Z1339 u89 89),(R u37 Z2281 37),(R u121 Z3150 121)⟩,⟨⟨Z459,Z4105,Z459,Z459⟩,(R u95 (R Z1603 u79 79) 95),Z2444,Z3328⟩,⟨Z770,(R u37 Z1880 37),(R u120 Z2684 120),Z3620⟩,⟨Z1092,Z2132,(R u120 Z2900 120),Z3835⟩⟩,⟨⟨⟨Z185,Z4019,Z185,Z185⟩,Z1507,Z2343,Z3209⟩,⟨⟨(R Z567 u11 11),Z4123,(R Z567 u11 11),(R Z567 u11 11)⟩,(R u37 (R u1 Z1666 1) 37),(R u57 Z2490 57),Z3390⟩,⟨Z804,(R u37 Z1913 37),(R u101 Z2729 101),Z3691⟩,⟨(R u71 Z1165 71),Z2191,(R u57 Z2928 57),Z3880⟩⟩,⟨⟨⟨Z334,Z4054,Z334,Z334⟩,Z1530,Z2367,(R Z3258 u123 123)⟩,⟨⟨Z612,Z4142,Z612,Z612⟩,Z1755,(R Z2566 u58 58),Z3469⟩,⟨(R u81 Z895 81),(R u101 (R u71 Z1988 71) 101),(R u120 Z2783 120),Z3746⟩,⟨(R u120 (R u84 Z1221 84) 120),Z2234,(R u121 Z2980 121),(R Z3933 u60 60)⟩⟩,⟨⟨⟨Z386,Z4072,Z386,Z386⟩,Z1546,Z2392,(R u120 Z3304 120)⟩,⟨⟨Z694,(R Z4165 u60 60),Z694,Z694⟩,Z1840,(R (R Z2642 u83 83) u123 123),Z3570⟩,⟨Z1025,Z2059,Z2821,Z3783⟩,⟨Z1299,Z2262,(R u57 Z3106 57),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4002,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1469 u31 31),(R u101 Z2316 101),(R Z3179 u58 58)⟩,⟨⟨Z482,Z4109,Z482,Z482⟩,Z1620,Z2458,Z3337⟩,⟨Z774,(R u101 Z1892 101),(R u84 Z2688 84),Z3653⟩,⟨Z1124,(R Z2141 u58 58),(R u120 Z2909 120),Z3841⟩⟩,⟨⟨⟨Z247,Z4024,Z247,Z247⟩,Z1511,Z2347,Z3214⟩,⟨⟨(R Z571 u11 11),Z4129,(R Z571 u11 11),(R Z571 u11 11)⟩,Z1712,(R u121 Z2519 121),Z3433⟩,⟨(R u81 (R u65 Z847 65) 81),(R u101 Z1934 101),Z2748,Z3707⟩,⟨Z1184,Z2201,(R u121 Z2933 121),Z3884⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4058,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1534,Z2371,Z3274⟩,⟨⟨Z635,Z4147,Z635,Z635⟩,Z1765,Z2590,Z3503⟩,⟨(R u84 Z903 84),Z2011,(R u120 Z2791 120),Z3757⟩,⟨(R u84 Z1225 84),Z2250,(R u57 Z3010 57),Z3941⟩⟩,⟨⟨⟨Z440,Z4077,Z440,Z440⟩,Z1550,Z2408,(R u120 Z3308 120)⟩,⟨Z701,Z1848,Z2647,Z3586⟩,⟨(R u81 Z1050 81),(R u57 Z2074 57),(R u120 Z2833 120),Z3789⟩,⟨(R Z1310 u58 58),Z2266,(R u57 Z3116 57),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4008,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1498 u89 89),Z2332,(R Z3184 u58 58)⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z4114,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,(R Z1628 u31 31),Z2472,Z3351⟩,⟨Z780,Z1905,(R u120 (R u84 Z2692 84) 120),Z3661⟩,⟨Z1128,Z2158,(R u57 Z2920 57),Z3868⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4028,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1515,Z2353,(R Z3234 u31 31)⟩,⟨⟨(R u75 Z581 75),Z4133,(R u75 Z581 75),(R u75 Z581 75)⟩,Z1727,(R u121 (R u81 Z2532 81) 121),Z3445⟩,⟨Z881,(R u101 Z1939 101),Z2762,Z3713⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z2217 u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123),Z3903⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4063,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1538,Z2375,Z3293⟩,⟨⟨Z659,Z4152,Z659,Z659⟩,(R (R Z1813 u67 67) u97 97),Z2594,Z3547⟩,⟨(R u84 Z1008 84),(R Z2035 u56 56),(R u120 Z2795 120),Z3762⟩,⟨(R u57 Z1242 57),Z2254,Z3092,Z3946⟩⟩,⟨⟨⟨Z450,Z4085,Z450,Z450⟩,(R u95 Z1583 95),Z2420,Z3317⟩,⟨(R u7 Z714 7),Z1861,Z2676,Z3596⟩,⟨(R u81 Z1067 81),Z2086,(R u120 Z2841 120),Z3808⟩,⟨(R Z1314 u58 58),Z2270,(R u121 Z3132 121),Z3968⟩⟩⟩,⟨⟨⟨⟨Z159,(R Z4014 u60 60),Z159,Z159⟩,Z1503,Z2339,Z3205⟩,⟨⟨Z558,Z4118,Z558,Z558⟩,Z1632,Z2485,Z3384⟩,⟨Z799,(R u37 Z1909 37),(R u37 Z2706 37),Z3668⟩,⟨(R u7 Z1139 7),Z2167,(R u57 Z2924 57),Z3876⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4033,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1519,Z2361,(R u95 Z3241 95)⟩,⟨⟨Z600,Z4138,Z600,Z600⟩,Z1735,Z2560,Z3454⟩,⟨(R (R Z887 u17 17) u20 20),(R u37 (R u7 Z1962 7) 37),Z2773,Z3719⟩,⟨(R u84 Z1213 84),Z2227,(R u121 Z2976 121),Z3917⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4068,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1542,Z2385,(R u120 Z3298 120)⟩,⟨⟨Z678,Z4157,Z678,Z678⟩,Z1819,Z2618,Z3564⟩,⟨(R (R u84 (R Z1020 u83 83) 84) u92 92),(R u120 Z2054 120),Z2799,Z3776⟩,⟨Z1289,Z2258,(R (R Z3102 u92 92) u123 123),Z3951⟩⟩,⟨⟨⟨Z454,Z4099,Z454,Z454⟩,(R u95 (R u91 Z1590 91) 95),(R Z2434 u79 79),Z3322⟩,⟨Z759,Z1869,(R u120 (R u84 Z2680 84) 120),Z3616⟩,⟨Z1080,Z2117,(R u120 Z2887 120),Z3824⟩,⟨(R (R Z1335 u89 89) u92 92),Z2274,(R u121 Z3142 121),Z3973⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z3979,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1406,(R u37 Z2285 37),Z3158⟩,⟨⟨Z460,Z4106,Z460,Z460⟩,Z1606,Z2445,Z3331⟩,⟨Z771,(R u37 (R Z1888 u5 5) 37),(R u120 Z2685 120),Z3632⟩,⟨Z1119,Z2135,(R u120 Z2906 120),Z3837⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4020,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1508,Z2344,Z3210⟩,⟨⟨(R Z568 u11 11),(R Z4126 u60 60),(R Z568 u11 11),(R Z568 u11 11)⟩,(R u37 (R u1 Z1672 1) 37),(R u57 Z2493 57),Z3403⟩,⟨(R Z805 u79 79),(R u37 Z1915 37),(R u101 Z2738 101),Z3692⟩,⟨(R u95 (R u71 Z1169 71) 95),(R Z2193 u11 11),(R (R u57 Z2929 57) u58 58),Z3881⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4055,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1531,Z2368,Z3264⟩,⟨⟨Z615,(R Z4144 u60 60),Z615,Z615⟩,(R (R Z1760 u66 66) u97 97),Z2579,Z3488⟩,⟨(R u81 Z897 81),(R u101 (R u71 Z1997 71) 101),Z2784,Z3752⟩,⟨Z1222,Z2236,(R u121 Z2981 121),Z3935⟩⟩,⟨⟨⟨(R u1 Z392 1),Z4073,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1547,Z2394,(R u120 Z3305 120)⟩,⟨⟨Z696,(R Z4166 u60 60),Z696,Z696⟩,Z1842,(R (R Z2644 u83 83) u123 123),Z3581⟩,⟨Z1032,Z2064,Z2824,Z3784⟩,⟨Z1300,Z2263,(R u57 Z3110 57),(R Z3957 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4005,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1470 u31 31),Z2325,(R Z3180 u58 58)⟩,⟨⟨Z485,(R Z4111 u60 60),Z485,Z485⟩,Z1623,Z2459,Z3338⟩,⟨Z775,(R u101 Z1896 101),(R u84 Z2689 84),Z3654⟩,⟨Z1125,(R Z2142 u58 58),(R u120 Z2910 120),Z3854⟩⟩,⟨⟨⟨Z264,Z4025,Z264,Z264⟩,Z1512,Z2348,Z3219⟩,⟨⟨Z572,Z4130,Z572,Z572⟩,Z1723,(R u121 (R u81 Z2523 81) 121),Z3434⟩,⟨(R u81 (R u65 Z856 65) 81),(R u101 Z1936 101),Z2753,Z3708⟩,⟨Z1196,(R u75 Z2205 75),(R u121 Z2939 121),Z3885⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4059,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1535,Z2372,Z3280⟩,⟨⟨(R (R (R Z646 u69 69) u73 73) u79 79),Z4148,(R (R (R Z646 u69 69) u73 73) u79 79),(R (R (R Z646 u69 69) u73 73) u79 79)⟩,Z1773,Z2591,Z3524⟩,⟨(R u84 Z905 84),Z2022,(R u120 Z2792 120),Z3758⟩,⟨(R u120 (R u84 Z1226 84) 120),Z2251,(R u57 Z3011 57),Z3942⟩⟩,⟨⟨⟨Z443,Z4078,Z443,Z443⟩,Z1551,Z2409,Z3309⟩,⟨Z702,Z1851,Z2650,Z3589⟩,⟨(R u81 Z1054 81),(R u57 Z2076 57),(R u120 Z2834 120),Z3791⟩,⟨(R Z1311 u58 58),Z2267,(R u57 Z3117 57),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4009,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1500,Z2333,Z3186⟩,⟨⟨(R u91 (R u75 Z529 75) 91),Z4115,(R u91 (R u75 Z529 75) 91),(R u91 (R u75 Z529 75) 91)⟩,(R Z1629 u31 31),Z2482,Z3352⟩,⟨Z795,(R u37 Z1906 37),(R u84 Z2693 84),Z3663⟩,⟨Z1129,Z2164,(R u57 Z2921 57),Z3873⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4029,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1516,Z2356,(R Z3235 u31 31)⟩,⟨⟨Z587,Z4134,Z587,Z587⟩,Z1728,Z2541,Z3446⟩,⟨Z882,(R u101 Z1940 101),Z2770,Z3715⟩,⟨(R (R Z1208 u20 20) u56 56),Z2223,(R u121 Z2973 121),Z3907⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4064,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1539,Z2377,(R u120 Z3295 120)⟩,⟨⟨Z665,Z4153,Z665,Z665⟩,(R (R Z1814 u67 67) u97 97),Z2600,Z3550⟩,⟨(R (R u84 (R Z1017 u83 83) 84) u92 92),(R u120 Z2049 120),Z2796,Z3763⟩,⟨(R u57 Z1245 57),Z2255,(R Z3099 u123 123),Z3948⟩⟩,⟨⟨⟨Z451,Z4087,Z451,Z451⟩,(R u95 (R u91 Z1584 91) 95),(R Z2430 u79 79),Z3318⟩,⟨(R u7 Z720 7),Z1862,(R u84 Z2677 84),Z3613⟩,⟨(R Z1073 u69 69),(R u121 Z2093 121),Z2850,Z3810⟩,⟨Z1331,Z2271,(R u121 Z3136 121),Z3969⟩⟩⟩,⟨⟨⟨⟨(R Z162 u20 20),Z4015,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1504,Z2340,Z3206⟩,⟨⟨Z559,Z4119,Z559,Z559⟩,(R u95 Z1635 95),Z2486,Z3385⟩,⟨Z800,(R u37 Z1910 37),(R u37 Z2710 37),Z3670⟩,⟨(R u7 Z1145 7),Z2168,(R u57 Z2925 57),Z3877⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4050,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1520,Z2362,(R u95 Z3246 95)⟩,⟨⟨Z602,Z4139,Z602,Z602⟩,Z1749,(R Z2562 u58 58),Z3456⟩,⟨(R u84 (R u81 Z891 81) 84),(R u37 (R u7 Z1971 7) 37),(R Z2776 u56 56),Z3721⟩,⟨(R u120 (R u84 Z1215 84) 120),Z2228,(R u121 Z2977 121),Z3921⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4069,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1543,Z2386,(R u120 Z3301 120)⟩,⟨⟨Z681,(R Z4159 u60 60),Z681,Z681⟩,Z1825,Z2620,Z3566⟩,⟨(R (R u84 (R Z1021 u83 83) 84) u92 92),Z2055,Z2804,Z3778⟩,⟨Z1290,Z2259,(R (R Z3103 u92 92) u123 123),Z3952⟩⟩,⟨⟨⟨Z455,Z4101,Z455,Z455⟩,(R u95 (R u91 Z1592 91) 95),Z2435,Z3324⟩,⟨Z761,Z1870,Z2681,Z3617⟩,⟨Z1083,Z2119,(R u120 Z2888 120),Z3825⟩,⟨(R (R Z1336 u89 89) u92 92),Z2275,(R u121 Z3143 121),Z3974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z39 1),Z3999,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R (R Z1418 u20 20) u27 27) u60 60),(R u37 Z2291 37),Z3160⟩,⟨⟨Z478,Z4107,Z478,Z478⟩,Z1617,Z2456,Z3333⟩,⟨Z772,(R u101 Z1889 101),(R u120 (R u84 Z2686 84) 120),Z3645⟩,⟨Z1120,(R Z2138 u58 58),(R u120 Z2907 120),Z3839⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4022,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1509,Z2345,Z3211⟩,⟨⟨(R Z569 u11 11),(R Z4127 u60 60),(R Z569 u11 11),(R Z569 u11 11)⟩,(R u37 (R u1 Z1677 1) 37),(R u57 Z2499 57),Z3408⟩,⟨(R Z807 u79 79),(R u101 Z1932 101),(R u101 Z2742 101),Z3696⟩,⟨(R u95 (R u71 Z1175 71) 95),(R Z2194 u11 11),(R u121 Z2931 121),Z3882⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4056,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1532,Z2369,Z3267⟩,⟨⟨(R Z621 u5 5),Z4145,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R Z1761 u66 66) u97 97),Z2588,Z3500⟩,⟨(R u81 Z899 81),(R u101 (R u71 Z1999 71) 101),Z2788,Z3754⟩,⟨(R u120 Z1223 120),Z2238,(R u121 Z2982 121),Z3937⟩⟩,⟨⟨⟨(R u1 Z395 1),Z4074,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1548,Z2401,Z3306⟩,⟨⟨Z697,Z4167,Z697,Z697⟩,Z1843,(R (R Z2645 u83 83) u123 123),Z3582⟩,⟨Z1038,(R u57 Z2067 57),(R Z2829 u56 56),Z3786⟩,⟨Z1302,Z2264,(R u57 Z3111 57),Z3958⟩⟩⟩,⟨⟨⟨⟨Z61,Z4006,Z61,Z61⟩,(R u95 Z1475 95),Z2329,(R Z3181 u58 58)⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z4112,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,Z1624,Z2460,Z3339⟩,⟨Z777,(R u101 Z1901 101),(R u120 Z2690 120),Z3656⟩,⟨Z1126,(R Z2143 u58 58),(R u120 Z2911 120),Z3861⟩⟩,⟨⟨⟨Z287,Z4026,Z287,Z287⟩,Z1513,Z2349,Z3232⟩,⟨⟨(R u75 Z574 75),Z4131,(R u75 Z574 75),(R u75 Z574 75)⟩,Z1724,(R u121 Z2525 121),Z3437⟩,⟨(R (R (R u81 Z859 81) u83 83) u89 89),(R u101 Z1937 101),Z2758,Z3710⟩,⟨(R (R Z1204 u20 20) u56 56),(R u75 Z2211 75),(R u121 Z2940 121),Z3886⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4060,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1536,Z2373,Z3291⟩,⟨⟨Z652,(R Z4150 u60 60),Z652,Z652⟩,Z1788,Z2592,Z3545⟩,⟨Z908,Z2029,(R u120 Z2793 120),Z3759⟩,⟨(R u120 (R u84 Z1227 84) 120),Z2252,(R u57 Z3013 57),Z3944⟩⟩,⟨⟨⟨Z444,Z4079,Z444,Z444⟩,(R u95 (R u91 Z1580 91) 95),Z2411,(R u120 Z3310 120)⟩,⟨Z704,Z1853,(R u120 Z2674 120),Z3591⟩,⟨(R u81 Z1056 81),(R u57 Z2080 57),(R u120 Z2837 120),Z3792⟩,⟨(R Z1312 u58 58),Z2268,(R u57 Z3118 57),Z3964⟩⟩⟩,⟨⟨⟨⟨Z141,Z4010,Z141,Z141⟩,Z1501,Z2335,Z3202⟩,⟨⟨(R (R u75 (R (R Z541 u67 67) u73 73) 75) u79 79),Z4116,(R (R u75 (R (R Z541 u67 67) u73 73) 75) u79 79),(R (R u75 (R (R Z541 u67 67) u73 73) 75) u79 79)⟩,(R Z1630 u31 31),Z2483,Z3353⟩,⟨Z797,(R u37 Z1907 37),Z2700,Z3665⟩,⟨(R u7 Z1132 7),Z2165,(R u57 Z2922 57),Z3874⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4031 u60 60),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1517,Z2358,(R Z3236 u31 31)⟩,⟨⟨(R Z598 u92 92),Z4135,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1729,Z2544,Z3449⟩,⟨Z883,(R u101 Z1941 101),Z2771,Z3716⟩,⟨(R u84 Z1209 84),Z2224,(R u121 Z2974 121),Z3909⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4065,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1540,Z2382,Z3296⟩,⟨⟨Z668,(R Z4155 u60 60),Z668,Z668⟩,(R (R Z1817 u67 67) u97 97),Z2615,Z3551⟩,⟨(R (R u84 (R Z1018 u83 83) 84) u92 92),(R u120 Z2051 120),Z2797,Z3764⟩,⟨(R u57 Z1254 57),Z2256,(R (R Z3100 u92 92) u123 123),Z3949⟩⟩,⟨⟨⟨Z452,Z4089,Z452,Z452⟩,(R u95 (R u91 Z1586 91) 95),(R Z2432 u79 79),Z3319⟩,⟨(R (R Z728 u11 11) u31 31),Z1867,(R u120 Z2678 120),Z3614⟩,⟨Z1076,(R u121 Z2096 121),Z2858,Z3820⟩,⟨Z1333,Z2272,(R u121 Z3137 121),Z3971⟩⟩⟩,⟨⟨⟨⟨(R Z164 u20 20),Z4016,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1505,Z2341,Z3207⟩,⟨⟨Z560,Z4120,Z560,Z560⟩,(R u95 Z1636 95),Z2487,Z3386⟩,⟨Z801,(R u37 Z1911 37),(R u37 Z2716 37),Z3689⟩,⟨(R u7 Z1148 7),Z2169,(R u57 Z2926 57),Z3878⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4051,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1528,Z2365,(R u95 Z3252 95)⟩,⟨⟨Z605,Z4140,Z605,Z605⟩,Z1750,(R Z2563 u58 58),Z3458⟩,⟨(R u84 (R u81 Z892 81) 84),(R u37 (R u7 Z1973 7) 37),(R u120 Z2780 120),Z3722⟩,⟨(R u84 Z1219 84),Z2230,(R u121 Z2978 121),Z3923⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4070,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1544,Z2388,Z3302⟩,⟨⟨Z686,Z4160,Z686,Z686⟩,Z1831,Z2632,Z3568⟩,⟨(R (R u84 Z1022 84) u92 92),(R u120 Z2056 120),Z2806,Z3780⟩,⟨Z1291,Z2260,(R Z3104 u92 92),Z3953⟩⟩,⟨⟨⟨Z456,Z4103,Z456,Z456⟩,(R u95 Z1594 95),Z2437,Z3325⟩,⟨Z764,(R u37 Z1873 37),(R u84 Z2682 84),Z3618⟩,⟨Z1088,Z2121,(R u120 Z2894 120),Z3830⟩,⟨(R (R Z1337 u89 89) u92 92),Z2276,(R u121 Z3144 121),Z3975⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1794878 ok1794878)
