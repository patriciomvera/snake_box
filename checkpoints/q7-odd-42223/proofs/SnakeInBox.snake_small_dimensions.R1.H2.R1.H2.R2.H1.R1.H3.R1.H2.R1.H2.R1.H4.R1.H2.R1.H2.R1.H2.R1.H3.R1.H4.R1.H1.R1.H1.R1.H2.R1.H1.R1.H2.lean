import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2134030 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 69823350956063) (lf 68726792429613) (lf 327704)) (node (lf 46731190542357) (lf 15906611405) (lf 2056315) (lf 589876)) (node (lf 2617548835) (lf 15101272277) (lf 3293455) (lf 16912449615)) (node (lf 12819226795) (lf 15772475619) (lf 3391829) (lf 12819226795))) (node (node (lf 4630814725) (lf 1614019) (lf 139104127590573) (lf 17046683672)) (node (lf 48930482233353) (lf 101553901350691461298487312) (lf 139105067180221) (lf 125356808634426)) (node (lf 55528894341157) (lf 53332555767885) (lf 3522845) (lf 131956697071716)) (node (lf 132503030849709) (lf 1044961022799544484) (lf 3539301) (lf 132503030849709))) (node (node (lf 40134926082057) (lf 954875284410613892) (lf 7584194609) (lf 11543085096)) (node (lf 18143888187405) (lf 12544200349672429731860) (lf 140204511576254) (lf 17046683712)) (node (lf 10920940892388331929636) (lf 139103053717709) (lf 3391797) (lf 10920940892388331929636)) (node (lf 1387137825643986964) (lf 1908841) (lf 3219847) (lf 1387137825643986964))) (node (node (lf 3288604689) (lf 1794243) (lf 1007667) (lf 102266124582956)) (node (lf 12819095707) (lf 14967054547) (lf 3252619) (lf 1695816)) (node (lf 11068532859376786243596) (lf 1843297) (lf 3293509) (lf 11068532859376786243596)) (node (lf 9224227824150620029098) (lf 7315742763) (lf 1105984) (lf 9224227824150620029098)))) (node (node (node (lf 1597573) (lf 12819325087) (lf 139104396091627) (lf 524312)) (node (lf 29139004465157) (lf 778319) (lf 8255135803) (lf 15033172020)) (node (lf 11476983971) (lf 104576584825608357357961242) (lf 3277079) (lf 123159530176596)) (node (lf 16040583343) (lf 1876069) (lf 3359067) (lf 16040583343))) (node (node (lf 13221666949) (lf 1613893) (lf 1957999) (lf 102265050841116)) (node (lf 10330573015638421454856) (lf 1728595) (lf 139105000063164) (lf 139650460008506)) (node (lf 94569074278532) (lf 105181121531399715726917660) (lf 3375401) (lf 138553901154406)) (node (lf 3959857203) (lf 56631493189671) (lf 3309933) (lf 3959857203))) (node (node (lf 95118293082253) (lf 12027628456416746422278) (lf 132507192074449) (lf 1597480)) (node (lf 103914654638229) (lf 119311307530437) (lf 8523849793) (lf 14228676692)) (node (lf 1400875) (lf 8265136760400524181660) (lf 3522869) (lf 1400875)) (node (lf 1564839) (lf 62129454243881) (lf 3359103) (lf 1564839))) (node (node (lf 1204243) (lf 1679437) (lf 13651140118577370775602) (lf 13892943916)) (node (lf 53328528793625) (lf 122060287918230) (lf 3449251) (lf 15435874376)) (node (lf 130304812884133) (lf 123710025212113) (lf 3457353) (lf 130304812884133)) (node (lf 9224227823600260169882) (lf 16846266603) (lf 1695879) (lf 9224227823600260169882)))) (node (node (node (lf 1597587) (lf 1144019321196232862) (lf 139104127639725) (lf 647192)) (node (lf 85771907383428) (lf 1827023) (lf 16980598971) (lf 16912449588)) (node (lf 29139809902627) (lf 14832853147) (lf 3473689) (lf 138552693194836)) (node (lf 35737416605737) (lf 13134568226422339960868) (lf 3318163) (lf 35737416605737))) (node (node (lf 319495) (lf 55530236715013) (lf 140203907735727) (lf 13892812828)) (node (lf 50031738724379) (lf 14698586323) (lf 2089087) (lf 647232)) (node (lf 1368103) (lf 121510733455517) (lf 3506473) (lf 139654889193596)) (node (lf 1532083) (lf 108203214782563847118798886) (lf 3457393) (lf 1532083))) (node (node (lf 1695889) (lf 99135754527527676485877768) (lf 1085498367919390896) (lf 14227767336)) (node (lf 2214846487) (lf 121510599237829) (lf 8389533793) (lf 15435874371)) (node (lf 10994736874783114616866) (lf 15101321435) (lf 3408193) (lf 10994736874783114616866)) (node (lf 11585104751532957909034) (lf 57731139051561) (lf 1105944) (lf 11585104751532957909034))) (node (node (lf 10403094675) (lf 5167947789) (lf 1859795) (lf 126455380754476)) (node (lf 53330676293661) (lf 1777753) (lf 3178765) (lf 14227767375)) (node (lf 8707709974640019669132) (lf 1013430876934635680) (lf 3195211) (lf 8707709974640019669132)) (node (lf 139100905906333) (lf 16040943787) (lf 15033491552) (lf 139100905906333)))) (node (node (node (lf 2483101701) (lf 1441187619047604256) (lf 139104396091597) (lf 15301640216)) (node (lf 1237015) (lf 62128917192777) (lf 16846250171) (lf 12482838586)) (node (lf 55528357437477) (lf 1810525) (lf 3277083) (lf 131956428636256)) (node (lf 35737416572945) (lf 130307766132933) (lf 3514795) (lf 35737416572945))) (node (node (lf 1630343) (lf 125908377247941) (lf 9372026984762365821102) (lf 126454307012636)) (node (lf 120409073885339) (lf 1744981) (lf 140204578824415) (lf 15301640256)) (node (lf 1035923583015338118) (lf 123709890928797) (lf 3457325) (lf 1035923583015338118)) (node (lf 12550824083) (lf 1071984270166999238) (lf 3252619) (lf 12550824083))) (node (node (lf 1140957193) (lf 1679555) (lf 974931) (lf 16107044904)) (node (lf 4228112407) (lf 990910679573217428) (lf 1729451534465237088) (lf 16913031292)) (node (lf 1053937981860438178) (lf 140202833862815) (lf 3522881) (lf 1053937981860438178)) (node (lf 103916399648939) (lf 16175145191) (lf 425991) (lf 103916399648939))) (node (node (lf 46730922074131) (lf 15906513101) (lf 8523800679) (lf 12482723892)) (node (lf 123705863954589) (lf 53332287234073) (lf 3162383) (lf 15302516836)) (node (lf 3154468903) (lf 6778806307) (lf 3342667) (lf 3154468903)) (node (lf 35738356244527) (lf 59930565189677) (lf 16107233392) (lf 35738356244527))))) (node (node (node (node (lf 1106053) (lf 69823216705583) (lf 59930162339885) (lf 11543085080)) (node (lf 29138736029701) (lf 8707854109071898083468) (lf 8389615675) (lf 647220)) (node (lf 2886000675) (lf 6376104027) (lf 3326223) (lf 16913129596)) (node (lf 16040452267) (lf 15504007331) (lf 3473749) (lf 16040452267))) (node (node (lf 10000375941) (lf 1630403) (lf 130307497500845) (lf 10469310492)) (node (lf 10330320810210796666888) (lf 132506252353741) (lf 139105067049149) (lf 126456320278586)) (node (lf 55528894275589) (lf 68725987057749) (lf 3211559) (lf 138553766936676)) (node (lf 132503030833297) (lf 1062975421309026468) (lf 3359079) (lf 132503030833297))) (node (node (lf 24740957921293) (lf 1026932878448541828) (lf 111225344864161882050265136) (lf 426024)) (node (lf 10478164982626875818004) (lf 12544182333624451366932) (lf 140203706269886) (lf 589891)) (node (lf 10920940888539839889416) (lf 121510330736797) (lf 3424565) (lf 10920940888539839889416)) (node (lf 1387137825643986964) (lf 62129454243941) (lf 3416479) (lf 1387137825643986964))) (node (node (lf 11879587985) (lf 1925315) (lf 811091) (lf 11543248940)) (node (lf 1318945) (lf 14967054535) (lf 3285391) (lf 14227767368)) (node (lf 103915460059301) (lf 6510338141) (lf 3162439) (lf 103915460059301)) (node (lf 9224227824150620029082) (lf 7449960491) (lf 1597575) (lf 9224227824150620029082)))) (node (node (node (lf 1204359) (lf 17114325179) (lf 132507057873069) (lf 548888)) (node (lf 46732801187861) (lf 909391) (lf 17114833147) (lf 15301640244)) (node (lf 15235113123) (lf 14967087323) (lf 3375385) (lf 125358553464916)) (node (lf 1450033) (lf 13134568226422340206660) (lf 3277149) (lf 1450033))) (node (node (lf 13221798021) (lf 46734412161093) (lf 110621361578709332567638062) (lf 10469507100)) (node (lf 10330573015638421438472) (lf 6107603027) (lf 139104999932092) (lf 548928)) (node (lf 125355869642914) (lf 123709890978005) (lf 3408169) (lf 139653412798566)) (node (lf 3557187619) (lf 65428391780391) (lf 3342701) (lf 3557187619))) (node (node (lf 112711552966797) (lf 1035941177349128326) (lf 132507057856721) (lf 589864)) (node (lf 121508719730837) (lf 119311307530389) (lf 8523751521) (lf 15033172035)) (node (lf 32438747504683) (lf 9298167940976811278492) (lf 3359035) (lf 32438747504683)) (node (lf 1564823) (lf 57731273269289) (lf 3383707) (lf 1564823))) (node (node (lf 1812127763) (lf 7315529805) (lf 2056419) (lf 116559775957036)) (node (lf 18143888220177) (lf 118761350283414) (lf 3482023) (lf 16107044936)) (node (lf 6936768500368374268044) (lf 1013431976714764496) (lf 3490121) (lf 6936768500368374268044)) (node (lf 103916399599773) (lf 15906726059) (lf 14227767303) (lf 103916399599773)))) (node (node (node (lf 1597603) (lf 4362592305) (lf 139104396091621) (lf 1695768)) (node (lf 116558702747794) (lf 1958095) (lf 17114816747) (lf 17046683700)) (node (lf 55528088969251) (lf 14967070931) (lf 3490073) (lf 139652204838996)) (node (lf 26941055115281) (lf 130307766132963) (lf 3408225) (lf 26941055115281))) (node (node (lf 581639) (lf 55531042086981) (lf 140203773485287) (lf 116558702215196)) (node (lf 50031738740763) (lf 14295916691) (lf 8523800639) (lf 1695808)) (node (lf 56628003282983) (lf 139103053766813) (lf 3522857) (lf 56628003282983)) (node (lf 1466531) (lf 128108608643271) (lf 3482023) (lf 1466531))) (node (node (lf 1695919) (lf 99135754527527676485861384) (lf 1085498367650955440) (lf 15033172008)) (node (lf 4228128799) (lf 121510599237781) (lf 8389533761) (lf 15436636262)) (node (lf 102816082665643) (lf 140202833862875) (lf 3440961) (lf 102816082665643)) (node (lf 11585104751532957909018) (lf 62129453998121) (lf 10470088732) (lf 11585104751532957909018))) (node (node (lf 12013707411) (lf 7315496973) (lf 1859763) (lf 131952938975276)) (node (lf 35736342700049) (lf 53332287332425) (lf 3195149) (lf 14228774996)) (node (lf 8707709976289488437388) (lf 1859683) (lf 3244363) (lf 8707709976289488437388)) (node (lf 103916332482716) (lf 9224444023324234498218) (lf 15301927012) (lf 103916332482716)))) (node (node (node (lf 4630585349) (lf 565315) (lf 139104396091565) (lf 15435874328)) (node (lf 1252017190627065862) (lf 62127843385361) (lf 16846119099) (lf 13893058618)) (node (lf 29139809902597) (lf 53332555817045) (lf 3326235) (lf 138553498501216)) (node (lf 62126769446953) (lf 128108474179749) (lf 3391845) (lf 62126769446953))) (node (node (lf 22541666164741) (lf 117111747289221) (lf 9372026984762097385646) (lf 131951865233436)) (node (lf 981871590655615122) (lf 48933972369477) (lf 140203773386943) (lf 15435874368)) (node (lf 26940786647049) (lf 139103322218701) (lf 3522861) (lf 26940786647049)) (node (lf 1387137825643986964) (lf 1071984270166999206) (lf 3342711) (lf 1387137825643986964))) (node (node (lf 3288473613) (lf 1794253) (lf 974899) (lf 16912449576)) (node (lf 10805829783) (lf 972894631594852500) (lf 3187075) (lf 17046683715)) (node (lf 1053944579064422562) (lf 17114587355) (lf 3547567) (lf 1053944579064422562)) (node (lf 138001394393259) (lf 16175145189) (lf 1105972) (lf 138001394393259))) (node (node (lf 29139004465171) (lf 14832738501) (lf 205617131085926) (lf 524340)) (node (lf 123705863938193) (lf 15101272277) (lf 3211535) (lf 15436734566)) (node (lf 12819243183) (lf 15504023779) (lf 3178833) (lf 12819243183)) (node (lf 35738356244511) (lf 68727060930661) (lf 16912539772) (lf 35738356244511))))) (node (node (node (node (lf 1204357) (lf 69823216705567) (lf 110016824881924623630434348) (lf 426008)) (node (lf 46730922074117) (lf 663631) (lf 8523833403) (lf 1695796)) (node (lf 12013838499) (lf 6241869851) (lf 3211543) (lf 17046683727)) (node (lf 12819226791) (lf 15772442787) (lf 3490133) (lf 12819226791))) (node (node (lf 13221601413) (lf 1728707) (lf 139104127393965) (lf 94568469331996)) (node (lf 10330573015638421454868) (lf 132505178579089) (lf 139104127525053) (lf 131953878499386)) (node (lf 125905692565667) (lf 53332555767837) (lf 3227943) (lf 139653278580836)) (node (lf 97318457409680) (lf 1062977070777794724) (lf 3408231) (lf 97318457409680))) (node (node (lf 9887797112474236461060) (lf 1026937276495052932) (lf 132507192107241) (lf 12482723880)) (node (lf 10478164982626875768844) (lf 12544200348022960848916) (lf 8523849841) (lf 1597512)) (node (lf 10920940892388331929608) (lf 139103053717661) (lf 3473717) (lf 10920940892388331929608)) (node (lf 169328347742228) (lf 57731273498697) (lf 3441021) (lf 169328347742228))) (node (node (lf 14027071633) (lf 1925339) (lf 811059) (lf 13087637548)) (node (lf 18144022470681) (lf 14967054487) (lf 3350935) (lf 15033172040)) (node (lf 130304007577765) (lf 6510321697) (lf 3227975) (lf 130304007577765)) (node (lf 9224227824150619963546) (lf 16040960235) (lf 589831) (lf 9224227824150619963546)))) (node (node (node (lf 1335431) (lf 17114325167) (lf 139104127639781) (lf 1597464)) (node (lf 117108525670547) (lf 1712335) (lf 16980599019) (lf 15435874356)) (node (lf 8338730055520019054755) (lf 14832853203) (lf 3408153) (lf 126458065109076)) (node (lf 35737416622121) (lf 13134568226422340206628) (lf 3342685) (lf 35737416622121))) (node (node (lf 73735) (lf 55530505183301) (lf 140203907735787) (lf 13087506460)) (node (lf 1269787) (lf 5704933395) (lf 1139548160517701820) (lf 1597504)) (node (lf 125355399856260) (lf 139103322218715) (lf 3424553) (lf 138554572243056)) (node (lf 3557187603) (lf 65427854647335) (lf 3162479) (lf 3557187603))) (node (node (lf 9961593105864873607174) (lf 99135754491495030974873608) (lf 1085498367919587536) (lf 647208)) (node (lf 8117414157133615939724) (lf 121510330785989) (lf 8523751489) (lf 15033983072)) (node (lf 32438613270563) (lf 1826911) (lf 3391803) (lf 32438613270563)) (node (lf 104465551376534) (lf 62129454227529) (lf 3244417) (lf 104465551376534))) (node (node (lf 5570256915) (lf 6241755205) (lf 2056403) (lf 123156845821996)) (node (lf 35736342732825) (lf 122060287819926) (lf 3514795) (lf 16912449608)) (node (lf 8707655931444491223180) (lf 1013431976714764448) (lf 3539273) (lf 8707655931444491223180)) (node (lf 139100906021037) (lf 16040943843) (lf 14228185172) (lf 139100906021037)))) (node (node (node (lf 873787397950718084) (lf 4362592289) (lf 132507057823949) (lf 14227767320)) (node (lf 116558232961156) (lf 1712209) (lf 17114816731) (lf 12482773050)) (node (lf 55528894275619) (lf 16846151899) (lf 3522841) (lf 125359358771296)) (node (lf 62125695672361) (lf 128108474425541) (lf 3473761) (lf 62125695672361))) (node (node (lf 1237127) (lf 97926090784102505085681668) (lf 140203773485231) (lf 123155772080156)) (node (lf 10404368998033204142098) (lf 1794259) (lf 8523735103) (lf 14227767360)) (node (lf 10847144907794593103878) (lf 123709890928845) (lf 3195179) (lf 10847144907794593103878)) (node (lf 1466515) (lf 131407277777095) (lf 3539313) (lf 1466515))) (node (node (lf 927837191354318982) (lf 12175328519692063703106) (lf 1085497268139327664) (lf 15301640232)) (node (lf 2080595991) (lf 119311307415701) (lf 8389402689) (lf 16107044931)) (node (lf 102815948431523) (lf 17114603743) (lf 3473729) (lf 102815948431523)) (node (lf 11585104749883086422042) (lf 132506789404901) (lf 1105960) (lf 11585104749883086422042))) (node (node (lf 1220629) (lf 14027432133) (lf 1728691) (lf 138550008840236)) (node (lf 53328528744465) (lf 53332287332377) (lf 3244301) (lf 15033172047)) (node (lf 3288719399) (lf 6913040483) (lf 3260747) (lf 3288719399)) (node (lf 138551150198940) (lf 1941613) (lf 15436144742) (lf 138551150198940)))) (node (node (node (lf 1409392645) (lf 581699) (lf 132507057627309) (lf 16107044888)) (node (lf 1237139) (lf 101553310987325458780586000) (lf 2072701) (lf 116560715481146)) (node (lf 55528894308389) (lf 51133398294557) (lf 3391773) (lf 139653010145376)) (node (lf 62125695639569) (lf 1062977070778040516) (lf 3457381) (lf 62125695639569))) (node (node (lf 22541666230281) (lf 125908377182341) (lf 9372022478413690945710) (lf 138548935098396)) (node (lf 1286173) (lf 46734814781461) (lf 140204511707358) (lf 16107044928)) (node (lf 57727649128457) (lf 123709890863261) (lf 3309873) (lf 57727649128457)) (node (lf 169328347856932) (lf 1044962122311188646) (lf 3449251) (lf 169328347856932))) (node (node (lf 3288473609) (lf 1925325) (lf 1007715) (lf 17046683688)) (node (lf 12819112095) (lf 990909030104334484) (lf 3195139) (lf 17047249022)) (node (lf 1417261) (lf 17114587295) (lf 3178821) (lf 1417261)) (node (lf 138001528610971) (lf 131957033582820) (lf 12483354682) (lf 138001528610971))) (node (node (lf 46732801122323) (lf 15906480325) (lf 1908953) (lf 548916)) (node (lf 88521290514576) (lf 1777877) (lf 3244303) (lf 16107044943)) (node (lf 16040468655) (lf 15772459235) (lf 3211601) (lf 16040468655)) (node (lf 69823350956091) (lf 62129722662989) (lf 17046757502) (lf 69823350956091))))) (node (node (node (node (lf 1335429) (lf 12819325103) (lf 132507057873125) (lf 12482723864)) (node (lf 46732801155093) (lf 647239) (lf 8255266875) (lf 14227767348)) (node (lf 15235063971) (lf 6107586587) (lf 3227927) (lf 17047347326)) (node (lf 16040452263) (lf 8634112179769926238370) (lf 3539285) (lf 16040452263))) (node (node (lf 11074183301) (lf 1859779) (lf 8855504637150434525356) (lf 10469408796)) (node (lf 10330573011789929414664) (lf 132506252353681) (lf 139105000063196) (lf 138550948364346)) (node (lf 125905692565637) (lf 68725718491165) (lf 3309863) (lf 131956831289446)) (node (lf 1466419) (lf 1892455) (lf 3457383) (lf 1466419))) (node (node (lf 9887797121270329483268) (lf 1630279) (lf 132507192107217) (lf 524328)) (node (lf 121506572230805) (lf 12544200349672429617172) (lf 8523849825) (lf 14227767363)) (node (lf 10920940892388331913224) (lf 139103053652125) (lf 3506485) (lf 10920940892388331913224)) (node (lf 1466519) (lf 57731273498665) (lf 3473789) (lf 1466519))) (node (node (lf 14027202705) (lf 1053962173398220994) (lf 679987) (lf 11543314476)) (node (lf 35736342749209) (lf 122060287918278) (lf 3416479) (lf 15301640264)) (node (lf 103915460010125) (lf 106389051217826615441096736) (lf 3408201) (lf 103915460010125)) (node (lf 9224218816401005428890) (lf 15906726115) (lf 1105992) (lf 9224218816401005428890)))) (node (node (node (lf 1335443) (lf 17114325151) (lf 130307900350637) (lf 589848)) (node (lf 117108525670533) (lf 1695943) (lf 16980599003) (lf 16107044916)) (node (lf 1351717) (lf 16846135515) (lf 3424537) (lf 131955623329876)) (node (lf 62125695688745) (lf 13134550210374361710628) (lf 3244383) (lf 62125695688745))) (node (node (lf 188423) (lf 55531042054213) (lf 140203907735783) (lf 10469572636)) (node (lf 32437673631771) (lf 1745107) (lf 139104060407996) (lf 589888)) (node (lf 125355869642884) (lf 139103053766869) (lf 3457321) (lf 139654083887216)) (node (lf 3959840803) (lf 108203214782563847118798918) (lf 3285391) (lf 3959840803))) (node (node (lf 1433745) (lf 99135754527523827993837576) (lf 1085498367919587504) (lf 1695784)) (node (lf 8117414155484147122316) (lf 121510330785941) (lf 8523620417) (lf 15302418532)) (node (lf 58827831877675) (lf 12913288357382577569822) (lf 3350935) (lf 58827831877675)) (node (lf 1531963) (lf 62129454227497) (lf 196615) (lf 1531963))) (node (node (lf 10134659219) (lf 7315497029) (lf 2056371) (lf 125355869110316)) (node (lf 53328528777241) (lf 122059885166742) (lf 3547567) (lf 17046683720)) (node (lf 8707709976289488486540) (lf 1013431976714698912) (lf 3162443) (lf 8707709976289488486540)) (node (lf 139100906021021) (lf 16846282987) (lf 15033171975) (lf 139100906021021)))) (node (node (node (lf 872488965) (lf 4362477601) (lf 132507057823917) (lf 15033171992)) (node (lf 116558702747780) (lf 62127843418185) (lf 17114816699) (lf 13087752250)) (node (lf 29140078370853) (lf 9224371956933029675162) (lf 3195163) (lf 126458870415456)) (node (lf 62126769446957) (lf 130307497681093) (lf 3490145) (lf 62126769446957))) (node (node (lf 1368199) (lf 97926681079912863791333380) (lf 8855513644349823500462) (lf 125354795368476)) (node (lf 102815008792731) (lf 1728659) (lf 115457101795695841518534718) (lf 15033172032)) (node (lf 15503515811) (lf 139103322218709) (lf 3391789) (lf 15503515811)) (node (lf 12550824099) (lf 128108608413863) (lf 3359091) (lf 12550824099))) (node (node (lf 1187857) (lf 1695949) (lf 974947) (lf 15435874344)) (node (lf 4228112411) (lf 990910679573217476) (lf 7584096321) (lf 16107724912)) (node (lf 129205167038635) (lf 15101321375) (lf 3506497) (lf 129205167038635)) (node (lf 105016045559979) (lf 15638257893) (lf 11543830572) (lf 105016045559979))) (node (node (lf 29138736029715) (lf 14832771277) (lf 137454121795762) (lf 139649520484396)) (node (lf 53330676293657) (lf 48933972287513) (lf 3326221) (lf 15301640271)) (node (lf 7449485359) (lf 7181475939) (lf 3293515) (lf 7449485359)) (node (lf 1564735) (lf 62129722712165) (lf 16107044871) (lf 1564735)))) (node (node (node (lf 4630618117) (lf 680003) (lf 139104127590605) (lf 16912449560)) (node (lf 1302679) (lf 101553901283135817486237712) (lf 1711436586065690716) (lf 123157785346106)) (node (lf 55528088969221) (lf 68725718605853) (lf 3490077) (lf 126459138850916)) (node (lf 91882494649641645491191824) (lf 1062977070778040484) (lf 3506533) (lf 91882494649641645491191824))) (node (node (lf 40134926016521) (lf 1026937276964839618) (lf 1974385) (lf 139648446742556)) (node (lf 51129237069845) (lf 12544200349672429731908) (lf 140204511707326) (lf 16912449600)) (node (lf 10920688686960707141640) (lf 139103322218653) (lf 3375413) (lf 10920688686960707141640)) (node (lf 169328347856916) (lf 1071984270166769830) (lf 3187075) (lf 169328347856916))) (node (node (lf 5435957257) (lf 1794255) (lf 1007699) (lf 11543150636)) (node (lf 14966595743) (lf 990910679573102740) (lf 3227907) (lf 647240)) (node (lf 11068532859376786292772) (lf 9371954918371161129118) (lf 3195205) (lf 11068532859376786292772)) (node (lf 7010609527555859234970) (lf 1925227) (lf 524295) (lf 7010609527555859234970))) (node (node (lf 29139004497941) (lf 13758931085) (lf 1900760) (lf 1597492)) (node (lf 1335331) (lf 1843417) (lf 3260687) (lf 16107823216)) (node (lf 11745452199) (lf 15369789603) (lf 3260753) (lf 11745452199)) (node (lf 69823350956079) (lf 62129722662957) (lf 10469212184) (lf 69823350956079))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x152131c2630029 0x1502399c0fb01f2 0x13a42a147358b86 0x1ce619b84a68e6f) (w 0x95426f85b90ae5 0xcec133473b8002 0x170c2c0473d865a 0x1d0610581f28e7f)) (q (w 0x1d0e197834104cd 0xbba2acc4ef0ab1 0x16cc2ce4745856a 0xe343a4c5450e8f) (w 0x427084de8e97 0x13862de855289bf 0x6fa2d1c5cb0b45 0x13b42c2474d8352))) (q (q (w 0x1d4639b85c48e9f 0xb0a3a9c417073d 0xf6c3a947558452 0x1d5e09081bc8ea7) (w 0x1523acc1170379 0x1394281475b8092 0x1240b944e5809a 0x11a62db84688a07)) (q (w 0x14322dbc74f0a8d 0x1d7e2a0875d8b86 0xabc1734761814e 0x152627785488ec7) (w 0x12b23b2c2b108ed 0x124423b4767868a 0x17262e585c88ed3 0x165a3b5c2af05d5)))) (q (q (q (w 0xbf416d45978b32 0x1dbe19b82d88edb 0x12aa3b8c2fd05b1 0xc043b74773868a) (w 0x1dd61ed847e8edf 0xb6a3bbc33905b1 0x1dee15787798452 0x95427d85c10ae1)) (q (w 0xf5c23f4571809a 0x1a5c2ee80148efb 0x1b2636480148d2f 0x154229ac5c10a69) (w 0x8640dd877f8e6a 0x1e0e21084a88f03 0x145a29bc5c30a6d 0x1d0a28bc5050b82))) (q (q (w 0x1e1625484af091a 0x12a23c3c2b105b1 0x170c2cd47898836 0x14e62d985388b37) (w 0x1512290c4ef0a41 0x37402a478b89d6 0x16cc2c140dd82f6 0x1d241c7478d8b3a)) (q (w 0x171a3c8c1c10f1f 0x125c0f445c78b66 0x1e4e21784be83d3 0x1e562458421094d) (w 0x129a3cbc48b094d 0x3f23ccc27d04f6 0x1e6e1b5837101be 0x1e761fa8319094d))))) (q (q (q (q (w 0x14723bfc77f0389 0xdec1ce451d8b86 0x1e862db82c28f3f 0x12343d1c48f04cd) (w 0x1e9e23882d88f4b 0x1cc23d4c1ef0955 0x79a3d5c491092e 0xd5426047ad82aa)) (q (w 0x1ae420986bc8f5f 0x147e276851e8f63 0x582103c20703c1 0x54c10347b387ea) (w 0x2dc10481e282a7 0x6f20a9c15300aa 0x1ed61c782078e92 0xb0a3dbc48503a1))) (q (q (w 0x21c17b81bf08ce 0x102420c87a28f73 0x13723d1c4af0956 0x6a40de47bb8b82) (w 0x136c2b782548f7b 0x15be245879289b7 0xe723c9c46b097d 0x1f0620387bf86fa)) (q (w 0xb9a3e1c2b105ad 0x11321a8c351056a 0x2ea3e2c42d0812 0x1c09747c78622) (w 0x21c0e2412b8256 0xcdc18082de825f 0x12a413d87a48f93 0x47432047a38f46)))) (q (q (q (w 0x1f2e1e083910242 0x1f361e9829904a1 0xe323e7c1a90eb1 0x17142ce849f08ba) (w 0x150c2a284e909d6 0x1386270850e89d3 0x11ac1be873d094d 0x144e2cc85128a87)) (q (w 0x138e12a84e30ae9 0x12ba2bac2390745 0x5240ea473d884a 0x12c0678171015a) (w 0x33e04382c2815b 0x19da056c1f10159 0x107c21287250eae 0x1f4e0f884ae8fa3))) (q (q (w 0x1b7438387d10f49 0x124424586a90352 0x1f5604386208fa3 0x2aa3ebc0ed0c41) (w 0x1f6e17b87d98082 0x1f4c31f87d70c42 0x6fc2a084e70a1a 0x45c33b86c10faa)) (q (w 0xe8c13d86ef0cba 0x1c1c3d2846b021e 0x124435481a90dba 0x11fa3e9c48b0d26) (w 0x10431047d785fe 0x1cbc32e819b028e 0x1bbc3eb83c107b6 0x1f762a084e70a56)))))) (q (q (q (q (q (w 0x1b023efc0ef0fb1 0x6a43e981bd0fba 0x122c34984910d52 0x188407b87d88fbb) (w 0x1504273850d05e6 0x1b043ecc65d0dde 0x1aa40d487d3037a 0x1f7438e86930922)) (q (w 0x122c34987d50916 0xbcc11782c68fa7 0xb0c17b86208fbb 0xf0408e838f08c6) (w 0x13ac2ce865d045e 0x151c27685850a8a 0xb0a276c1a9037e 0x1c722c2c38f08c6))) (q (q (w 0x6a40df82ff0fb2 0x1f64276847e8fb3 0x1a4c3e987250dde 0x122c36084910d52) (w 0x13b624586930faa 0x22c3e9c3250fb9 0xbd407b80a48fab 0x19dc056863e8fb3)) (q (w 0x1f860988140815b 0x1f8e11783cd0721 0x484275859d0dde 0x1cbc39286770a8a) (w 0x106420f84250fa2 0x1c1c3d284ed07ea 0x13b624586930dba 0xe443e8c59b0a55)))) (q (q (q (w 0x1d763ae85808fcb 0x2ac29785b30a21 0x1f9e0cd8041028e 0x952108c04f0421) (w 0x2043ef45738ae6 0x1fae1ea839e8fd3 0x14b23f6c191028d 0x13ac297452d8b7a)) (q (w 0x1fbe025817089d7 0x11b41b8827505ad 0x3dc38e83010fe3 0x1d0c07186210d82) (w 0x1e942768713091a 0x1fce24586dd0e0e 0x1fc08781210159 0x15042a681bf037a))) (q (q (w 0xbf423f40ad8352 0x122c27687130a83 0x1d7c055454d8782 0x4740ddc1bb0feb) (w 0x10434987f78352 0x1fee17e82d68ff3 0x1c4c246874308da 0x122c36e870709da)) (q (w 0x1b043f686768ffb 0x18fc27381f10a56 0x120408e807f015a 0x1d0c3d284910d52) (w 0x1c4c3c28621091a 0x122c36e870709da 0x1043fc869300ea 0x8e4377872505f2))))) (q (q (q (q (w 0x1e9424886a90ffa 0x13b438986dd0e0e 0x153424586210fe6 0x2b413e87fa815b) (w 0x1c4c3a187a508da 0x1c1c24686dd09da 0x13ec02640ad8916 0x122c056865c8903)) (q (w 0x139e2778514815b 0x11b413e830105ad 0x1c7427687130e86 0x1b7438387a5015a) (w 0x1c4a277c48b091a 0x2b438e84ed0602 0x8440e644fb8916 0x92c23f83b70f36))) (q (q (w 0xdac03780df05d6 0x8ec13a80c90122 0x11b427d82d70fe2 0x1e942fe849108de) (w 0x2b438e848d0e86 0x13b438984ef0f0a 0x1dbc24586dd0e0e 0x1c74276871308da)) (q (w 0x143a056c48b015a 0x10437740df8b7a 0x1f7a27dc14709df 0x171c2ce450f85f2) (w 0x14be3c5852e8a2b 0x119c160454d825e 0x159a2dec1c10b3b 0x16062c0824f0b86)))) (q (q (q (w 0xb022e1c45f0581 0x14541c645c78646 0x14562308465093e 0x1d0e055875f037d) (w 0x1e1608e83cf028d 0x1e2e17a80870e85 0x6fc3d2c75f0145 0x1fb615782da8fbf)) (q (w 0x1d0a2bcc57904a9 0x16dc16047f380fe 0xbfc17447f9837e 0x1ffe21783b88ffb) (w 0x562400c1a90385 0xdec3ff480387e2 0x116c22c87f8900b 0xa4c1468452900f))) (q (q (w 0x834107805488a7 0x48408b86549013 0xc3418582e69017 0x118c15e838e861b) (w 0x7042978140857b 0xc3c18881e2901b 0x203e08e866e8623 0x77e0f2846f03bd)) (q (w 0x79621787930ffd 0x12fa237c5af09fd 0xe9227fc49907ca 0x4743904793882e) (w 0x180408e86189023 0x12640ab81e09027 0x6fa40ac1b103d6 0xc2c260459d8b3a))))))) (q (q (q (q (q (q (w 0x12640f0430f861e 0x20660aa81e0902f 0x6860d181a100a9 0x191a234c5cb08d1) (w 0x11940e0481b823a 0x207e232838c903b 0x152a06ec06301b9 0x1d1c1c8454b8b96)) (q (w 0x137626e80009043 0x600087bb0a09 0xdb2237c46f0099 0x60c401450586aa) (w 0x92e111824a8307 0xe1a21ec2930879 0xa4c21d4387844e 0x10e614984388877))) (q (q (w 0x90a122c2210489 0x88411f42438442 0xd7e148835e847f 0x4e221bc293086d) (w 0x8841204037806e 0x26e017809a8273 0xa72120c2850541 0xcc124429d850a)) (q (w 0x8d610d82348067 0x8da124c289069d 0xa1414f42378436 0xa2e145842a8513) (w 0x150a018c0310269 0xcd43f84135844e 0xa8611087a2853f 0x54a1a7c2f30fd1)))) (q (q (q (w 0xf4c3f341538362 0x13f627e804c8857 0x13227cc4f90099 0x15dc12a404d8a02) (w 0xc262c4830884ab 0xc2223dc5bb08f5 0x16cc2b443098b96 0x150e2d985a68a03)) (q (w 0x15aa2b4c5b30b61 0x156c29d456b8b32 0x14ce2ad85328a77 0x16b22adc5bf0ac5) (w 0x16fc27c45638b7e 0x13ce2e084f289f3 0x13722afc5c10abd 0x16e42b244dd8b82))) (q (q (w 0x141e2dc85068acb 0x15fa292c5b90a49 0x16442b045778b5e 0x1362c8804c8ac3) (w 0x13da12ac59104a9 0x153c28d44f78a9e 0x89e11380148a37 0x52110c2210029)) (q (w 0x89400a425984b2 0x88e1118014844b 0x52130c2610029 0x199400a454f8d8a) (w 0x162632480148aff 0x522c8c6dd0029 0x18b400a45998d9e 0x16b636980148b4f))))) (q (q (q (q (w 0x522d7c67f0029 0x183400a45b18d5a 0x16e636c80148b67 0x522ddc6cd0029) (w 0x4413340158dae 0x2600482668023 0x99a009c01304cd 0x87401942678bc6)) (q (w 0xa3c1254033850e 0x88e01c82228497 0x153a133c5e904cd 0x175c2bf454f8bce) (w 0x16262ea85888aff 0x16622c8c5fd0b21 0x174c2d345998be6 0x16b62fa85ac8b4f))) (q (q (w 0x16ba2dfc5ed0d91 0x17842d845af8bb6 0x16ce2e885b28b63 0x16ea2dcc5fb0b71) (w 0x17e400a45bb8be2 0x54e0f58152802b 0x55c2e0c0110b61 0x55c00486b302aa)) (q (w 0x2409645cb8d66 0x5ac20584170026 0x88416e416b82de 0x175e00885be8ba7) (w 0x178e311811d0c6d 0x79a2f3c46d05b5 0x125c0f041e7836e 0x77a2f4c1b10416)))) (q (q (q (w 0x137a104c0b70412 0x9820d5c1ab035a 0x7a20dcc1b9036e 0x11da0f4c1b10416) (w 0x126c18b45ed86fa 0x55440b8012862f 0x140e0f585028be7 0xee22fcc46d05b1)) (q (w 0x4640a3460d8866 0x19261ec847e8c5b 0x175a332c3f50719 0xbe43e645d78026) (w 0x442d3467f8082 0x4434b46ad8026 0x442d946c58026 0x4c2bf46c98026))) (q (q (w 0x109400446cd8022 0x12ac257848d091e 0x1b4e23584bc8d9f 0x170236bc087037d) (w 0x104435986cf0026 0x12ac24784af084a 0x4400485b08b83 0x242d746cf8026)) (q (w 0x123c36cc0130022 0x12bc25584090832 0xab416046dd8d0a 0x1eee00885988f47) (w 0x19cc20c80090d99 0x192438b46cd8cd2 0x10c0b047e78e32 0xf4c0a340438326)))))) (q (q (q (q (q (w 0x3d405541938082 0x106c25747e9807a 0x200e17b86988fe3 0x11da362c0090d89) (w 0x8bc2c24817820e 0xa541b7482387a2 0xc6c1908578904b 0x15e6117838e8643)) (q (w 0x10e2413c229071d 0x61e1dc83bd030e 0xef61bd83d7073d 0xb0221cc0410d5d) (w 0x20a617a8081064a 0x20ae04f835f05cd 0x20b607b80ed0c69 0x29a417c3e5086d))) (q (q (w 0x4641c648318132 0x1b6634286d89067 0xe3241ac41f081a 0x1cfc3ee48378e8e) (w 0x1d1c1c748398a1a 0xc9441c834e9077 0xf1c1c648398102 0x80427e483d86ea)) (q (w 0x150c2a241ff83fe 0x6ac01981c1075e 0x20ac17542018aca 0x159608b81928a87) (w 0x1f8a415c52f028d 0x20fe34c85450e8e 0x2106017802d014d 0x210e0f8841b0c75)))) (q (q (q (w 0x51a407c117101d 0x24356484589d6 0x4bc3af87da8d5b 0x208e17b88228ebf) (w 0x1b3a423c2ff0d6d 0x212624786cf8d66 0x13ac425c1930d5d 0xf6c35e484d8a8a)) (q (w 0x53c26d84f0909f 0x53e0b0815f008a 0x1d3c0e08467019d 0xe3c2d0859f0a92) (w 0x167e0c986e289b7 0xbfc38448518336 0x175e00485d690a7 0xc6e155831b0581))) (q (q (w 0xfde1fb83770719 0x1bb2292c5250061 0xbfc38d48558082 0x21c08e882290af) (w 0x216e1ed87d690b3 0x162242ec2ff0ca5 0x193c00480130022 0xde415e846890bf)) (q (w 0x26a0d7c1af0226 0xb02000c2ad0002 0xb0a15ec2ab0606 0xc22181c21f0436) (w 0xaac058831d057a 0x138c2c58328857b 0xb0413682c28613 0x894113847684db))))) (q (q (q (q (w 0x138e2108720863b 0x1b22184c26d0611 0x1b26309848d091e 0x218601e80f30155) (w 0x198a089c1130719 0x1b5a431c1950336 0x170433148658352 0x123424786d88b83)) (q (w 0x19cc209866e90cf 0x138e20d84e290d3 0x21ae34784130d15 0x106400980090f75) (w 0x523ddc7210df2 0x1bfc00980090022 0x21b6209841f002b 0x5620d84250029))) (q (q (w 0x3ae01e80eb0155 0x21be36784190d79 0x21223ddc86d0f75 0x104c2534849891a) (w 0x184c00486c890e3 0x175a364c48f091a 0x442dc45d78de6 0x21ce38180130012)) (q (w 0x101243ac10f028d 0x4040a248778466 0x47c0a34101828e 0x3cc27e411f8076) (w 0x44e1bc811290f3 0xde62fb86d50ae1 0x67a12ac2550b51 0x7420cfc04d0a7a)))) (q (q (q (w 0x12f206bc1d501ae 0x67a0eac42d0926 0xddc419453d82ea 0x16a615682c28ae3) (w 0x30a2fbc2f50b8d 0x33a072c0af01ca 0x87c10d867d0b02 0x141210ec2f7043a)) (q (w 0x3b43ed458185fe 0xb8c261487b8102 0x1d763ae80a690fb 0x21f243fc4011065) (w 0x12fa402c805085e 0x11c416d4435886a 0x22061aa876290fb 0x220e0d981b50441))) (q (q (w 0xfa61f783e908a1 0x17e21f7c3f90ae1 0xdc21fcc5e704f6 0x90a2b8c3350546) (w 0xb5c16c85e78052 0x221e3ed86ec910b 0xf6c39684d70d7d 0x20e437648898e36)) (q (w 0x196c44487230e36 0x136e08e84da9113 0x8bc17b80810d22 0x196c376872306ea) (w 0xf041ec83db0e52 0x11c27984809117 0x13ce3d081c08903 0x47426d846508c6)))))))) (q (q (q (q (q (q (q (w 0x1eac3d7873089b7 0x86435384cd03ee 0x204076819b0e9a 0x155c2a386910d7e) (w 0x1e86445872d1112 0x1e84289887b0d7d 0x1cfc3dc47a18dda 0x29428687ab8e6a)) (q (w 0x222617b808101da 0x92a3d0c7a10cb5 0x562445c47f07b2 0x6dc40c41598212) (w 0x6400d84f29033 0x70401080ce8033 0x2ac28687350e7e 0x56200cc0830032))) (q (q (w 0x1e341c8402182fe 0x56611783d10fba 0x1e2a279c2fd0ec5 0x16dc0df478b81ee) (w 0x1f761a086c48f1b 0x1b12446c0ad10e1 0x223e34d840d083e 0x862448c19b0325)) (q (w 0x11ac1ce48938aa6 0xa8620984a90542 0x1f7244ac48b08ed 0x1b123eec69b065e) (w 0x123c246888f0aea 0x2643b545758d36 0x8a43dc8678912f 0x43c39a873f0746)))) (q (q (q (w 0x3b443d842b0a1a 0x13b2215c2f70102 0x18a419f84a7099a 0x1a6434d81350856) (w 0x1a92215c6070d2a 0x11fa215c42b10b6 0x11b42ba82d70736 0x4d41808337094e)) (q (w 0x10ac32241358d36 0x1b1209ac1350d3a 0x12bc247848d0676 0x14fa215c69b0952) (w 0x21c26d457588d2 0x8bc303880309b7 0x19e41e086990c8a 0x1ee609a86a10fae))) (q (q (w 0x3c0ad812d02d9 0x2440f9804f00c6 0xa7c027c0c90f36 0x1b1411d827f04ea) (w 0x123c24685f905ae 0xc0419b84a708da 0x4d421587b90d3a 0x5a409540638d36)) (q (w 0x1f240648370826b 0x56e19b827d04f2 0x13340fb84bf0d51 0x168435285590432) (w 0x1b141c8840907ca 0x1dbc3e482b10452 0x1a5434d80e30192 0x9e603184a107ea))))) (q (q (q (q (w 0x1a642d085330325 0x10ae1e082290722 0x151408684eb0fc1 0x23c23a81c50d2e) (w 0x1f2416b8075011a 0x109c1f583e70856 0x9e41b8844b0d4a 0x19840f9819102b6)) (q (w 0xf0403183f50d2a 0x19e408e833708fa 0x20842a2415b8d42 0x1fc16b81c50452) (w 0x7c436286290562 0x4d40ad84250822 0xf0403183f50d36 0x19e408e833708fa))) (q (q (w 0x1b1209ac6450d42 0x123c24682d704fa 0x12aa0adc69b08da 0x18c23e815b026a) (w 0x181a09ac607066e 0x56e32284e710f6 0x168413cc7cb0cf1 0x104434c822f02b6)) (q (w 0xcfc19686290d8a 0xfd434a869b0676 0x4d434e86a100c6 0x9e4117869882b7) (w 0x106426686a484f3 0x123c276848d0d8a 0x18c34a869b0956 0x56e0ad81350d3a)))) (q (q (q (w 0x19e4090812f0c0d 0x198413c85a10a92 0x1a74350806307ea 0x20fc0e24279826a) (w 0x18a40458645023a 0x106c0f886790d4a 0x4d434e815b04f2 0x4d603183f50d42)) (q (w 0x223c1eb824b06a1 0x18c2ee847d026a 0x4d6297819280c7 0x25a031c0630fad) (w 0x1a7a049c093000a 0x25e34a806309ae 0x20f20adc02b0271 0x1fc2874279823a))) (q (q (w 0x18c267869e87cf 0x5f421e43eb8d2a 0xe7413a8455089a 0x21c3af417d87b6) (w 0x72417183be8857 0x10f621784bf097a 0xe92225c3d90c92 0x1eac35082290826)) (q (w 0x10ac286810f023a 0xbf434e80870fb6 0x3dc04b86a508fe 0x1a54031869f0c0e) (w 0x11143ee84a68d2f 0x71c44a84bf07da 0x92c3b582af0396 0x474215869d08fa)))))) (q (q (q (q (q (w 0x112c34b83db0d42 0xfac35480ad0bba 0x191433c80970d4a 0x1a54031869f01ee) (w 0xb5a031c6990c0e 0xfae18c8097855e 0x112e27c84f10089 0xef40adc15b0739)) (q (w 0xdec12e840d0d2f 0x1ee639a81c48ebf 0x1a622a6c54d1121 0x15143a7874710b2) (w 0x1a6608e812f0a8e 0x1a841ed84d30d49 0x1a9c34a86450d32 0x191623f860700c6))) (q (q (w 0x1a5426a82ff0d3d 0x191632280630d4e 0x1a9a26dc22f09b5 0x1a6634a806309a6) (w 0x1a5403184d50d4d 0x1f763fa81c48d43 0x1a7a3f0c07f01da 0x92c3b183550d42)) (q (w 0x11fc34c86a507b2 0x191434e85dd05fa 0x19163d281c48bbb 0x1a542ee84c90d51) (w 0x18e33c80630d4e 0x21603c808509b9 0x1dc226ec10f0741 0x4741c845dd855e)))) (q (q (q (w 0x1a661ea879e8cf3 0xe3a08ac11509bd 0x6fa34ec1bd08ca 0x5d41d8407b80f6) (w 0xd54173417782ee 0x8a43c781c48763 0x1a8616c82d700ea 0x8a403a881d071d)) (q (w 0xe2a352c2d705b2 0x1e3e161877188c6 0x1e9600880090121 0x6060c081850219) (w 0x616248849b10e5 0x1fd602082f90155 0xabc17d83371109 0x207618c87f89007))) (q (q (w 0x18c4356482190e2 0x22c03f86148c63 0x14007812c8d5b 0x135426b872c907b) (w 0xbdc1e884da907f 0x1c24329871509b7 0x1a0242cc6e50c2e 0x1254260488f90f6)) (q (w 0x3dc3fa489986a6 0xa4c14884bc9137 0xdd41e1838c913b 0x1ad40cb866a8787) (w 0x22861f68476913f 0xb6c16c827b0485 0xd0c19880089147 0x10bc17184bc914b))))) (q (q (q (q (w 0x7c433147ff8ffe 0x19ec31581c30242 0x134426986b6914f 0x125c10584be9153) (w 0x8b4118873a9157 0x1cee17e8614845b 0x150c12d830b1109 0xffc1e148ad89e6)) (q (w 0x1bc11343c38242 0x89e16b82d90052 0x61c12e83e50d2d 0xe8234bc37b0772) (w 0xdce1b984630eaa 0x1d56246840d0951 0xe32457c30b0a85 0x1642458c375078a))) (q (q (w 0x22ce38380130022 0x8c61188123071d 0x22d619583350025 0x1de61c780750ef1) (w 0x6f245bc07f0c7d 0x42401b48b98a5e 0x1c1c00488b28213 0x92e01c824a9167)) (q (w 0x1b120c2c4990309 0xe04306469b8d36 0x138e27188688703 0x52306c40d10d9) (w 0x104c34c40158822 0x1b1600a86cc8d33 0x222a366c37b0fd5 0x6dc2f947eb8072)))) (q (q (q (w 0xde637e83788be7 0x2012000c02f0001 0x11c4113480587aa 0xaf624482bc844f) (w 0x1a6a116c21b0459 0x1a6e24b8493092a 0x23b7c2af0edd 0x10540be4001843e)) (q (w 0x2b419784a682fb 0xc5e05c831690d3 0x21ca436c4db0c3d 0x1a42445c41d0816) (w 0xf6c391865b10da 0x1fac3b5871108fe 0x15140e248bb8dda 0x150c1f684be917b))) (q (q (w 0x9ec185833910e6 0x1fc43e87a70c7a 0x1e9e3b182af00ea 0x21cc00383430121) (w 0xb5c1f6830b070e 0xfd4114845105b6 0x51c13c838f0316 0x1e9c45e84eb0e8e)) (q (w 0x474394837508ee 0x1c443b182af0082 0xfb6391861f09b6 0x12e4439833506bd) (w 0x8a422883e905ae 0x9e41c7818b07ea 0xdd42758747028e 0x6121afc315023a))))))) (q (q (q (q (q (q (w 0x1ef403a806307f2 0xfb41af8545117a 0x71c38882af0ec6 0x10404f809d0396) (w 0xf0445d861f09b6 0xf64394824b0dda 0x196c1ed8723023a 0x3dc1b3409f88fe)) (q (w 0xc641b4871b05f2 0x165445e807505b2 0x61614a834d055e 0x150c4398493097d) (w 0xb5c1b4830b04ee 0x6143a3838f0452 0x27c0e586bf0892 0x136c38882af0ec6))) (q (q (w 0xf0445d811d0c3e 0xdd432d824b0dda 0xf6c39183d90e52 0x18b204fc69108fe) (w 0x2294451418587a2 0x1f443f1435f85b2 0xfa6296889286d3 0x137a1f6c8910dd9)) (q (w 0x26a088c11b0222 0x12a2224c46f0a12 0x1d4424f44b98812 0xe7a2cac4831002) (w 0x12640f34407880e 0x16f639f85bc83cf 0xbba0a6c14d09bd 0x1d42ee44df8496)))) (q (q (q (w 0xcfc27684aa8c5b 0x1e603c87a28ea3 0x1eb23d1c0870581 0x7ac05c849b0372) (w 0x22604481aa8373 0x12ac253842103e5 0x12a414084aa8357 0x64a3d3c48b0503)) (q (w 0x191c1e883fb0fca 0x182435786bf0d72 0xfec1c847ad8d7a 0x10441581c48fcb) (w 0x2006269868f0dd6 0x200443ec4d30c39 0x1c841e886ea9003 0xf3c1e986e69127))) (q (q (w 0x200640088939126 0x1f94452c7490389 0x192c32a8659079a 0x1a92400c8010c86) (w 0x224429587350b36 0x1a44391872d1126 0x200432d861f0dda 0x43c0c581a10f5a)) (q (w 0x9f411c87ef02de 0x2dc03a82d70452 0x12441fc83430096 0x7ac40c85f303be) (w 0x55400680070372 0x3340ee847683bf 0x1fbc0b7810701ba 0x90c13e827b04fe))))) (q (q (q (q (w 0x7ac0db800d000e 0x79c00940cd82aa 0x33416b8343018e 0x1c0dc81eb1146) (w 0x31e0ef8155001a 0xe8c1a1840f0025 0x3361bf812505ae 0x79c0b880e10eb5)) (q (w 0x33411c8013081e 0x31c092837f0302 0x6e40f581b703be 0x31e0aa800d000e) (w 0x5aa066c4230025 0x4a06ec16f083a 0x54a070c4250822 0x12c02480130932))) (q (q (w 0x12600680070372 0x31a025c40f0199 0x1882063c2af05fa 0x336377865d1136) (w 0x5ae329819b0e31 0x606347819b0c85 0x12e092804b02e1 0x1a3a0b8c4910ee5)) (q (w 0x1b920eec6591022 0x136c37741df89b6 0x7ac24884a887f3 0x187426d86ea881f) (w 0x1a9626d86ae8847 0x21b4376475b8c12 0x12c39180c70e22 0x3400381b90f5b)))) (q (q (q (w 0x1240aa865b0d22 0x10ea207c40f03d6 0x8040ff443b8bd2 0xdd40a3811f007a) (w 0x4dc086420188f2 0x1a443d6865a8fdf 0x3840aa81eb0092 0x3400381b9081e)) (q (w 0x7ac10481a0881f 0x1b023d6c155001a 0x1a3a400c4d3098a 0x17a4400870f0846) (w 0x103c0b787ad02aa 0x31c0f581550092 0x7ac2f488008f5b 0x2066207881182aa))) (q (q (w 0x191c436c4d30cb1 0x1c84211870e9177 0x31c20788bb1032 0x554024804b01ba) (w 0x7ac00680070372 0x108c408868e8847 0x55402480dd081e 0x7ac00680070372)) (q (w 0x1b9c2a6861881bb 0x1eb4390870b0d72 0x12c087840f1176 0x31c00381b90092) (w 0xe0c09b810d02ca 0x3406e81a1036e 0x12e0f581550412 0x68402588190d1d)))))) (q (q (q (q (q (w 0x554104800d01ba 0x134c207404b83d6 0x17a4264872e81bb 0x3740f58155081e) (w 0x1c0dc80130816 0x102c35e40dd801a 0x3400381b90026 0x10ea06ec81901ba)) (q (w 0xfcc0d0817b0096 0x126405b80dd02de 0x4c2f9838503ce 0x1c0dc81550092) (w 0x5ba025c1eb001a 0x1c6205bc1a1083a 0x21c30c40dd89aa 0x132435e410d8e16))) (q (q (w 0x2dc09bc8010e5e 0x34024804b0412 0x103c0f581550bd2 0x12e06c80a48093) (w 0x9e205bc30108fd 0x1ef206cc11d040e 0x55608e82790e92 0x114a0b2c47105dd)) (q (w 0x1460298051034a 0x14e0c8811702bd 0xa3c14983d90771 0x5be383889d08d6) (w 0x5bc37d81550d09 0x95c383889d0d36 0x5bc26486b282df 0x1bfc12f80151116)))) (q (q (q (w 0x184a0b7c64f07ea 0x1acc0c881470082 0x1a1413c85a10a66 0xf6437086fb0232) (w 0x5bc33480510782 0x5be32783f50dfe 0x1be420b83db00a1 0x712028c6ff02de)) (q (w 0xf6c226416f822e 0x14437f828d0526 0x1bcc26d868480a3 0x1be4147829109e6) (w 0x184c370864f00a2 0x1c0a0bdc4cd00a3 0x1c1c44e848b09a6 0x146359805102f6))) (q (q (w 0x33a044c0890389 0x8a426e417b845e 0x18c20d2c0cf0382 0x6de1a2832f0682) (w 0x18f41a1833110e5 0x20c0dd41b98e22 0x12a2041c45b0076 0x19220ddc66b002a)) (q (w 0x177408641e785fa 0x1774386420780ea 0x19d420b872c8413 0x474103425789c6) (w 0x81e22d81bd037e 0x21c17b875d0f45 0x1fc3ef425f88b2 0x1c241a28635105a))))) (q (q (q (q (w 0x97e18c845b04be 0x11e4146c4cd0fcd 0x51a148c4cf051f 0x201a149c45b1172) (w 0xbbe386808705ee 0x1c841c1c4db0e1d 0xee632486ea870b 0xf641c243f38dd2)) (q (w 0xfcc23f82ef07ae 0xc6423c8337099a 0xe1604f872c85df 0xa44177840f899a) (w 0x1c2404387f88523 0x116422d82ff05fa 0xa441788319099e 0x234108879a8523))) (q (q (w 0x11dc3b782750922 0xecc1228243039a 0xd5c3eb877d076e 0xbac17481b5000a) (w 0xa34002c2b7013a 0x84626784790962 0xa7c04880c9095d 0x200c014827d0f32)) (q (w 0x1f441c742458ede 0x66c020811d0f0a 0x91438786e30e16 0xa3c3eb877d0782) (w 0x8a426784570422 0x1f6c1f942118c92 0x81c2a384cd0a26 0x8fc13a837101c6)))) (q (q (q (w 0x21c15c84790efa 0x1404123824e840f 0xf5c3af8583030e 0xf4c38a80cf06f6) (w 0x1b9402084db05ee 0x81c3f382b908b2 0x133c23c84b10422 0x1b5a0c3c6490452)) (q (w 0x81e06785870a92 0xbc417f82fd0e12 0x116422d8229030e 0x43c2a64187899e) (w 0xf5c34c83a10e32 0x1b9426d871506f6 0x84617f82fd0e12 0x136c387819b0525))) (q (q (w 0xfca11fc11d0082 0x11e411f828d899a 0x7042978890847f 0x1334390428f88b6) (w 0x1f5c3be83c1047e 0x133c10880970c92 0x43c147423f830e 0xdec1eb83a10dca)) (q (w 0xbbe0ef8714856f 0x1c243f38087056e 0x61c1088097047e 0x8220c3c4cf08f2) (w 0xa32104c075010e 0x8a404b870d09b6 0x7042a28747071e 0xbfc22b845b023a))))))))) (q (q (q (q (q (q (q (q (w 0x133c38b87d70782 0x82623c81870412 0x1c7c1ed84cd0e4d 0x61c38b87d70412) (w 0x61e14884cf08f2 0x133c0c38857081d 0x8261ec87d6830f 0x61a11fc0ed0fe5)) (q (w 0x145c04d41878992 0x20ca146c06b016a 0xa4622b83ff079e 0xade39083830dd5) (w 0x1b942a3874f0bed 0x21c26d81c10dda 0xd5e08e845908b6 0x1ae21c1c323100d))) (q (q (w 0xe0a1dbc6a50efa 0x8a41034383810e 0x1ae41c186bf0d32 0xbfc35b86af09b6) (w 0x1ad435e83b705e2 0x11e422c845b0d76 0x1cfc0d24207830e 0x1f342b685670a92)) (q (w 0x1abc34b8041048e 0x10fc22c845b05ea 0xf5c1bd86b5010e 0x91e15a8316834b) (w 0xf5c0d287d70d6d 0xad635286b8834b 0x12c435d86b5034a 0x696103818708f2)))) (q (q (q (w 0x1df2103c3570e45 0x11e435d81a505fa 0x141224317830e 0xabc17e833705ae) (w 0x11e435d86bf0d6e 0x69418b84cb0962 0x79c35e4005830e 0x11e435d800503cf)) (q (w 0x1626281a5030e 0xb5c03a82290f21 0x91622b845b0bba 0x1aea18bc2fd055e) (w 0x61c002847903ce 0x34429e4005834a 0x2ac0a3814310fe 0x13ac3a387e9014e))) (q (q (w 0x7042a385450a26 0xf44020845708b6 0x344030819e830f 0x191a030c0a70156) (w 0x19620cfc005099a 0x195c002819f0c92 0x1e8a0cfc00508f2 0x1b920d2c45905ee)) (q (w 0xe0e17a81e785ee 0x1432984cf0c8d 0xede3a7817a800b 0x160cf82ff0009) (w 0xb5c16c87990bcd 0xb5c01482d8833f 0x5c60f7817087e7 0xc72211c0870fb1))))) (q (q (q (q (w 0xc44008800904ce 0x8ec16f431180a2 0x1d2c0de443b811e 0x1cbc08e83cf08a7) (w 0x1e0c1fa841b0e4a 0x126622b845b0952 0x1417884ef0e85 0xa3a26ec45b00fe)) (q (w 0x1cbc39286ef023a 0x3b426e86490efa 0x12640f8863f00fe 0x1406644dd800a) (w 0x69438944ef80fe 0x6ac39c86ef0632 0x1bba0d5c0050842 0x1ce4389851790f6))) (q (q (w 0x6ac39280d907ea 0x144c3a784ef0e3a 0x18fc03f81bf0a8e 0x1cac24c81ed03e2) (w 0x1b0432e845b09ba 0x14439941ab800a 0x15602880548933 0x6820a9c05102a5)) (q (w 0x14440441a180a2 0x4e028801289bb 0x22008c0510021 0x144150400980a2) (w 0x13be02887a48543 0x22d2063c051018d 0x144070453d80a2 0xd7e028835e81c3)))) (q (q (q (w 0x1c72024c0510091 0x160e002805189aa 0xbfc23f83d9026d 0x1c9408e83168bcf) (w 0xfcc4418477072a 0x17f419c82af012e 0x4da2f4c3c105fe 0xfe439245f387b6)) (q (w 0x17a41fcc7130be6 0x1436085830fae 0x2643b587128b07 0x1bbc02087df09b6) (w 0x4dc1ed87eb0e4a 0x135438e87d705fe 0x160c31f807f01da 0x197422d81ab0e62))) (q (q (w 0x1cc20d5c0050d82 0x14600280ad00a2 0x1f5c05685f30e61 0x2643ef4583800a) (w 0x3b437782eb0082 0x1cbc31f87eb00fe 0x36418b83fb0672 0x116c2c18725023a)) (q (w 0x2b4398846d0d82 0x1cac3eb83c105fe 0x179c3eb83f9000a 0x6ac056873100a2) (w 0x146002865d0d82 0x22341a288b70199 0x151c28984d70e5e 0x116c002865d0eb2)))))) (q (q (q (q (q (w 0x1b02066c0050d82 0x1bbc02081850322 0x151427580cd0e4a 0x14433b865d0eb2) (w 0x53a066c45b000a 0x18c0c880f70106 0x129c0f783f50d82 0x1fa418c863f0956)) (q (w 0x1fe4136831b1052 0x334389808705ea 0x1514289874f0a72 0x197408b87590a8e) (w 0x1c1436d845908b6 0x1405680510cee 0x1cc426a86c08107 0x1f5a041c0050106))) (q (q (w 0x64427d80cd8782 0x1d642a284eb0d82 0x20c38e865d022e 0x1422d80510cee) (w 0x20e1cc84a680a3 0xb341d141ab85be 0x8f42d342df88e2 0x17b41d181b3036a)) (q (w 0x6dc20682df06fa 0x6d624581ab068a 0xb7e405880f0c81 0xfe624581f10ee5) (w 0x6d227dc11d1121 0x178a0dac54108fa 0x43c0da82df07f2 0x99c11288a2836b)))) (q (q (q (w 0x4427780090026 0x129c4348341068a 0x11fc245842d088a 0x10bc0e483be8b07) (w 0xbf404f41e583ca 0xe6404b45a78e5a 0xf6c38c83370e72 0x17a633287388bcf)) (q (w 0x115c38c872103ba 0x17f60e5876a8be7 0x160c1258613897e 0x6d2332c6490c9f) (w 0x6fc0de807500fe 0x25a0dac05108b6 0x2254020839504be 0x2640e386530dca))) (q (q (w 0xabc173876b06aa 0x14423f877d0496 0x1b942f486e684bf 0x17a432a466988ae) (w 0x115c33488910ca6 0x194c08e87148bd3 0x17a62f4819f066e 0xd543d781cb0ff9)) (q (w 0x97c15785e88cd3 0x6d42a284eb0e8e 0x11fc1e080510916 0x1df4125888084bf) (w 0x47442a82928bd3 0x1c6c0cd85e90e46 0x11fc1e0825f0cb6 0x150212fc4d700a2))))) (q (q (q (q (w 0x2a212fc25f08fa 0xbe40208513112e 0x6d4375824b0a8e 0x11fc1ed877d0cb2) (w 0x18ec1fc86728153 0x10414987e10322 0xee432c81dd05f2 0x11fc1e0805107b2)) (q (w 0x184a1dcc0f70152 0x193c1ee45838b06 0x122c07b80a90772 0x11fc028825f0b4e) (w 0x1d242f940a9800a 0x1994028848b036a 0x11fc1e080a90bce 0x1412f85a70916))) (q (q (w 0x2418e40a980a2 0x11cc1be801104ce 0xb441d2839d020e 0xf441e386e8836b) (w 0x192c1e2865684bf 0xbf4054425f84be 0x3721dcc4d30153 0x92c15782e706aa)) (q (w 0x2a402883db0efa 0x13ba2f3c47f0772 0xce419a832b0926 0xabc18b866905b6) (w 0x15143a3838f0452 0x1c840ee8719037a 0x14422b845b07b2 0x179c23f83c10772)))) (q (q (q (w 0x28a18bc0a909aa 0x85c28987470ef2 0x6f414985470a8a 0x1c54372811d0082) (w 0xb9c04c83550ca6 0xc5c12582af0ed6 0x14422b845b09aa 0x179c23f83c10152)) (q (w 0xcdc0cf40a985fa 0x15142208836862f 0x116c08e81bd0526 0x1abc02086b908ae) (w 0x11fc1eb83c10152 0xf6435e80a90c8e 0x1b3a1dcc47f0152 0xdfc11385e78682))) (q (q (w 0x71c35f889506fa 0xb9c1ad876b006a 0xd5445485e9855e 0xabc028824b05ce) (w 0x10fc1dc83dd0152 0x92c2f445f388fe 0x1af4245864e8bd3 0x1402885e90b4e)) (q (w 0x1d1c41345a78152 0x6f403a854505b6 0x1ae417c811d030e 0xd5435b86b10bbe) (w 0xf6c12586af05ce 0x116c2f985a70d7a 0x11fc1e0805108ae 0x191c05483b9055e))))))) (q (q (q (q (q (q (w 0x12aa054c2fd0152 0x3b418c863703e2 0x1c2c24587430ff2 0x47416f8723021a) (w 0x312086c45908b6 0x7c43d1862f0142 0x11c25384a90632 0xa4411983f50cce)) (q (w 0xf401d838f071a 0xa4c28f874f0e8e 0x47424585470a8a 0x1b9c37680870dae) (w 0x116422b845b0dc6 0x43417b870a830f 0x61c0208293023a 0x13dc23d410d8336))) (q (q (w 0x43615b8005021a 0xf5c1ec82b709a6 0xf040548051074e 0xa460fb87ae830f) (w 0xbd405086e50432 0x20341d584428143 0x199c26b8117053a 0x157c1fa84210afa)) (q (w 0x9b418c8237094e 0xec05087f9019e 0x66c1c48459007a 0x1d3c028848b010e) (w 0x154c2a285690a8e 0x2a437186d70e6e 0x72c176403b88b6 0x2861aa87af007b)))) (q (q (q (w 0xec3c582378dca 0x1b8c37486ed0916 0xf04054805108b6 0x8fa01dc24b08fe) (w 0x7c43c1423f88b6 0x19ac319848b053b 0x1e5433643ab8e22 0xc6407185810e36)) (q (w 0x21c26b87f90e86 0x116422d823f0756 0xee602080a900a2 0x1c44384848b0141) (w 0x45c1dc82f705f2 0x66c01d80410526 0x11fc1e080a900a2 0x160438c403b8496))) (q (q (w 0x1d0c18c878b01c6 0x21c17b87f90082 0xf6c01d870f0dd6 0x2a4028845908b6) (w 0x10fc1ee403b88fe 0x28623f81870076 0x3b406280e50901 0x18cc031826f00fe)) (q (w 0x7c40f68231071e 0x147c3a3866b0632 0x6440c687970952 0xfd42a385450332) (w 0x10406c81bd0526 0x1b8c386848b023a 0x1c4437885eb0e16 0x2a4028845708b6))))) (q (q (q (q (w 0xde2118c47f0782 0xf7c0cc818d0162 0x3b43c080c301ca 0x83431d8063086e) (w 0xcfc25e81f70416 0xbd438c83550f5e 0x8cc3cb83190f46 0x364245838f07ea)) (q (w 0x1c9c396872103ba 0x147c043845908ae 0x15143a385470e9e 0x1eea21bc45b0dae) (w 0x12f416f835b071a 0xfd422284090836 0x122c1e084570f2e 0x69417a823688f7))) (q (q (w 0x122c23d83190f46 0x1d1c21b809f0496 0x1b5c2a385450e9e 0x116c01d80a10462) (w 0x61c1e0805108b2 0x72c3d7403b88fe 0xd5417382ed08da 0x20c2118c7090143)) (q (w 0xbdc2a382ed0a26 0x21c36b83550082 0x134c06e870f0dd6 0x8de22d83db0496) (w 0x8c612584d50461 0x2841abc3570e29 0x8dc11884d50496 0x1440c3803b093a)))) (q (q (q (w 0x194a01dc47f0152 0x92c050818789ae 0x8c61ed877d0cb2 0x192c0bdc2f702f5) (w 0x8c421bc655046f 0x194436b85470e9e 0x14422c845b0076 0x1ada01dc47f0152)) (q (w 0x2843ed81a506ca 0x1443be824b0d5e 0x151c3a78513010e 0x116c05486b50dae) (w 0xec35a8647056a 0x10bc1dd403b8152 0x4fc3878131034b 0x151414984eb07a6))) (q (q (w 0xeac08b87590322 0x116c3718041047e 0x11f417880a900a2 0xec35a84d306f6) (w 0x72440242318152 0x8c4387842f0776 0xec23e80a900a2 0x135c372423186f6)) (q (w 0xa3e043828f05fe 0x1bac23dc48b1041 0x120622c845b0dda 0x5e4081852509e9) (w 0x10443d813f008a 0x57c0b0801f0902 0x218414782570322 0x144c1d3838900a2)))))) (q (q (q (q (q (w 0x9b42a2853909d6 0xfd41d0810f010e 0x1d3c0678229073a 0xbc422d86d70a8e) (w 0x95e1bd847d08b2 0x10843d888631095 0x13ac1c482570d7e 0xe741d0810f0a8a)) (q (w 0x151c3a780cf0452 0x1164178845b0dae 0x1b9212bc37b08fa 0x10bc38c428f85fe) (w 0x4fc09883bb05fe 0xa3c02087db042e 0x144c1bd847d09a6 0x11642e3854509d6))) (q (q (w 0xbc42a3874f010e 0x171c423845b0dae 0x8a41d0810f04ae 0x1b5c2a3874f019e) (w 0x116422d8231010e 0xec23e82f100a2 0x135c42e413f86f6 0x134c32d42318c8e)) (q (w 0x196c2e3865284af 0x8c432c869905fe 0x151c3a780cf0452 0x4fc32880870dae) (w 0xbc4054845908b6 0x135c429413f8076 0xa3e08b854c8463 0xbfc26b86e50772)))) (q (q (q (w 0x8c617880a90462 0x10841d688630289 0x13ac3cb867f0082 0xc6435b86af0ad6) (w 0x1f5c1e485470a8a 0x1aec04386d70ff2 0x116c11886b50d7e 0xbc4054805108b2)) (q (w 0x4fc269823188fa 0xc8c35b43b98076 0x1ad404387f90fae 0x116422d82310772) (w 0xec23e82f10152 0x6441494231827e 0xeb40a143b9822e 0x15142b584eb04a2))) (q (q (w 0xf2c22d81bd0a8e 0xee426a83aa875b 0x1b8c02083cb047e 0x14438687d70e12) (w 0xeae23e82f10152 0x226c42b847b0e31 0x11f402887d70902 0x144c22c808705e2)) (q (w 0x116c1d586d70a8e 0x62c14a845488f7 0x1e4c0878293075a 0x1041dc866d082e) (w 0x37438b86e50796 0x8a423d832305fe 0x1fe42a3874f019e 0x116c1d580870dae))))) (q (q (q (q (w 0xa4e23e82f108b2 0x1d3c44685c70d7d 0x1f5c2a383190d6e 0x1af404386d70ff2) (w 0x116c11882930d6a 0xbc4054800508b2 0x4fe09f803b08fa 0x2234118c4d70cb1)) (q (w 0xc6432984d50cb6 0x194404387f90fae 0x116422d813f0c8e 0x11f417880a9000a) (w 0xf3c08640058076 0x1c2c35a8051087e 0x1c3a09fc0050152 0x1c44245813f087a))) (q (q (w 0xe9c01d847d00a2 0x1354384413f8152 0x1ad409f82ff0527 0x43209fc03b0152) (w 0x2a4028843f1126 0x4f40a7410d800a 0x7bc1c6867300c6 0x1e5c25583f503e2)) (q (w 0x1bf40ee863b0916 0x4f622b87210e5a 0xb8c1c6c48b0979 0x4f40f2842f040e) (w 0x1e2c414831b0032 0x14e43fc831901ee 0x9b418185450e8e 0xbc443084590e9e)))) (q (q (q (w 0x116c36b85470a26 0x84438d4019810e 0x1423e80510032 0x151c3a780cf0452) (w 0xec17886d7021a 0xe9c22c845b027e 0xeea00cc03b05fe 0x12f4261846b0392)) (q (w 0xc8c17f8858821b 0x1fe400280a90032 0xbc422c808708b6 0x4fc15a813f0076) (w 0x1d3c11b4019800a 0x194432a86d70a8e 0x2a422c845b0032 0x7c43354019800a))) (q (q (w 0x10411f83b90c66 0x122c1fa86e30952 0x1c3438883c701b2 0x2a4028845b0e16) (w 0xfd43cb413d85e2 0x1ba410386e701b2 0x1fe418c80511136 0x1b5c2a38513010e)) (q (w 0x116409e82f108b6 0xec17f813d05de 0xa4a00cc019000a 0xd5a028c0a90fae) (w 0x127402884d50fae 0x1401d847d0032 0x6415a86b48033 0x192a00cc0050152)))))))) (q (q (q (q (q (q (q (w 0x195436b8547076e 0x116c00280190ca2 0xec17880a908b2 0x661ad8744800b) (w 0xee37687890ccd 0x12ac20883330bad 0x1c7419f863e80a3 0x1c2419f86328153)) (q (w 0x4fe0568772827b 0x197439284db0e25 0xf941a48796840f 0x1c8c26d87108423) (w 0x81e10386ee846f 0xd7411fc43100a9 0xa4e26e84c1097e 0xbbe01a803905d5))) (q (q (w 0x21ba181c2ff0761 0x11da1abc6bd0812 0x4c2a743ab8362 0xeae24b83aa875b) (w 0xdb403780c90121 0x1dbc17483f30956 0xd5415782fb066e 0x207444640c98916)) (q (w 0x10ea1dbc45908b6 0x107c3cb43b98686 0x242d6443b8682 0x88221ec0110026) (w 0x8e413380110026 0x240944239847a 0x2400985ba8253 0xbec122447b8022)))) (q (q (q (w 0x25a122c337055e 0x1d8a240c2fb0472 0x14f400480110446 0x6e2111c33505f6) (w 0x7320dbc2b9036e 0x11ea0dcc20b0362 0x124c2f644f78682 0x157e20683a28a7b)) (q (w 0x74c2d3c0d50519 0x88e19582228b8f 0x183a2f4c35b0981 0x11e430d45f3845e) (w 0x133c30446138c42 0x193e00286170c42 0x18542a2822f1075 0x18644098245037a))) (q (q (w 0x1f5c30783c107ae 0x1422b845b0c26 0x132430f42458c9e 0x91400286210c12) (w 0x115c1e88578848b 0x1443e861e8c27 0x199626b861c8c9f 0x1ed2334c0050c2e)) (q (w 0x187222bc45708b6 0x11fc30b84d70ffe 0x19fe1bd80050916 0x187c00284d50c2d) (w 0x91433f8685800a 0x6f43a486128cff 0x1864409860f0c2a 0x116c23f82fd0c02))))) (q (q (q (q (w 0x19a2309c67f000a 0x14304861307b2 0x11fc1ed86648c27 0xdfc0944665800a) (w 0x8a41ce83a506fa 0x1d642a3874f057e 0x116c15081f10c06 0x104c002860108b2)) (q (w 0x17fc199834707b6 0x22341db83190d5a 0xbf430a84d70c3a 0x1430b866505e2) (w 0x12c42c141298962 0x18541dbc2fd0916 0x1874125860f045e 0x204c1e3845709ae))) (q (q (w 0x185c30d81290c32 0x182434280050c02 0x4a612280050c26 0x1f5c1c683b50141) (w 0x43222bc2ff06aa 0x1822086c42f07b2 0x1422b810d0c9e 0x92c050400586aa)) (q (w 0x4a4002810d85fe 0x125411c4005848a 0x1134033844e8253 0x91624584be80cf) (w 0x1136336841108f5 0x1662227c1ed0951 0x116600480110026 0x94a22dc0110b65)))) (q (q (q (w 0xa7433b4583852a 0x125400945998c7e 0x4c22d46138926 0x193e1a0845b8012) (w 0x1a722dbc5b70389 0xac36646658b36 0x9ec34c84130272 0x44404481bc8057)) (q (w 0x19a60f8813e8113 0x22ca33fc4190db1 0x5fc0844685868e 0x1cd439f859c8213) (w 0x113e248844e82ff 0x123c257834708f5 0x7c43c4841b091a 0x1a5e2ba87bc8b3b))) (q (q (w 0x1a522e9c2250ba5 0xf1c43f469b8e9a 0x6b403d469d86ea 0xcbc2f3407b8112) (w 0x179e0f6865e8113 0x114e230845d08a5 0x4e222ec1a90d2d 0x17e40d541398012)) (q (w 0x1fe415582488357 0x19bc11786668493 0x17e6210844e88c3 0x90a34bc34710cd) (w 0xf6c1504025804a 0xafa36dc7190d67 0xcbc27b40bf817e 0x95612a8404857f)))))) (q (q (q (q (q (w 0x197a202c2ad0ff1 0x192434744f783e2 0x1a5c36e46e18d1a 0x13dc32f868f0f12) (w 0xccc20485d68d2f 0x1b7625582810952 0xd5a379c1f10fe1 0x95237cc4a90666)) (q (w 0x9f4213425584d6 0xee40ab800884d7 0xac4159822503c2 0x31c0f5847508da) (w 0x92c45784f2818f 0x1dd438c41e18bba 0x16a603e85a88773 0xc82202c07d0809))) (q (q (w 0x157a190c0b50a36 0x1e342d4451b86fa 0x33c305407d80fa 0x86e10f821b0d8e) (w 0x16f210fc1ad0809 0x1094256455f8e6a 0xccc22d44ad868e 0xc1419445a9868e)) (q (w 0x77c329426d84da 0xc1630b81df8e2a 0xca626784cd0db6 0x2d615582ad0169) (w 0x146405a826d0581 0x39c272846f0b1a 0xbc40c888610432 0x17bc37a83b90ca6)))) (q (q (q (w 0x1edc0e9814b093a 0x152c289874f0aa6 0x6a429f85470e6e 0x1a7c432848503fa) (w 0x21c05e81ef060a 0x1dfc10c43058c2e 0x1a621dcc191022e 0x1b92015c8710056)) (q (w 0x194c2c6c1170856 0x19b4182882d0b7b 0x1b92182c617099a 0x151c28980870fb6) (w 0x1a7c329861710ca 0xc142ce81ed105a 0x185c19484cd0e32 0x7bc36e4305899e))) (q (q (w 0x133c38443298922 0x133c30b4305860a 0x54c0d185028db7 0xf6c20b839f08d6) (w 0x133c264871a82a7 0x1acc15a4305860a 0x140e28786ae856b 0x1ea215ac1ef0569)) (q (w 0x74c34a46dd8922 0x3a405382b5051a 0xd3c21580410c56 0xc6c289853f0a96) (w 0x1abc160845f08ce 0x151c3a782f5010e 0x1af435b8647025e 0x1ac190428d8c12))))) (q (q (q (q (w 0x74c25b83e301aa 0x1a5424281a90f6e 0xd8c052862b0dba 0xa3418c8365064a) (w 0x1724289874f0636 0x4bc29f85470a96 0x21c35586b10996 0x1ad430486b705ea)) (q (w 0xccc367428d860a 0x132c35b42b5868e 0x140c3154321860a 0x1ae433186b303e2) (w 0x191c35e811d022e 0x21c0bf850d06c7 0x144c1b143e385ea 0x1b7434a88650a8e))) (q (q (w 0xf8c18c83250c56 0x21c14683638642 0xc1435b86090d6a 0x26c21c80a6851b) (w 0x7bc37c86dc87c7 0xc862488321060a 0xc942af850d0a05 0xf8a25bc2f5010e)) (q (w 0x1aba1f1c087080a 0x141c1f183650fea 0x151c28987e909fa 0x6a410182050382) (w 0x12dc31583210d2a 0xbd404385df0d62 0xa3435b86b50c12 0x80e1828647060a)))) (q (q (q (w 0x80a102c4250d9d 0x1ad4304808706c6 0x1afa101c3050d6e 0xc1435b8203098e) (w 0xa3626b868e8407 0x80c182c4cf0d11 0x91e19982468643 0x170a00bc0170895)) (q (w 0x10437243098612 0xd961ed868a86c7 0xc82017c02f0891 0x1ac01743218572) (w 0xdd41e3883287c7 0xce01983ae880b 0x74a1d7c7710589 0x1e3c2328463017e))) (q (q (w 0x133439640bf8716 0xf4c340438b8992 0xda61b488908893 0x872225c0e710f1) (w 0x87602086d10796 0x27a0bec25d02f9 0x211204fc36110ae 0x4bc2158545042e)) (q (w 0x1d4c33a44b78082 0x27a27ec10f022e 0x27e190838b0992 0x17fc1c5c33f0db9) (w 0x157e266861c8a07 0x11622e4c2ff0ef9 0x12ac1408409065a 0x140c03144598952))))))) (q (q (q (q (q (w 0x140e0e287bd0d5a 0xe3c1ba82090c35 0x8bc28185450e8e 0xae430c881307a2) (w 0x216c3078321013e 0x140e190855f0c0a 0x1cf2355c4cd0d1d 0x1e743c746d18676)) (q (w 0x143439f859b058e 0xe2c313808110f6 0x8bc1e882f70922 0x9541f081d08df3) (w 0xaf405f825308ce 0x1cfc2cd85010586 0x1434288815d0a96 0x20443d81f30a16))) (q (q (w 0xf4402082f7017a 0x15f412040bf845e 0x6bc042840301e6 0x208c1c882530432) (w 0x1cfc2cd856b0aa6 0x14a429585310a5a 0xd840c88119030a 0xf4402082f70642)) (q (w 0x2160fe8485045e 0x2fc3c486d110cd 0x21434b865f0c4e 0x176433e843f093a) (w 0x18c0fe84850d06 0x27c34583210df2 0x4400483ac810b 0x199c246848f0da2)))) (q (q (q (w 0x1a0205fc49d0076 0x21628186ab010a 0xc84042885b0d55 0xae426682b6810b) (w 0x45c2668672835f 0x94e02082f70fc2 0x94c31d828f0c49 0x112a129c38b0bf2)) (q (w 0x85c0a281110266 0x1bf439383cb096e 0x210405384cd00d6 0x152c28984eb03a6) (w 0x1d0c29f85470a8a 0x6a4242886503fa 0x172410e825300c6 0x10417b8087035e))) (q (q (w 0x7b416f87e080d7 0x12441c584590c6e 0xb7c06684b68223 0x27c042806b10b6) (w 0xcfc37985030642 0x6a43a180ed0c6e 0x1ac42d811100c6 0x21c17b84db0082)) (q (w 0xc8404f80850a06 0x1ba412f820080d7 0x179436186df010e 0xee425a8209023a) (w 0x151427580870322 0x47409784cd0dd6 0xc8428180850dce 0x7b433340cd80d6))))) (q (q (q (w 0x18bc07680cd0076 0x1bac24e84910716 0xc8404f8503099a 0xf8443b403b80d6) (w 0x97c1ba8155071e 0x16ac104811d0dd2 0x1e040c6819909ca 0x127407680af019a)) (q (w 0x1d1c2f286df010e 0x74c26686eb0a8a 0x12140fe81a903a2 0x14fc2a5803b00c6) (w 0x1ac373811d025e 0xc8404f80850a06 0xdd410486e8819b 0x11bc28c80b508ba))) (q (q (w 0xee40a580e701e6 0x1bac2f286df010e 0x6a40e881d3099a 0x14fc2a5848503fa) (w 0xc84373811d025e 0x199c0f880be8223 0x18c066862f0222 0x140c26686eb0076)) (w 0x1ac190809f010a 0x216c26686ea8077 0xee190806b0076 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3136320309993406652420),(2,974901),(4,128657491853445),(8,128657491853459),(9,128657491853475),(10,1139541012483776624),(11,1582216129874555527191914881294342),(12,140202431004822),(16,128654404575399),(18,125358017388685),(21,9335178533710530912468),(23,2877899257575767162896),(24,1324114368627269666),(25,886463599936557923641494093896),(27,126455515504802),(29,572022029566877737),(30,122060287819967),(33,90673421170501635002310673),(36,102815948365981),(37,84628054283725385901482004),(38,14942214005766452543494),(39,21559758648193953758354206170581240475346575392900),(40,5132068671380192457887825276411988),(41,90673421260580225223573545),(42,95668115996806),(48,3122256788917757960300927649347426896278781958),(49,1523770),(51,1085498367919587473),(60,12544200349672429264915),(61,119997251088368065889673222),(62,3247009800328160100371),(65,9335178529312350109893),(68,1139539363417989184),(73,14228357269),(75,120960776315076),(77,152834129715218),(79,1134976933005271105),(80,140202833805510),(84,9372085521654668328988),(86,16980598910),(90,10404346509172259651611),(91,15571099861),(99,534854480056560543610554261638),(100,140204712927445),(103,102761941677051505598177305),(107,11585104749883086422047),(108,3984960646211776692265),(110,1080987064260755521),(111,3449113),(112,1139541012483776675),(114,85837127659277656353087508),(117,84628054184644544429195281),(128,10920940892388331905032),(132,15436439719),(134,17114644705),(137,13134568226422339739683),(138,982954919004746136508650536964),(143,89464348029139843910148101),(148,9408970009756571443397),(149,15302230181),(151,1387155418031357977),(154,93393688858179925933588505),(155,17047617661),(156,1053962173800874181),(158,9335047913369357680668),(159,1139527816330846334),(166,982944340645534065972954054660),(167,27404360062709763976092039114932252269254893764612),(169,72846230082835415831912582),(170,3984960646212179370025),(172,2190750330402161762012256058769428),(173,71335183677961896250146981),(178,124809469542550),(181,1080987062314213425),(183,1387137825308483604),(184,139102516633757),(187,108203214755541699262816303),(189,102762421292397422382063641),(190,9372031483413855486157),(191,15384998937023700443156),(192,131945757835313),(193,131403183644834),(194,89464237222574612355031048),(195,123152886145064),(201,89464679944432381115793433),(207,76473782489603825892761810),(208,1085464828586475654),(210,9408924972660920434854),(213,76473155304808919395377300),(218,5071186778737607447326195296411852),(219,1053963823134769180),(220,140200283259030),(221,626473225785863616042352934956),(234,140203907703006),(238,131956697071653),(239,8412724156710349348889),(240,76775276056727937070284948),(242,1148550411701772486),(243,1008859099062509593),(244,140200283291802),(255,119688341966159519812812806),(257,1008922873287327797),(258,9335119983066211524672),(259,9371972926716181389337),(264,5172640918833043061140562239914140),(269,1531340427444641845),(271,414379549934395411),(272,887298196832829572),(273,1053966022762799317),(274,950348591616016516),(275,68614657803417266240544902),(278,2150185509078721673959301611405318),(280,131947905425448),(282,11953868503918762827780),(283,623990696393527666154492207129),(284,1053968221517553861),(287,9408924976504311513222),(288,12396716473473078755344),(289,125358017388676),(290,140204713033918),(291,1139532766213791901),(292,58156280634436545555098157024400359444),(293,1884359),(299,138546048933928),(300,923326993851793540),(303,15435898981),(304,986377388634980484),(305,1058434982672908420),(307,128657491853447),(309,8855504637150434468012),(310,473729549459023703516738106775474431811604),(316,13134568225872584024105),(320,139104999809212),(324,12396716465226405969936),(325,13503584177088541573166),(326,131947905425460),(328,140204511600703),(329,1148555360107364486),(334,1139548160047554717),(335,9261278953679904940192),(336,1139543212447015100),(346,1139539363417530432),(347,72543961847000059248713753),(351,9335106466769972928608),(367,125355868725285),(375,14497235079),(385,140202833756358),(386,123153825669172),(388,31058292606920534653843129826186277166925872332820),(390,121510733480134),(391,140202565394622),(392,5071181823651981825033096855437474),(395,76473782489606574671831250),(397,12544222869320035377172),(398,9224173766658688598148),(400,1008876143438897217),(404,9335137985368012595284),(423,84628386424220445135052825),(424,123709756735686),(427,1139541012483276864),(431,70730573135648049870381204),(433,1008859095840792585),(434,132506788331572),(436,2292179710789637620605844568965145),(441,841869352860943665953132683284),(444,594245072691046850945888796688),(448,1148547113166889158),(449,123151275696153),(450,138552961630320),(451,1053968771944571042),(453,139103321940125),(454,140204713033950),(469,140202900865211),(471,7221379650771543236788617770205204),(472,1148541614534836422),(475,9408979020804049772742),(476,19647332203718386087362580),(478,129757876101284),(481,13134590743870720876589),(497,2877899257576035639312),(499,84628386370166254490329113),(500,1337604827618082848),(501,118761551593565),(502,732936670158882317153029357593),(503,13134563722822712401961),(505,990910679573217413),(507,13134590746069945851940),(508,1148557007495995549),(514,13134568225872583958569),(515,8892389116999154548900),(519,1135025861877006401),(529,84628386424216047893815318),(533,25692367130158954212229145),(538,1148555359705088175),(539,102767106765392143265890329),(540,35187123757065),(541,1148557008570065101),(542,1053968771273293926),(548,62129453826089),(550,76473302856242410617045036),(551,139104060137645),(553,4538385488073688784932),(555,140204712976609),(557,128657491853336),(558,36876591371245432701624356),(560,1026915278745280556),(564,15237560108916392214578),(567,14794640053176776130566),(573,1053965472738410592),(576,8634107674520561860821),(588,1013405584475791494),(598,9335178513916435472541),(604,1139548160853369020),(621,3726625148993387438105),(622,140200551514246),(623,126458737082518),(624,2629913),(625,1139541005369638956),(627,3547417),(628,93394131737694472273362980),(629,3481897),(630,139105066270805),(631,1053962173263610005),(633,14899912902),(635,1139514620110077996),(636,14351918195407746891782),(637,732894659137920337414279471129),(638,623994626030090107404973056037),(639,1148548212879507643),(642,1148541614803320992),(643,3252503),(647,84628386370159656615223316),(649,3514649),(650,37782916828106975730884644),(651,693323193438320831176116510745),(653,1139539913710534820),(654,3416349),(655,3514653),(656,3547421),(658,1787985130246430754),(663,2531625),(665,3547433),(666,3219755),(667,3416365),(668,3481901),(669,3547437),(670,1148547112965390514),(672,1900757),(673,9371954915622247874758),(676,3547445),(677,3383611),(678,279800141245680150874348093465),(679,89070240825416),(684,3547457),(685,3187015),(687,131949918691352),(688,3318085),(689,3187055),(690,732894658104812587947611463705),(692,3481969),(693,3514697),(695,1148557009375518910),(696,8892344072205713907872),(697,14610298737421724516418),(698,11400637341584805478450),(699,3285329),(700,107598235323386772274618404),(703,774708206148550700),(704,140202833838240),(705,99139628415845147576139784),(706,7221379649562506678158901750562836),(708,89070240825384),(710,554626154955706322307638362137),(712,1144003375592931454),(714,37782916774040687840886804),(715,3514721),(716,76776124724056059007041564),(717,3416421),(718,9335137991964142837856),(719,732924580494727187504629579801),(721,3383655),(723,49479902519319),(724,1139539363417530392),(726,1035916984536039526),(727,89070240825396),(728,89070240825408),(729,89070240825368),(731,187470289600532),(732,1134996176338190460),(733,1008895386771816544),(734,67703388056116494422245401),(735,954852191243370580),(736,1139531664620781612),(737,12544339963460102823956),(739,777463220229410247710043504663),(740,15504023777),(741,8043699253277296517184),(745,66498779121444518171295876),(747,1053962173800874068),(750,14765695124),(753,1026906480504512540),(755,1139514622123343916),(756,140204511551678),(758,1126029114828538034),(761,55531042021400),(763,102763306790157805840179220),(764,139103590375597),(766,118761551610047),(774,1139541013222342768),(777,140204578537635),(790,14765694997),(792,1053962173263609884),(802,16019595419596077100335112),(804,16175128792),(807,9335106465120504160280),(818,126041880357604387694485540),(820,1139527815324213374),(828,107598382910851808959569961),(831,9335137999115062558772),(834,76776124651994073097543806),(843,1139497024904134700),(844,1139543212379906244),(845,1387210944106897428),(846,13134644787066249257001),(848,4462664967283386772967006430208036),(850,3726625144045585113113),(854,116551789551637),(857,139104396026044),(866,9335119983066211024940),(868,139105066909720),(870,1085497268072390820),(871,128657491853376),(872,1139534414541717677),(873,140203706310878),(875,1387155418031472665),(876,128657491853364),(877,123153825669144),(878,139102986395805),(880,118754772828212),(889,1139543211641249949),(892,42041399371878889312381069652878762009),(922,3416373),(923,3449141),(924,1139548160517742805),(925,14563311640),(927,3416405),(928,1148522921024913564),(929,26598323611591230288461832),(931,3481957),(932,2924853),(934,169328750534676),(935,3514709),(936,9335065914577821614165),(937,1085493419445690532),(938,139103993372860),(939,1387164214124494893),(941,454910295904002089),(944,11400484168065083408392),(945,122060287942854),(946,1126024166355148978),(947,9335178530960543547549),(948,1139534964633067698),(949,118761551610006),(950,117112082825364),(951,139103322153108),(953,1139548158973935773),(954,16175112408),(955,8302007727800892760212),(957,118761551200325),(958,15504023768),(963,990912329042010260),(964,1139548160852983981),(965,29319587364910404303265800),(966,187470289715220),(967,7221379650771543236786418746949652),(968,257522057164172478927826354196),(969,8892375604548789969060),(971,140204713017564),(972,139104999809221),(975,1062977070912282820),(976,9298208420038216753177),(979,140204712763580),(981,15384967403578830790681),(983,140204511600830),(984,1139541005369638976),(985,11069113823728717037580),(987,11585127269531094761514),(988,229251731456020),(989,9335119983066211024996),(990,169328750534692),(991,1062978720246833348),(992,1085496718383685828),(993,990912329042010308),(994,9408979020804519690448),(995,995382389537726610),(996,1139534415078654100),(997,107602994903118861514080309),(999,1387141124380270633),(1001,102762421346442267177754644),(1002,102762421346442267177951261),(1003,1900769),(1005,84627943648301887787311124),(1006,26598323548540835505274888),(1007,16020111928430140967780360),(1008,26598766346961997491544072),(1009,107598567396306945705582628),(1010,107599010140684363212816420),(1012,84628386437713650757304337),(1013,16175005895),(1014,118761551593620),(1015,8523413673437543301283),(1018,84628386370159656816549908),(1019,2048741265249344318599826751258632),(1020,27808540860944495759736852),(1021,120960574963908),(1022,123709958013078),(1025,1139536065151541452),(1026,9408924972111030329534),(1031,1026915276597567525),(1033,125347882639384),(1034,1058450378587480221),(1035,1126015367510270115),(1037,55529632604197),(1039,13134568226422339821604),(1042,1013431976714305617),(1045,11400556238304780255240),(1046,1008892082800304153),(1047,1080995318115123374),(1049,107598382910851810972770345),(1050,1139541013222342708),(1052,30528955996465789566951449),(1054,15302172819),(1055,138554572021825),(1056,1261056275853246471),(1057,9335119958324179501084),(1060,139105066909760),(1061,89464679903899984469458969),(1062,93393688817647529287254041),(1063,128108473483328),(1064,732924580494727196850478415897),(1069,16175112417),(1071,128657491853352),(1073,94565583691817),(1074,1387155418434150425),(1076,1139540462795399294),(1077,1139541005369638964),(1078,131949784473640),(1080,1139548160853319900),(1082,10921215642752396894216),(1085,84627943648315082530856985),(1086,131949784473624),(1088,1148541614534860998),(1089,108313908920452),(1090,8412706208291128754380),(1091,693322588901624034371947405332),(1092,210471872083772570854572105750),(1094,1139543212245614718),(1095,84627943612279138686312473),(1096,89464679944441726964629529),(1097,131956697014313),(1098,1148557008368713906),(1100,140202833830078),(1101,84628386370172851560062996),(1103,954857686586523697),(1104,1126031314254446770),(1106,196266382622740),(1107,762647535731209033245463379988),(1108,15033409649),(1109,17114710203),(1110,76775202269751642232078534),(1112,13134568225872584187940),(1113,1144042962843959422)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2134030,get4 s2134030 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2134030 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1044255832d10bd 0x12440f6844f0da2 0x21601d860080d7 0x4bc031806b05bd) (w 0x7c4311406b90ca 0xfd416f8889095e 0xbac3c785850132 0xbfc3eb87eb0782)) (q (w 0x5ec16382a90632 0x196432582f7045e 0x15143a78747099a 0x190c043806b0a8e) (w 0xc8404f8655010a 0x133432c406b8076 0xc84035885b0076 0x1ae20d844e8077))) (q (q (w 0x292042c45f0611 0x9204fc0ed0102 0xbfc3f5402584fe 0x33619b82be817f) (w 0x12aa088c035044d 0x7c4256417b8916 0x806264840e835f 0x1f2104c1710651)) (q (w 0x16400b407d835a 0x6b60dd8710802f 0x5a0ddc00508b9 0x7b43124017805a) (w 0xff41d7402d83de 0x4c18e421d8466 0x4641b442278012 0x94e44786428467)))) (q (q (q (w 0xf8a12ac0050075 0x9f416b40d581aa 0x12ac257846d0d92 0x1401d873a84ff) (w 0xdfc088428f8c0a 0xc540e384770616 0xabc3b1876b0a86 0x86215ec24b0223)) (q (w 0x10c0b081ff0182 0x17fc301807b0322 0x14ec0b881ed038a 0x168430385590a92) (w 0x129c1fa827902aa 0x173c1ba86a108da 0x204c13f86110c16 0x19242af40438c32))) (q (q (w 0x185419b80430c36 0x157a021c0050076 0x11fc1e080430eea 0xa3c264861f0db6) (w 0x67a021c6010c0a 0x30619b807b855e 0x6ea0ffc23905ad 0xdf420341bb890a)) (q (w 0xa3e264869084ff 0x1401d84c90e21 0xabc456428f851e 0xc0432442bf85fa) (w 0xfcc04682208587 0x107422a430985ae 0xc760718570862b 0xb62100c3010401))))) (q (q (q (q (w 0x133c38d43098612 0x806264828f0402 0x80a147c4d50d11 0x17b42404321800a) (w 0x882194c2af06a2 0x25c1f9847706fe 0x150c037830b0936 0x92c0f0876b09e6)) (q (w 0x78615782ef0362 0x90627c857b0481 0xafc3b483b30495 0xabc18b847f0362) (w 0x1ee2177c49105fa 0x51c319852b00fe 0x4741e880410716 0x1a1c38586510e12))) (q (q (w 0x12cc10982ef0076 0x1b8a1b4c4b1099e 0x1a04002803b05de 0x1c3a1b4c4b106d2) (w 0x80c42d83ad899a 0x13ba1d7c03b0d0e 0x10341c981ab0eca 0xcdc39c847f083e)) (q (w 0xac34743938602 0x1423c868d099a 0xca2015c491075e 0xdec12581e1066e) (w 0xbf424881b10ed2 0xda4258802b055e 0x10c10081fd00c6 0xc0424880c08057)))) (q (q (q (w 0x133c26687188183 0x7f603f87dc83c3 0xca60c883e90309 0x1ef21b4c6970c4d) (w 0xf4441583af823a 0x80c34343b3823a 0xfa608b87dc87c7 0x7fa1fec3010ee9)) (q (w 0x7fe236848d091e 0x1a3a203c2d10f7d 0xbbc207c4cd056e 0x13c25742ef8962) (w 0xa7c13e802504ea 0x67c1f982d704ba 0xabc3b78803066e 0xbfc177840f004b))) (q (q (w 0x13e0f082010086 0x95634082550dc5 0x9f634586f90d0d 0xca433581ed0359) (w 0xec385863301da 0x12441c5827d000a 0x1b820d6c041093a 0x8b213ec00508f2)) (q (w 0xf8403683070206 0x1edc0e98143071e 0x15142a584eb0e8e 0xdd40aa81bb0a7e) (w 0x1c3408e83af0352 0x1c2c34385eb0de2 0x1040d68063090a 0x10c015820104aa)))))) (q (q (q (q (q (w 0x9606080248057 0xd4413e803b0056 0x1f5c05f86490782 0x804027843f05fe) (w 0x1c2426d86888057 0x141f1406d8e2a 0x133c03640c18d0e 0x10e015804304aa)) (q (w 0xbf4324824b057d 0x12c4027802b0086 0xec01286508057 0x9617f8643000a) (w 0xac01284cf0ca5 0x9f401d40258402 0x78417f83ad099a 0xec00283048057))) (q (q (w 0x94015885b0182 0x25c0ff80828057 0x78417e87d7066e 0x80401582fd0eea) (w 0x1041944025804a 0xee04581c48057 0x10e0d485750e99 0x19b2027c15b073d)) (q (w 0xfc401040838f5e 0x3060c184be8043 0x130425f8359047d 0xd5423684de8207) (w 0xdbc218849882b7 0x60e151833d0986 0x60c217803502b5 0x92a0adc3550986)))) (q (q (q (w 0x1f5c18184c3076a 0xa44236818386aa 0x34c02541ad83ee 0x34e0d6828e8097) (w 0x6ee1ed806d0dc9 0x78615281a30629 0x78404182150b19 0x13041ad847b0376)) (q (w 0x17c414984bf085a 0x7dc15c80dd0ca6 0x134c06981ad09aa 0x1b9410a87da8403) (w 0x151c28980870ca6 0x1354043869f0e9a 0x6b4100849701a6 0xae442d820681a7))) (q (q (w 0xbdc37741ad804a 0x1c740d681368403 0x34c012869309aa 0x122c24b86a681a7) (w 0xe9211fc7af045b 0x1a2c27583db10ea 0x6441a788390a22 0x1e640f785e70c4e)) (q (w 0x1b641e587a70832 0x10b432180410d1a 0x1a24340835b085e 0x18c26084bf0d22) (w 0x956069822d03ee 0x1a3a13ec3250185 0x7dc069823f04aa 0x1ebc26b8688847f))))) (q (q (q (q (w 0xd6c123425583ee 0x34c1168254848f 0x1ebc38d423f847e 0xa46069869084ab) (w 0x782113c011044d 0x189c0f9883906ca 0x1e5c3408643068e 0x10b436c84190f4e)) (q (w 0xa4c26084bf06b6 0x1a242ed81cf0d1e 0x7dc01284ed0f5e 0x1ebc11f868909ae) (w 0x7dc012829109da 0x89e1338226847f 0xc3c14084a907ca 0x1e5a148c4bf0956))) (q (q (w 0x13f214fc419068e 0x8dc215803706fe 0xb9432d86ed039a 0x12fc1c2842f0862) (w 0x3dc26b883f0982 0x8fc0fb82b904aa 0x221c32d42a581a6 0x1b5c177c5470a26)) (q (w 0x34c11f8087034e 0x3dc12a41a7854a 0x69e06981f7034e 0x219212ac3550ff9) (w 0x21c0d3822d05de 0x1c6a116c0d3047e 0x3dc11641838306 0x34c23681f70306)))) (q (q (q (w 0x107c3cf4183834e 0x13fc23d41a78f32 0x91c0f787a70952 0x8b607b87af105a) (w 0x194a123c1170855 0x16f404142a5822e 0x1ebc0d8829103da 0x60c276823f045a)) (q (w 0x1f1a041c02503ee 0x8401b81e9001e 0x143421180990372 0x1064253831902fe) (w 0x15bc218842d044e 0x7b40f78245010e 0xd741ad81b10522 0xbd401284ed0982))) (q (q (w 0x196412382888043 0x26c02f85090aee 0x12c21180ab06ce 0x87c0bf850d0b26) (w 0xd34043863b064a 0xa440f7822d0982 0xbd401284ed0362 0x8fc0c180830042)) (q (w 0x8b604184d703ee 0x91e0f684d70ce5 0x8b41348211044d 0xd6c0418021048e) (w 0xa440f784c1048a 0x60c27687af0362 0xae401281f7047e 0x20e1b186528043))))))) (q (q (q (q (q (q (w 0xd1c00b87b30f2d 0x2aa108c0bd04d2 0x151c28980870106 0x13b43d7806310ca) (w 0x13b43d781e7004a 0x84c1084083804a 0x1bf43cb87bb0242 0x5740f9829f068e)) (q (w 0xba0f3c1fb03f2 0x87c1b3828500be 0x79e0f386c480bf 0x15bc2d680d90b11) (w 0x240088013084e 0xd6c3dd860d03ce 0xf941fa80630352 0x135c42181f7048a))) (q (q (w 0xc6419284ab0f2e 0xbd43c5842300be 0x13b4260834d0106 0x7e401281f70306) (w 0x165c28981a903f6 0x21942a285390a8e 0x85411f802100c6 0x31402c80d48043)) (q (w 0x139c290809f0186 0x139c055808101da 0x143428b40838102 0x1a4c32e808702fe) (w 0x2a410080250042 0x9406987310632 0x108410340a98042 0x8406987310572)))) (q (q (q (w 0x15343774183804a 0x129c0c18677022e 0x6b4397865d0152 0x1cc427686930e3a) (w 0x2a6012802101a6 0x7e40d4824900bd 0x141c2c7817f0b26 0x197202fc21f0136)) (q (w 0x1aa40f7863f0a2e 0x108c055804b00be 0x129c18c817f0a1a 0x13b434980870952) (w 0x9401080d30e62 0x12e05482f501ee 0x1cba02fc413040d 0x12c02f809b89ae))) (q (q (w 0x1cc415c86930152 0x86010802501a6 0x1b4a025c3ff0465 0x10bc1df83bb05c6) (w 0x1372054c64907b2 0x8ac12040d381f6 0x2820c1c24f04a2 0xf640f240a185fe)) (q (w 0x514099818283cb 0x60e1e5852b0ace 0x1a3a0f3c0bf0141 0x172415b41f789a6) (w 0x7dc15c84d30cb2 0x18a100c10d03ce 0x54e08781a902a6 0xee421587430cda))))) (q (q (q (q (w 0x1042f880870042 0x19b423987528423 0x4c408782a5039a 0x29c0a281470132) (w 0x19b2109c50d0a56 0x8a408782a50f26 0x85639a87ab025e 0x4021c4830085)) (q (w 0xea4105811b00c6 0x29c0a281470202 0x143429581830426 0x39c0798217042a) (w 0x10403683cb0422 0x17bc37a8087000a 0xa3c26a81bb087e 0xbc438b86e50572))) (q (q (w 0x194c15c81bb08fe 0x724054400189aa 0x6ec23f806d100a 0x135400086e50ca6) (w 0x134c06e40018572 0x80426a86350002 0x8dc2e4810c8003 0x1a44376865b0572)) (q (w 0x10ac0a9878a80db 0x17ec15c8041046e 0x21c01083b90cea 0x20fc32d86ed01ee) (w 0x18f4348806d0e36 0x102439040018002 0xdba036c60d0f76 0xe3421884470932)))) (q (q (q (w 0xa7c20486d906a6 0x37619f87970bb6 0x10a424c88250885 0xd4c44c838d041a) (w 0x12c3404101867e 0x112408088350d16 0x176c2aa85690c86 0x65c19f879707ea)) (q (w 0x1d4427b80dd0d1e 0x38c2c0404b804a 0xcfc010804b0432 0x13dc06e868f032e) (w 0x189c00080250ea2 0x21ac01586808097 0x37632180210f2e 0x1a041ed802b0d15))) (q (q (w 0xd341b382950f8a 0xc6419986d903aa 0x8642ab859701ba 0xa7c1b486430322) (w 0x189c00080210d1e 0x12c34482f501ee 0xae025868909ae 0x212025c1210fc5)) (q (w 0x34a042c4870912 0x2843d785810072 0x401284ed067e 0x2d413687f881a7) (w 0x52c23785190b16 0x6a404281d103a6 0x1374032836a810b 0xd5417f85810072)))))) (q (q (q (q (q (w 0x9427680a10f5e 0xe34219810c8143 0xcb4318800106aa 0x406980a10676) (w 0x11841dc84368143 0x169c0e9845f019e 0x77c07b84230636 0x21c0108025111a)) (q (w 0x144c29f854b0352 0x2d643285470e9e 0x1c6407b83b90cb1 0x21c01080b50ce6) (w 0x12ac36e81f100c6 0x2d61c1802509da 0x33e10581b10521 0x3cc04240d383de))) (q (q (w 0x1c642ce866d01ce 0x169c21180a50dea 0x1fe42e182ab03a6 0x2d4420821b0632) (w 0x127401082b90706 0x14fc2a581a9010e 0x21942a3874f0a26 0x34c050802b00c6)) (q (w 0x296000802509da 0x39c07983830109 0x152c04381970432 0x1b2c2a3874f0a7e) (w 0x154c26b85ef0dea 0x21601088650e6e 0x12a425583330899 0x21433681f1035e)))) (q (q (q (w 0x34c052806309ae 0x9400084ed093a 0x108a042c0a10056 0x117c155854b0b8e) (w 0x5fc3fc853f0a1a 0x18a418c88650352 0x1e2420d802d094e 0x13b431183b90c4a)) (q (w 0x8417a8087004a 0x2d626b863a814b 0x21431a882d014a 0x601580010142) (w 0xae10c84e110f5 0x2160628273093d 0x13e2050c4dd0205 0x1962052c06301ca))) (q (q (w 0x66c01540dd84ae 0x792015c0ed0042 0x134c15b40e5817e 0x11fc3be87a103ee) (w 0x415c80dd05fe 0x43422b810d01ca 0x5dc041858681bb 0x194c01587188107)) (q (w 0x85428640e58dca 0x194c0ef81bb10f6 0x39e15c86890dca 0x5fc079c50d0a1d) (w 0x20434886ed0cb6 0x20c3e94101864a 0xf041ed865506ea 0x1934192808101da))))) (q (q (q (q (w 0x13c1a681648207 0x115414a827706ce 0x20a086c88d0826 0x19541ba87d304be) (w 0x195c0028103021a 0xae443d864d0c86 0x92c012808101da 0x164c2d2818b064a)) (q (w 0x20e286809f0132 0x3542a3851f04f9 0x1b7c09d818d025e 0x17404186810c96) (w 0x3b4286809f0156 0x17e4052405d8102 0x11c345865f09e2 0x9c41178191031a))) (q (q (w 0x1a04321805b003e 0x31416385d90d06 0x17428e873f02fe 0x7e192808101da) (w 0x154c0bf80df04a5 0x40400f82190aa2 0xe0c073832509aa 0x404080ed0042)) (q (w 0x394000401f81ba 0xa32023c01f01ba 0x1baa02dc55102fe 0x135c0bf865901e6) (w 0x8402d82190302 0xc9417a808101da 0x400f804700b7 0xb8c0e484c2803f)))) (q (q (q (w 0x79432480a9085e 0x11c02d80e4808f 0x606e8001003e 0x1a4a00fc20b00c5) (w 0x16e0008025035a 0x10435481a90f15 0x19dc02f86ef089e 0x21c26a83b90e62)) (q (w 0x8415c865d0d26 0x402d871d01ee 0x409b4021804a 0xac08b859880b7) (w 0xae437782070a9a 0x9427680010cba 0x1cbc349805b0e62 0x600080250042))) (q (q (w 0x5436284090ce5 0xae09181148043 0x21c202dc2fb1101 0x8a43e5405d8916) (w 0x11ea02fc0b70f92 0x1dd2041c3430662 0x1354329409f85fa 0x2940f3886c814b)) (q (w 0xe6416b40a98cb6 0xac40c38301016e 0x10ec206865910be 0x432884b1111a) (w 0x195a062c48b094e 0x35632588b1008e 0x11c423a87ef0449 0x17c18b808d011e)))))))) (q (q (q (q (q (q (q (w 0x195c32981490602 0x65c1e184d702be 0x14e43a380d50cb2 0x4ac16f81bd0a8a) (w 0x129c1fa80c50caa 0x190432183450352 0x34c03186510baa 0x17e00080a90916)) (q (w 0x6d2054c2fd0e11 0x12c4209805d10d2 0x3f2062c43b0916 0x432840dd80ca) (w 0x100445280d481bf 0x19043ba865505be 0x190c03f82fd10da 0x17e02f80df0c46))) (q (q (w 0x72c42f842d0489 0x67c3b58341065e 0xbf402387750496 0x194c118848b055e) (w 0x17c32d80d58192 0xbec282405f81be 0x2ee05d81e881cb 0x205418483430621)) (q (w 0x39e0d8804903d6 0x11c125805b0149 0x196c436865b01be 0x6bc02884a8814b) (w 0xcbc00a405183e2 0x560f6844f0956 0x33e24581ed019d 0x29400080d50ca1)))) (q (q (q (w 0x125c06081e8814b 0xdac06d80dc8183 0xd5415782e901ca 0x4740a340d585f6) (w 0x376309881681b7 0xb7429e812908ed 0x198c08c864681bf 0x11b416b40e58d72)) (q (w 0x3ce18083370e72 0x25a07ec2fb012d 0x40e114810185fa 0x994213410d8722) (w 0x107c257411584b6 0x123424786cf0682 0x46e05b88a88233 0x110408641238d7e))) (q (q (w 0x1d1c0c98123068a 0x6a40e0854509d6 0x24402486090d2a 0x191c1e6867b00ea) (w 0x12bc24780e0821b 0x35a070c3450ee6 0x54407086bf0906 0x148c2938535009a)) (q (w 0xfdc0ce818f0062 0x13ac3a381930286 0x70429f85450a96 0x182434a80410352) (w 0x1d42ef86b10092 0x57432383cd0cf6 0xc64081404d81fe 0x1d1c1fd84e90fca))))) (q (q (q (q (w 0x13404840d78a8a 0x20f408683dd074e 0x43c35c812b025a 0x1b3a026c43f004e) (w 0x12a4140832f081a 0x13408c80ff8956 0x64c09288628207 0x43c04686090b62)) (q (w 0x3c048410d804e 0x1bc3b5400f804e 0x11f4125800f0b62 0x191c086811b07ae) (w 0x1afc0e2854509d6 0x1d4087804d0206 0x3e357867b004e 0x105406e404d909e))) (q (q (w 0x1dd416a82cb073a 0xdfc08284c70d82 0x143c315808d0b62 0x7142a38513004e) (w 0x23603a867b021e 0x182404683fd0d6d 0x134357808d8c8e 0x3c35e86b30d7e)) (q (w 0x1adc125805a809b 0x1abc17882f90c92 0x36c0a1817500c2 0x182435783d10082) (w 0x57435e85df0d62 0x13ac2a385130d82 0x43c03a81c50a8a 0x1ae400780618cf6)))) (q (q (q (w 0x376026812b0c8e 0x10a070c0e10121 0x97c1ba86a10552 0xce418082c30d76) (w 0x1a5426380050d6e 0x10e35f80750092 0x20f406e80e10122 0x9c087812b025a)) (q (w 0x13435c800f0d7a 0xb4c3ba400f8cf6 0x4da024c413094e 0x2440f886bf0086) (w 0x129a021c4b10cf6 0x1360568895059e 0x1afc0e280d700c1 0xf0402186c1009a))) (q (q (w 0x19ec3238075021e 0x3c0958169107a 0xe240968105020e 0x48c03040d7804e) (w 0x1b0402680d70c8e 0x9c0968107020a 0x3c1c4812b02d2 0x4ac096883d0086)) (q (w 0x3c013810f0712 0x123c0be86ce8087 0x124235848b091a 0x123c11c8698809b) (w 0x1afc024804d091a 0x1ae41ed86af011a 0x7fa024c6bd0086 0x1adc1c98301066e)))))) (q (q (q (q (q (w 0x18ac048850f00e6 0x151428984eb021a 0x18240e286af0a8e 0x19ec0138075021e) (w 0x12402186b90c8e 0x13426286be809b 0x7a40fa404d8092 0x1adc05b839b01e6)) (q (w 0x58c0b4850f00e2 0x434431862b0122 0x151428984eb0326 0x18240e286af0a8e) (w 0x1ae4024804d0d82 0x9c03a810f0086 0x3e323800f0cf6 0x1fc35a83450c55))) (q (q (w 0x43104043810e 0x1592024c0250e26 0x1a52026c66310c6 0xcdc07e406190ca) (w 0x1b3c15887fa80e7 0x236252840d083e 0x3bc32380410fb9 0xd1428d862b021e)) (q (w 0x23425380430112 0x1abc03986b705f2 0x80c056407381fe 0x4240dc408d800a) (w 0x7ac06040d783d2 0x82c1d581e30216 0x191a060c1b103d2 0x1d1c3cb83f504f2)))) (q (q (q (w 0x19ec0d488a70a8a 0x37634a86bb0d72 0x193a070c1a90ead 0xdfc3a940fd865e) (w 0x4161ed87928207 0x41e33d875b0c8d 0x9c01481050d72 0xc8436041098d7a)) (q (w 0x1abc20081588217 0xf6c32386b901ca 0x302072c6630646 0x2404986950172) (w 0x105423584710b2a 0x9fc1d283a107ea 0x191c08b81070d72 0x198c1918029004e))) (q (q (w 0x1af403a810901ca 0xd8415c867b0216 0x27e04f86bc8127 0x47402082f90fb9) (w 0x1ae405cc6470d5e 0x18ac30480ef013e 0x24c35a808f0cf6 0xf6c1d2409380ea)) (q (w 0x27e35e86b90f62 0x23425480cb094d 0x3bc05c408d811e 0x18ac33d80750c12) (w 0x1b7402380dc8173 0x42c1ab833302f6 0x2e405e808f011a 0xe241b080750d7a))))) (q (q (q (q (w 0x19ec0138029013e 0x1aea046c0930d7e 0xb0c3a383f504f2 0x71435a854501e6) (w 0x191c357811d09b6 0x27c33d86bd0c12 0x1adc014802700ea 0x136c3044093811a)) (q (w 0xc742e5409f8c8e 0xe1c04c87650146 0x75c0ed8157039a 0x5cc0b681f503b2) (w 0x4c40c583f50cc6 0x50c0a382790d3a 0x151428984eb0e8e 0x47402081c50a8e))) (q (q (w 0x182435d83c50c8e 0x1ad4180808f0586 0x9c0038075013e 0x23435b86af0046) (w 0x24c35f83890d7a 0x8e26d8646800f 0x1ae2003c0070cf5 0x23435b800710b6)) (q (w 0x216c35e40078d7a 0x27419c8090811b 0x474157876b0d42 0xdd41e2867b0c8e) (w 0xc0416180bf0d76 0x23435c80070d7a 0x1ae404f867a811f 0x23604786b5011a)))) (q (q (q (w 0x47404c87610389 0x1924125867b05d6 0xbe402082fd055e 0x1d435e86090c8e) (w 0x19ea047c08d0d6e 0x23c30486b50046 0x43c1b981768047 0xbc0998143028a)) (q (w 0x1fd43f480a701d2 0x168c289874f09d6 0x18429f85470a8a 0x1c435d80d70796) (w 0x11c020806900de 0x140858609012a 0x1d435886470cf6 0x8c35c83db000e))) (q (q (w 0x1adc35a82f30d7a 0x1ae41ed8541011a 0x1e35786bd0046 0x43c08b87530cc5) (w 0xc6444686be8047 0xbc15680790bee 0x29c0a3814302ea 0x1514289874f09d6)) (q (w 0x1ae407480f50a8e 0x10ac09784b10082 0x42c304808709b6 0xbfc17e86b70d6a) (w 0x18617886bd0d62 0x1be23f86af0796 0x68c2b3858308a9 0xf2c14980410f56))))))) (q (q (q (q (q (q (w 0x1abc35a810b0c12 0xbc42f082ff05fa 0x414114841708fe 0x11ac08781170cc6) (w 0x1bc08e86b90046 0x42a037c67b0d7a 0x1af415c867b008e 0x1c603786bb06c2)) (q (w 0x191a03cc35503a9 0xe5c3cb408d87a2 0xb5416882c901be 0x11dc1668796811f) (w 0x23c23f83950732 0x1784039823d1106 0x812039c6090916 0x3143ba408f8822))) (q (q (w 0x10bc455409387b6 0xbf417f810a812b 0x11f403786bb012a 0x27e21688aa812b) (w 0xabc1af8777057e 0x92c35784db0d6a 0x11fc1ed83d90d72 0x182432380070d7a)) (q (w 0x25632386bd012a 0x1aea05cc5f90cc5 0xf6c011806f06f6 0x8e35e811d0d72) (w 0x1aec1ba877b071d 0x1ad418082c300df 0x216c35c83d109b6 0x144c3a3850f0d6e)))) (q (q (q (w 0x7142a385450d5e 0x254315860900fe 0x191c01180070d7a 0x1c324806e812b) (w 0x6f42a2874707a2 0x8c04a86950352 0x18435e86af0c8e 0x191c01186af07a2)) (q (w 0x1c35286b4800f 0x1ada003c6470c12 0x1af41ed807110b6 0x8e00386b90c8e) (w 0x11fc01182fd0d69 0x1af400386b907b6 0x8e26580078cf6 0xaf2030c6b70d82))) (q (q (w 0x19ea037c47f07ae 0x1f0c367407180e6 0x1ce2068399094a 0x1ca037c07100dd) (w 0x7fc25380ff083e 0x1be23f806f066e 0x1fc34a81ef0c55 0x1c60de81c50352)) (q (w 0xca039c0410765 0x15742ad85630516 0x5041378133046a 0xf0c1c783ef023e) (w 0x141ba83c701b2 0x14fc2d181210352 0x3842a2874709d6 0xce0c880730002))))) (q (q (q (q (w 0xc411a85610a4d 0x256052865c8063 0x100c0b082710721 0x88411282d6817f) (w 0x99c00980090022 0x23e04786628183 0x88a062c4930869 0xd543d780970926)) (q (w 0x124c45084be812f 0x21c2ee86b48197 0x45c0e080750086 0x45c42684650c12) (w 0x1afa06bc1950c12 0x212a06bc0d709a2 0x14cc08b8609032a 0xf3c06b88330b42))) (q (q (w 0x2bc0e940d787fe 0x366000861a815f 0x135439440dd8e1a 0x39606e817101bf) (w 0x3a6012866901bd 0x37e38f809301bd 0x394351861b00e6 0x19c40c8868d0dd2)) (q (w 0x94395865701d2 0x1040fe40dd81ba 0x47430d80e585f2 0x37431c80f10d1a) (w 0x1c3406f86570dd2 0x1aec012872b01b2 0xdfc0d9847681b3 0x37e26b86ba81bb)))) (q (q (q (w 0x1c9a074c1f10ecd 0x207a06cc0d901be 0x37e3ab812107fe 0x9438680c90e55) (w 0x36438b86bb0002 0x160438b40c98c36 0x1aec012872b01b2 0x9406a872a81e7)) (q (w 0x186c35d80010e1a 0x28206ac0d90e2e 0x1264062843d02b6 0x35407d84dd1132) (w 0x36438b85f501e6 0x28635d80250e56 0x1ca405084d30e4d 0x1aea050c6bb0192))) (q (q (w 0x1e439340d589a6 0xcd4195843d01aa 0x94386872b0142 0x36438b86bb0002) (w 0x1e606487290c36 0x1daa050c0250b61 0xd601c803505fa 0x16fc2d880010ba1)) (q (w 0x34001800b006a 0x2e1ec80788007 0x92a006c3d500f1 0xdec03c4035874e) (w 0x32621780788073 0x1e201bc3a7006d 0x10cc03c40d587ae 0x3ce3be807881b3)))))) (q (q (q (q (q (w 0x1e207ac64900f1 0xef403c40ff8702 0x42e36680788213 0x1e2086c2c300f1) (w 0x69c03c4047808e 0x46e1d3882e8233 0x174a03cc1a500f1 0x98c03a807f036e)) (q (w 0xfa42bf41238006 0x16ec1fc804101ee 0xbc418080910a9e 0x16fc09180c10ba6) (w 0x16bc2d88001014a 0x127412c826104c6 0x13542dd41238006 0xb6c06080910672))) (q (q (w 0x964110826104c6 0xc00085bf044a 0x4a600085bf05fa 0x48c1a280910ed9) (w 0x89411080250b22 0x42df81290b72 0x3541d040918006 0xc02a41238072)) (q (w 0x4a600181a080ab 0x882095c00309b9 0xc149412d8006 0x31e00180c6825f) (w 0x442001c00301cd 0x31c00140e785fa 0x151427580da8007 0x6440b7804107a2)))) (q (q (q (w 0x24c33686e50e2a 0x1fc0568719002a 0x185c05281710c6a 0x224437240158e3a) (w 0x45c0b7854509d6 0x104406640c780fe 0x4460f6844f02f6 0x1adc00a80c700bd)) (q (w 0x19b40b886350c2e 0x71200ac71d0222 0x18d439a83450c5a 0x1c640c980c70a56) (w 0x1b9403987150126 0x1adc02f81170322 0x5403186170cda 0x1daa02fc71d0e36))) (q (q (w 0xbc404c80f5006a 0x1cc3fb87df02d6 0x31e37280410352 0xabc3b581c70a79) (w 0x4c601a82fd0223 0x3cc06a82e301fd 0x10843cb80cd0262 0x1fc41680c70e2a)) (q (w 0x13ca07fc3f90c6a 0x1e5c06680d9006a 0x31c25e87150842 0x1adc052882d01fe) (w 0x17c1fc863500fe 0x2b430b801500c6 0x1ada00ac71b0e3a 0x2a407a405f804a))))) (q (q (q (q (w 0x5602f8014818f 0x1c2435b80010c2d 0x1e5a00ac01500bf 0x19c09540cd881a) (w 0x32425e4067897e 0x5600a868881ff 0x70a058c0b10185 0xe403c40c389d2)) (q (w 0x64435b400d801a 0x16840208533030a 0x2c329869d0dca 0x543ba847f0e2a) (w 0x1adc00080a880f3 0x1c6203cc61700f2 0x5433680791152 0xb6c13d834a80f3))) (q (q (w 0x30e28a80c28263 0x17c03c82fd0005 0x52001c20b092e 0x20c41640799152) (w 0x71c0e580a30196 0xafc08082eb0132 0x10435b80a9055e 0x1d1c1c782290c2e)) (q (w 0x7142a385450a26 0xf1c02f82b9023a 0x1b9438a83750ca6 0x20e3448075006a) (w 0x28e01a82bf00bd 0xe3c11480a905b5 0x151423487470552 0x120c0d487bd0a7e)))) (q (q (q (w 0xdd41e380150572 0x1a2408e800500be 0xd6c09840058ca6 0x130405482af0bba) (w 0x1a7c001820b092e 0x5424e80a3000a 0x17c04187150572 0xae405487748007)) (q (w 0x1603c871900be 0x2ac05380d1005d 0xe0028002802b 0x1c6402f82b9018d) (w 0x18a001c00300f2 0x19a40b886770066 0x1f044594005804a 0xf6c1a0832f05a2))) (q (q (w 0xafa02fc775111a 0x1c9203cc0350712 0x94024807901ce 0x26a03cc061006a) (w 0xc01282fd01ea 0x18603c80610092 0xbf4158825b1109 0x20e44f870e80f3)) (q (w 0x18204dc2fd03fd 0x9435840618962 0x1c1401a805a8147 0x184051c0a300b7) (w 0x72c065822680c3 0x24c0cf8341038e 0xd6c35884d70dfa 0xbf401a82eb09e6))))))))) (q (q (q (q (q (q (q (q (w 0x18438280ad055e 0x18638080a30006 0x1bc435880010c21 0x16c378406180c2) (w 0x18443588001004a 0xc26a86b080b7 0xa02dc06100b6 0xbfc00140618762)) (q (w 0x2a60b880628147 0x35437e84fb0ded 0xc05b810d0157 0x193427385331136) (w 0x1ac400086f10dbe 0x150205bc05b0c22 0x31e00086f101aa 0x25c15781cb04a9))) (q (q (w 0xbc417c82290006 0x1bdc1e88251049a 0xa1405b856d018e 0x1040128705050e) (w 0x1ac400086f10dbe 0x25e308864d00b6 0x94412682f10ef5 0x150205bc287050a)) (q (w 0x150437840c78782 0x39e30886b10002 0x14cc073800b0155 0x1d406380b70ada) (w 0x1bc436f8041012e 0x193430886b10002 0xc04001405b80b6 0x2ae19b8002812f)))) (q (q (q (w 0xa05bc33f0005 0xce400140c781f6 0x3ee19d800281cf 0xa086c3350005) (w 0xd5400141318546 0x4ee1a980028267 0xa0a2c3590005 0xcac0014149854e)) (q (w 0x54e196800282a3 0xa07cc0f90005 0xdac001415786e2 0xe1b6800282b3) (w 0x4f20adc3610691 0xffc025413d8156 0x17e049805e8097 0x12aa017c287005d))) (q (q (w 0x4cc25e41638156 0x16e02d868282cb 0x5620b4c13303a9 0x562032c00300ca) (w 0xb5a098c131021a 0x1dd20b5c30b0626 0x4331416d812e 0x4d40b741738c06)) (q (w 0x7120bbc195022e 0x24050417d826a 0x107c0c0c0110026 0xd0416e41838746) (w 0x123423680270012 0x4c0504027891e 0x8e401380ad0022 0x26a013c48d091e))))) (q (q (q (q (w 0x8e40c180270682 0x2b4247848d08d6 0x2b4012867a804f 0x3ac03e80148137) (w 0x16c04582f70082 0x1f6c0718156802b 0x1b3c304827507ce 0x6fc2a385130116)) (q (w 0x28a03ec08b0352 0xbc404582c7064a 0x6a4045807d0f1a 0x14ac026407d8452) (w 0x182431587ab03e2 0x123403e80a18d7a 0x18c0568025091e 0xe8c11484a30922))) (q (q (w 0x11ac250839f07b6 0x2b401286470136 0x1ad405680250d5e 0x1f60568025004e) (w 0xe8c257827b0271 0x1f4247848d08d6 0x4d40e1407d804e 0x107c367409b810e)) (q (w 0x123c246802500fa 0x13342d8407d815a 0x107c00880090026 0x123c1c487bb015a) (w 0x16c2b940e3891a 0x4d602d814e81d7 0x182200bc05b002d 0x1c43186af0136)))) (q (q (q (w 0x18c0d4807d021e 0x191c05680250922 0x9433d80ad004a 0x132c07d405b815a) (w 0x123c0c08025000e 0xbc1284139891a 0x50c0ba819d01a2 0x144c2b584eb014e)) (q (w 0x10417b809b0856 0x1a6c30485470a8a 0xa0c31582950116 0x4e4257816703e2) (w 0x604071810f0736 0x18c0d4848d091e 0x1c35783d30922 0x9409285b100d2))) (q (q (w 0xbe03e8127015a 0x1eac0c7850d0029 0x12bc30480a10136 0xbc1ce822904f6) (w 0x19ec357843f0352 0x16c00381810c8e 0x43c247848d08d6 0x2b401280e300fa)) (q (w 0x9c35a849100c6 0x22200ac0ad004a 0x1bc23e84a7080e 0xdf40274027802a) (w 0x16dc163402f84ba 0xe741cf8229021e 0x5bc05c869a80b7 0x1f61a7860880d3)))))) (q (q (q (q (q (w 0x5fc28680a30d5e 0xbc15a862b0116 0x1ad432382f108fa 0x5401384a70632) (w 0xbac0e38476805f 0xbdc304408b8552 0x1b3c1be808b0582 0xd4186807d01f6)) (q (w 0x151c289874f0d5e 0xc6435a864700d2 0xbc0798015094e 0x10e43044027804e) (w 0x1f3c2a284eb028e 0x198c4318063022e 0x9c31581f103de 0x3cc1e480150952))) (q (q (w 0x9e3238007005e 0x129c01380430c11 0x21c3044027802a 0x1c0bb8646805f) (w 0x9c2108663005e 0x9e33d86090d5e 0x1ad4017c2fd00dd 0x29433b4027804e)) (q (w 0x10e012819b032e 0x135c034c09708fd 0x1f6012809480df 0x6ac377807502f9) (w 0x135c03780ab012e 0x943898677022e 0x1be03e80430002 0x110c21484d702c9)))) (q (q (q (w 0x22e0378043002a 0x433581170b3d 0x71c113409b8086 0x13cc3b5835b0222) (w 0x26c21d803505fa 0x1bc04585b50a66 0x1be013801500fa 0x3340ac813b0181)) (q (w 0xa5426b843b0156 0x5ac459407d85fa 0x11fc20f840d0732 0x2ac04b8159094e) (w 0xa5400a86ef0532 0x18a03ec02500fa 0x11436e84f5029a 0x1fc03b813d0c66))) (q (q (w 0x14c0b081c5003a 0x64c29585370e6a 0x1b8c14b82990536 0x1b1c33580a5022e) (w 0x1bc03e87130bd6 0x9c0218001004a 0x129c26b80aa803b 0x9c00e83f5002a)) (q (w 0x10e03f8176803b 0x5ba022c0490d81 0x18fc295807f0e6a 0x1040c88005030a) (w 0x8243f0863e800b 0x1cc07a86a905e2 0x1043608191000a 0xae402f87250dde))))) (q (q (q (q (w 0x16022872f022e 0x1be33580510c65 0x7ec09a80b303a5 0x6c0a5801700b2) (w 0x57c0b08679017e 0x13ac29c874701b6 0x6a429f85450a96 0x5e08e8453075e)) (q (w 0x18ca00dc1330981 0x4a4228405981ca 0x83c0a284c080ef 0x22e063805480fb) (w 0x10b40ea814500ed 0x12fc0a4812a8137 0x2ce26986b48143 0x4cc05cc0a305cd))) (q (q (w 0x31e05584a68183 0x1882068c3330d09 0x1bcc33b843f000a 0x102432e80d10d26) (w 0x129c1a28044800b 0x1ea002c005015a 0x1992022c0970156 0xe24022407b8e6a)) (q (w 0x36a068c731015a 0x130201fc03f0332 0x5740f940db8256 0x25c157806081c7) (w 0xdd41e2857880c3 0x4a60128692824f 0x203c0e2807f0c05 0x224403c8020826b)))) (q (q (q (w 0x180c0b9866b0cce 0xebc2a284eb0cc6 0x19bc252802d0cc2 0x4043354021901e) (w 0xf4433c822908c2 0x1d1c33783f50cce 0x129401081350a8a 0x1f0a016c6410043)) (q (w 0xac40cf4079865e 0x18209ac32f091e 0x50e0798139806a 0x5cc33580970cde) (w 0x51633180250cee 0x58c06380210cbd 0x5cc3358641015a 0x5141c48663004a))) (q (q (w 0x198c26986748043 0x4e400540218042 0x25c23f80210ce6 0x5cc012866b0cee) (w 0x2c2a040218cc6 0xd140168796828b 0xb7c3f08625027e 0xbe426b867300be)) (q (w 0x5cc33580210082 0x198c32080250cee 0xb6333865f0c06 0x19d401084d50cc5) (w 0xac0754021805a 0xb605b87968057 0xb5a075c0150955 0x12bc236848d04d6))))))) (q (q (q (q (q (q (w 0x25c16c413f82c6 0x3e40454147855e 0x3e606480668117 0x26a0a5c1e10041) (w 0x4a433d409b8816 0x402286868253 0x19ec01280ad0c0a 0xa320a6c3890d22)) (q (w 0x1a4c1a087970832 0xbf42fe414f804a 0x1b6421684bf02af 0x58617e813482bf) (w 0x122c1c4814f02be 0x19ec0a280350d22 0x57e000867a829f 0x53e0a781678d0e))) (q (q (w 0x24e345809302cd 0x31c09a84090cfd 0x53c0af8687012e 0x1a4424580930712) (w 0x10b4050809a8127 0x19603280da8143 0x3d206dc13b02a2 0x18140af86870272)) (q (w 0x4302414f8146 0x820afc2fd0d0e 0x24c3024105820a 0x53c26a867a8127) (w 0x134c0a640938126 0x24c33d868b0d1e 0x53633d8093051a 0x35401a84d700c1)))) (q (q (q (w 0x1a1c347847f029a 0x57c049867b0002 0x46402740938cf6 0x181201cc03901aa) (w 0x28c23f40938126 0x4a604981288233 0x18620a6c0a50c01 0x514449414f8002)) (q (w 0x496092802082bf 0x1ae20b3c0a301e5 0x1a0b5c725004a 0x5d63978173804a) (w 0x13a0bbc3410f2d 0x13e12e837d081a 0x107c22d820b0bd1 0x4620bec015094e))) (q (q (w 0x10c401b417f89ae 0x187401c80dd0372 0x5fc25282e105ca 0x6c410582910982) (w 0x5f423f80151156 0x59a01cc609009e 0x36006861d09ae 0x72c00680350031)) (q (w 0x82006c6090392 0x12e42d4404f882e 0x3ec22d40dd82f6 0x784006815a82fb) (w 0x17414e83db00be 0x36245812b0962 0x183c07e822f0c29 0xf1c216838f02b7))))) (q (q (q (q (w 0x122c07c806706ea 0x1f540ab861482ff 0x5fc005860f006a 0x151c2a2874f0e8e) (w 0x180440985ff075e 0x1e24094879703e2 0x106c245820b0c0e 0x183a006c00d0c32)) (q (w 0x55e2a28747024e 0x18143008813075e 0x5fe10586070c32 0x1740bec15302f9) (w 0x1dc30a80c902fe 0x340a480c70142 0x4ac107848b0836 0x1760b4817c801b))) (q (q (w 0x111422d813b0979 0x122c3cb84190812 0x182202ec11900ba 0x17602e8621004a) (w 0x286075875502f9 0x12e025874901c1 0x3cc08d802d0e81 0x94310805d0142)) (q (w 0x7a016c1890c12 0x12f401686190096 0x187405181330036 0x94056862100ba) (w 0x183c302815d0c12 0x7c0228614803f 0xb63048025015a 0x3341cc807908b5)))) (q (q (q (w 0x31c23f802d0876 0x7c30a80ab012e 0x182401280ad0c42 0x4cc01e801a803f) (w 0x2b431080f3006a 0xb60518609004a 0x113c0bd841102f9 0x1824012862103da)) (q (w 0xb1a022c01f0042 0x1d342a3874f0be6 0xac3c8404b8c0a 0x118c15d82ad0556) (w 0xac2f982c48057 0x1d3c3a3821d0096 0x1ab43a685470a8a 0x5f42ff861507be))) (q (q (w 0x182c18c80b70156 0x186402e861d0b9e 0x11430381a9005a 0x1814051847f0782) (w 0x116c09d80648057 0xac2538411084a 0x2b400f80210146 0x7e30480250c42)) (q (w 0x182430e802b89ae 0xdc17281cc805b 0x34239837f0982 0xe435681f300b6) (w 0x10b421885a90bfe 0x19c30a83190c0a 0x104c02f888d05e2 0xb435983db0eea)))))) (q (q (q (q (q (w 0xde01280ad0c42 0x56a022c5f30c29 0x18840068245085a 0xd14022400d804a) (w 0x1d1c1c7800d03e6 0xfd42a284a9094e 0xb43038155075e 0xf1c1ba8025015a)) (q (w 0xdc30c88130c02 0x18540ab803a801b 0x2b431080d30bfe 0xd6c22d403b804a) (w 0xec07e84a70832 0x82c45584c1085a 0x18840168813001a 0xdc30c8025015a))) (q (q (w 0x1822006c6090c0a 0x11c30e402b8056 0x182401286210056 0x3bc072400d801a) (w 0x25c09980028057 0xb60f680208007 0x8201bc4210041 0x1094010403b8836)) (q (w 0x11e0f88020808b 0x82025c4110041 0x1d4c010405b8cd2 0x1960d7802080bb) (w 0x82028c0510041 0x57402640a1819e 0x2de0818020809b 0x82041c15d0105)))) (q (q (q (w 0x1ac01040c981d2 0x26e04d802080d7 0x72010c0770041 0x57408a401d82ba) (w 0x3360ae813e80ef 0x16ca067c14f0d71 0x2600880090122 0x1c2a008c04b0111)) (q (w 0x4c0044089819e 0x135426880068013 0x24600f861e8027 0x33e21f814d000d) (w 0x34e01a846d0181 0x38630780010dc5 0xd4060846d0035 0x3be05180f481d3))) (q (q (w 0xcc01084bb05d9 0x12c407081270c2a 0x5541fa811d006a 0x3f61d785450e8e) (w 0x12ec06d81310011 0xfd404d802101a6 0x52405180fd02aa 0x83c10580630256)) (q (w 0x33c07780e90396 0x8621f80070126 0xcc00f84010c3d 0x1c25881550042) (w 0x82c0318093087e 0x7e06780ef01d2 0x1dd400f80610111 0x7e07780350146))))) (q (q (q (q (w 0x8630f80010e21 0x102420c835b0011 0x1c00580f901fe 0x22005c48b087e) (w 0x186258886902ee 0xd4258805f076d 0x1f84037409b828a 0x1a1c044811d0066)) (q (w 0x72c187406f8002 0xa7c07140198032 0x10b400c85d70296 0xa842098067025e) (w 0xd403783db10e2 0x2c32882f90082 0x34000809b01c2 0x10fc00384b1039e))) (q (q (w 0x162005c48b003e 0x25407b8001022e 0xa8404981ef0072 0x1ac00f84b107b6) (w 0x1c070800b00c6 0x402c4019887e 0x3201cc00d01ee 0x24c0908039014a)) (q (w 0x2c031806b003e 0x22421f800701c2 0x406e40198032 0xe624581ef0412) (w 0x166005809f00c5 0x16403084190011 0x2c03180390032 0x17c0b0843f000e)))) (q (q (q (w 0x2c03180390032 0x2e21f80070962 0x1c17e84d50709 0x66005801f087e) (w 0x2c00c84d50041 0x2e00f843f000e 0xaa00cc125016d 0x5cc310401f822e)) (q (w 0x122010c00b087e 0x3d201cc00b02da 0x1fc3224059812e 0x264073863f01da) (w 0x104157876b0d42 0x4741ba80350dde 0x1c9404b8059078e 0x9402480390cba))) (q (q (w 0x84005843f000e 0x1cc426a80218252 0x10fc0038025000a 0x7c37740058016) (w 0x18fc31081290042 0x10fc0038025000a 0x27417540398016 0x4b4238803505fa)) (q (w 0x41402e810b047a 0x4740b5804f0032 0xe437780e5021e 0x188407b80490252) (w 0x94002863f0042 0x1974005843f000e 0x10fc0058007004a 0x18fc012862a800b)))))))) (q (q (q (q (q (q (w 0x18ec269863c8017 0x2d200cc62b000a 0x50a010c62b000a 0x2c0108039812e) (w 0x17fc31580010c66 0x1cd42cd80de809f 0x2244314852b0142 0x18ec311819b00e6)) (q (w 0x178c00c862f000a 0xf04094804f0c6e 0x2c010809708fe 0x17fc31580010c66) (w 0x18841e0801c8017 0x31c23f80f3006e 0x54002872f0d26 0x540688724802b))) (q (q (w 0x135c3988049012e 0x1b040028175026e 0x66073800a802b 0x1e200ec04b0011) (w 0x12a2010c47f0732 0x3ec0a98849011e 0x1430e40378b82 0x13e03d852a8093)) (q (w 0x166040807f0d0d 0x51a02ec20d0189 0x6603a807f0032 0x17e24980d902c9) (w 0x52030c07f02dd 0x1640e240678266 0x1514275885080b3 0x122c028800b00b2)))) (q (q (q (w 0x53408e84d30e22 0x5400281290e1e 0x14630a870b004a 0x1438780b30e21) (w 0x1426b870e80b3 0x4f436e806280d7 0x10c037c00b002e 0x1b8c1e68615014a)) (q (w 0x1b1c02c868700d6 0xffc0418025002a 0x14438580050e1e 0x125c105801a80a3) (w 0x11b401e84c08037 0xd405180c10266 0x59c012801500d6 0x149201ec06b00a2))) (q (q (w 0x19400e405182f2 0x1436a401d8192 0x42401a811080b3 0x1bac072810f03ba) (w 0x14024804b05fa 0x3c426b8049014a 0x12c0128015018e 0x129a00ec01d0016)) (q (w 0x7400480450682 0x12e04b80da803b 0x9400a84e309ae 0xf9c26b86ea80cb) (w 0xebc2a385130096 0x7402d800b00ca 0x340128015014a 0xb40bd400d8076))))) (q (q (q (q (w 0x74197800d00c6 0x944348025002a 0x401e848b003a 0x135c01c8014801b) (w 0x1cb40128001007a 0x13ac1f6401d800a 0xb603a81c50a8a 0x8a4376804f1121)) (q (w 0x7439183cf023a 0x143968015014a 0x1fb401e4039804a 0x25c01c802d0002) (w 0x7439184d7023a 0x401e80050e5a 0x760128015014a 0xb600081390079))) (q (q (w 0x4040a8810d0011 0x401e802d00be 0xb626a8025002a 0xe60c681f90431) (w 0x21201dc1fb015d 0xc7c058404f864e 0xe401d804f06f2 0x152c28f85530b8a)) (q (w 0x1d3429f85470e6e 0x5405281a90906 0xe6076807f004a 0x32c1f882b30175) (w 0x18c10581b11156 0x1f402a80570072 0x9941ef849300ba 0x401e800509a6)))) (q (q (q (w 0xee05e8025002a 0x9400dc01b0029 0xfc1bb8038809f 0x1c840ee86eb0f22) (w 0x294000803d0472 0xb41148025002a 0x1d342a284eb0352 0x1254025403980fe)) (q (w 0x13c01c8062807f 0xf0400284d30076 0x5401f809708fe 0xe6000803d004a) (w 0x5402e808b0005 0x4cc0ac400381ce 0x39c001800904ea 0x25c01f80390016))) (q (q (w 0x9400a8001007a 0x1baa001c01d005a 0x1354001402d800a 0x135c0164003803a) (w 0xc006800b003e 0x760128015014a 0x1b400b803302bd 0x340c88001007a)) (q (w 0x9400a80a50006 0x1da00bc3f500b2 0xc0068017000a 0x135c05e8025002a) (w 0xd1401280150f2e 0xf4001817100c6 0x8200bc01d0002 0x1e5c00b860d05fa)))))) (q (q (q (w 0xd14012801509ae 0x401e8003003a 0x10140898050802f 0x1d1c2e6814100a6) (w 0x151426c84eb0a72 0x11fc1e0806f00c2 0x127402c8721012e 0x2940068191022e)) (q (w 0x5c06383f5000a 0xc000803d0916 0xc200ec025002a 0x101433c811302f2) (w 0x5044488053017e 0x13ac29c8747023e 0xfd40068191022e 0x11fc1e0848b018e))) (q (w 0xc000803d012e 0x9400a80a5002e 0xebc054800a803f 0xf400f854500c2) (w 0x5400680a50002 0xfc003004a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5704785945),(1,138542827610137),(2,241),(3,917568),(4,128657491853377),(5,1277980),(6,9408978924035281092633),(7,117109062541376),(8,9335119975919049506860),(9,1024097),(10,2080894),(11,53330676457497),(12,959319500745023509),(13,12550389856),(14,1026882292054138905),(15,508962287592579097),(17,8523620416),(18,1040449),(19,16980418624),(21,29319144589002841736323097),(23,139103590588480),(26,1630311),(27,1139514066260721708),(30,14227767361),(31,140202431127648),(33,34154847867463557793947673),(34,139104127393836),(35,139100905775148),(36,917528),(38,732894658104862130292291608601),(51,14966308960),(52,15571001440),(56,93096623014043260987670553),(70,57731139051584),(71,1139541012482883628),(72,8322285592),(75,14564368480),(81,1777760),(82,140192094945305),(85,139103053717600),(86,16980598910),(92,122059885166688),(97,309517654655852345187541221396),(99,1139548160517644384),(102,5132043909859618858111531433590829),(106,15638241382),(107,34155881083300515299041321),(108,140203773485158),(117,139103590645948),(131,6778691648),(140,1900640),(145,125907236061286),(148,52),(154,1139536064748912853),(168,121510733455456),(172,999920078052524128),(177,1139548158973935712),(183,1387137825308483604),(201,89464679944432381115793433),(289,125358017388676),(501,118761551593565),(541,1148557008570065101),(629,3481897),(663,2531625),(736,1139531664620781612),(828,107598382910851808959569961),(871,128657491853376),(922,3416373),(931,3481957),(934,169328750534676),(963,990912329042010260),(1014,118761551593620),(1037,55529632604197),(1086,131949784473624),(1090,8412706208291128754380),(1096,89464679944441726964629529)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2134030 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0xf4006801902dd 0x29400b80030002 0x1b9a00cc025002a 0x642a284eb1122) (w 0x340528117003e 0x740018025002a 0x103401f8008801b 0x5c063800d0876)) (q (w 0x9400a80030916 0x21f2000c001007a 0x1ad2001c001000a 0x40264009807a) (w 0x5e0008070801b 0x5200cc0eb0199 0x36400a401d8926 0x5625e8014803f))) (q (q (w 0x2a010c3450015 0x19c05c400b808e 0x7c0338014804b 0x1c2688118802b) (w 0x7e06a80270d7e 0x1afa016c1070d72 0x6c34a40138026 0x19ec04387350e9a)) (q (w 0x28c176401b8c12 0x143403380a70132 0x10417b84c50036 0x19ec0098609010e) (w 0xd435780070c8e 0x5a009c6bf005a 0x3608b800d0a5e 0x41c35c80270025)))) (q (q (q (w 0x170400884a88027 0x35c05680130012 0x191c056800702c6 0x23a008c0130012) (w 0xac0638097026a 0x474008800d0016 0x191c05680070d72 0x4c00486af0c12)) (q (w 0x4c004867b005e 0x19e200dc0230023 0x13ac3a381930882 0x5c16b85450452) (w 0x2ac063803708da 0xf04003801b012e 0x1ae4323811d0d5e 0x24304867b004e))) (q (q (w 0x25c00c40178026 0x10c265800d0042 0xac0054005800a 0xac444280970b82) (w 0x5c0478045065e 0x1abc08e8609000a 0x4c00480070c8e 0x9c35c867b0022)) (q (w 0x1400d8068800b 0x22002c0130012 0x92005c01305fa 0xd426884c5055e) (w 0x1afc0098009000e 0x131400e400d800a 0x4600286bf000e 0x1c26284d10029))))) (q (q (q (w 0x4400680050d7e 0x56006801e8023 0x1344262806702b1 0x1c00286bf0016) (w 0x5600a824304ea 0xa411d87870d9d 0x2c0098009002a 0x13440a840158022)) (q (w 0x1c00a827b0d9e 0x1435f80130012 0x1fb400440118022 0x56008800b0026) (w 0x1d433d881b0185 0x1c00286bf07f6 0x3c09186b9011a 0x340098009002a))) (q (w 0x441f586af0022 0x1600980090016 0x4a2000c0010251 0x242001c0050006) (w 0xe00280030002 0x122000c0010009 0x4001800509ae 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h30 h58 h64 h91 h92 h100 h107 h122 h124
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u28 := (R u92 Z1394 92)
  have u90 := (R u124 (R u92 (R u91 Z1424 91) 92) 124)
  have u96 := (R u124 (R u92 (R u91 Z1427 91) 92) 124)
  have u84 := (R u124 (R u92 (R u91 Z1429 91) 92) 124)
  have u76 := (R u124 (R u92 (R u91 Z1430 91) 92) 124)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u107 Z3028 107) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2134030 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1563,Z2771,(R (R Z3940 u76 76) u84 84)⟩,⟨Z453,(R u101 Z1939 101),Z3105,(R (R Z4022 u90 90) u100 100)⟩,⟨(R u1 Z814 1),(R u124 Z2261 124),Z3388,Z4128⟩,⟨(R u71 Z1169 71),(R u121 Z2525 121),Z3708,(R u71 Z1169 71)⟩⟩,⟨⟨(R u1 Z45 1),(R u101 (R u65 Z1692 65) 101),Z2797,(R Z3959 u76 76)⟩,⟨Z564,Z2035,Z3193,Z4059⟩,⟨Z882,Z2340,Z3458,Z4154⟩,⟨Z1212,(R Z2591 u122 122),Z3783,Z1212⟩⟩,⟨⟨Z161,(R Z1760 u100 100),(R u64 Z2874 64),(R Z3980 u84 84)⟩,⟨Z663,(R Z2140 u58 58),(R (R Z3260 u123 123) u128 128),(R Z4078 u96 96)⟩,⟨(R Z992 u28 28),Z2372,Z3564,(R Z992 u28 28)⟩,⟨(R (R Z1312 u28 28) u58 58),Z2647,Z3868,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R u7 Z342 7),(R u101 Z1898 101),(R u57 Z2925 57),Z4001⟩,⟨(R u71 Z745 71),(R u107 Z2197 107),Z3322,(R Z4104 u100 100)⟩,⟨(R Z1102 u30 30),Z2435,Z3639,(R Z1102 u30 30)⟩,⟨Z1495,(R u37 Z2710 37),(R Z3910 u96 96),Z1495⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u91 Z1591 91),Z2781,(R (R Z3945 u76 76) u96 96)⟩,⟨Z457,(R u37 (R u7 Z1973 7) 37),(R u57 Z3124 57),(R Z4027 u90 90)⟩,⟨(R u65 Z849 65),Z2299,Z3427,Z4133⟩,⟨(R u71 Z1175 71),Z2541,Z3733,(R u71 Z1175 71)⟩⟩,⟨⟨(R u65 Z70 65),Z1712,Z2806,Z3964⟩,⟨(R Z571 u28 28),Z2064,(R (R Z3206 u122 122) u128 128),Z4064⟩,⟨(R (R Z911 u84 84) u90 90),Z2353,Z3508,Z4160⟩,⟨(R u57 Z1242 57),Z2610,Z3816,(R u57 Z1242 57)⟩⟩,⟨⟨Z287,(R Z1787 u43 43),Z2891,(R Z3986 u84 84)⟩,⟨Z690,Z2145,(R u64 Z3268 64),Z4086⟩,⟨Z1023,Z2377,Z3570,Z1023⟩,⟨(R u92 (R u91 Z1372 91) 92),Z2654,Z3880,(R u92 (R u91 Z1372 91) 92)⟩⟩,⟨⟨Z387,Z1905,(R (R u57 Z2929 57) u58 58),Z4007⟩,⟨Z765,(R (R u107 Z2219 107) u123 123),Z3333,(R Z4109 u100 100)⟩,⟨Z1120,Z2463,Z3656,Z1120⟩,⟨Z1499,(R u101 Z2734 101),Z3920,Z1499⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1603 u96 96),Z2788,(R Z3949 u76 76)⟩,⟨(R (R Z487 u76 76) u90 90),(R u101 (R u71 Z1999 71) 101),(R u121 Z3138 121),(R Z4032 u90 90)⟩,⟨Z866,(R u101 Z2311 101),Z3436,Z4138⟩,⟨Z1193,(R Z2567 u58 58),Z3756,Z1193⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1728,Z2841,Z3970⟩,⟨Z609,(R u121 Z2096 121),Z3211,(R Z4068 u96 96)⟩,⟨Z917,Z2362,Z3514,Z4167⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2616,Z3829,(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨(R u71 Z322 71),Z1843,(R Z2909 u128 128),(R Z3990 u84 84)⟩,⟨(R u7 Z710 7),Z2154,(R u64 Z3278 64),Z4093⟩,⟨(R Z1046 u5 5),(R u107 Z2409 107),Z3615,(R Z1046 u5 5)⟩,⟨(R Z1469 u30 30),Z2663,(R Z3896 u76 76),(R Z1469 u30 30)⟩⟩,⟨⟨(R u65 Z418 65),(R u37 Z1912 37),(R u121 Z2942 121),Z4012⟩,⟨Z774,Z2223,Z3372,Z4114⟩,⟨Z1127,(R Z2487 u128 128),Z3663,Z1127⟩,⟨Z1546,(R u101 Z2742 101),Z3926,Z1546⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1627 u28 28) u30 30),Z2793,(R Z3954 u76 76)⟩,⟨Z493,Z2028,(R u121 Z3149 121),(R Z4053 u100 100)⟩,⟨Z877,Z2329,Z3446,Z4149⟩,⟨Z1199,Z2579,Z3763,Z1199⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1755,Z2856,Z3975⟩,⟨Z635,Z2117,Z3251,(R Z4073 u96 96)⟩,⟨(R Z966 u84 84),Z2368,Z3531,(R Z966 u84 84)⟩,⟨(R u121 Z1280 121),(R Z2641 u123 123),Z3854,(R u121 Z1280 121)⟩⟩,⟨⟨(R u7 Z335 7),(R u101 Z1890 101),(R u57 Z2921 57),(R Z3995 u84 84)⟩,⟨(R u7 Z722 7),(R Z2166 u122 122),(R u64 (R Z3285 u60 60) 64),Z4100⟩,⟨(R Z1072 u69 69),Z2418,Z3619,(R Z1072 u69 69)⟩,⟨Z1478,(R u124 Z2678 124),(R Z3903 u90 90),Z1478⟩⟩,⟨⟨Z444,(R u101 Z1934 101),(R u57 Z3010 57),(R Z4018 u90 90)⟩,⟨Z788,Z2241,Z3382,Z4121⟩,⟨(R u7 Z1141 7),(R u57 Z2497 57),Z3670,(R u7 Z1141 7)⟩,⟨Z1555,Z2760,Z3932,Z1555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1568,Z2772,(R Z3941 u76 76)⟩,⟨Z454,Z1957,(R u57 Z3112 57),(R Z4023 u90 90)⟩,⟨(R u1 Z823 1),(R u37 Z2278 37),Z3390,Z4129⟩,⟨(R u71 Z1171 71),(R u121 Z2529 121),Z3712,(R u71 Z1171 71)⟩⟩,⟨⟨(R u65 Z66 65),(R u101 (R u65 Z1698 65) 101),Z2798,(R Z3960 u84 84)⟩,⟨(R Z567 u28 28),Z2051,Z3194,Z4060⟩,⟨Z884,Z2341,Z3500,Z4156⟩,⟨Z1224,(R Z2592 u122 122),Z3784,Z1224⟩⟩,⟨⟨Z261,(R Z1761 u100 100),Z2882,(R (R Z3981 u84 84) u90 90)⟩,⟨(R Z675 u30 30),(R Z2141 u58 58),(R (R Z3262 u123 123) u128 128),(R Z4079 u100 100)⟩,⟨(R Z994 u28 28),Z2373,Z3566,(R Z994 u28 28)⟩,⟨(R (R Z1313 u30 30) u58 58),Z2648,Z3875,(R (R Z1313 u30 30) u58 58)⟩⟩,⟨⟨(R u71 Z368 71),(R u101 Z1899 101),(R u57 Z2926 57),(R Z4002 u96 96)⟩,⟨Z758,(R u107 Z2201 107),Z3324,(R Z4105 u100 100)⟩,⟨Z1107,(R u64 Z2438 64),Z3642,Z1107⟩,⟨Z1496,(R u37 Z2716 37),Z3914,Z1496⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u91 Z1592 91),Z2783,(R Z3946 u76 76)⟩,⟨Z459,(R u37 (R u7 Z1974 7) 37),(R u121 Z3132 121),(R Z4028 u90 90)⟩,⟨(R u65 Z856 65),(R u101 Z2304 101),Z3432,Z4134⟩,⟨Z1182,(R Z2562 u58 58),Z3746,Z1182⟩⟩,⟨⟨(R u65 Z71 65),Z1723,Z2830,(R Z3965 u96 96)⟩,⟨(R Z572 u28 28),(R u57 Z2070 57),(R (R Z3207 u122 122) u128 128),(R Z4065 u96 96)⟩,⟨(R (R Z912 u84 84) u90 90),Z2356,Z3509,Z4161⟩,⟨(R u57 Z1244 57),Z2612,Z3817,(R u57 Z1244 57)⟩⟩,⟨⟨Z293,(R Z1814 u100 100),Z2897,(R (R Z3987 u84 84) u100 100)⟩,⟨Z697,Z2147,(R u64 Z3272 64),Z4089⟩,⟨Z1025,Z2379,Z3589,Z1025⟩,⟨(R u92 (R u91 Z1373 91) 92),Z2657,Z3881,(R u92 (R u91 Z1373 91) 92)⟩⟩,⟨⟨(R u1 Z398 1),(R u37 Z1908 37),(R u121 Z2939 121),Z4008⟩,⟨Z769,(R (R u107 Z2220 107) u123 123),Z3335,(R Z4110 u100 100)⟩,⟨Z1123,(R Z2482 u128 128),Z3658,Z1123⟩,⟨Z1534,(R u101 Z2736 101),Z3921,Z1534⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u64 Z1615 64),Z2790,(R Z3950 u76 76)⟩,⟨(R (R Z489 u76 76) u90 90),(R u101 (R u71 Z2000 71) 101),(R u121 Z3142 121),(R Z4033 u90 90)⟩,⟨Z868,(R u101 Z2313 101),Z3437,Z4139⟩,⟨Z1194,Z2568,Z3759,Z1194⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1729,Z2843,Z3971⟩,⟨Z615,(R u121 Z2100 121),(R u64 Z3218 64),(R Z4069 u96 96)⟩,⟨Z924,Z2365,Z3515,Z924⟩,⟨(R u121 (R u91 Z1276 91) 121),Z2623,Z3830,(R u121 (R u91 Z1276 91) 121)⟩⟩,⟨⟨(R u71 Z332 71),Z1844,(R Z2910 u128 128),(R Z3992 u84 84)⟩,⟨(R u7 Z713 7),Z2156,(R u64 Z3279 64),Z4094⟩,⟨Z1051,Z2411,Z3616,Z1051⟩,⟨(R Z1470 u30 30),Z2666,Z3898,(R Z1470 u30 30)⟩⟩,⟨⟨(R u65 Z421 65),(R u37 Z1915 37),(R u121 Z2943 121),Z4013⟩,⟨Z775,Z2234,Z3373,Z4115⟩,⟨Z1128,Z2488,Z3665,Z1128⟩,⟨(R (R Z1547 u90 90) u96 96),Z2748,Z3928,(R (R Z1547 u90 90) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u37 (R u1 Z1666 1) 37),Z2794,(R Z3955 u76 76)⟩,⟨(R (R Z519 u27 27) u43 43),Z2030,(R u121 Z3150 121),Z4055⟩,⟨Z878,Z2330,Z3449,Z4151⟩,⟨Z1200,Z2583,Z3776,Z1200⟩⟩,⟨⟨Z155,Z1756,Z2857,Z3976⟩,⟨(R Z647 u69 69),Z2119,Z3257,(R Z4074 u96 96)⟩,⟨Z982,Z2369,Z3534,Z982⟩,⟨(R (R Z1309 u28 28) u30 30),(R Z2642 u123 123),Z3857,(R (R Z1309 u28 28) u30 30)⟩⟩,⟨⟨(R u7 Z337 7),(R u101 Z1891 101),(R u57 Z2922 57),(R Z3997 u84 84)⟩,⟨(R u71 Z736 71),(R Z2167 u122 122),Z3318,Z4101⟩,⟨(R Z1075 u69 69),(R u107 Z2420 107),Z3620,(R Z1075 u69 69)⟩,⟨Z1482,(R u124 Z2684 124),(R Z3904 u90 90),Z1482⟩⟩,⟨⟨Z446,(R u101 Z1936 101),(R (R (R Z3024 u27 27) u43 43) u60 60),(R (R Z4019 u90 90) u96 96)⟩,⟨Z799,(R u107 Z2250 107),Z3384,Z4123⟩,⟨(R u71 Z1163 71),(R u121 Z2516 121),Z3689,(R u71 Z1163 71)⟩,⟨Z1556,Z2764,Z3936,Z1556⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1569,Z2777,(R (R Z3942 u76 76) u90 90)⟩,⟨Z455,(R u37 (R u7 Z1962 7) 37),(R u57 Z3118 57),(R Z4024 u90 90)⟩,⟨(R u65 Z845 65),(R u37 Z2285 37),Z3424,Z4130⟩,⟨(R u71 Z1172 71),(R u121 Z2532 121),Z3713,(R u71 Z1172 71)⟩⟩,⟨⟨(R u65 Z68 65),(R u101 (R u65 Z1703 65) 101),Z2799,Z3961⟩,⟨(R Z569 u28 28),Z2053,Z3204,Z4061⟩,⟨Z897,Z2342,Z3501,Z4157⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z2593 u122 122),Z3786,(R (R Z1229 u84 84) u96 96)⟩⟩,⟨⟨(R Z269 u5 5),(R Z1762 u100 100),Z2886,(R Z3983 u84 84)⟩,⟨(R Z678 u30 30),(R Z2142 u58 58),(R u64 Z3266 64),(R Z4080 u100 100)⟩,⟨(R Z995 u28 28),Z2374,Z3568,(R Z995 u28 28)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z2650,Z3876,(R (R (R Z1314 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u71 Z369 71),(R u101 Z1901 101),(R u57 Z2927 57),Z4004⟩,⟨Z759,(R u107 Z2203 107),Z3328,(R Z4107 u100 100)⟩,⟨Z1115,(R u64 Z2451 64),Z3645,Z1115⟩,⟨Z1497,(R u101 Z2729 101),(R Z3915 u100 100),Z1497⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u91 Z1597 91),Z2784,(R Z3947 u76 76)⟩,⟨Z473,(R u101 (R u71 Z1988 71) 101),(R u121 Z3136 121),(R Z4029 u90 90)⟩,⟨Z859,(R u101 Z2307 101),Z3433,Z4135⟩,⟨Z1187,(R Z2563 u58 58),Z3749,Z1187⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1724,Z2834,Z3967⟩,⟨Z599,(R u57 Z2074 57),(R Z3209 u122 122),(R Z4066 u96 96)⟩,⟨(R (R Z914 u84 84) u90 90),Z2358,Z3510,Z4163⟩,⟨(R u57 Z1245 57),Z2614,Z3818,(R u57 Z1245 57)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1841,(R Z2906 u128 128),(R Z3988 u84 84)⟩,⟨Z702,Z2148,(R u64 Z3273 64),Z4090⟩,⟨Z1028,Z2382,Z3591,Z1028⟩,⟨(R (R u91 Z1393 91) u123 123),Z2659,Z3889,(R (R u91 Z1393 91) u123 123)⟩⟩,⟨⟨(R u1 Z405 1),(R u37 Z1910 37),(R u121 Z2940 121),Z4010⟩,⟨Z770,(R (R u107 Z2221 107) u123 123),Z3337,(R Z4112 u100 100)⟩,⟨Z1125,(R Z2484 u128 128),Z3660,Z1125⟩,⟨Z1535,(R u101 Z2738 101),Z3922,Z1535⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u64 Z1616 64),Z2791,(R Z3951 u76 76)⟩,⟨(R (R Z490 u76 76) u90 90),Z2011,(R u121 Z3143 121),(R Z4050 u96 96)⟩,⟨Z873,(R u101 Z2316 101),Z3439,Z4147⟩,⟨Z1195,Z2570,Z3761,Z1195⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1734,Z2847,Z3973⟩,⟨(R Z621 u5 5),(R u121 (R u107 Z2102 107) 121),(R u64 Z3220 64),(R Z4070 u96 96)⟩,⟨(R Z943 u27 27),Z2366,Z3519,(R Z943 u27 27)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z2626,Z3832,(R u121 (R u91 Z1277 91) 121)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u37 (R Z1888 u5 5) 37),(R Z2911 u128 128),(R Z3993 u84 84)⟩,⟨(R u7 Z716 7),Z2158,(R u64 Z3280 64),Z4095⟩,⟨Z1054,(R u107 Z2414 107),Z3617,Z1054⟩,⟨(R Z1472 u30 30),Z2674,(R Z3900 u84 84),(R Z1472 u30 30)⟩⟩,⟨⟨Z440,(R u101 Z1932 101),(R u121 Z2944 121),Z4015⟩,⟨Z776,Z2236,Z3375,Z4118⟩,⟨(R u7 Z1135 7),(R u57 Z2490 57),Z3666,(R u7 Z1135 7)⟩,⟨(R (R Z1549 u90 90) u96 96),Z2753,Z3930,(R (R Z1549 u90 90) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u37 (R u1 Z1672 1) 37),Z2795,(R Z3956 u76 76)⟩,⟨(R u107 (R u91 Z535 91) 107),Z2033,Z3158,Z4056⟩,⟨Z879,Z2336,Z3452,Z4152⟩,⟨Z1201,(R Z2588 u122 122),Z3780,Z1201⟩⟩,⟨⟨Z158,Z1758,Z2858,Z3978⟩,⟨Z652,Z2126,(R (R Z3258 u123 123) u128 128),(R Z4075 u96 96)⟩,⟨Z989,Z2370,Z3550,Z989⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z2644 u123 123),Z3861,(R (R (R Z1310 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u7 Z340 7),(R u101 Z1892 101),(R u57 Z2923 57),(R Z3998 u84 84)⟩,⟨(R u71 Z739 71),(R Z2168 u122 122),Z3319,Z4102⟩,⟨Z1076,(R u107 Z2427 107),Z3632,Z1076⟩,⟨Z1489,(R (R Z2696 u84 84) u100 100),Z3908,Z1489⟩⟩,⟨⟨Z450,(R u101 Z1937 101),(R u124 (R u92 Z3098 92) 124),(R Z4020 u90 90)⟩,⟨(R (R Z805 u76 76) u96 96),(R u124 (R u107 Z2252 107) 124),Z3385,Z4124⟩,⟨(R u71 Z1165 71),(R u121 Z2519 121),Z3690,(R u71 Z1165 71)⟩,⟨Z1557,Z2765,Z3938,Z1557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u91 Z1590 91),Z2780,(R Z3944 u76 76)⟩,⟨Z456,(R u37 (R u7 Z1971 7) 37),(R u57 Z3123 57),(R Z4025 u90 90)⟩,⟨(R u65 Z847 65),(R u37 Z2294 37),Z3425,Z4131⟩,⟨(R u71 Z1174 71),Z2537,Z3715,(R u71 Z1174 71)⟩⟩,⟨⟨(R u65 Z69 65),(R u101 (R u65 Z1704 65) 101),Z2802,(R Z3962 u90 90)⟩,⟨(R Z570 u28 28),Z2057,(R (R Z3205 u122 122) u128 128),Z4063⟩,⟨Z909,Z2349,Z3505,Z4158⟩,⟨Z1235,Z2594,Z3789,Z1235⟩⟩,⟨⟨(R Z270 u5 5),Z1765,Z2888,(R (R Z3984 u84 84) u96 96)⟩,⟨Z685,(R Z2143 u58 58),(R u64 Z3267 64),Z4085⟩,⟨(R Z996 u28 28),Z2375,Z3569,(R Z996 u28 28)⟩,⟨(R u92 (R u91 Z1370 91) 92),Z2651,Z3877,(R u92 (R u91 Z1370 91) 92)⟩⟩,⟨⟨(R u71 Z370 71),(R u101 (R Z1904 u69 69) 101),(R u57 Z2928 57),(R Z4005 u100 100)⟩,⟨Z764,(R (R u107 Z2217 107) u123 123),Z3331,(R Z4108 u100 100)⟩,⟨Z1119,Z2457,Z3653,Z1119⟩,⟨Z1498,(R u101 Z2732 101),(R Z3916 u100 100),Z1498⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u91 Z1598 91),Z2786,(R (R Z3948 u76 76) u100 100)⟩,⟨Z484,(R u101 (R u71 Z1997 71) 101),(R u121 Z3137 121),(R Z4030 u90 90)⟩,⟨Z864,(R u101 Z2310 101),Z3434,Z4136⟩,⟨Z1189,(R Z2565 u58 58),Z3753,Z1189⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1726,Z2837,(R Z3968 u100 100)⟩,⟨Z602,(R u121 (R u107 Z2093 107) 121),(R (R Z3210 u122 122) u128 128),(R (R Z4067 u96 96) u100 100)⟩,⟨(R (R Z916 u84 84) u90 90),Z2361,Z3512,Z4164⟩,⟨(R u57 Z1253 57),Z2615,Z3823,(R u57 Z1253 57)⟩⟩,⟨⟨(R u71 Z321 71),Z1842,(R Z2907 u128 128),(R Z3989 u84 84)⟩,⟨Z703,Z2150,(R u64 Z3274 64),Z4092⟩,⟨Z1032,(R Z2408 u43 43),Z3613,Z1032⟩,⟨Z1447,Z2660,(R Z3895 u76 76),Z1447⟩⟩,⟨⟨(R u65 Z415 65),(R u37 Z1911 37),(R u121 Z2941 121),Z4011⟩,⟨Z771,(R (R u107 Z2222 107) u123 123),Z3339,(R Z4113 u100 100)⟩,⟨Z1126,(R Z2485 u128 128),Z3661,Z1126⟩,⟨Z1536,(R u101 Z2740 101),Z3925,Z1536⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u64 Z1626 64),Z2792,(R Z3953 u76 76)⟩,⟨(R (R Z492 u76 76) u90 90),Z2023,(R u121 Z3144 121),Z4052⟩,⟨Z875,Z2325,Z3443,Z4148⟩,⟨Z1197,Z2573,Z3762,Z1197⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1735,Z2855,Z3974⟩,⟨Z628,(R u121 (R u107 Z2106 107) 121),Z3237,(R Z4072 u96 96)⟩,⟨(R u91 Z958 91),Z2367,Z3528,(R u91 Z958 91)⟩,⟨(R u121 Z1279 121),Z2630,Z3833,(R u121 Z1279 121)⟩⟩,⟨⟨Z334,(R u101 Z1889 101),(R u57 Z2920 57),(R Z3994 u84 84)⟩,⟨(R u7 Z719 7),(R Z2164 u122 122),(R u64 Z3284 64),Z4096⟩,⟨Z1058,(R u107 Z2415 107),Z3618,Z1058⟩,⟨Z1475,(R u124 Z2675 124),Z3902,Z1475⟩⟩,⟨⟨Z443,(R u101 Z1933 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4016⟩,⟨Z777,Z2238,Z3380,Z4120⟩,⟨(R u7 Z1139 7),(R u57 Z2493 57),Z3668,(R u7 Z1139 7)⟩,⟨Z1553,Z2754,Z3931,Z1553⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u37 (R u1 Z1677 1) 37),Z2796,(R Z3958 u76 76)⟩,⟨(R u107 (R u91 Z538 91) 107),Z2034,(R (R Z3183 u30 30) u58 58),Z4058⟩,⟨Z880,Z2339,Z3456,Z4153⟩,⟨Z1206,(R Z2589 u122 122),Z3782,Z1206⟩⟩,⟨⟨Z160,(R Z1759 u100 100),Z2859,Z3979⟩,⟨Z659,(R Z2138 u58 58),(R (R Z3259 u123 123) u128 128),(R Z4077 u96 96)⟩,⟨(R Z991 u28 28),Z2371,Z3563,(R Z991 u28 28)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z2645 u123 123),Z3866,(R (R (R Z1311 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u7 Z341 7),(R u101 Z1895 101),(R u57 Z2924 57),(R Z3999 u90 90)⟩,⟨(R u71 Z740 71),(R Z2169 u122 122),Z3321,(R Z4103 u100 100)⟩,⟨(R Z1098 u30 30),Z2432,Z3633,(R Z1098 u30 30)⟩,⟨Z1494,Z2700,(R Z3909 u96 96),Z1494⟩⟩,⟨⟨Z452,(R u101 Z1938 101),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),(R Z4021 u90 90)⟩,⟨Z811,(R u124 (R u107 Z2255 107) 124),Z3386,Z4125⟩,⟨(R u71 Z1167 71),(R u121 Z2523 121),Z3692,(R u71 Z1167 71)⟩,⟨Z1562,Z2766,(R Z3939 u76 76),Z1562⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
