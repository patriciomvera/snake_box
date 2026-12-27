import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2225677 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 12885450816) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1044931881915957384) (lf 9076798002144061571222) (lf 17249067201)) (node (lf 1433735) (lf 1107989974220062870) (lf 69825498701855) (lf 3440973)) (node (lf 7896026205551422750854) (lf 9371810785588751483038) (lf 1908841) (lf 10200743943)) (node (lf 53330676293649) (lf 12175328519692063703106) (lf 7852433461) (lf 11274715176))) (node (node (node (lf 78582687194285503361908741) (lf 15033983072) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 11879702699) (lf 6510288969) (lf 3227913)) (node (lf 5570207763) (lf 94905178124558541550600218) (lf 1843297) (lf 3318163)) (node (lf 32437673631771) (lf 9445602264933595480224) (lf 1957999) (lf 1597575)) (node (lf 123708011454609) (lf 1712209) (lf 16577650871) (lf 12482723884))) (node (node (node (lf 1122439) (lf 15034081376) (lf 1122439) (lf 1122439)) (lf 106114751733905) (lf 1008925627905540248) (lf 3326247)) (node (lf 46731190509573) (lf 33538661785629) (lf 6913040483) (lf 3506535)) (node (lf 51129237020685) (lf 55530236715013) (lf 1712305) (lf 92369177608216)) (node (lf 55528357437477) (lf 14698586323) (lf 16846119099) (lf 1695796))) (node (node (node (lf 6198790635083801870468) (lf 126458870415456) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 93091568025196665124454420) (lf 53332555767837) (lf 3350935)) (node (lf 47830433718291) (lf 106115691405487) (lf 61029942616135) (lf 3408249)) (node (lf 10805829787) (lf 44535120453701) (lf 2056439) (lf 139648178307096)) (node (lf 127005875298467) (lf 990910679573217476) (lf 140203773386943) (lf 123157516910646)))) (node (node (node (node (lf 1597573) (lf 13893107776) (lf 1597573) (lf 1597573)) (lf 58827831877675) (lf 1777753) (lf 17248821441)) (node (lf 3288473609) (lf 450585) (lf 123710025195679) (lf 3375445)) (node (lf 119307280507029) (lf 4362575905) (lf 7047258185) (lf 11275395112)) (node (lf 106113677910169) (lf 5436448837) (lf 974935) (lf 13087604776))) (node (node (node (lf 10000375941) (lf 17046683715) (lf 10000375941) (lf 10000375941)) (lf 12819226791) (lf 119311441764553) (lf 3244303)) (node (lf 10403094675) (lf 9224227824150620029082) (lf 106390194929471083827036192) (lf 3490145)) (node (lf 87421711769747) (lf 565315) (lf 13503584176538449985582) (lf 1695879)) (node (lf 1335331) (lf 123709085524113) (lf 13872528069060857757784) (lf 647212))) (node (node (node (lf 1122313) (lf 15436734566) (lf 1122313) (lf 1122313)) (lf 1466419) (lf 14832853203) (lf 3391797)) (node (lf 86321931657363) (lf 12953559197) (lf 6913024035) (lf 3211631)) (node (lf 85837127663781805736230924) (lf 117111478853765) (lf 958547) (lf 102264782405656)) (node (lf 55528894275589) (lf 14698569875) (lf 140754267373756) (lf 819252))) (node (node (node (lf 24740957921293) (lf 139653412798566) (lf 24740957921293) (lf 24740957921293)) (lf 3691307031) (lf 14832853205) (lf 3547567)) (node (lf 87421443301523) (lf 106115691372703) (lf 108203214782563847118569510) (lf 3506553)) (node (lf 10671579287) (lf 99135754527527676485861384) (lf 2056419) (lf 102265050841116)) (node (lf 8486322024707295297670) (lf 990910679573102740) (lf 9445881521099197104318) (lf 105565599039546)))) (node (node (node (node (lf 1597587) (lf 12885721152) (lf 1597587) (lf 1597587)) (lf 11068316686594672508964) (lf 53332287348809) (lf 3285391)) (node (lf 11879456905) (lf 434201) (lf 140202699612375) (lf 3490133)) (node (lf 88520954912905) (lf 106115691421873) (lf 15638257865) (lf 12214255623)) (node (lf 106113677893785) (lf 663631) (lf 8523800631) (lf 116559507521576))) (node (node (node (lf 13221666949) (lf 117661166649416) (lf 13221666949) (lf 13221666949)) (lf 1450033) (lf 119311441666201) (lf 3522835)) (node (lf 1220629) (lf 35738222026805) (lf 141302345441489) (lf 3424613)) (node (lf 102815008776339) (lf 1614019) (lf 140203773452463) (lf 15033171975)) (node (lf 11476967587) (lf 1728595) (lf 8523833403) (lf 17046683692))) (node (node (node (lf 92918464454789) (lf 14227898452) (lf 92918464454789) (lf 92918464454789)) (lf 3959840803) (lf 16846151899) (lf 3309881)) (node (lf 117108525703317) (lf 69823350956087) (lf 13134604255219359170628) (lf 3342703)) (node (lf 103914386137229) (lf 1630279) (lf 974899) (lf 109961363914776)) (node (lf 1368103) (lf 102762974726248130400632900) (lf 115457138711704186634747998) (lf 105565330604086))) (node (node (lf 9664831620) (lf 105015642742935) (lf 123709890928797) (lf 3375433)) (node (lf 118208171548823) (lf 105015911309487) (lf 131407143297191) (lf 3416479)) (node (lf 14966579351) (lf 114912455614601) (lf 1859763) (lf 13892812828)) (node (lf 128104447402149) (lf 103367511405016791359471638) (lf 8658083937) (lf 12482895930)))) (node (node (node (node (lf 872488965) (lf 13423370312) (lf 872488965) (lf 872488965)) (lf 7449468971) (lf 53332287332425) (lf 3514795)) (node (lf 14027202705) (lf 11511056562061215858712) (lf 8265145767599913156766) (lf 3424599)) (node (lf 972861642219094152) (lf 106115557105825) (lf 7449960547) (lf 12885426183)) (node (lf 123708011454621) (lf 1712335) (lf 17114783959) (lf 126455112319016))) (node (node (node (lf 73735) (lf 139651399532616) (lf 73735) (lf 73735)) (lf 11215908654132681310224) (lf 123709622395033) (lf 3522845)) (node (lf 46732801122323) (lf 33539064438813) (lf 9445746397716005126304) (lf 3359079)) (node (lf 981886983952629915) (lf 1613893) (lf 17248936169) (lf 15435874311)) (node (lf 8338730055520019054755) (lf 6107619411) (lf 2056411) (lf 548916))) (node (node (node (lf 92919001391241) (lf 14362116182) (lf 92919001391241) (lf 92919001391241)) (lf 12282388627) (lf 53332555817045) (lf 3473723)) (node (lf 954848893111279762) (lf 69823216705567) (lf 13134604253569890156580) (lf 3473779)) (node (lf 8117414157133615890572) (lf 7896134315035445444742) (lf 811091) (lf 117657945423896)) (node (lf 100617059377319) (lf 102762974726246480931749908) (lf 115457138711701987074490430) (lf 12214460470))) (node (node (lf 1187975) (lf 855784546461073558) (lf 53332690034775) (lf 3195211)) (node (lf 118209782145171) (lf 140200551866527) (lf 8781695141208057757862) (lf 3441023)) (node (lf 53330676293663) (lf 8560226109437932765320) (lf 958549) (lf 10469802012)) (node (lf 792726454291169416) (lf 118211661586583) (lf 2105599) (lf 123157785346106))))) (node (node (node (node (node (lf 1106053) (lf 13087801408) (lf 1106053) (lf 1106053)) (lf 1044931881915941000) (lf 9076770979996205891734) (lf 141304358772929)) (node (lf 1433759) (lf 450613) (lf 69825364451415) (lf 3457357)) (node (lf 1253401) (lf 9371806279240076607646) (lf 7047274597) (lf 10201653272)) (node (lf 88521357631641) (lf 1794255) (lf 2023543) (lf 100066832859176))) (node (node (node (lf 10000343173) (lf 819267) (lf 10000343173) (lf 10000343173)) (lf 12819243183) (lf 6510288921) (lf 3293449)) (node (lf 1812127763) (lf 94905178115550791936065562) (lf 106390194929471084095537232) (lf 3375457)) (node (lf 32437539397651) (lf 1153027620231053472) (lf 69826438324327) (lf 13422362631)) (node (lf 7084274890716363292816) (lf 53331750395977) (lf 1144050110474928310) (lf 12885426220))) (node (node (node (lf 1237127) (lf 819279) (lf 1237127) (lf 1237127)) (lf 12953460905) (lf 1794139) (lf 3522861)) (node (lf 46732801187861) (lf 106115557187741) (lf 7181475939) (lf 3539303)) (node (lf 85835946946058649289785356) (lf 55531042086981) (lf 1153052362061512880) (lf 10200907800)) (node (lf 55528894308389) (lf 14295916691) (lf 2056381) (lf 14227767348))) (node (node (node (lf 7379382255801213173892) (lf 139653010145376) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1499191) (lf 53332555702301) (lf 3375425)) (node (lf 47830836387863) (lf 106115691405471) (lf 108203214782563847118798918) (lf 3424633)) (node (lf 10805829783) (lf 99135754527527676485877828) (lf 2023651) (lf 92369446043676)) (node (lf 127005875364007) (lf 990910679573217428) (lf 9445881521099734106334) (lf 12214632502)))) (node (node (node (node (lf 1204359) (lf 116561118134336) (lf 1204359) (lf 1204359)) (lf 102816082649251) (lf 53332287348821) (lf 3195139)) (node (lf 5435957257) (lf 4362510377) (lf 140202833862871) (lf 3391829)) (node (lf 88520954929289) (lf 8657575997) (lf 7047258153) (lf 1105964)) (node (lf 123705863954585) (lf 6241787981) (lf 974903) (lf 109962437656616))) (node (node (node (lf 11074117765) (lf 17047249022) (lf 11074117765) (lf 11074117765)) (lf 16040452263) (lf 119311441764505) (lf 3260687)) (node (lf 12013707411) (lf 9224218816401005428890) (lf 106390194929469984315408416) (lf 3514795)) (node (lf 102815008792731) (lf 581699) (lf 17114718439) (lf 14227767303)) (node (lf 6644080675) (lf 14027399313) (lf 2056315) (lf 1695788))) (node (node (node (lf 40133852209157) (lf 17047347326) (lf 40133852209157) (lf 40133852209157)) (lf 3691421747) (lf 16846135515) (lf 3473717)) (node (lf 117108257235091) (lf 105565801365660) (lf 15504007331) (lf 3244399)) (node (lf 103914654638235) (lf 116561655931074) (lf 958515) (lf 105563317338136)) (node (lf 11275640994) (lf 1744981) (lf 2089087) (lf 15435874356))) (node (node (lf 24740957888517) (lf 105015642841255) (lf 121510733455517) (lf 3178821)) (node (lf 100615582834835) (lf 140200686117047) (lf 131407143526599) (lf 3539321)) (node (lf 12819095707) (lf 119310502125765) (lf 2056403) (lf 105563585773596)) (node (lf 1384489) (lf 1761367) (lf 9445881518900173848766) (lf 12482797626)))) (node (node (node (node (lf 1597603) (lf 126456722931776) (lf 1597603) (lf 1597603)) (lf 11068316686594672508940) (lf 6510288983) (lf 3293443)) (node (lf 14026940553) (lf 532521) (lf 122610245099679) (lf 3539285)) (node (lf 119307817394325) (lf 106115691421857) (lf 15638257833) (lf 12214919222)) (node (lf 123705863938201) (lf 647239) (lf 7986798679) (lf 117659019165736))) (node (node (node (lf 13221798021) (lf 123158724870216) (lf 13221798021) (lf 13221798021)) (lf 35737416622125) (lf 123709622493385) (lf 3195157)) (node (lf 15944596496403) (lf 35738222026797) (lf 123709622460577) (lf 3457381)) (node (lf 120409073901723) (lf 1630403) (lf 1144045712428351662) (lf 15033491552)) (node (lf 12013838499) (lf 5839167571) (lf 8255266875) (lf 12214255668))) (node (node (node (lf 92919001325701) (lf 126458065109076) (lf 92919001325701) (lf 92919001325701)) (lf 3959840787) (lf 14967070875) (lf 3359035)) (node (lf 117108257235077) (lf 69823350956063) (lf 13134604255219359170596) (lf 3482023)) (node (lf 8117288054694580748428) (lf 56630687899719) (lf 1007715) (lf 10201194520)) (node (lf 88858040197222780681601030) (lf 102762089264516544363790356) (lf 115457138711704186634747966) (lf 12214362166))) (node (node (lf 10470162573) (lf 135802505322663) (lf 15101304989) (lf 3408201)) (node (lf 118209782161559) (lf 105015911309471) (lf 135805189808295) (lf 3359103)) (node (lf 14966841503) (lf 128107668971721) (lf 1728691) (lf 116558702215196)) (node (lf 97318121824393) (lf 103367511432038939215052822) (lf 8658083905) (lf 13893058618)))) (node (node (node (node (lf 2483200005) (lf 14228676692) (lf 2483200005) (lf 2483200005)) (lf 4228243495) (lf 6510288981) (lf 3522821)) (node (lf 7674638256168252833928) (lf 1531963) (lf 9371954918371161129118) (lf 3473751)) (node (lf 972865490711134344) (lf 869299194305052832) (lf 7449960491) (lf 12886007872)) (node (lf 106113677861009) (lf 1695943) (lf 17114783927) (lf 139649252048936))) (node (node (node (lf 188423) (lf 14228774996) (lf 188423) (lf 188423)) (lf 106114751783081) (lf 1008925627905638600) (lf 3211559)) (node (lf 15944596496389) (lf 35738221977645) (lf 9445746397715736690848) (lf 3408231)) (node (lf 981886983952621714) (lf 46734412161093) (lf 2105577) (lf 15436144742)) (node (lf 1351717) (lf 5839151123) (lf 2056379) (lf 1597492))) (node (node (node (lf 110511187435657) (lf 126458199326806) (lf 110511187435657) (lf 110511187435657)) (lf 12550824083) (lf 53332555816989) (lf 3522875)) (node (lf 954848892909928580) (lf 96111964126363120197550110) (lf 13134604255219358924836) (lf 3506547)) (node (lf 4228112411) (lf 8486430125394151096454) (lf 811059) (lf 123155503644696)) (node (lf 127005338443943) (lf 102762974726248130400518164) (lf 115457101795695841518534718) (lf 13893025846))) (node (node (lf 1302673) (lf 1107989974220161190) (lf 69825498701915) (lf 3244363)) (node (lf 118209782210711) (lf 140200551833775) (lf 9076843046387410583718) (lf 3473791)) (node (lf 53328528777241) (lf 8560262138234951729288) (lf 958517) (lf 126454307012636)) (node (lf 1044931881915957412) (lf 122609976533143) (lf 17249067233) (lf 12483067962))))) (node (node (node (node (node (lf 1204357) (lf 109964048269376) (lf 1204357) (lf 1204357)) (lf 32438747504683) (lf 9076798002144061472918) (lf 2105569)) (node (lf 927837191354318982) (lf 532535) (lf 123710025195735) (lf 3227987)) (node (lf 88520954929301) (lf 1581121) (lf 57731273498697) (lf 10470088732)) (node (lf 106113677910173) (lf 1794243) (lf 1040503) (lf 102265856147496))) (node (node (node (lf 11074084997) (lf 1597540) (lf 11074084997) (lf 11074084997)) (lf 16040468655) (lf 5973286937) (lf 3244301)) (node (lf 82814444134824463330082835) (lf 105016045559963) (lf 106389051217826615441096736) (lf 3408225)) (node (lf 50031738724379) (lf 1153027620096835744) (lf 69826438291503) (lf 13422878792)) (node (lf 8264866511433774596240) (lf 53331750363153) (lf 1056873) (lf 1597484))) (node (node (node (lf 1368199) (lf 1695844) (lf 1368199) (lf 1368199)) (lf 11879653521) (lf 8255168603) (lf 3309873)) (node (lf 46732801122309) (lf 12953559227) (lf 6778806307) (lf 3359083)) (node (lf 85837127663781805736280084) (lf 55530505150469) (lf 1007733) (lf 10200973336)) (node (lf 55528894341157) (lf 14698602707) (lf 2105533) (lf 14362001460))) (node (node (node (lf 7379454317793767399558) (lf 15435874404) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 3691405335) (lf 51132995575837) (lf 3440961)) (node (lf 47832446984211) (lf 140200686117051) (lf 108203214782563847118798886) (lf 3449251)) (node (lf 12819112095) (lf 99135754527523827993837576) (lf 2023635) (lf 10469408796)) (node (lf 6715398561535624495238) (lf 972894631594852500) (lf 9445881521099734106302) (lf 126456051843126)))) (node (node (node (node (lf 1335431) (lf 117660629778496) (lf 1335431) (lf 1335431)) (lf 11678343330) (lf 48934106603593) (lf 3227907)) (node (lf 11879456909) (lf 532533) (lf 123710025162911) (lf 3424597)) (node (lf 119307817394327) (lf 8657575985) (lf 57731139051561) (lf 425991)) (node (lf 123708011454623) (lf 6241755205) (lf 8523800679) (lf 11274936360))) (node (node (node (lf 13221601413) (lf 13893173320) (lf 13221601413) (lf 13221601413)) (lf 16040583343) (lf 123709622509769) (lf 3293455)) (node (lf 10403111059) (lf 9224227823600260169882) (lf 123710025113761) (lf 3375461)) (node (lf 120407194837147) (lf 680003) (lf 16040911023) (lf 14228185172)) (node (lf 2886000675) (lf 15101206673) (lf 8523833451) (lf 15033172012))) (node (node (node (lf 79790579942186610048679940) (lf 117661971955796) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3959857203) (lf 14832853147) (lf 3506485)) (node (lf 117108525670547) (lf 1564735) (lf 126459072495778) (lf 3285391)) (node (lf 103914386186389) (lf 109964384813188) (lf 1007735) (lf 10201096216)) (node (lf 11074289796) (lf 46734814781461) (lf 69827243663455) (lf 17046683700))) (node (node (lf 42334217805837) (lf 105015642841239) (lf 14832853149) (lf 3162439)) (node (lf 118207768879251) (lf 140200686117039) (lf 131407143526567) (lf 3187075)) (node (lf 14966579355) (lf 110514274869385) (lf 2056371) (lf 13087506460)) (node (lf 97318121824421) (lf 103367511432038939215151174) (lf 9408965512754617893054) (lf 13087752250)))) (node (node (node (node (lf 873787397950718084) (lf 139650862661696) (lf 873787397950718084) (lf 873787397950718084)) (lf 11068316684945203691532) (lf 5973401673) (lf 3326211)) (node (lf 11879587985) (lf 532505) (lf 140202699612319) (lf 3359063)) (node (lf 720660063086346376) (lf 141300197744829) (lf 128108608430249) (lf 12482723847)) (node (lf 106113677893777) (lf 778319) (lf 7986667575) (lf 123156577386536))) (node (node (node (lf 7231862348606289805445) (lf 13422592072) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 26941055115281) (lf 123709622493337) (lf 3227927)) (node (lf 29139004465171) (lf 33539064504365) (lf 9445746397716005191888) (lf 3506533)) (node (lf 120409073868947) (lf 1728707) (lf 1958097) (lf 819207)) (node (lf 11476983971) (lf 6107603027) (lf 8255135803) (lf 12482723892))) (node (node (node (lf 110511187370117) (lf 139652204838996) (lf 110511187370117) (lf 110511187370117)) (lf 12550856883) (lf 9224371956933029675162) (lf 3391803)) (node (lf 117108525670533) (lf 69823216705591) (lf 13134550210374361710628) (lf 3359091)) (node (lf 8117414157133615939732) (lf 98531217785703672605851654) (lf 1007699) (lf 13892780056)) (node (lf 100616656707747) (lf 102762974726248130400632852) (lf 115457138711704186634616894) (lf 13087719478))) (node (node (lf 10470137988) (lf 135802505322647) (lf 14832803997) (lf 3457353)) (node (lf 100615985488019) (lf 140200551866551) (lf 9076870068535266394310) (lf 3383707)) (node (lf 1318945) (lf 8560262142083443769540) (lf 1126035161941164210) (lf 117658213859356)) (node (lf 97318121808009) (lf 122610110881991) (lf 70927023611969) (lf 116560715481146)))) (node (node (node (node (lf 4630683653) (lf 14362894422) (lf 4630683653) (lf 4630683653)) (lf 7449468967) (lf 5973385289) (lf 3547567)) (node (lf 1204243) (lf 94905178124558541550665770) (lf 9371954918370892693662) (lf 3490135)) (node (lf 972865490711117960) (lf 1153027620231151792) (lf 7181459499) (lf 1597447)) (node (lf 123705863905425) (lf 1827023) (lf 16577781975) (lf 426028))) (node (node (node (lf 319495) (lf 14362992726) (lf 319495) (lf 319495)) (lf 11879702697) (lf 1008925627905638552) (lf 3227943)) (node (lf 46731190542357) (lf 35738221977629) (lf 9445746396616225063072) (lf 3424615)) (node (lf 1286173) (lf 55530505183301) (lf 1908945) (lf 17046757502)) (node (lf 55528357404707) (lf 102157552558725185994768402) (lf 17114816731) (lf 13422362676))) (node (node (node (lf 110512261177481) (lf 139652339056726) (lf 110512261177481) (lf 110512261177481)) (lf 837769598262853778) (lf 51133398294557) (lf 3244351)) (node (lf 954848893111279748) (lf 96114251527134608588390430) (lf 1892455) (lf 3252619)) (node (lf 6375596059) (lf 8486466157489704943750) (lf 679987) (lf 10201366552)) (node (lf 127005875314855) (lf 121510599237781) (lf 141304358756543) (lf 116560447045686))) (node (node (lf 1433745) (lf 1107989974220161174) (lf 53332690034719) (lf 3260747)) (node (lf 6715326495144419672198) (lf 140200551833759) (lf 9076870068535266164902) (lf 3506559)) (node (lf 53328528777233) (lf 8560262142083443769480) (lf 7852564565) (lf 139648446742556)) (node (lf 8560081976655523119240) (lf 9076798002144061571270) (lf 17249067201) (lf 126456320278586))))) (node (node (node (node (node (lf 1335429) (lf 12885549120) (lf 1335429) (lf 1335429)) (lf 32438613270563) (lf 9076798001593970114710) (lf 2105537)) (node (lf 1187857) (lf 450601) (lf 140202833862875) (lf 3277139)) (node (lf 84122774184073) (lf 4362592289) (lf 7047274569) (lf 11274616839)) (node (lf 123705863954589) (lf 14631420098) (lf 974951) (lf 105564391079976))) (node (node (node (lf 13221568645) (lf 15436636262) (lf 13221568645) (lf 13221568645)) (lf 11745452199) (lf 123709622509781) (lf 3211535)) (node (lf 10134659219) (lf 9224227824150620029098) (lf 106390194929471084095537184) (lf 3440993)) (node (lf 10404369013426501148690) (lf 1597507) (lf 13503516619794991923246) (lf 1105999)) (node (lf 8265006124671624773776) (lf 15101206729) (lf 1056857) (lf 13422362668))) (node (node (node (lf 1630343) (lf 15435874383) (lf 1630343) (lf 1630343)) (lf 12953460881) (lf 14967087323) (lf 3375413)) (node (lf 83418980732527781374738436) (lf 12685107357) (lf 7181492323) (lf 3441003)) (node (lf 85837127663780156267462668) (lf 97926681079912863791333380) (lf 958563) (lf 100065759117336)) (node (lf 55528357404677) (lf 14430134419) (lf 1810621) (lf 15033172020))) (node (node (node (lf 1155085) (lf 17046683748) (lf 1155085) (lf 1155085)) (lf 4228309015) (lf 15101305051) (lf 3522881)) (node (lf 84022336846697872777953286) (lf 106115691372719) (lf 108203214755541699262988326) (lf 3473785)) (node (lf 14966595743) (lf 99135754527527676485877768) (lf 2023603) (lf 100066027552796)) (node (lf 8486285992611741450374) (lf 990909030104334484) (lf 9445881521099733975230) (lf 139650191573046)))) (node (node (node (node (lf 1335443) (lf 123158187999296) (lf 1335443) (lf 1335443)) (lf 12483649698) (lf 5973401685) (lf 3252619)) (node (lf 10805715081) (lf 434217) (lf 140202833862815) (lf 3473749)) (node (lf 119307280507017) (lf 96718788228421268288176160) (lf 7047028777) (lf 1105972)) (node (lf 88521223381137) (lf 12249052440094493409292) (lf 8523800663) (lf 13892911144))) (node (node (node (lf 11074183301) (lf 116561655005256) (lf 11074183301) (lf 11074183301)) (lf 8781505959783715651750) (lf 123709622509721) (lf 3326223)) (node (lf 7748434236364146507923) (lf 1548349) (lf 123709890961569) (lf 3391845)) (node (lf 120409073885339) (lf 811075) (lf 17114718383) (lf 14362402902)) (node (lf 11208532131) (lf 1008921229322158224) (lf 8523833435) (lf 15435874348))) (node (node (node (lf 84122371432581) (lf 123159530176596) (lf 84122371432581) (lf 84122371432581)) (lf 3959873587) (lf 14967070931) (lf 3522869)) (node (lf 86321931657349) (lf 69823350956091) (lf 57731139264581) (lf 3309935)) (node (lf 103914654638229) (lf 116561454579844) (lf 974931) (lf 13087473688)) (node (lf 11275640964) (lf 51132995510293) (lf 69826438225983) (lf 102266795671606))) (node (node (lf 9887797121270329483268) (lf 100617327796375) (lf 15101305045) (lf 3211591)) (node (lf 100615985504407) (lf 140200686117023) (lf 135805726941383) (lf 3219847)) (node (lf 12819095703) (lf 119311039013063) (lf 1859795) (lf 109961632350236)) (node (lf 92919941079177) (lf 103367511432038939215151126) (lf 2105473) (lf 109963645616186)))) (node (node (node (node (lf 1089541) (lf 13422362691) (lf 1089541) (lf 1089541)) (lf 11068316686594672459788) (lf 5973401625) (lf 3350935)) (node (lf 14027071633) (lf 335897) (lf 140202699579551) (lf 3408215)) (node (lf 972865490711134356) (lf 141300197744801) (lf 15638012073) (lf 12483354682)) (node (lf 123705863938193) (lf 909391) (lf 17114783975) (lf 11275108392))) (node (node (node (lf 1105927) (lf 126457259802696) (lf 1105927) (lf 1105927)) (lf 35737416605713) (lf 119311307448473) (lf 3244315)) (node (lf 46731190509587) (lf 33539064504349) (lf 9445746397716005191840) (lf 3539301)) (node (lf 837756402579759250) (lf 1859779) (lf 1958065) (lf 1106020)) (node (lf 12013854883) (lf 5704933395) (lf 2089211) (lf 12885426228))) (node (node (node (lf 110512261111941) (lf 123159664394326) (lf 110512261111941) (lf 110512261111941)) (lf 12282388643) (lf 1810525) (lf 3440955)) (node (lf 702645114753925252) (lf 69823216705583) (lf 107598678058756990325784612) (lf 3391859)) (node (lf 8117414157133615939724) (lf 127008023060679) (lf 1007667) (lf 116558433779736)) (node (lf 127004935774371) (lf 102762974708232082422267924) (lf 115457138711704186097745982) (lf 109963377180726))) (node (node (lf 9961593105864873607174) (lf 135801968320663) (lf 1826911) (lf 3490121)) (node (lf 118208171532435) (lf 140200551866543) (lf 9076870068535266394278) (lf 3408255)) (node (lf 53328528793629) (lf 7969930299079227113608) (lf 958565) (lf 123155772080156)) (node (lf 128104984289445) (lf 122610110881943) (lf 8657838145) (lf 117660227125306)))) (node (node (node (node (lf 4630814725) (lf 15033172035) (lf 4630814725) (lf 4630814725)) (lf 7449600047) (lf 5973385241) (lf 3211529)) (node (lf 1543675923) (lf 94905178124558541550665754) (lf 9371950412022486253726) (lf 3539287)) (node (lf 1269787) (lf 1153027620231151776) (lf 13355992209000575549482) (lf 1105987)) (node (lf 123708011454617) (lf 1958095) (lf 16577781943) (lf 12214255660))) (node (node (node (lf 581639) (lf 15033172047) (lf 581639) (lf 581639)) (lf 12953460911) (lf 977398781112287384) (lf 3309863)) (node (lf 29139004465157) (lf 35738221912093) (lf 1859683) (lf 3457383)) (node (lf 15944730714125) (lf 55531042054213) (lf 2105521) (lf 85772107743256)) (node (lf 55528894275619) (lf 14430150867) (lf 17114816699) (lf 647220))) (node (node (node (lf 110512261243017) (lf 15033204832) (lf 110512261243017) (lf 110512261243017)) (lf 3557072917) (lf 53332555767885) (lf 3277119)) (node (lf 1237015) (lf 106115691405495) (lf 61029942616163) (lf 3375481)) (node (lf 6375596055) (lf 1646665) (lf 111830139851395718072385586) (lf 126454038577176)) (node (lf 100617059360931) (lf 119311307415701) (lf 140204310388927) (lf 117659958689846))) (node (node (lf 1302663) (lf 1107986125593821334) (lf 69825498701911) (lf 3342667)) (node (lf 7895918115861830975622) (lf 7084410014100092207262) (lf 9076870067985174806694) (lf 3539327)) (node (lf 53330676293661) (lf 8560262142083443753096) (lf 7852564533) (lf 11274649640)) (node (lf 1044928033423917192) (lf 8191327264458147414166) (lf 17249067233) (lf 139650460008506))))))
set_option maxRecDepth 524288 in
private def p2225677 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7a602281e890d726bc435449b873a126a1a5c33106950d36198834c899b0cdc266449f873a127a24cc39d093112761ce849c86bb0ccc1ae435986660d62299c39f0a650d6e199835a8bb30e742ec4895808622524e4c2eb0c020c8a301c2eb0c060c8a4b4c59d06ae13d2315c35712d10b6e31582da8c17182c000465b8cd2196a329c6f50ca5233604a88cc938f156c26949c581f209f236ac5070b5118de37a86d48c1b0004306863693871bcc36f49c180b217ac08e89bf805201d24dec5a101f609f24ddc56d0bcd112e22584470bcd26e600580430006010406d8114936f0a441478740936b03cc1ff49818fe626024d9c2eb050126c62818810836f06dc2ba43cd879a0f42202c4a306c20fb21ffc3ff0aca1012315c62b00ed255e2c28956935f106c2078856935b16242c587de93571fe43ff847f0fed26464c8838693530a0c4d3c2910e8d0d3e198834e934b14442958542879b15641e684d6934703b420049a187660f5247ac27d04f603bc47a499f83b209ea4cec02f01b5266e16685210ba525162c289449333037c1f7499785d20b9c042499585060a3c3c149938ad6178a4c8c33106660dd24c7c241118d263617d82fd0109262e079811a93130aa436f45eb80b2026a2f4c5eb0ac217a24c3c39f0732150a4c2c3b307e1260e121832293031c5c042497f848a25f602e820088f30ee423c83ec92f7017c100497981be0fc2310c6dd0c4125de2cb852b09e919fe2018405078a126a1c0c67f070125d62b283e092e711d41f149718f9a0a443b0496f88d21152465c27f04fa08a4465496d8766103419f83d712d71acc268496980be0dea264c4c7099221ea4b3c1d104fd259619f895492c70d4c2734961848621ca4afc4c109c504ee0b6813a92bb077413d495b8b521abc495495981f209fa4abc58b0fcd19ee33d838092ab130426849538ad615844a8c0f30805253e061894d88c225224a5c4d70ab20f5a4a4c419128d22ee19f88ba928f0cfc1e949458b0e21a24a1c0f304f924fe08581f8914b16dc415884b114919f60ea827a8c230e04308867c911b062c44646cd81e609fa34ac469127d0aa637a8694839f095416f82a88397072c00381ce8cbf066c12083228c5718ac366865e92830254042493f87820f9a49ec485078a0ff249dc0ef010924e61e083e0926f034c1f2493580aa0d241bd493385d61792477c5b711dd1dc63b8876d070d24c6123823f010924be1d58084844b02541128084925b03cc1ab8402925715dc26084d292530d7428a8358924f05ac09b45198a3213422ecc16d08a6126a2ebc3b307dd022e1b2808b06c515362ec854d0bad1b962d8829c8aa315442ab85d4845708ac11282008d1b1b9434648e1833e2382492c12b05e60aa2491c229040124861ab84068cf319e41c0491f8b3609f248ec2830fad246e14187de85f30bdc17c808492330a0c3e84917856a1e8a48ac5fb091616642f342b385661e72489c0d108ea0efc1f148e384aa04ac17988e291a7181c19242e185c2234a488c6070639243e23f85d4921b0a343b242bf857e1e72485c2f504f924260ec82f104f10af615f82bd0f39241e2b783e2920b11d4481c2c90b9124062bb87c891ff0aec15887a091fb0bb4177808491f708040d7820291f30b7c13e48f783aa09fa47ac1d9010908f611e82009123224413048ed91da1f0c2be87c891e712d425e8167034523c6297808491df14ac2f248ed8afe160442848eb8a2e1ef2474c3570b3a100a473c6b909cd239635c84d691c709f42b082a891c3182419248df864a059418e48dd83aa095c13f48db8982140c26b48d985d6166c2f248d7802a2356198833306f5222644484d691a70b8c04246b38d661b4c347487583b221d417388d18ace0a02467c1d504ae09e2466c2231197059404248c9847a021243ac2e704f118e611d81d90401187630e86388d5f21d435748c784760212462c6f10d5d230e1018201035e0732460c3c107c522fe1a7837a917b103c45dc3b307ad0f6e230841b07b5227621b811a8d17227434548b984861e8a45bc4370196046245ac8810dc1206e40d801491670e9c1be48b1874e12f2457c3c3015d22b621b837a8d631b9435847ed8fda1c5c00a48ab8c1212f2454c2430a85229e37986a2914b16e41c348a385aa1752313c0770702189c3778678914311c41f1489f88ea1722354c6ab0d51227637886a491370efc20146bd8dca1af244cc46102fe129a379c6f50de51b8e37286e2912f189436f489582d202b407e48938df21a6637286988c9f187432748918c321932447c0cb07860f8a446c19d01091b5636a855e91170624042462f84860624191461780ee185c31748858312066c0424879831a06840424691848a016410046198c321a420a2c87902891ae635686258dea1ae20a4c00100ee182c3778626828b179c44287bc80df05240a2806f02461894307c0010c1b183c30648898c96221e36986b2910b0a34141880505d61f5a333c61d0ccd220e17582f505952206378868a90ff140c41a487d80f601f417f487b80020e0430686dd0cf521e62cd87d705061ef243bc3ad048a150a43ac6f10dc11926378864890e7144c0ee820087a70f4c2a483da90e3116c23c84a690df21bc2098421106121be42b8415106521b620984230eb121ae4268413109d) (ReplayFast.packedGroup 6 0x1fd419f80c3146a1a4c347864f110e28dc13040db80b2047408d8271014e03cc0fc802f01b611bc25e84b70752127c1a68938948f1fcc38b82410476265c04280ef147e233c08b805303e61fb40558278948b0a3c3c2493b8b3e24ea521c2c10f41290602f843701e6046445b88cf01a61fb251fc0ef023528f608e8163023128ee0ee8201023a04640b188c8904b209437048ef8bf2165c4774a3980be0df251bc55b09ad28d606189a5867e22f247fc8ff0f6924be4d28a33125d26ee0c88324844b0bac2cd831f063a26ec112414986ae05222ffc5ff0bc528ce29585970bc605cc2f24a3193f20fb2517c12d08a928b644b84e8914f175445384a6945703441f44991838a1e821b1c4d113220d8a514c17102011a0e341868e940b11dc50249bb82c6059c4dd4a2785a6189a512c023005e07fa500c027006607fa352ca010d491016354840507a1288e06f8175023526ee4dd827c943b14ec2e4467f88060ff40b880a701f90ffe1ff84030cfe15cc0b989bc8d171a2c25349678492259a2d6c5ad143928861d983ec943f0efc1f04a1d8b5e189a50dc55909c5286606983e5004e046250bc46907c524de1a48936818b116422f80c4942b16e423485c8940322041ea46c18a42178a06ec4e30d821af434286f907da155450140d981b2001406e48c7942a28044cb8185118e0c7250ac19504820c9234bc8810d2d284e26886b38d660f424aac68f110e2552508c6850d81281650285e2941f15dc3fd4a0d8e6e0a2c34e41b5844e06d410648c9848a232247cc25511f1282e1d3837e94130f84503c3e300620d3249dc99704f609f40f1893a82931684079889a81c7095c12c833081c3038c0708148940b14842714a038b1e11fc2e849cb8b1e0aa437983ed1396174219dc41907a6274c19d86269403265c18f49ff876e0f5a4fec4c3121127ee26184d093f3156427349f78cf6131430749f58a2227ce2cf84cb03c213da4f8c2d50ba527be212882e923f0bac48f439187220e542514823865a0ca41e847359086208c39a862693db278c3a089eb85221e024f4c59b0bcd24862ce892093ab0c944ea831e93cf11dc2ea46f190761bc24f1c29713c527962e487258b721d54004872493c70a3c3a249e1936e1d12355c8450026002435549df8b12175a4eec5b90e6d1c963aa85b90e49276e2fc860510c5276619a83370ae90e361ea838d07ad27462d8848113a11a763c7869c8df71bec34184e293af0b3c2ea469d8012004c008869c93ab0ba449849d3876a11641ea49d185b217524e7c11f08ee1152378c0090de1273609182a28e5b202439649cb86a2148427a49af86ca135c4c8c8c50ce5261e347888709ad25fe35b84d6926b17242dc8826921f16c416788028e6f1f0439b49098382134a415c0a701fd209e3ed80130012004436c4825918a134a410c5b11005031605c80c510f5207616481589037174440cc89307d9200e2c7890e8fab130427347bb8a1a1e9619f894a8f1305ac0b984548edb11ec2408626846b08d403482168d570044355474f8f8217242dc87378026004400486d28e5b004c00880090dad1ca628d80770d9e0132392c01300221b6a378c0130de11c8610281488e3b05a405681008e1715ac1f140e9819603ac074811511b601640424705905a108442046f580b60eac04d425b80a2026a074c25b078603a409880ae89fb047408a842b020113e627c856309f904d609a83848de3004437740158e66005236dc7030db51b6638986d88daf1c6c36b46d38e1e1b4a377c72d10351b1e39786c68d8b1cec36246bf8e0a1afa355c7370d551a8639e86a08d3b1c2434e46878e161a1a33cc7250cf11bb62dc89348dbb0e6c48443878e520e1a330c0370cc10cce0238332864f1c7c193435d87360d721acc39b06b10d6e1cd835a86ab0e4c1958354870f1c841c3401380260e1a004c009070d00460088386802b208400a46db8e9e005236cc7d500291b5e40180148da71eec00a46c7903a0052362c82700291afe3b680148d57209400a46a19056005234ec78900291a1e3d280148cf3206400a46618e3a00521c2c38500290cce1998014864f0c9c00a4335866a0052198c33100290cde19b80148c2b198430a46418cc2190203bc6a100ed000635080008c471a8431143bd8dba0ef231ec6dd0c7918d636e86348cdb1bbc33c460b8dde182a319c6ef0c6519a6376866c814b19a405240218cd20082321c6690c8518c637886308cab1bc432a46858d561a7233bc6ab0ced186e369861a8d071b4c35f46758da619d2316c6f50c59157e36c855e8d031b6c2af46318dae157a28fc6c70a3d18b6362851e877b1a141de46298d0e0ef21c7c681071d186e341838e814b18c405240778c5a01da309c62900ed008630d80208003184c00046158c2a0002202c411080925b64c38990929715f44a544c9865e132246ac57d12d922fe46a88be87b715e41ed496f8a2e25fa49ac3c112dd24ae21b89349253140c4954909866624a246dc255121122f62bc88bc8a5315dc46d41d3807a074a073c03b01cd0ef619683bc8a4f0e5c294434786520d1a026c3970a4d00e601c804c86ab00fc1aa4225873e0892030c04100c1018e020806280cb010403243af87320eba07fc04301fd0406021810081fb010c07e41e7808a079a0f2c04503c9)) (q (ReplayFast.packedGroup 6 0x1c1642085f10e09251e54887c1128e181c1468808928f07142bf85bb09820e0c1cc839d073e140c26986b50c320a3440487eb150a090c28b884b105a2a342f88841150e1dc42e4845708de20ec061841d128d2a461628a8a951f0a3c3e043d98a260f62546c5770b0e071449488c50dc21c14146829110121d5416288e095172024544c28d0f811c1641687050da92a1e304819908e612e2542c2e50bfa17a2541c4730b912a065278a5f010929fe3e4850b0f0129f62cf81e104f529ee2c787c494a30a4c14787b6926b16ec44f418588d2209a096c12d030a0c5c5288934922315b44e34185825a1f6c389818512622442469c887125104b6096824711a5036e19f841d01b504b646987db0e2604b452889310c0e0c7c0b58157005201c2096c7130fb604b449888d2825b29440aa812d104d29e637185a894ef175410f85d08d9f01dc3674a73864a0c7c12388fc94a311b441349a3878e268a51dc059022903a600580e8925b168449649ab808a011c27c43d987360e7c27c433b87b20cea4c9c9ab132525062898a3a9037164c539432986522942133c58f12810386205826681b715f406d403b807603823b6c58f10350e561ca876c9437164c50d499180162642465ca45119524b6218892c84df159c13749658a0a25924e3c601138d290e2cd8a4292a316844a8490f8bea243a4efc40f13bd1fc62d087f0874b16841d249eb852e27aa36ec0470db90d76023835c86b7011c1ad4a6d909600245364a75888e127a341c4c10afa0ecc1a9840d067e139c34183d694e710341a983b30afa1304282833f09ae1ab435a82a90cee18641f8836507ae037c02480b10231040651e810092e703444b94a7186a620e2537c1c50f6129b6425801300221a82535c4c10a0a134a50dc2a90c4a286c1f84a6984822562533c33f07ad299616f825504f5298e06a80cd0da509be2b9826f080d298631c81d90476298401281fa86b3011c1ac4a6180fa018c31c49bd932e26f404240918122018c0ff4a5f84aa0764178827a94bb15cc1fe4a5b85220a243d94a59817a25323eac5050fa918b6104862c94af0d341f343a5878e03e42034181874a06042554a55874a12a24b1c5050982258a1b4c3a506d1294e13484e694a30cf41a0887a928311fc4a0855507d9293e13f816f04f529360b984068a6714cc2a1468187e21a143404a4b838a1e8a013c02703f1292634286b492cb15f44b24a47869a0f92522c043008a09fa521c1d905f609ea508ca1107e129060fd8025040119f612b867c93f327e41f8493383ba09fa056c0ad12651a960bf84610d4928de16a8820941f115c45349f78082011410049e985be0c724e3c2ed0a5e1792352c6a5094d26ce22b8175094d099e2c7847f05521bcc2eb82671005264612c8997132202124d5c39f073a178a4c9c08511fa0c8c0b385e6932303d413e496180be080a1ecc32d06520f624acc05d040525062fa8802926705a407f48d1890e16f42f348b184ae078413f48a9822e008c08d489b804e0d3a445c257066502460fd809103fd1fc612c895884f3234413c40dd86a6163c208847f01ba154c2ac881a8fd7181c454471782c2250238ac39b073a0e7c2cc8993080d1a4e15c829e8c07004c30140a9879202a422a4603802200241c3825d13b116be21988b081b70f5c2ac84d080cf0a343f48a4500ce17bc06d87f90be222943ff82430fe61c5c14182910f9e1d24175859b139224cc0cd869288b7231449440679486019a12fc45b08f6129a033ca45051a1fa4148874900ce162c2d787ce80cf291414687e905221d2406d87f900ce11843fa8a0f05061f3c301888b0b521bac370864f118a097c4c889c704c1097e06d87f908c6116c50787150fd61fc405a80bf04be226c478c4c313ed222e28485030fde222c3fe489b904a16a2140c2410476265c04280ef0501222e0ee87f30e2e145402f84370c720804120888b148d221607588b68fef23140e289288f4303cc2d0842b1135183612181dd0b3e21cc4b7805f132e0c8c14081630349019e522828d0fd20a0c14887cf0e9216bc03385090a061fbc3fe805f12c116be2c185870b1216143fe87f70ffe077407989b280cf0a343f48a4501b61fe414187cf05221d243018a0f0fe61c5c2d486df0dd61b8437482a90de6193c30e88810d52019c2d780f30b4221d4467827d04b21fb402988850f4116be14687e9148a036c3fc82830f9e0a443a48603141e16a436f82a90de61bac327861d0dc2220437486a900ce16bc0ba84a708ee26ac2fe85b713d116be14687e9148a036c3fc82830f9e0a443a48603141e16a436f82a90de61bac327861d0dc2220437486a900ce090c14687e9028f181c19141278c0e197a033c28d0fd2291406d87f905061f3c14887490c06283c3f987170e2a1fac166899705d609040cd80590ffe1e843fb89ab1006129c2a884a30aaa16bc0bb83a107de17ac06f8067022a02c41308147037e0724051860d024d1e860798115023602c4218842b0fde25243fa46038fe61c5c20484210836104c3f787f50fee017c07986028d2718bc47846039482046c0cd899681b70a343f482910e920a0c3e78a45027a1e8406d84390d2614243f740db8c12067c3f98717148e180c191899705d2036a349c1c505820a443a48a0f085e10e421a87f70fde) (ReplayFast.packedGroup 6 0x203c40a85f10f6e15ec52a81dd0b3e1024184880d0cc61fa412685b1156a1bdc37e86f90d0a1b8c2d48501057e10dc40583b311fe18c41a884bf09f5198e54b8a54861307742cf80f30fe21eec4c642bf900a1424408408d811a08c614687c6811b295420485f7011a0a343e6876502fe0afc54b87b50b620b3c47787c508fe243c45386ff08c2199c3e1830f086e08c41ac851313ee2a62046c5f714aa07742cf8409051a1f3447787c508fe0c2404688ef0f8a17dc0ee859f081210ec3e1805f0a2a2adc1008663046226643da82cf11260c3c06f817504fe1eec08a8259155f033c369499983ba167c12a8a45149e2232477c1dd0b3e03cc3f887bb11de1b4a046c5f703ba167c2048aaf0f8a11fc0468309886e1ef43e485770a1216a436f82a90de6243c55a87b50aaa26643aa408d955e1f1423f82af0bee07742cf840908761f0c02f851504022adc3518309094e115c15882550eaa29ec52283830212023255bc47f05521bcc4ef890f01be1d543da4ab588fe07742cf88030ba20b34290827b0ae21b7254bc1dd0b3e09543aa8a45152d2abe0ee859f01e61d541584a5583861edc510c28f0f0d25260be8a5491ff11fc51041c3851a0a4c3c040c5867e231444081c3018922c614686d28f77167c45843cd8b720022062c4d705661eec26184c501890ace19f88c511020f344a442b191fe0ac4159489388fe208444985d6955b0d6454cc1dd0b3e144c27d857104fe2a5e5278a96880b0ecc37b86fd11021a142024a7b821a29ea549c0c9019e1b1a546c1b5054d29ee0c7882c8bb30f1c07c80af0bb20e92539c4cb15250096012803306f1233624b8a7b0f99125e4668a730b0e162c3f282910ebe03cc4a28583151a0bac13e89310ada2a6443a85fd092d2a662c388cd0b161f94148875f14e603cc5468583128a0bac13e82570ada09e44e381e6951b23342c3828d102523de079842b0f420d6c02f88b70232034c44588f70d8926b61b2808b0071255e28984f8919b255c2c58583119a2a344d644978cbe125c2f34a8d8a5617e454f8826931b1b5c477c003151923364ab85b7131a2ab44ab8583119a03cc47782fd155e07743f8827f04ae0a3436b800315312ace0e287ac956303cc21587a114320cca557c957119a0a3c2c1852b0bf22a7c34e48cd851e255c2c488cd0f252ab64ab85b705220a344c6874a91df23bc4ab4a9d8012004c54e4aa98922265a4abc5890b0a0a442c189570ec221741478aa90f352aae1468814955303cc39e81dd0a262a2c5544aa78a262a2c5534aa98fe209fc12b86a0954f0ffc445827e954b077413c4497892e0212551c1dd05020802550c19b0312021247cc0f311f12a7e2de84910bc5244e2158912953b004436d4a9b831e021254cc05315292a5e0878a95911a21ca298c5310db928ae23a8a2a9527078427d4a91948a211441e41a780fa069a027c04f02392a3e02d80848cd7063c08e466986aa19a43354a8d8a262a2e02981dd04f209fc5198a2510920452544c05311520464424802f03f12a1e4b78084950b032436b45ff8b6e17fa4f7c41f13dd1b7627f86dd09ed2a06289852b09f108962fe85b70449231e16488c694e7161c2c4885a946715c40ee84fb1482222a4d5c3e306d60f9a0fec1cd03f92336289852b135626b40ee85b70bf223bc27c8a3305f60d6444688cc93ab0764042488b84b2222a4dec0090022004c363490388e6240a4cbc0110012004c00a450f8a1e142c41a4991870e263e008801306612636300852b11b1251e008801300121b12485c2551215250e05380d692830d241f4493b802619e249ac043008e100a112c22511b124c6021804504f124be0e882cd04f123f629584f687070e0c54048f58706263a473c38314e51c5e1c1871685030e0c14046038706180a470c3831321234e1c189bc918f0e0c463460d87061832466c383125d0ffe1c183fe91970e0c4a048c9870624ea446c383119121e61c189d480130e0c004401187060042074c38301d1004e1c1801290970e0c4cb484987062332422c38313190be61c182f890830e0c47e483d870623d2416c383119520261c189308fe70e0c44647db870621e2170c38305c102161c180848f830b1c49a445187c200c41f1409981260264100415988a215d2046c08d02b11eae01883768717129c1c584a88ee311d423487708f1f037c3aac25504fd1c562d0825512851c1606183d48abf0d4c1f6431b83220c6a1ecc0df07e50e7e075827e873b16844a14383951e0e0a1cdc8c512c90e66260835311ce25921c1c78f0706181c5454383870607443d5839b07320e741cf8a891012090c2a188450a02144c28b8577109220b426089470b0e1fcc3e081c5049a24a435688870c4a139c1a98283052220f43ed875501e6168438a840710960ec42d8855e87071eac1ec884907061aac4a387049077234c325470595161fcc1ec884909820e6c1c18399073e181c3f582430a02145c41685870aee1c1415782c90b8e170c3b887c1049a071426986ad0d6e231432786e104c20a4414180b101861d543ed883b11b21e84425883d0b62105431b85a9076217c41f1843510811c162bb858709822a1445287c1038a134c46286e105221d544708704950b1f042bb858709820e7c0e284d3118a1b8414182910fb61d5446c88e11096))) (q (q (ReplayFast.packedGroup 6 0x43e283887e811b29540468409021e1edc409857b0be21c6c095847708fe20342d080f3085610c446e880b06b6201420383a50a0e15cc1d883350b520c1c370876b110214fa095c10f0be21edc2bd808d1026102409580df01e6203419d880b086e0604402433b901a10244ef82a90dbe2622095c10f0be21edc2bd808d10261024095876b0676203436a880b086e2014283835302f216a436f83ed855218941f685550ab2175449784e68dab20342f8857b0812118406183b307aa22043708988867710ac19d880a8257043c38d85f10f6e15ec046881314aa102436a880b085610dc095880d100a1fa4283835302f220842d482cd0dbe09e4154862503a228c236ac10f0be21edc2bd808d1026295420483cb0676203421d805f13121b7c379853b059a233c13c81d90da926264d885a88dab1c6c38286d701921b5229dc05f0e3620843f488db058e145c38288e3111a230a19dc5f10af602344098719100e295420485a10862237440285070b521b7c37086e90de62204354853b059a1c54498827904fa1fa40ec82590b62274416b86d70ba2148c382876b08c2030c4a4833a8e0b014c06786d593ae04540c180848a770234218835b0b42295420485d506c216c43f4853b0ed614fe23087048a77168412a8a4511b61c54179808511ba275c1838a84825703444eb88db02560bcc04241818a0e0d4c2d4898907e505e62838353030104ae12a89d704f21a9413e812b0ac206d4156410f82f217d452a808d0812275406f804301e603ac0778109021a043c29d84370f862134429857b08fe11ec36f82a90de60fbc48785550fea175412a82cd0a2e2234101820111f609dc377883d00561bd229dc409087614fc29d89f70daa279a4fbc57b1201279e51387ec8a7f1b5452687ec8a7711d42dd82c7113e055429f853b025e002446149d582f2275421b873493ab05e44f3847f13aa26624f3c1790bea2954046840914f215142a4857b0e1a1ee43df87cb0f7a1f0c283842b0f8a27dc1a980dd13ce06041f685230a4a1d942ea82a902fe0b4c351838b04be25243134a79811a29e43f649e781a2275c4f34a7982f2102453c89d5144f0a34133c5f50e1a1ee43df87bd0eca1f141a9850702fe06042d480dd0dbe1ba4291852505521aa4133847912920e2c5134a7982f2295420489d5087603444eb89e7149b0a344fbc5f50f7a1ed43e283530a0e060448749e791b616ec163889f11c6021429f853b13ed275e02c818f022927562158735851a1f0a359c18315350c1e06786b282f30c1c06f857902f210c42fa808d08121fb423d86df0552199c4cc46d588fe266223dc5a90a060f5e14687c8860f15e40bc8431011a10241eb89990fda11ec183899908fe1fb42bc85f5051a1d9423084a70d4e1b8c274c5a909c3140c3e4447b88f605fc486447b8bea0ecc23f84e108f50f5e04687ed0af205e421885f508120f5c14687b50f8a1f24487850314f21be21ebca550af205e402f84e9022a033c06483d711b60b1c47186d5058e15842b3827315191b5614686d3001a2a1a274c3d714aa15e40bc805f031e060c35282730bb2145c27445d991b60214263c00b0006003445843d78af205e421885f514aa023420484c704aa0f5c4cc87ed08fe0ecc486817f051a118425387b5059e13821ebc25704b2295402f85d907ae04522ecca5500be063c0c186a50a2e1762352c93113aa09e22ecc25504d613a618082230401131e218805f0bea102413f81d5098e26643f6847f076613a408a80b10a9b1a9448644e98bea09f4166847f076613840ba847b88f6129a270c6a30d4e0aa437986e307da153427085a8898f29ec08a80c907af033c4584179879610ec07985a1011a295420486d502f202c4263825507ae0b3c1c844c78796023452a86d502f202c421d80f30b42102413e82cd07af0d6c3f689a10bea141c2d486df0dc21bcc440836107aa0f5c230833f0ef10d861d8855513ce101a0bcc08d14aa1b541e5843b01e616841ad840906c215cc12c825704aa101c23b817908f71184486436194aa0f2c21d80f30b4209fc0ea81d1011a0d6c2ec86d5081222c4029811502ea20b404387ed134217d428385a90dbe1b84374862511022314354836108c225943bc4361894e12ac23b847b09020e8c20383b107a20d8419f84e709d2131c29287348dab0f2c21d80f30daa032406789d704ae22c24ebc5a104fe075445846d5879610ec07985a106b61024359857304b2095c12a840708ee1fb436a89a1851a1ef23f6c28d0f951b562fa85070b521b7c37986d50fda229e2d889d68dab17d40018053022a063c0c1808503b209e416685d50b620e4614687b482f317d436a81790cf20e443f746d58bea1ff41c886c482f317d40bc86d48723014c2d882cf022a05d445341798bea1b8437488810d52208c253839102ea045402986610fda0b3c0bc46b381e61684522827d04fe29ec2ec81d5045204540298059066a293404245ad89820cfc35984d683031bf437c86850dc60fb42a485a882f31ba435481810dbe1bcc25384a30baa15340bc83a30a4a16b24ccc28d0f89089e1788279044e0a9a4c6c041151d23be2368154912708b436e478f8aee142c2d4466788fe277a331c46101862682184c80d08fe07742cf82a90de62ad42aa85b107de1e3c3f4408d811a) (ReplayFast.packedGroup 6 0x254c45388dd078e2764492827e83030aa40c0495f8af2141c20e85a90dbe0aa414688ef10de10bc4cc818187660d4c0c0898501be25743e445cd885e2ab20c0c5530c4a17340c0495d8c4a13043ea89670c6d24960ec87f31151241e0648aae8b9f10e402f85ce868711941a183d0916706ec49445cd8b9a138a3d5c35d0b9f145c459447b883a16a21d4c3b3081a157a19dc6bb118a1342167c2d1059e0a343d942cf91de0a341678391059a09540e18715075209ec2cf835d04f2037c4cc83cb11da21bc3e5840f0b9e1ef421c805f08f61b84462833b03760e9c1bb83390a521f2219dc1c300be09e407789310675173e169850706a6173c2d48a1b0dbd0ea616682cf0722070c38a8999126221bc0e881d503ba07641ae83a9051a1eaa341c5050d051eae1e588ed0f961ef4207890687531fcc0e1843900be28fc08e811b010a029c1d487ab1161241e169850706a6173c51685a891df0a343a248978b52225c4b148bf8766103c1ea48bb8b3e2572449c0230062282a437c5cb060a21ac02a82950e8903e61e380f90801086e10d84e490d70a3402a86a785221d2a346c3bd0c6d129e2dd82c7094d050e034814287a70d0c1e9466b8d5a134231dc3530a0a130431886810d76294a2fac3c1142d146628485188bb30a3414287b28a77281c50f44db8a06257a159c41b0af21424159405589b61edc14280548173160405c89fe89b70a0c02a412f858e04ba02ac0550f660a343e844d589aa151c26d44a98d120f42062c4190189129e2e4846d0de10ffe45f803306f50f662b38a5c873711a44cb438b805a0d32097c12f11dd0c261cd86e084ef291c01983e484632aac3e641a79036219a02ac0550f9a015455540dd8afa22ea02ac0550461023645b80d30665015652a808d01ba1c6c3db85f10af601542cf85d9101a11fc20983090dbe16a415f805f034e1dac253880b04ee0f620d3c59f0e36069c13bc0ef152901563db857b0be21c6c52a808d102601541ae880d08fe104c169880500be09dc3b583ff0aca129c40589370952017c38d811b116e1b5c46781650715129e209857b08c2198c344868d05521a9c4ef8a23094d0ffe2f8857b08fe104c16988050e36204428185a90dc22204331880b09520f6602f88dd023222dc06986d684ef17c43db857b08fe104c169880500be1c6c1ec856512e6202c1ff80df01de09dc2eb82a90dbe16a4280845a87ff17c43db857b08fe104c169880500be262408d86df031e060c37986a5059a14ea1ecc05f034e204406f85030b521b7c15489df07de202c1d8897285a7141c1a982d2834f29e446e8119019e1b5a02ac813011a16841ff8055034e0d6a133c4a7025704ac2d441a78b4203cc046805f0236069c0e883ff06a223743db857b04ce2044546880a81bb18ec06e808d14aa167c53d85d90bea0f644cc847f08260a343b2817f0cd615cc12c825704aa1b4c3da84510b620b3c507466b83ba167c13f8a4f04f603ac335805300b21b4c04284cb112519ae2cf81dd149e2a521ecc08d14aa167c53d85d903ba17d44cc847f051a1f0c3b28ab70d460f6231dc08d14aa03742cf8a7b0bb207742cf863b01a211d44b989070ae61b74527827b045a021402c866a8c7707742cf85f511da21ac14687c50f862adc36f85a90f9214243de805f152a060c51f45d983ba167c0798aa680ab01540648a84895303ac077838b80be18ea06ec3d7071621bc2d0835d0bea295404685770bb211fc209828d0f961d9406e850302fe017c254463b8a2e22344958a968bb321bc2d08998871721bc2b2808d12e60f5c1c588ed0b4217d4435828d0f96140c2d486df0de6275452a805f0ac2159c16385d9124a010c13b863a871716842fa838a8bb32954046811b031e15842b382c7124a1762437c5f514aa02341eb886f00be2934547835d051a1f2c3e287650aee140c23f841302fe12a62d486e90d5212a41d0851706f928c628b8a30952f23ec46b4a8f949a2954437805f07ae17d404680f307fe237408d835104ce23b40d381d1051a1f2c3e18a8d8982140c20d84e7112e16a20d3c755034e09e2526ca5510de017c1eb8a7b011a29e45428a4d01a211d451583e30e160d242b983c1150f004c4ec4a4d80be29e42fa88ed051a1f2c3e287c310d6140c23f85a90dbe0aa455b89df03aa076406f87050da521be2fa83d7011a0d6c1ff838b851a1f2c3de87c510de15dc281835308fe0b4e52685a884cf03cc1df88b71561037623f85f50e1a1ee43df87cb0f7a1d94437850706a605e40bf826701ba06042a285230a4a1a8c2ea894905a60e2a542c0f300aa0ffc46e80cf066529ee021804500fe02044988755060129e607580c9023129360c086de87b3102c44c418185520f640c04a3187560df2513c7cb0b02214a1ffc0f307fd279e1f183c10e5927563da890f0f8921c61e8833f0f910e2e1c588710c4d01562d080f307fe26c408c835b00aa222a4d8c5a101e6046408b808f105924be26087c8914f16842b9825508021ed423b88a690ff15cc4458950811b02343e6808d1555027e1dd809f07e11b5628b888d11f518ee28b845a8c170a343e6453f81921b1222dc88d0401069e0b281a70601028e051887a87db116c370408d811a08c6118880e867722340fc43078c1618ec0e941818de60fb2095c6a90dd1)) (q (ReplayFast.packedGroup 6 0x21942bf88b9040623ec1008271022a02c401782610d8a19340658619129e214a026c7ed10261cec18d8869009a1cec3f688130486017c28b86391542051a29fc02b03990c6e12186011392166c32f8aa1122218aa026c865106e142421082c30ef61fb440982430f9615fc24b85f10b521b7c37586e10dd2194c379864311021aa44a7885311ee216c23f8949009a1ff43038239858a27a2026c1eb0f9621943f68497108e1ce412682b70b62274410c8a030c2e01dc36886450f5e013411c81c504120842161c7ed1026090c3e588650afe125c0c882c313921ff443485b10a7e140428b85f106b620dc21085a90dbe1bcc18d87cb092e0b3417388030baa216c23b85a101e60e9446e88a08a7f1fb440982430e7627c431c88fb040228b4425827111361c1429f4a2d8fda204c121831a93e31fb440982430e760164425831b85920c6a161c2c305be0c6a4c7c3bf08560f8a4c3c24d0545251e3e587af038a2192451c5b1114524f6233894689030c9418f82e911e9060614a818085b30b6424048a18e0a1b1240ec0eb04b2275c315434781a2207200ec01d068d07fe02f851503fd023602f842b0b4203cc3d088dd011a046240cc497078a0ff449e849100a904ee229813a805b00b41a747f3892e09342d886368fb7144c49d88ba88070f1c07684028e7b0c9418e819b05c1136626c85db0ab22062390c5b1053e1b9409081230e411bee42583228d73242c35c8a6a89b31bec2ed414f8692263a04ac46f0866031404a85f4818b0e1c009800900220cc419a83e0812b02c421988a508de18142e483a7097a031415784b502ce0f0424383e10e7a219c3d88339029e1f9c3e6857f038a092c130864b110e136426a84c10a0221a4285879b111a150c29687db0fe602520a7c43308de0f044528605074e12d4243873d08a2172425e80c50f9a053c147879a829f10cc302846f074e12f425a81670a2e2234461812900be073400780d6818b053c45085f50ae615940624941859211d444f856b0b7225041f348f38b6227c21fac3f506b122e60dd81c51172080a449c9871349222652588778afe222413045518756150a0fec33909a902561d388930c0a11bc06b85af11e615440078095011e21dc27881fc82bb0b6414f815d0ba917fe24385fe8d5f1abc26a4a2588d22a72511c59b04f625bc42246a78d4e1eda10cc2d7053a08642e948fd8a26165c47e49778a2625da080c101023114c60ed8530943f058c07f4a17942e1e1c14b874a942f0a5414987408ff714a43fd45bd8b7a1152505c19d15420152503c58906a6141c27346cf872e1b3c293432b86560cb41f849ff83ba22ec2b884fa93ab15b42f649c584b227124ccc1dd150126460e28a6a879f1254517432f88be11641e7832e92d70cfc4b549899092023c100497f874a04da1e9c45f07a51f3e125824d0f9d0bfe0b282fe80bb01741bc49158bce245455445c188ee17e42f340c5870e004406245bf8b7e1704536432f865e135a4bcc251040e1b924b3c5770a1210542d449638f960d5c3e2495f8a2e150a4aec00b00061b6a4acc735030316140c0495787361722492c45113220f822a8c3a7124a23ca240c5b1024212042a88692928300241a6493388d21cda44ac407112a1152435c49710d5077e0ef82788717034c4a0415380660cc206ac38b02a5013e069804e819b033406a86da807f00fc01e84e691ff190436848f98b3e24ca062c009150d02ee2be80c4804302ec01045ad8a0a16b2478c59f154505e620a81788f83167c3e0438384aa0e0a1ccc5930731198e20586628c77102c47f462b8b362a422a7c5150c5514362d088f88823164c31d40c58a1a0312010c34100411016208840486c3153c1b045ad8afa16b20bcc59302f10cbe19788f092a7000c54447c180062a2a1c1ca4507050e6628283988a3315dc28c447b8af211ea253c7c1094d1c1600187048cc7160433148ff8b1e23fa113c255044d24ee2b38a328c5710c431548f78b4223da341c5930d05239e30088e681eb096407a48bf8af222fa1d4c593075124de21b8936924b0174518490b8b26258a0a4c4290291229e12b8a7c9137066c51d40f98b4203e21cdc46f07351b362cc8a9e8d1f166c48545d98b3e29ca2e7c04301f602122e6c5a10d9903761d9857d01ba1a241a982a912f2257228fc011001224ea035c3750097226c1be402180d6071c025802112fd116e347888712c904a628b888d072207640fd40f581ea04a405743918a2e22344ac80848123289404841818be60602167c2090a46147a107c20f045d06062ec82cf10de23bc0e1828d0e1e06040ee83910f7a10e428a805f04021734077805f08b51736552884902350e460ee828d0e1e17341c880f30fe22a943dd8a890da50e462e6841d06be07742cf828d0e1e15e4437899906b21f24284847b0dbe1b8444080dd0162173c2d8839104aa297c1c187f30f57016408e45cf8de6174c29089568b9b0d7c146870f0b9a21ba0c0c28d038623bc43781810b420d743d585cf0f791eae14687cb0af2141c23d86e1118a25943e44181851a1c3c0e188ef10de06043de843900be1eac079811b031606743f986a5105a0764544887e8f57017c43784390f55060614687cb0e1e15e40e188ef10de0d7c20e850706b616a436f86f312be06044cc80f312a2) (q (ReplayFast.packedGroup 6 0x1f8218dc2eb063520264048607101d204e07782789013125c43789da83ff07740ff47fd8e0a1fb607780848fcb0abc559887689970adc13041e183c2132c4cd827a8fb70d4c2c98985149225923e5c57f132113662d882d70a4a13623e0c2a90c4a27e2240c2410bd5000e00184808f77000c46347998006211a086c0030219191600186448637000c18d477b8006282a0a7c003029d1ace00186b28e7b000c51141538006054a39dc0030e791cce00189888dab000c36a439180060e42094c00302511676001859c844b000c112472f80062a82296c0030a5913fe00184fe8e4f000c47a47218006239a38bc0030e2d0a0600182808e3f000c469471b8006264a279c00309e513be00184ee81c7000c07144eb800613aa389c00311191c3e00189d88e13000c43c4135800604d2198c00306610cde0018336870b000c1c247038006235a19ac00306691bfe001884a8df7000c42446dd8006211217cc00305f11b4600188408d8b000c41e46bf80062022170c00305c1021600180848d0f0ae4390465b90fe03cc454412d8fa204b43b342e388520ff202ac003052a1b6c18283850b96161402a82e3094210d41cd80c480bb145c1d5805c8c2f0a6c0f481dd00f1137629782ed0bd1057626e815c809b25dc02645318a6201320ffc1ff009918363ed804c8bff23f402645d993fe01322d7c999009914ce26e85328b4723e4026459f917601322ceca99009905260a4804c8b2f1eec026454f92760132296ca95009914ae26e89448a3b2a9402645158bb20132289c54f009914463e0804c89ff23c402644fb8dba013227cc8a7009913de490804c89eb24b402644f38c1a0132278c969009913be465804c89db272c02644eb91920132266c9f50099132e4f9804c898f23a402641e383c601320edc1db009911be278804c83af075c02641e183c201321abc35700990f76296804c871b13ac0264387899601320eec1dd00990d76279804c86b7165c02642c38b3a013214dc51300990a2e28a804c83d3167c02641e78a2201320d5c4dd03cd053626e81e8814713fc026408189f2013203fc4f7009901e627d804c808f13d402640458a560132021c4ef00990106276804c806f1374266401f89ba0d7200ac4dd06b50036439804c801713742d1400380060a0c38740038e260204161829b0016166c03f8003060224c2001c70f008a01040068003051e1c24121803680171c4c00680030016131c0a682c30e1e0034001800b002a0ad43434015858616c426380790e26007c3038043008a09e413f856d0e1e125c0238041001a000c14887030f421cbc30b828f0e12005408a811b07ba17241888037839a07e200ac2cd001a000c0058175033e0c4c00a85c908fe283a00fc713008a0034001804300161bbc13f8573003e102449a840f0e5d007e387800d003e0a444ae401f8e26010c0228079098e0b0c13c827f0ae615b4166800d0016000c377870f006e1afc4dc80c3033e0c4c00f40378082010c1648191022a02c400f86091505007e2c085b1049a125c38f8727006e0034001800b002a0a2c39783b308fe200c37f86f70dfa193c32d88810c621a1413086e5053e274c45e838d0356277c00f851d01450a2e2e5807f008e010c203849b088e025630385c880f30034001800b00f2005404a85f70dad0256006800300161c4c0a6800d0016000c03c85f1002901e637d870f001a002c00187130bde025436886d7052a1c0c35082c3053601e41c3862b05161c221c3c6c5001615cc1c38467090e17fc2de89270a6a064c25c4095812a17bc2f9871b08de1c0c0cf8903137111be148870e812b1c4c00680030016025400a85f70be21c6c0a6c6a105d624c204ac5ef05860a6c0068003001611bc2d786d70be61a8445280950b920d341c38695090e23441e085bd029a249a2d7c46f0bde1c4c02280430e1e09fc13c856d0ae6172418985af14120a4421a87028df716e41c346d1801a000c00586a105d61b1646883868c2f010402184090826046c0cf873285871c4c03f80790102260416182df098f00340058003098e1b5a171c1810ddd0b0e4988712809b0134430893d05c6013443087ed10260b0c0cf88ab0c121f2c39d83ad0c2e0a0c37d87e48c2f1fb440987cb04861b42171c77b05c61b143cc42e38fda204c02688610c120b0c3f68813055e0134430819f0f961cec192831f11ea0b8c30b477b809a218416187cb051e1e6414187e5086a289c429842f10b610e441b87ed1026067c39d860910d21ff412688c70ef6030c4a382610c9a186451a886490d30b1439e831f04820b82423c05f01e61ce443a8aa08f5f166c2db82eb0bfa179a3afc2df04aa0a9a086caa1021a21d239cc43113151ca62fe88d8809b1f2c02686d1851e1e62362c28f0f95191618f8325048e0b8230bc7fd056a1eba026c7cb009a0a0c3f2453f859226ea026c04d05871d7c14887ca82bb0eac03e85170a6501363f6881304861f2c24b873b009a0bac42582e705d2282c02c815d106e145c53486f50daa14fa0aec7ed10260134175886905be1ff42d882c30ef61f2c15b824d0e76212c04382cd10ca15fc24b88470e72185c28085f1084216a436f86530de60a7410c815d0e52174a30bc2c30ef61f2c3f68813009a0b7c3fe82b7049a1cec4258059092e0bac1738a0b0486) (ReplayFast.packedGroup 6 0x76143801d05061e0200ec01d05a20e2414187b68713007416682d105aa0a2414383890e760a0c3da440582aa00a40ab43898e961d243a082c506ab181c422426581c21ed2080c7850e921fa43b482430c0e14fa070c7450f021cec3db401d8506240400e8289050e0a0c14284130be21d143c087b71196162c274401d850617c42c588c905060a1414382890e8a1e043db801d0b6222ea00ec28306be162c2f88413120204043dc83b308fe200c07086f70dfa1a2435186df0d0a16a44ef863b04ca0d54318866f003a116422f866d09861f2200ec3b3080a19a41ea83d10946133c1c4801c8203162c1428283050e0a242f882630f861d143c087b70df20404464c7bd11920a1414187b7050e1e0414487450be2232e36f86f3146e22ee39d87b482030fac02f84370202034c36981d70f511be614282830f6e0a1c3c082890e8a162c23f84130be20f0c06588bb058a1ed451b86fd0df21aa437188cb0f7a10dc46389b307c5232e2f888c992ce1f2245dc283050a1edc45d8094918f017c21b811c812b277404a48bb88d2004245cc609033e0c8a435c24310d6182418e486b8c1221aa455c4210b511c7e1d38193087212f230ac0370ae913162d086ff133e1c7a259c6090965006e44088c50035119628b83a706fd117639c80f3097620b211ec4bb0109036e0ed823c80371074284833f0afa134406d84d513f61564262801b016e0f4430a845d08ca0e02453c0df0fb5228e07580c913ae03d404248a1819e0324350488d81de04520cbc1970109099e2838266868b0d14313487b8a6a17a243cc24502b921ce28b824312d9099e23b848b0bee10840bf826690df10542f8847f05a50d060e3834109ad21ae37f81a1000521a60918125109d2196297808487fb122c1fe4863885a12d2430c18d034202122e8c9c30ba1217e14a895890b70e9c1be4857875a0a9a259c3ad096620f2429c5991229196e23386f080b703cc0cf811b0cb6016c37f839c9083114c24d404b874e079c2168357009621023fbc609034206343fb44ff890a1f6226cc35b09fd0b8e16183bf05c50e4e1c984d88d0f0e4c343432f87260cba427c39310f50b6e1c982da86530e4c194403b872600ea313c3930c4d18461c986108cdb0e4c336438187260e0203bc39300ed19ee1c9867a8c270e4c30944c987261322425c76701861f72424c72d0022004c0048054908f04f406b47318e621c220acc44f02b12116121831c90870634042484186ae10b41ba453b877e14ea41fc3ad0da10b8e1ab82e2906712dc04b84b4903f0cfc2be8362901f0e6c25a83a70a6a28242b285e2900f1a541f2849908691efe2208a0887270e4c3df47f98916178a3bdc77b12ad1fde04286bf07ba150a2c6c439033e12f226cc2b9106503762c980dc85a7163416943078b26136210cc5b1043102ee1c980ba807b00f418347d9886621022afc5930abd0d1e0c883468f53145c3fc471788621c5a240c19b090116462c888f28f1b1644451477b88661e3226ec60109b912ee03e877a871710dc1c544a18c0e1ea221dc4a1087510f6250843c834b12840d24441894211021d7c4a1075d126e250849a8933128424c449d89421272153c4bb054d12e625c82a6896f12dc15344b5896a0a9a25ec4bd054d06760ce82a6834306841534187830e0a9a0c5c18b054d06360c682a6890b1214153446788ce0a9a257c4af054d067e0cf82a6884f109c153442f885e0a9a216c42d054d10e621c82a6896712cc15343ad875a0a9a256c4ad054d12c625882a6874f0e9c153448d891a0a9a247c48f054d122624482a6890f121c153448b89160a9a238c471054d064e0c982a6832f065c153447388e60a9a21ac435054d181630282a68bf717ec153419983320a9a304c609054d10ce21982a68f5317e4302886a8e770b1430382430e751e362b585b910811d4e161835700f10e4e147878d07260a44141828d0ea61f6411c880687270e4c260884287271ea44218503092e0e4c3fb86ba8ff3090c4bd4397882a157a1c9c393072e138a3f0c291051a1d2a3e3c00f000e035a3d6c72f03b224fc43a467f85860d5c33f47ab8a2e25821cfc259073d1e560cd87aa8eef16bc296805f06b11d6e0ee824312de1bfc3064731908a062435f471786ae100a27fc0450bc513ce14d8080898f10a426342a78f8e13cc146880f132e0a0c148828f0fc21d6c3ca885f0f5a071423485b90af61cc440f883f0c0e090c18d85c9120a0a9c0e78863055e1ddc3fc823912521ab435b86530c9e098405880bf0bea043419182cd0dfe021c419423984860a6c27f41cf8b760b1411c82df039e0c7c11d871690830e6c492483782a6009a419c9790d0d20262b285730e5e066c17386c48fcb1cbc08d408d811a00543d044f389e60a3440744f3852213ca07ec0fd02de058c19042a7849209343fc85bb058a0b7c15381cf000627a4110871689e720243ad828f0f2a213c121853f106e0a0c3f084f30fca197c31783230c1a1a94042810d01e6042c0ec88570c7207e428b81bb10be206c41947e58486211442087f9049a14fc3bb80c30dfe0164006815d1066217c260833f0fc92116384831d05ce1cba420c2c50e7513ce121850109e620cc28384ff89fe183402c86fe89e7090c02f84f30c720574397883d8dfe0c8a41bc31b0506))))) (q (q (q (ReplayFast.packedGroup 6 0xc8c2f7823901e6007c0ea80eb02a6037c0f881d106f619bc01786c70a9219e2015c02b04b504960ad88b8813b07cc001802f03da07c44614039807218e439781af024e0814377809d04b203ac47687c303e6046c48f80b101921dcc092827304f1049642a84090e5608e42c3800303760b3437f82df010e1fd412681ef0b620adc32386490ca61bcc370829f024a04840a885f11042174c10c85a909be1a343094273800607b40a342058072049c31c872f000608e4019802f005607cc33780ef01e61c9c042801f0402096c138865f0962056e02e843a824f06bc31c800302b600bc0f980ef0e4e02141008271024d06be00181af11f61c9c0d9c2e91025056e121815b036610d410081d1040a08e404686c70cf207dc2a480df03e61b4c2bd831b0c7507de2f882748367056c1028239011a18e4397823b147e037c393808511f6080433c86c703a209c42a485ef0cbd056e11c808d003e081431c872f086e24ac51f87030e4e23ea01cc5170071013e4fb86eb0dc2193c46285290ff61f240f787788073000c0f881f70472013c01c815b11da06cc017802b03e60c6c0798855109a21bc0cf88b9023a1bfc25985ea8367000c47681f103ee08e437781b30b9a213418d885510de22e430486ff0f760eb403a848082b708e412c80eb0fe223b443a8279123e21343978855023621bc0a84039809e081401c827302b609d618d86a082b708e400a87a104ea14040d4831b0f62219c3e686070e620abc13b815b0ffd09de00181f103ee0b7c53288cf064615940868105148d056e11c8587000606ec182826303d6056c356892882b7093426083530ca6189448584e3043a074c31e865d0d96149c2d98209053a261c0ad82dc84eb0c6c42e4273847200543d0804f0a02161c00181bb04e61f142bd88590c0e1eec13a84210be2256a13ac43504ed09ce13a843504e6034413b42b5833e22e430488570dfd09de0cf800303ee22e437f83ad138109d611c89f710dd00e611c80150f42013c001802f13ee07cc18d827300721f1443787cc807308e400a842101be000c18d802f0f4209d442e8607007220240868276807308e418d800310ce13041a987b1105227dc015801703ee14042c3810303d61cc419182af059a1bfc16f808704b61ffc1d0824d056a0d1401c85b304120a743e588870cb100e61a9867b0cda1884364803906ce19c43e08a1b043a149a1a2c33d06c50ad62da83b90d0109d611c800313ee00543d085010b0e06ec2f8886f11560fb442c4273833e10d408e404f905e013c3de420581d6032c0f9404f8472000c0fb8835009e159410281f304ee09d40868146840b15ec0dd80b101a21dbc39d87ef107607ba027c239063620e441a84c10af600543d08831102e1c8c00181f10a02161c0dd8a650fde09342d8839f04e6013c33c81a90cfa1e9c16686ff056a021c30387bb0ede0a043ca80b110ee098432386530fe61b94349868707720824102812106890a0620484350be21a8a027c00303e229943f7824d04720c6c41c80150f4220c440b872303ee005c01787a7079a181c48287310ede0a0413d82cd0dfe0c4c043804f072610d432a85f10dee2082140c0030ae609b413b810d064509ce00188dd03e600bc33c423b90ea1f920f9c8750e5e04520f7c24d0995054637f8241000621d4397815d022a00bc43584b30bd6054403a415d800607bc02c86ff04f1000e0ae823b0d0a07cc08a80b10c0e000c15782810472090c19187ab04060b7c280827310ba20e43e687ff10ce023412684c110aa0cfc537887684e708e414086070476000c26781d50d0a07cc08d811504861eac19182df04061404295801504e60b3405884090df219a42f886fd087620bc2bc85a905921b7c37087410edd1be6303823b099e075434281f3023604540ae824306461bfc21784b315261be237ec52b002a02c420486690be210ec37e88510af211ec16486df0dc21de43a0c6f3110211841b083d48dfb13042bb85a90dbe1b84379888106c2299c3fa87f30f85057637e86070476000c34281f3022a046c0ae898306221bfc0a884b309011bf60f986070476000c3428115023605744c183110dfe12cc37cc9bf0bd507ce267823b0c0e01640f9883c8c63017c21c811a82bb08e4303823b00060a0431889830dfe0c440ae46a38b52270c410463187d61a1411d86310d461bfc02c843b02351a8e34284cf0476181c32f83230d4a07cc21d8a3e8c6318c42674685899e07643038684899f181c11d8003099e1c9c18888128c63181c11d8281047207640ea86690c62014c08a868581de09c432f80848c6327dc1f5823b0502181c11c863101d6090c44d883c8cd3034c334423b84761eb2140c607050218ac175865e8a9310541a985070b0e1f0436f85a90a8e15245088a068cdf1cbc3ca87ed022d19a64fb863b802a1e8406586318d8e19e443786a08acf111c24c42818502090c0fc87ad04d6051a274c0670ed10a062b384e903e60a02274c25904ae014c36980590dfe1eb42508322899f07e43d680591079130e0ce818b01090bfe1e18334846f166421788530bc620cc11b84b685f3178c2f382378dba0be411682fe846708dc119861289470e1c0eb875288bf12e425b83a7087d116621983a709790e2621a839b111d0b4611f829b03b607ea11dc23b0e5d) (ReplayFast.packedGroup 6 0x140417889f705021ed2018c10d01e6168446e80310862015400a81dd0fe2051c19940b98f8601be0c087cc80ab0154086810b0171015608680f30b42015446e88b1021a03cc0378705022101be0868031085601bc02a810305f625643054111821a02e6018842b00aa1cd402a890d021a00c42188055051a1ef405c846100aa0a342bc810d030203cc2d08111080e01bc3e685e102a2077405185710b9905462c3826682230434018842b0ae60f1c2d080f311ba15ac38788ed0b9a076438281dd076210c420480b900aa161c2fb8039021e16a43708881051a1f0c3b2846110e100c608685a101e62374018811112a2100c19a4111806204340ad85cd03ba02340a885a101e620b404b818f1362044403786fb0172015446e80150666268c476858702ba117428085dd0bc2150a018c10d02b617340ee8151136201bc0b2802f0062069c4da403182a204340ad89b1022200c42e681dd011a1684079882d012e063c05880b900aa11dc0d7895106ee0ec447685f700721cd4210854c835f01bc0a8810d02b626c401785cd03ba05940d3c1290029057623b85870bee02bc37487350d52106c44c890c82b701bc08680f304d6254c43f415180de0434079811b1152017c02c887f0b9a07640ee8151010902e6037810d0b4203cc21780b910fe17340ec81dd026220b4042863102a305cc00a89b4826301640ce811a81730434217806f0b4203cc4548953033a09ac416406f821a1684079839d0ae601bc217887f080222a4246819d0d4901be08680f30a3a023413c81d903a20e742b985a1138a015446e806f098223b42c385f70a0602bc36f86e90c4a1aa4273835112a209bc20484770172226409886d30e0a1d92098c28d00a902e608680f30a3a01540468734815f17dc2d4841b0e6901be1eb8055821a168407988dd0006015436b81470262000c08680b9085e02bc2d080f311ba015436b80d310161edc0378805019e1dac22d894e8173000c08685a101e6237402a86d700de20143db80af01a6202c067876b005e014c08d815112a61bec0b281d903ba080c0428501033a02e4098415181e60e7428e8573002a2542037c0530e7202bc218802f0b4203cc037839d0ae610040b3812880df1bec3d54055821a02bc05880030f6e125c400871900aa168407982590fe2032406581d103ba1dac405858102a2017c39c843108ba05d441684030d1e021c0ce83510fd2118420d88110a06130427386c30d76193c30e888103de0f4c0e281c9037e01ba0a8c003021a1edc05780cb101603243b587f103ba0f1c402801512a210bc08780b9102104c600188108173160419f8955129d02be2d080f311ba000c05c86d704b21fc44e289b103b207742188015015d02e600187b7092e1c6402a85a101e6005c0298115023210242178431085623b4402880b026201f404181d9105a1a9412482fb044620540fc82010be206ec28085a910221bac370833f0c9e220446282b304c202e4197413181e604c40a3c29b0a2104c600180f30e0a1dac0a3825500a60464215880b0f6e030c2188055021e04c20a3c00301e6014c08c842b10161edc0618431022a125c02a85a10b9a20b40ee84bb021e1a3c098c7e9049a202c402881109820cfc44440af936210bc07983c7114602bc1d2816b08a62104347813880ab01542d080f300061edc24b81310fd2095438a868f14be1d5417982cd102a0774042808d00b212ec405845d022a046c2c08015100a02c4204842f0be2043c23d86df0dc21bcc440836114ce2042098c0550006245a02ac2b1057a1684079875503ba023438a82f314be021402c868f11ba049c24b84bb022a01543b981810ef901562d080f311ba042c06780551141049e3b2890713ad0496002834d110a0d3a086c7c500060a34406410b84b217341e381d91145027612c88db013a021405782f30aca09f204ec13111b6021201cc00313422012015c4bd08e62702001c02b02ba000c0fa810b00b21bfc0a3402b800608e404e81b300561e6407985a10b9a1fc400a81f3047609e446e8573080e00bc21782eb070a126a015c09d03661c9c1008501007215e411c8587000600ac11d80df01d6043420d8125024e00bc0fb86c70b521b7c154866704e9049e015811d032200e4086823b01be02740d98727040214042bc82390b0e000c0dd87a90636049c3e2885d0eea216441885f101860cfc455873b009d049604e81b30e4e080428b8003036200e4086841b005608ec06f809d03661c9c10085010af208e42c381bb063604942f785390b521b7c37082a9110223140a8811d0162056c4c2866714e1056e42c87a5106105463978317045d049604e81b30e4e08040018239063600e4086802b047603ac06f85010af2161c0dd8125023a064409387c510ba1dd442c88310be2030c19f88ab039e013a093c579024e21bc0d341278f7a20e43b786670d2e198a092c3cb0a7e2672086c02b013a06cc393819f06360ad445c8609093e111c37f83ad097900ae015810d013a06cc39380390796001c3d4843b117212cc30486ff0bd614fc03a402b821a02740d98727040200e41e58003024a00ac37f88b90a2e10ea015c02b06e610ec1d64125839a000a04ec0390796000c11c81d903aa07b404e80eb01de03cc1388153010a007c092800303da0764397809d04e2)) (q (ReplayFast.packedGroup 6 0x12e2013c033004d01be17486ff0e4e25f202ac66301862242024c5170e260e4404280491185013e28b806e80930eac012402b890e119c25c402980aa02640ce805900f6013c081804912b21f342cd80310f861f241f587770e260eb400f809b005a01743de840d005600a44538114805300c4058810900521a0c46e86d303a20e7a015c19d005502660278103009225643e6859b00aa18ac36e856d0bca179c2478864809f040c02489590f9a01542fd404980aa10d404c80af020a01241d6839b0c0a12f2024c0af01de026406980cb0da6075401883eb010a01240f4838709f208b427d404980aa00c4024809901a6032c36980af01de03441f582570c5623343e68085013a0e6c2f981d5016210d400180eb14be1b14165822303f206ec027833907c215ac50e404f8f92013c07340eb80aa00c43e480490132034c06586d3015e03bc1f582570c5623343e68085013a0e6c2f981d5086a158c4ba833901d607e411081b881d706ec29488c50dc2039e4b388ea815f012404c80d301961b4c12b80d100aa10d40018131023620b40c58561010a236c165860512ad012604c80d301961b4c12b81a90f921ee401883eb04c607ac024805f00b2041c3de862b0b2e23343e684c10a0a0d4c2f989f7082a259c16986df0dd2120c31286770faa138c1b285250a460cf40e986410701026604c805500a6017c21a839b069a0fa204cc055086a000c51e811d03260674042809d07361c2c1f1856514be0b2c50e406f80be10e442d405580aa03bc057808500b201bc04c852c80df00c403787cd08fe27dc20985f70b12015406f85010b521b7c15486f307de243c2aa87b50baa095416680e6815f00c403787cd13ee104c2fb858900aa03bc07580af0a0216a436f86f3121e1ed412a82f101cf167c43788ea815f00c41f5809d00be014c1ac87bd0da621bc28a409d83b21c4c100406f80de015407780eb00620fac2cd80af01ce021436e862b03b219f42b986d300a6034c500822b07ce159c04e40e7815e00c402a80ef07d61ddc04cc0590f9227dc01884130bee1624037805501d60fac00f85030b521b7c31280990f7a242c0e882450401026602c843712560df436981d5013102be28b8031082616244fb85f70a0216a437088c50dbe189415487c900aa03bc06f83eb0f7a1ddc389890b06a6074450d83f30a4211dc04e8059116607e204ec59b0dba2754315406f8f860154081895900de09c4073406f80aa01bc075867d0da6027403e810300aa1f0c01889590f9a1f242c488ed01de0fac3bb801f0a0602bc18487bd01d30174019839081cf1f3402a80310bee1f242c480ef07d609b439e877700720c244b3409d820601544ac87cd11da03bc04286dd013901be3e1859b00dd027601885890f86102c02a80df07d6040c4ac87c90f9a166c52185710ada14c428180af0dbe0aa42e085d680ab0154467827903b202743b280f50d66241c073409d8062015428e859307d609e40e8809d0f860ecc20580e900b2042c08681190b3609f42b687c308c2007c476843b0bee04943e48503098202bc27286e90a421aa42f68477113103a6074810b816202743e184610062015428e859311da1f2445f850311021b8405740e980aa1a9404e80310a3a164c13c81d101ce059c05c859b0c5615b42f6852111da1f2428184c102161392073c03107d603a204ec03100aa14742c988cf01ce1b4c12c80cb115e09f42cd87cd0bee11fc08686a5013a05843da88c7121e05e43de410d80b212ec08a40e78062015428e859304f2074402980d30232102421b87bd0a0e17dc4fb88970f91015602a81d903aa039c08682bd01eb1d94093870514c6021436983c301e90436073805503aa076401883eb057a1d94359890701d3045c08a805f0875039e02a81dd125e01540ea80e90dba049c07387c308c207740e880310f86102c1d986dd0b260fac00f88ed021a00e409c810f0dc104e647684e1015d049635d810f91020f4419c805c821b23b42c98a070a0e042e31286df015d039e02a81d501d21b74093817f00b21a3c3da81dd03a20b3438680310206098c08586d301a6046421b87bd0bee043c2a4810d0cca0c3c09281210246039c31a82330f39049608686570b26044450386250dbe22ac2a2854b053d04462ad8553053d04362c9810c821701540ea80e90dba049c09e80590d1e0bf413580cb115e042c09c410d8d7a1b8c50385471155042e06581250d2903a6018805503ba164c13581d9000602e4074803100aa07742c981d503b21b4c085805301a60bcc11e811480ab00c402a810d01060bc417d87b501721f34487847f0be60444369859702f200e402f86d4822300c41cf81e902f200e402f8884821b0154001810d0da609641cf85830b3602e4074c0cb115e05ac0428301097603a2086c2cd006223742cb85830b3602e43e685f708fe042c179808500b212ec08d84370f7a21bc0bc85451005042e01887cd08fe17dc00187b50602243c0b281790072017c44e4055806201542cd86dd05fa09fc2b8856d0ae6254c1f5810b12de10ea085c5f70b12001c4a9840900a600141f5843701a61ef408a86fb0e6607e4280815313ee1f241f385a90ace1b7c2ff862506a6130427185f90d8101564a98053059a00c41f588cd01721f3406981150df6059425d8201010a) (q (ReplayFast.packedGroup 6 0x26a43a2409787460d12047c9e111de1d2c30387bb0e7e00fc3a4875d011e1d5c2bc80510e8a043c06181c503de19343258619110e253c3a889290eb5023e4f088ef0e96088c028875d0aee023c3b085f1012e1d4410b86ff0cfa1d6c28180e703b2238436d80570692090c3038517064614cc101817501ea0e8401783e707ca115c204812b0955039e37f867d04f6096436d824301cd085e477874b011e025c3a881e18c0e21e43ad409791de1d2c01f8749011e1d842d880510be21d742bb8223084214242d486df0dc21bcc4628243012e077414d854f148207ec0f081cc812f043c3e58744811f23bc3a585fd011e085c3a8408f91de1d2c175867d0bfa16dc12189c70a2e2724512871b14d203d404b808f039a00bc01989ab06f1041e24284b681f312141e280f908aa12dc0c6813680a31d1402889b681d70e9c0f387f680a30894477874b048618141158745135203ac191805100df041c03740eb91de1d2c121822b058a1814110818d03420c4c11986a50ada15cc12c80eb153901463a882250ec223bc3a582210c0a1d144d4822f0486043c3ae81c50af608ac162874905921cfc15787010e9a12e425e8323059a1bfc043823704720fd400681dd0536145402881cd03f508e63a2810f0f961d7211bc24d0d5a1adc329864f072602fc1304233848606841898861098a018e0ec8062845f090c30283ad074e12cc37f83230196183425681d9002a018c1ec84c48457181411089e4844b08842db86050b922a74243822502ba1d2c302802b0b6e0a143a3859b0bc6179c297813b1105089654e84870b6e18141d685350bc617a42cd86d10e8e0a143a5422188ce2a7210bc5b70442141c1af859b05d61ebc3948521044a2a74227849108961d64220835314121d143ae89f7021e085c3ab84c1067e071447242258f5e121c54e4221808a0d7c2db872904420d642d78a168443011411042238b0a161c2c487610eb201142fc82218d9a2a7210fc1e709e1087648d87c4843710cc1cd8a56842f161c26d4029852a00a43a241c3891608da014c285038600a43d942118ba216a2102c3a70b1907de009800900220cca0fac387066d07ce345866283e323ec0a641ed874e17ec25a41d38f9214243de41cf849e0b5437241c7884618142048423082e1f1420f87c3084a1ef40dcc39b077e0e9c27f84b4835b164c1a982a90c4a28141d4415f8dba179a0a9c7d1101a007440a408b85061d9203bc225000625c201fc607039d00f615483b90c6e11142af401986a6105426085870aee142401e81c70392074c4d786b7118a006432186e10b520c2c10b403d86a6105426085870aee142401e81d309ae1ab435b86b5118a0a1414982950c4a190c33b86e10372242c2d481ad0616084201ec353082a13042c38509038206f401f803d0d3619d41428295037100fe26085770a120cea01ec1bd03820d4c20a84c10b0e15dc284890b09c6087401e808b0ce619dc46286e90a3216a42f982850a4e23fc0a9403d9216142426081bd03820a141a9858709c6087401f841502a600f431f832d065601dc0af855e83a713042c385770a12135c462830d0dc2259a0e4c5770a120d0201ec58706a6138c10e803f02a600f431f83bb00ee0fc40af8396837f087c10d41b982a626b4311863e835f130401f87d509c608741ca85270d9e1b2423e866c832f166c2cc87de830f0ae42d8869312f221a209dc187032d033604a813b019a0b2440282c90f6e06bc16487b708ea1f8421b89e6835f03443f040cd8276025406688050c0e06ba0d8c7d700061e2a0d7c94101a21ef41488750819b04ec23a81b1113e16e40d7801301a21d3c14880cc8363181c25087b6835f15ac2dc814f07cd06a64d48a5b0e89056e00e87b2812b025409dc13b02ab1e4414787c28277202c09d875705221f0a09dc00301ab1f7414187c2812b035404a835f027626dc06881a8827704ec4d486070f7504ee164847512260d1c0c880d10006055438e889b022a014c038409585920252085c7b3003a1f1206ac7b7021e11d41af84a102b620442bd8a5105061f840e287870fa2244c068803106b20354085859d10de2054452881d0e5a1ae41e08695079e07441a68713000e20da085c1270e59035606884750216064c21a838902760354515409588ea02520d4c6071281069e0e284d4821f043c3cf82830f39069612782d50b620a7c4e7878c82db114c0b68498833714d42f1418b8336091c04d417f887211920bcc02d06fd05a64c6873882a3182418f831d031a1afa087c10f0f3901be0ee828b00dd043e087815082c718244ab415d8c02137443084b882b71284253415389c6139c10e81d282a31e8c146879c828f11dc23f839b086618141d384b482730a2c251410f851e0a44087877e826305cc2b340e58b2a0aa431287c108f2139c07284c8824f11a41e08a08824b11a449c41178766102c23f84ec821f000c3a1410d81e610ac3d085a1077e005450c840111160e742e6845d045205cc4c6410b832610d423884b68213181c29941078dfe0c5443c40f58ae615941e183bf143e09f2065c6090196210c19140eb859217141918163143e069409b848508a9039e28b8a40819706843048322815f11444a183e280c709e41918a1f0342058c002800f039a07e40948062813b05a422a40998912) (ReplayFast.packedGroup 6 0x1664363407d8916121c0098009002226f419a840f0fb21bc2026c04d0916121c4de84150a3d013600c85b70c0a203c4f78051028a105420e865b03862132015c0cd01660be200cc02b0916121c087872d0026002400889bd017a0cdc1998439086a147c3788019009a2832015c4090b6e181401583a1075a0e9c066807d086a051443d812f033602ce30285b709b2177c0598353023a1f8c1428810823b1304282881e8033006435540cd8b36057a03ec225023a0a243e8402b8b6e181403e85e70bd215942cd852f019a04ec042802b095e130c0b08455017900ae302802b02fd04ee2db807d0c0a179c2f480cd0b3604ec25c802b08e6002441380bd050e1a7412280750bd504ee2db807d0c0a179c2f480cd0a5e130c08ec29504490336297859b0c0a054c3e884b909860a24112407d8b6e1814066807d023a054c25c819d02760524405872d02fa05da0a4c22502920bd4144822282930f2c2db860509b2054c03d887d0e5a052421683c5002a25fc2de414980fa007c21f8233142d047606685b70c0a13642048193052a014421c842f033a051425c802b08ae04742bc8507032e21f42cd81490d55065e17a817e832703343028193086a067432d84b88327033403e85b70c0a02f4015813b02ee0bd406a817d92ae0a9437641778b6e04bc1658956819b16dc3028177025e255c1cd8435097205940d1814b019a1bb405e41778dba05dc0be846702ff0a14413417d8b6e181426c8177052a014421c81450dba12e417c85df0166043c00c82850fc505de36e85b70c0a136420487d11022054c25c82f90b3220341448051087220143ed82690731054e233872c80330cfc00c412f8e6a202a059c6050b6e02cc0a985e9025e203436881a1075a047425c4153890e18142db80b3137904be30285b70bc60a140cb411d88ce26f208ac3350666102420783fd0d8d043608e811507ee28a206ec4c10a06103c0f9859b0af2161c06e8309134a16ac2d486890bde06b2080c4130d4503c630282cb0ef5016e250824d049613a43c182c50e61012e16081c50afe125c13080df0c9a192430c86e10096000c02d85f108c2198c2d483d50f26140c1d884f480b7000c21c820500b6115c45f8792809715fc130864d0c320f2c0788503020208140258457117e0872080c66307b60ce414189950a261f7a078c57f04c21924370864b110e193430c8497132a252c2d4805f067217c40bf40df838a0b04078878b0a120a0c06f87830ab60934086822081e30b040e2800305061f5c28480df0e761f3a06fc33f0afe098443b864d0ab218645334055883a01543c580031239015620d819f081208141d382a7088e21cc34e404f838a07cc0c080df01860b04080804f0812106c20783a7101a0a3c3c382170a2e017c09c824b06fe140c260833910ed013e147818101860b0408081c50afe1e1c09e87190796125c14187d1042e0fac02785f10cc611fc02a80f10d12155c126817702fa1bcc12d8802809f017c21c804f003e07a40ee81ff09de0e7c4ce4101838a201428482830fa20a3c3c3821707d604341ac827281bf07cc25081810116037c20d841d100a11cc38f40df83e60604250812f0be2069c40280df144213040f385590aa612fc0f98139101a054c23f827303d207741a8807f0a421db206fc1f30302128409785f1034e20140e281010506037a09cc43105860d5c09c8819001104062f881c50afe125c28588250f1d037e0c087d101161e1c10b851700be0fac06f801f03d2077406d852d0d221ff44458a4e81bf017c28b83cb0206037c281859d07fe07fa06fc3b30be2022c0c0857f092e16a436f86e105521fcc46286670202135c06f85bb058e0ce411388e304cd04be0458181038a15fc081819308e61c7c4028509067e0a3c3c382830fa2085c1f583b306b209cc26b810d0d5a02c43f98101025e1cb2139c4bf0982185a0d3c33f0a1215fc24b85a90dc223140d34271897a29d415340d181a2022a083c467020d08c615d8230847710c409cc2c3027108c616080cd011507ce0f982830f9907ce13887e704620c1411d81f284e30a3c3e642398a2e15420a8c60904720542137c509115509b61df84c682730a2c02f81390e2e1c0a135c1f5008d022e3b2808b051a1daa133c05d0109022e133808b0e7e0a443b2408b8ec6000c045876684cf0a3c3b242638a06161c4ad425b94ee0b6a11ec4bd0972121421f423b85221f3204ac305012a1d8a11cc2e103421912018c0310fbd05e60bc809a846f1d9c164812c83e307c4100423380f60174074834e845f1c04388871900061c1a050c0a10c5107ce40a876100061e6a05ec01303e5000606180bd018202dc14c80010ca108ae1a4843307360f82111c7d1052a1d1a0f9c01100120a5436d41498766130419f81ad095104362be833f112502ce2cc87f8814b094c09180b30776029434f83f081e3118423f81f281db125c204841b0842104c147822305060a3410b810d0fae1f743ef83bf126e125c204841b0842104c147822305060a3410b810d0fbe1f743eb899500be08ac07880ed029108ae02f811b116e06240a4c6d50db1043601887910f261e2c1df80f302922864086887f123d088e141842310da1d1c2d0808e844300c43c9850d0f09085e3e880310f0d071e0e38744825707a404740e7811e)))) (q (q (ReplayFast.packedGroup 6 0x22a09dc195011504d60c7808a826706440454127858e022a08fc2c901150326064808a823b172c18141158b96126a088c5cb093904262f181f2820f179c0f941058bca07ca080c5e903e503fe24a81f281f70bdc0f940f985de07ca079c2ed03e503c617d81f281d70bf40f940e9892207ca06fc2e503e5036e17581f281b314bc0f94045808a07ca06bc2f503e503362fc81f2819717f40f940bd86b607ca059c59903e502be2cd81f2814b14140d740998afa284a048c585042100f62c9803c802b162400a408980f603a2043c5b30c5901ce2bb826e80e316241cb406f83d2176202dc07d00b50196122823880c70a6c06d405b8f6e2944141821680ab02241b44053817a014602582830fc60a3c001879680970a443ae403b8c26189c307820904a62732016c02d06f100d611f831d07ba08a404040298f6600744b1402188da022a00cc46b011500562f8810080170a0c14781b08003002c010800100a200a44f5886b14b5002e005804b0002005421f80290032181403d83ad034209c2010c015006a0004028802900421bfc52d40358002002c01480b308ce181435f83190912117a010c0150002014430280290042218401a806313d500d60008a5b00a10086302832300510056000805114b600840598467005200541d68073078a16e424284550016012c1a5800101b200ec16281330ebe00fc042820b0396019401a81348077005401485410166119c2dc80210c0a12cc07c401580a6012c059846700020f142dc848508aa008402889eb0536005452d803b01f5014e0148605009602cc233800b000208f4430805113d6298452d404b8166119c30283a700961214431404b800201444f58a5b074e000430280290032090c28b886b0eb601bc0318108804300a4164819900950006014819f00020b24025400181160084204800b0052043c302801903e600ec0008283051e014c00187cf0fc600dc3ee405381161e5c3c8805b006d000605984670052043c2dc860500761ed415c87c9040a1ef42848021085e1f1400587c30e1a1ee41828443003202dc0dd81c1037a1e04000824300060b4414d88b903f6080c18181d700a612240b581410da5012e01480b308ce181419286bf0a82026201dc029058a054201bc0c30095008630280b308ce00a40cf84b709121afc1928029058a181405984670052043c005819f040a041c25b84890d7e12f41d68453004202141ac88ed003207cc45c82e7045a08a401b87c90f861ed43e287bd0f6616c420783b3049e0a1c20884f30f0100de0458283051e1f743f1884b00aa037a010c2c902ae1014038400b8052181405984670016081421a81268017002c30280b308ce109c0dc853a801700640288029016616e40b18605120a0f0423389eb14b6002c219845900de0784057818d0d49002e00c81f3016616e430284670052058c162805105221ed42d889eb04861f143e4870d0f72002c2d285a714b627dc2c282af120a022c087812706b21ef407884b304e621d4065802110c20b3437f84b9010e11dc01b84d10d5a194c15486f30726176c2ae85210abe0a6c3f540378042110c19c86950076134c356865312f20e4c01b82490b4500ee0dd81bd006e0a6c0ee8090806f16c41a9830700760fcc0528699059e0ca2005c6050166119c2dc8029003201440b18905078203341d384330372116411584b5118202bc18980eb0f8e035c01b80ab02b2032c00540cd8166119c2dc802913ee00640f9858502c60b1415783c1021e049c21380f1019a1b7c37086530de6231414887c90f6a1ef4284870d034a013c3d982cd019700a44f5824310ea032a066c2910f921ef44b387c48173156c12982510042183a027c5b1088625e42ea84770dda047c14f81110542094c2688209065100a60278029051a013e066801903e602e442f810f003207cc05c80bd0f6e202c027829100a102e605c843500a2047405c8435052a0142078c435078202b407884890dd903c621a882b01fe001410d40b9827600640598051028a113c05c810f12e6045205cc0b3028a113c244805101720064302846701e60e9c13884c3021e045444780f111821144178810503be0e1208ac11503e503ce07981f2828b014400c81f30c0a02cc23384b5074e03ce0938144817302cc24283c50b4202e402880f3085e100205cc01902a602e40598467090a16e41e284550c0a12dc0a585c882a7040c0598467090a16e41e284550c0a057425b816102a5057600c80b882a712dc41981a28173109c14880b90f6d03ee2d08407074a03ec09b414187921152000c40f09821f6c1cc88d504d2000205bc3b30aee0cfc20e84d50d6e1ad43218619117a0d0c1e880c1016e050410a8149840e08244274145817a25643db880b009e043a09dc295023b0a443db4115817a25643db804f1015033648c87b6816700640f980b3109102f6408818110a102ce05e80b300a102f639b802b85060a3c41380030d39006600c802b091e121c35f8737052201440cf89c90506209a015c02b003218140ae883f10f500ae015822508ce02ce1488736809b0a5c34e402b8b8e00640cf8720803300642db8605009a01f40a9872d090e203c0f684b5096e20cc4058805074200ac43d407d851a00a2026c0190b6e1814026807d101e07b4233865b00260024008840f022a) (ReplayFast.packedGroup 6 0x46a020c6070c5e014a01bc00b0b7202543c48043000e002c0f3803700b900b6003800b03ce000401680250081010e24984f6808303f401bc1e9008e15c413e402d80f6020c005800106ae009407e81e9005a222c08e872f1152102401b800101fa01fc1478792806f000407e81e90f861f2402787c4805b013400040258016181c3ad862f0351001e29a8006804705c404e4007812a00d408f800b03ce000430385c30a6e0094016806b012210a40038023008601044db8036808307a428a82ff07ce053c07180ad0aea010413f404388520f7c4238379002202a4030807b0221008e1a4800906f2008c34a4007801600943038001006a047c04a85c30a6e00b40358091058a07dc021838d06d60f0434a85750156211c003807904b9024606285f5024a0f041a488470152029c13681110f12059c191406b804a14dc01a85c307ba025408f800b0c0e0e2c21b872f00ea031437a83c1010a1e24191402d804a00d42e18095023e0b1400581e7005a014c21b8a3880a7002c3ad800100a610a408a405380161d6c4d4803782160002016c75b03ee010c237838d07821ea44d585750156211c003825c804b002c016875b004a11bc3d481a8804b002c016875b0a6e00d42e183dd012a0b140f3800100d608cc01b896100be00944614037887a02441618602805b00d429b85c307ba025400581e70002181c0678117006e27b403d872f131a00b404d40378c0e000400581e7006a02541ee85c30a6e033c08b807b06ae010c08e872f131a05e41918409059a23b408f810f058a00043038053025a019c147824d006e1e42096c7b514fe00543e2411d80f203f208bc085022e0d5c021846f01fa06cc03c411780d602443978431107a03f2048c085087a0b0c1e2849301222252067c69d051e1cda04ac5c7006901fe029800b0eb607a4000841309d60554027c249006a047c08782c50016079c000860700fe013a029c0530f9101fe2b885f10b1e1e3c14786df0f6a16c408b404f8f0200dc3cb404d84fa03f201ac0350016181c026804f064a0c740b281e700fe150c1b88063012901fe1ee846f12de0212027c6070002002c01a804d009e033c005803506ae017607e8000809f0d5c0f381e906ba010c2a18371040203f2026c04d0c0e16e42e48449001600d41ab81e70002090c11f86bf0a6e013c02e81e90051017602e807f0ae2293c07e405d81ee01e40f2404f8486181c005803506ae000439880fc806b013c005860703ce000402e82c303d200d404a806b087a1cbc192824301fb08744ca815a812b0eac2a080948123173c27b405d809a16e430385c90892017404880f701fa181c06740fd8016181c0f3803503c903de1c381b681230174027800b03b6024411980848123090c303809106a9017602686070b7217242238449009e002c0f3800101020f7429b853500d601743ad87a9087a13dc07e800501ee0d3c133405d8c0e0174067c73100f327ac047405d809a16e4005860703ce02042e4844d00f215c41c383dd041a0aac29b805d012b237c042409182ca0c9202ec07b023a0c72026c013002200240264029932a00a2026c00b0c0e079c19a81f506660cc404882c3043e1d4c1ee804d03ca0174121823b010a03f4203817302ce0c82026c6070e62185c0268a9c8123013c00581e70002181c4de801d104e1cc430b843d06ea0dec1d58060809f002c0008607142a013c04889bd003a06143988a2505220082048c26d019e0b8a027ca15000217c40f385c9029e1aac2b4856b0ac216ac1f081f70aee011c20484290a4226f40a3801d0122209c28586170d390086499874e80170004010800b0be216143de81d313ee22ac02787368057118c036833d0c35002e087828f004205f40058095000215ec2f884970a1201cc0e282830dd61b8432788c500560b14033829103de02c409680bb104e000c54e412d81621a7405dc1fd0d2900ae303802b0f060a44398812a8057181c01580bb0b920a4451240bb85221c92015c607000606142e485b9005502561e58607023e1dc42e480950ac20a44073804b8486057a010c00102c605b401085f1021e04b400084970c0e02ec08f804b0a1201cc0e2816a80971e5c121815f009502ee24b80c3017605f63cb829105061d7400187e282ef0714061894d0582224205dc94d116a01ca010c7c302c602ec47681d30c0e05dc08f80210e9d05de000841908c216142f885a90dc22204411870d00361f220b6c1630a1e0a3c3e180010832043c3e485850be207043c7816b867e1aba0b1c7bd00170a44005875082bf04cc19240bb8a3e1cdc05d86f0825b0a0c14887dd0256000c147879081771aac24b8001060a07dc0098011001217c40fa8661064e01cc37088810176253c34e811f0c2e0a0c096415d83ce1542027c6df0de611a42dc86070b920b143da83c1000217c41578653034a1ecc087811f05b216144fb87c908861b8446286eb0c861ee438687bd03a6013c16682d702ba1e040e089fd046a135419e862682bb090c30640ad815a1bb40b8811082b324243c04157808a13ca0a9c0d1131d006600c88c082a305b40834115877e09b4171867f02e217d408a40cf82e20452064c0cf01921b5a0a5c71312bd051606c810482830364042413d827a0b2a03ac13d00e904de09e81368117060c04540cf819e)) (q (ReplayFast.packedGroup 6 0x90c025874514b60c74192813b0dfd00361478015001a002c00387e0802b0004009c04d001607142f88048801b0004006800b000e003e005807d009a15dc3c3829b05061f4410b81dd03d20fac34883830fd2003c1ac82bf00de0b3400a400f83d20a6c0ff805f00fe073429680ef0a21003603e800d001e0a0c11b400f8266047c3038708801b002c03e804d038a00042f8800d025e1dc40a9880d0826013a006c00b000217c402681c50836013a005c10f00160024006400b801e278c000800d001e005c3c08745114a032c1218a5b015e036c0058013064619f40b3808500361f0c07a86150e6e096422380e9070a007c04487be80370034007804d0002006c00b874514b602bc00980cb0f02090c06d8323114a002c0b380850a0615dc1e580190f7a08cc39b80e9003d006e08f80170f0201dc0d440178522018c4d44013914a032c0798144801f003400781eb006d003e00680cb009a140c2bb8035020613041828001008200e4210802d0f021c343dc82650006090c3d9801b0f86008401887c506a6025c00980230aca003c317865f010a0364080880706720d3400b802703a20394335400f801a000c0074013801a090c065803501a601d41a680130646011408985c712e9004e1218003002603cc02c818b0a7a07c2018c00d0196008401a842b0b8e14ea00dc24f057210842c3850300361aec339803a805b003445280cb050600c4016878280630034001873b0f9e013400080350a06010403080390086108414187dd0fa60c14081822f058207142c385770982134c35686b70ca60aa4312864f0c86098405880bf016a008c059803106a600f404b8149042a019403485550b6602940384023801a2294121873b0006032c0118045001f03e400980f30626016427e8005001e07340a681f8808b2294065862f0cbe050408240398f161ef414180388083032c08f80410e6200a2021c1c50afe11840bb855d00d500d60068035006f010c014402d806e03640164043819600b406c88a5006d00b606d80af0e5e00b402e8084806b0134000800d0086017c00184c10486032c28b87a9006a1eac01281f103a205d40c481bb01b2052c08083a108ee140c2c389290d5a1ad431286a909ce0d4402f88c3006624ac1bd8409094a118406a404380be000c0998034808304cc065811f063e011c0af40358486032c28b80250645003603e800d0d4d0066260896b14b1003652a800100fa01040f58103114a033400c8035017a011408481730e26014c1d78059001a1f4443e828301c1006652a800100fa006445280cd00a204bc03c87b7027a0a0c3e880af011a095406b81510085014603e8041100a0064028804c80770cfc23084c112ca026435686b70d6a1ac42aa83b5076e194c3218619129a0304033814905460a74032813f024206fc0de821300aa00ea033c06d07460e3a032c215027e0a8a028c7b700b6030c06e8010809303b4027404180fa1a9c03e87b714aa006400088a5019a010405e8045027200d4032810900ce05cc04280fb027a1722020ca55019a229403e87b700be010400883eb015e007c0418107020a036402480ff0e59013e2bb8262804b248c0f8401980fa1edc3f0800100fa013c3b88153101a104c3db810f079608c4068804d038a29540f580510206229406680250fd21cb4126869511820ce400c834d100a0d6400b8509050602ec3e886ad0d6a09cc2ce82a90cee21dc1a9809f135a031c319861e809f04bc026810f00fa1edc0e28a5503d6000414187d1042e0fac03d880506b210ec40d804e80f7295405780cd00fa229402f807f0192020400f8083020a036403d888d0091020e52a80eb01e20122040c03501d614b203fc1d504ae293c36a401981a210dc00c814e807300e43eb407b826a022c0424079942a1cb2035c4190b59019e02280350262042201ac0bd0069018e057808e80c3019c3da405d81de06cc0d5825704f9014e022829b0a8501462c4858b042d013e0ee8156808702bc2df80d700860ab2026c04d00fa2042026c0510f91011e1208012808706d413d404180b61f8201bc0db015e0412015c3a3005500d60228104805b091c0658322804b1dc409385c8802703e40798084802301f448c400b815e036c08340098016181c0038045017a22940848009088e1722004c607000e011405e88a5020a03cc06d800903ee004400981f5008e028c14d81e480472854301400b80160a6c00380bd0c0e2294022810501b600a2005c007017a181c4528045020a0c4c08f810f055e03e435f80f3010a057406d80df0212150c04986030886113c0748359010203dc0f288c3040600140dd8033005e043434a800b05061f0c3de87b50e1a1ee43e481d3016e1f12005c9a70f65001e0058035058a001c011802503ce07a400481f7002209aa012c0010b86209c30180090022004c00e82c30d8d008e0038035058a002c0f3860700461afc0ae8543010a00940f3802903b602041b88062805326543c082870f6500960f184cd05ce083a011c5b9012a0004014816f004615941e2802501fa03bc08e402980f6001c01a800b03ce000430380290ade15941e083c5008e00b418883130dfe150c07e836f06e2230c52d88a901cd00a604185b9012a002c0008789008600b40208037009a00a40f48078809b10dc397812506da) (q (ReplayFast.packedGroup 4 0xfc36f86eb0dd21b9c03086f30c3a1aa44e8825f000a0064437802b001e0ae400585b10de6194c026867b0c2202e431b8219077a028431381230285001600482430c0e1ef428b8005037607ec0948a69040607540ec82e900ae1b4c18e832311c2059c0b085650ac21cdc2e38454800b002c008804c80070134003800b00fa1edc00485f100061e040e080050842013a002c04d000e002c03e87b70c0e000c01487310f02070400485f10f7a013c20d84130f861f141df87a1126e222c2e6839d04520ba418981688007040c0268007001601f43db800909821ee438685f1001a16140f5800304ca1ecc15c82d5049e00743e280050f7a01cc36f86e10dce194c37988c50056073c2c881c90a36061a002c24300061cec00486070a2e017c3d58431004a230c317831d000a00bc019813702320dec39b85c70b860fe41fd8454801f148c0434007801a01340e2800b0be20a4407680070352013c09540078016003c0098006802317c4027400f81da0a3c005807d009a07142f885850aee016c00880150f0e003c1f5886f0b52007c40286e10a2e017c44088c50cc614a409783391159005602685030a16003a006c00d00161614026857700fa1edc08f80010c0e00242f880210982140c3e1841b0b521b844628159001a01f43db8607023e) (ReplayFast.packedGroup 1 0x878001000e1ee4386800b0be200342c2804d0aee01f43db80090982140c0018745038e06a40bd89eb0b52))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2225677 : (runProg 6 (evenMask 217) (s2225677,get4 s2225677 0) p2225677).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h28 h60 h90 h118 h120 h122 h126
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u54 := (R u118 Z2753 118)
  have u117 := (R u126 (R u120 (R u118 Z2781 118) 120) 126)
  have u114 := (R u126 (R u120 (R u118 Z2790 118) 120) 126)
  have u102 := (R u126 (R u120 (R u118 Z2793 118) 120) 126)
  have u86 := (R u126 (R u120 (R u118 Z2794 118) 120) 126)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2225677 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4065,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1021 u92 92),Z2219,(R u120 Z3299 120)⟩,⟨(R u71 Z328 71),(R Z1392 u92 92),Z2392,Z3674⟩,⟨Z545,Z1603,Z2647,Z3895⟩,⟨Z778,(R u37 (R Z1888 u5 5) 37),(R u57 Z2956 57),(R Z3981 u90 90)⟩⟩,⟨⟨⟨Z61,Z4090,Z61,Z61⟩,(R u71 Z1158 71),(R u60 Z2240 60),Z3353⟩,⟨(R u1 Z396 1),Z1471,Z2435,Z3756⟩,⟨Z602,Z1656,Z2806,Z3914⟩,⟨Z804,Z2011,(R u121 Z3041 121),(R Z4001 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4119,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1225,(R Z2274 u124 124),Z3506⟩,⟨Z458,Z1517,(R u57 Z2490 57),Z3791⟩,⟨Z670,Z1728,(R u120 (R u118 Z2901 118) 120),Z3940⟩,⟨Z877,(R u121 Z2096 121),(R u121 Z3150 121),(R Z4024 u90 90)⟩⟩,⟨⟨⟨Z188,Z4148,Z188,Z188⟩,Z1313,Z2342,Z3613⟩,⟨Z497,Z1581,Z2600,Z3859⟩,⟨(R u71 Z733 71),Z1819,(R u121 Z2935 121),Z3959⟩,⟨Z958,(R Z2164 u122 122),Z3257,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4069,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1032,Z2223,(R u126 Z3306 126)⟩,⟨(R u7 Z340 7),(R u60 (R u28 Z1404 28) 60),Z2412,Z3707⟩,⟨Z576,(R u28 Z1618 28),(R u60 Z2661 60),Z3900⟩,⟨Z790,(R u37 Z1906 37),(R u60 (R u57 Z3002 57) 60),Z3986⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4101,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u71 Z1172 71),Z2251,Z3385⟩,⟨(R u65 Z418 65),Z1496,Z2460,Z3762⟩,⟨Z626,(R u37 (R u1 Z1666 1) 37),(R Z2830 u56 56),Z3920⟩,⟨Z811,Z2055,(R u60 Z3073 60),(R Z4006 u86 86)⟩⟩,⟨⟨⟨Z141,Z4123,Z141,Z141⟩,Z1235,(R u101 Z2307 101),Z3564⟩,⟨Z467,(R u126 Z1542 126),(R u57 Z2503 57),Z3820⟩,⟨Z678,Z1753,(R u57 Z2917 57),Z3944⟩,⟨Z884,(R u121 Z2109 121),(R u126 (R Z3207 u122 122) 126),(R (R Z4028 u90 90) u114 114)⟩⟩,⟨⟨⟨Z261,Z4161,Z261,Z261⟩,(R u28 Z1349 28),(R u126 Z2361 126),Z3620⟩,⟨Z520,Z1585,Z2619,Z3863⟩,⟨(R u71 Z742 71),Z1844,(R u121 Z2939 121),Z3964⟩,⟨Z969,(R Z2169 u122 122),Z3261,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4073 u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1098 u54 54),Z2228,Z3324⟩,⟨(R u71 Z366 71),(R u60 (R u28 Z1410 28) 60),Z2420,Z3713⟩,⟨Z583,Z1634,(R u120 Z2679 120),Z3905⟩,⟨Z796,(R u37 (R u7 Z1962 7) 37),(R u57 Z3012 57),Z3990⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4106,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1182,Z2258,Z3410⟩,⟨Z440,Z1501,Z2478,Z3778⟩,⟨Z637,(R u101 (R u65 Z1692 65) 101),Z2850,Z3925⟩,⟨(R u65 Z843 65),Z2064,(R u57 Z3118 57),(R Z4016 u86 86)⟩⟩,⟨⟨⟨Z179,(R Z4134 u114 114),Z179,Z179⟩,(R u57 Z1253 57),(R u101 Z2316 101),Z3586⟩,⟨Z479,Z1560,(R Z2562 u54 54),Z3825⟩,⟨Z695,Z1765,(R u57 Z2922 57),Z3948⟩,⟨Z917,Z2138,Z3232,Z4035⟩⟩,⟨⟨(R (R (R Z296 u69 69) u86 86) u102 102),Z1384,Z2368,Z3652⟩,⟨Z526,Z1590,Z2639,Z3875⟩,⟨(R u71 Z749 71),Z1851,(R u121 Z2943 121),Z3970⟩,⟨Z1000,Z2194,(R u60 Z3270 60),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4080,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u7 Z1145 7),Z2234,Z3337⟩,⟨(R u71 Z370 71),(R u28 Z1415 28),Z2430,Z3719⟩,⟨(R Z596 u92 92),Z1646,(R u37 Z2712 37),Z3909⟩,⟨Z800,(R u101 (R u71 Z1988 71) 101),(R u121 Z3037 121),Z3994⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4113,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1207 u56 56),Z2267,Z3458⟩,⟨Z450,Z1508,Z2485,Z3784⟩,⟨(R Z649 u69 69),Z1712,(R u120 Z2890 120),Z3929⟩,⟨Z859,(R u57 Z2076 57),(R u126 (R u121 Z3137 121) 126),(R Z4020 u90 90)⟩⟩,⟨⟨⟨Z184,(R Z4141 u114 114),Z184,Z184⟩,(R u121 Z1277 121),Z2330,Z3594⟩,⟨(R Z489 u90 90),Z1569,(R Z2566 u54 54),Z3839⟩,⟨Z704,Z1813,(R u57 Z2926 57),Z3952⟩,⟨Z948,Z2142,Z3236,Z4039⟩⟩,⟨⟨(R u71 Z319 71),(R Z1388 u92 92),Z2383,Z3663⟩,⟨Z535,Z1595,Z2643,Z3883⟩,⟨Z768,Z1867,(R u60 (R u57 Z2949 57) 60),(R Z3974 u114 114)⟩,⟨(R Z1017 u92 92),Z2211,(R u126 (R u120 Z3292 120) 126),Z4058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4066,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1022 u92 92),Z2220,Z3300⟩,⟨(R u71 Z330 71),(R u60 (R u28 Z1398 28) 60),Z2394,Z3675⟩,⟨Z546,Z1605,(R u60 Z2649 60),Z3896⟩,⟨Z785,(R u101 Z1895 101),Z2999,Z3982⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4091 u114 114),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u71 Z1163 71),(R u60 Z2242 60),Z3357⟩,⟨(R u1 Z398 1),Z1472,Z2456,Z3758⟩,⟨Z605,(R Z1657 u92 92),Z2817,Z3915⟩,⟨Z805,Z2022,(R Z3050 u124 124),(R Z4002 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4120 u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u120 Z1226 120),Z2276,Z3534⟩,⟨Z459,Z1529,(R u57 Z2493 57),Z3792⟩,⟨Z673,Z1729,(R u120 Z2910 120),(R Z3941 u86 86)⟩,⟨Z879,(R u121 Z2100 121),(R u126 (R u118 Z3193 118) 126),(R Z4025 u90 90)⟩⟩,⟨⟨⟨Z189,Z4152,Z189,Z189⟩,Z1341,Z2344,Z3614⟩,⟨Z500,Z1582,Z2615,Z3860⟩,⟨(R u71 Z736 71),Z1839,(R u121 Z2936 121),Z3960⟩,⟨Z961,(R Z2166 u122 122),Z3258,(R Z4044 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4070,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1060,Z2224,Z3319⟩,⟨(R u7 Z341 7),(R u28 Z1405 28),Z2414,Z3708⟩,⟨Z577,(R u28 Z1619 28),(R u60 Z2662 60),(R Z3902 u86 86)⟩,⟨Z791,(R u37 Z1907 37),(R u60 (R u57 Z3003 57) 60),Z3987⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4102,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u71 Z1174 71),Z2253,Z3386⟩,⟨(R u65 Z421 65),Z1498,Z2461,Z3763⟩,⟨Z628,(R u37 (R u1 Z1672 1) 37),(R u120 Z2837 120),Z3921⟩,⟨(R u1 Z821 1),(R u120 Z2056 120),Z3105,(R Z4007 u86 86)⟩⟩,⟨⟨⟨Z156,Z4131,Z156,Z156⟩,(R u57 Z1239 57),(R u101 Z2310 101),Z3568⟩,⟨Z470,(R (R Z1547 u86 86) u90 90),(R u121 Z2529 121),Z3821⟩,⟨Z681,(R (R Z1759 u102 102) u114 114),(R u57 Z2918 57),Z3945⟩,⟨(R (R (R Z912 u86 86) u90 90) u114 114),Z2117,Z3211,(R Z4029 u90 90)⟩⟩,⟨⟨Z264,Z1378,Z2362,Z3632⟩,⟨Z522,Z1586,Z2632,Z3864⟩,⟨(R u71 Z745 71),Z1846,(R u121 Z2940 121),Z3965⟩,⟨Z970,Z2170,Z3262,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4074,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1100 u54 54),(R u60 Z2229 60),Z3325⟩,⟨(R u71 Z367 71),(R u60 (R u28 Z1412 28) 60),Z2421,Z3715⟩,⟨Z585,Z1635,(R u120 Z2680 120),Z3906⟩,⟨Z797,(R u37 (R u7 Z1971 7) 37),(R u57 Z3013 57),Z3991⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4107,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1184,Z2260,Z3413⟩,⟨Z441,Z1502,Z2479,Z3780⟩,⟨Z641,(R u101 (R u65 Z1698 65) 101),(R Z2858 u117 117),Z3926⟩,⟨(R u65 Z845 65),(R u57 Z2067 57),(R u57 Z3123 57),(R Z4017 u90 90)⟩⟩,⟨⟨⟨Z181,Z4135,Z181,Z181⟩,(R u57 Z1254 57),(R u101 Z2317 101),Z3589⟩,⟨Z481,Z1563,(R Z2563 u54 54),Z3830⟩,⟨Z700,Z1773,(R u57 Z2923 57),Z3949⟩,⟨Z938,Z2139,Z3233,Z4036⟩⟩,⟨⟨(R (R (R Z297 u69 69) u86 86) u102 102),Z1385,(R u126 Z2371 126),Z3653⟩,⟨Z529,Z1591,Z2640,Z3880⟩,⟨(R u71 Z751 71),Z1861,(R u121 Z2944 121),Z3971⟩,⟨Z1002,Z2195,(R u60 Z3271 60),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4086,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u7 Z1146 7),(R u60 Z2235 60),Z3338⟩,⟨Z386,Z1447,Z2432,Z3721⟩,⟨(R Z597 u92 92),(R Z1653 u92 92),(R u37 Z2716 37),Z3910⟩,⟨Z801,(R u101 (R u71 Z1997 71) 101),(R u121 Z3038 121),Z3998⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4115,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1213,(R Z2270 u124 124),Z3500⟩,⟨Z451,Z1511,Z2486,Z3786⟩,⟨(R Z651 u69 69),Z1723,(R u120 (R u118 Z2896 118) 120),Z3930⟩,⟨Z864,(R u57 Z2080 57),(R u126 (R u121 Z3138 121) 126),(R Z4021 u90 90)⟩⟩,⟨⟨⟨Z185,Z4142,Z185,Z185⟩,(R u121 Z1280 121),Z2333,Z3596⟩,⟨(R Z491 u90 90),Z1574,(R Z2567 u54 54),Z3840⟩,⟨(R u7 Z719 7),Z1814,(R u57 Z2927 57),Z3953⟩,⟨Z950,Z2143,Z3237,Z4040⟩⟩,⟨⟨(R u71 Z320 71),(R Z1389 u92 92),Z2385,Z3665⟩,⟨Z538,Z1597,Z2644,Z3884⟩,⟨Z771,Z1868,(R u60 (R u57 Z2950 57) 60),Z3975⟩,⟨(R Z1018 u92 92),Z2214,(R u126 Z3293 126),(R Z4059 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4067,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1025,Z2221,(R u126 (R u120 Z3304 120) 126)⟩,⟨(R u71 (R Z333 u69 69) 71),(R u60 (R u28 Z1401 28) 60),Z2409,Z3701⟩,⟨Z573,Z1606,Z2650,Z3898⟩,⟨Z787,(R u101 Z1898 101),(R u60 (R u57 Z3000 57) 60),Z3983⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4092 u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u71 Z1165 71),(R u60 Z2243 60),Z3375⟩,⟨Z410,Z1476,Z2457,Z3759⟩,⟨Z609,(R Z1658 u92 92),Z2824,Z3916⟩,⟨Z806,Z2029,(R u60 (R u28 Z3070 28) 60),(R Z4004 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4121 u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u120 Z1227 120),(R u37 Z2290 37),Z3550⟩,⟨Z460,(R u126 Z1530 126),(R u57 Z2497 57),Z3801⟩,⟨Z675,Z1731,(R u57 Z2915 57),(R Z3942 u90 90)⟩,⟨Z882,(R u121 Z2102 121),(R u126 (R u118 Z3199 118) 126),(R Z4026 u90 90)⟩⟩,⟨⟨⟨Z192,(R Z4153 u114 114),Z192,Z192⟩,(R u28 Z1344 28),Z2347,Z3616⟩,⟨Z509,Z1583,Z2616,Z3861⟩,⟨(R u71 Z739 71),Z1842,(R u121 Z2937 121),(R Z3962 u90 90)⟩,⟨Z964,(R Z2167 u122 122),Z3259,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4071,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R (R Z1072 u69 69) u86 86) u117 117),Z2225,Z3321⟩,⟨(R u71 Z363 71),(R u60 (R u28 Z1407 28) 60),Z2415,Z3710⟩,⟨Z579,(R u28 Z1624 28),Z2663,(R Z3903 u90 90)⟩,⟨Z794,(R u37 Z1910 37),(R u57 Z3010 57),Z3988⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4104,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u71 Z1175 71),Z2254,Z3388⟩,⟨(R u65 Z424 65),Z1499,Z2470,Z3775⟩,⟨Z629,(R u37 (R u1 Z1677 1) 37),(R u120 Z2839 120),Z3922⟩,⟨(R u1 Z823 1),(R u120 Z2057 120),(R u57 Z3116 57),(R Z4010 u86 86)⟩⟩,⟨⟨⟨Z162,Z4132,Z162,Z162⟩,(R u57 Z1242 57),(R u101 Z2311 101),Z3569⟩,⟨Z473,Z1553,(R (R Z2537 u114 114) u117 117),Z3823⟩,⟨Z684,(R (R Z1761 u102 102) u114 114),(R u57 Z2919 57),Z3946⟩,⟨(R (R (R Z915 u86 86) u90 90) u114 114),Z2126,Z3225,(R Z4033 u90 90)⟩⟩,⟨⟨Z267,Z1379,(R u126 Z2365 126),Z3642⟩,⟨Z523,Z1588,Z2633,Z3866⟩,⟨(R u71 Z746 71),Z1848,(R u121 Z2941 121),Z3967⟩,⟨Z997,Z2191,Z3263,Z4052⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4078,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1101 u54 54),(R u60 Z2231 60),Z3327⟩,⟨(R u71 Z368 71),(R u60 (R u28 Z1413 28) 60),Z2424,Z3716⟩,⟨(R Z593 u92 92),Z1636,Z2683,Z3907⟩,⟨Z798,(R u37 (R u7 Z1973 7) 37),(R u57 Z3015 57),Z3992⟩⟩,⟨⟨⟨Z87,(R Z4108 u114 114),Z87,Z87⟩,Z1194,Z2262,Z3425⟩,⟨Z446,Z1505,Z2482,Z3782⟩,⟨Z644,(R u101 (R u65 Z1703 65) 101),(R u120 (R u118 Z2888 118) 120),(R Z3927 u114 114)⟩,⟨(R u65 Z849 65),(R u57 Z2070 57),(R u57 Z3124 57),(R Z4018 u90 90)⟩⟩,⟨⟨⟨Z182,Z4139,Z182,Z182⟩,(R u121 Z1274 121),Z2325,Z3591⟩,⟨Z484,Z1566,(R Z2564 u54 54),Z3833⟩,⟨Z701,Z1788,(R u57 Z2924 57),Z3950⟩,⟨Z945,Z2140,Z3234,Z4037⟩⟩,⟨⟨(R (R (R Z298 u69 69) u86 86) u102 102),Z1386,(R u126 Z2374 126),Z3656⟩,⟨Z531,Z1592,Z2641,Z3881⟩,⟨Z758,Z1865,(R (R u121 Z2945 121) u122 122),Z3972⟩,⟨Z1008,Z2201,Z3274,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4088,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u7 Z1148 7),(R u60 Z2237 60),Z3339⟩,⟨Z387,Z1469,Z2433,Z3722⟩,⟨(R Z598 u92 92),(R Z1654 u92 92),(R u37 Z2719 37),Z3912⟩,⟨Z802,(R u101 (R u71 Z1999 71) 101),(R u121 Z3039 121),(R (R Z3999 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4117,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u120 Z1215 120),(R Z2272 u124 124),Z3501⟩,⟨Z453,Z1512,Z2487,Z3787⟩,⟨Z652,Z1724,(R u120 (R u118 Z2897 118) 120),Z3938⟩,⟨Z871,Z2086,(R u121 Z3143 121),(R Z4022 u90 90)⟩⟩,⟨⟨⟨Z186,Z4146,Z186,Z186⟩,(R Z1282 u90 90),Z2336,Z3609⟩,⟨(R Z492 u90 90),Z1578,Z2594,Z3854⟩,⟨(R u7 Z720 7),Z1817,(R u57 Z2928 57),(R Z3954 u114 114)⟩,⟨Z952,Z2156,Z3247,Z4041⟩⟩,⟨⟨(R u71 Z321 71),(R Z1390 u92 92),Z2386,Z3666⟩,⟨Z540,Z1598,Z2645,Z3885⟩,⟨Z773,Z1869,(R u57 Z2954 57),Z3979⟩,⟨Z1019,Z2217,(R u126 Z3294 126),Z4060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4068,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1028,Z2222,(R u126 (R u120 Z3305 120) 126)⟩,⟨Z334,(R u60 (R u28 Z1403 28) 60),Z2411,Z3703⟩,⟨Z574,(R u28 Z1612 28),(R u60 Z2655 60),Z3899⟩,⟨Z788,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u117 117),(R u60 (R u57 Z3001 57) 60),Z3984⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4094,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u71 Z1167 71),Z2250,Z3384⟩,⟨(R u65 Z415 65),Z1495,Z2458,Z3760⟩,⟨(R Z625 u5 5),Z1659,(R Z2829 u56 56),Z3919⟩,⟨Z808,(R u120 Z2054 120),(R u60 (R u28 Z3071 28) 60),(R Z4005 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4122,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u120 Z1228 120),(R u101 Z2304 101),Z3563⟩,⟨Z462,(R u126 Z1536 126),(R u57 Z2499 57),Z3805⟩,⟨Z677,Z1735,(R u57 Z2916 57),Z3943⟩,⟨Z883,(R u121 Z2106 121),(R u126 (R u118 Z3204 118) 126),(R Z4027 u90 90)⟩⟩,⟨⟨⟨Z247,(R Z4157 u114 114),Z247,Z247⟩,(R u28 Z1347 28),(R u126 Z2358 126),Z3619⟩,⟨Z514,Z1584,Z2618,Z3862⟩,⟨(R u71 Z740 71),Z1843,(R u121 Z2938 121),Z3963⟩,⟨Z966,(R Z2168 u122 122),Z3260,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4072,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R (R Z1074 u69 69) u86 86) u117 117),(R u60 Z2226 60),Z3322⟩,⟨(R u71 Z365 71),(R u60 (R u28 Z1409 28) 60),Z2418,Z3712⟩,⟨Z581,Z1630,(R u60 Z2667 60),(R Z3904 u90 90)⟩,⟨Z795,(R Z1931 u54 54),(R u57 Z3011 57),Z3989⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4105,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1177,Z2256,Z3390⟩,⟨Z436,Z1500,Z2474,Z3776⟩,⟨Z635,(R u37 (R u1 Z1678 1) 37),(R u120 Z2841 120),Z3924⟩,⟨(R u65 Z840 65),(R Z2059 u102 102),(R u57 Z3117 57),(R Z4012 u86 86)⟩⟩,⟨⟨⟨Z178,Z4133,Z178,Z178⟩,(R u57 Z1248 57),(R u101 Z2313 101),Z3570⟩,⟨Z477,Z1557,Z2544,Z3824⟩,⟨Z690,(R (R Z1763 u102 102) u114 114),(R u57 Z2921 57),Z3947⟩,⟨(R (R (R Z916 u86 86) u90 90) u114 114),Z2135,Z3231,Z4034⟩⟩,⟨⟨(R Z270 u5 5),Z1381,(R u126 Z2367 126),Z3644⟩,⟨Z525,Z1589,Z2637,Z3868⟩,⟨(R u71 Z748 71),Z1849,(R u121 Z2942 121),Z3968⟩,⟨Z999,Z2193,Z3264,Z4053⟩⟩⟩,⟨⟨⟨⟨Z35,Z4079,Z35,Z35⟩,(R Z1102 u54 54),(R u60 Z2233 60),Z3328⟩,⟨(R u71 Z369 71),(R u60 (R u28 Z1414 28) 60),Z2427,Z3718⟩,⟨(R Z595 u92 92),Z1642,(R u120 Z2692 120),Z3908⟩,⟨Z799,(R u37 (R u7 Z1974 7) 37),(R u121 Z3036 121),(R Z3993 u114 114)⟩⟩,⟨⟨⟨Z88,Z4109,Z88,Z88⟩,Z1196,Z2264,Z3445⟩,⟨Z447,Z1506,Z2484,Z3783⟩,⟨(R Z646 u69 69),(R u101 (R u65 Z1704 65) 101),(R u120 (R u118 Z2889 118) 120),(R Z3928 u114 114)⟩,⟨(R u65 Z851 65),(R u57 Z2074 57),(R u126 (R u121 Z3132 121) 126),(R Z4019 u90 90)⟩⟩,⟨⟨⟨Z183,Z4140,Z183,Z183⟩,(R u121 Z1276 121),Z2329,Z3593⟩,⟨(R Z487 u90 90),Z1568,Z2565,Z3835⟩,⟨Z702,Z1799,(R u57 Z2925 57),Z3951⟩,⟨Z947,Z2141,Z3235,Z4038⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1387,Z2382,Z3658⟩,⟨Z532,Z1594,Z2642,Z3882⟩,⟨Z762,Z1866,(R u60 (R u57 Z2948 57) 60),Z3973⟩,⟨Z1009,Z2203,(R u60 Z3283 60),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4089,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u7 Z1149 7),(R u60 Z2239 60),Z3352⟩,⟨(R u1 Z389 1),Z1470,Z2434,Z3724⟩,⟨Z599,(R Z1655 u92 92),(R Z2722 u54 54),Z3913⟩,⟨Z803,(R u101 (R u71 Z2000 71) 101),(R u121 Z3040 121),(R Z4000 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4118,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u120 Z1217 120),(R Z2273 u124 124),Z3505⟩,⟨Z457,Z1514,Z2488,Z3789⟩,⟨Z657,Z1726,(R u120 (R u118 Z2900 118) 120),Z3939⟩,⟨Z873,(R u121 Z2093 121),(R u121 Z3144 121),(R Z4023 u90 90)⟩⟩,⟨⟨⟨Z187,(R Z4147 u114 114),Z187,Z187⟩,(R u28 Z1302 28),Z2340,Z3610⟩,⟨Z493,Z1580,Z2595,Z3858⟩,⟨(R u7 Z723 7),Z1818,(R u57 Z2929 57),Z3955⟩,⟨Z954,Z2158,Z3255,Z4042⟩⟩,⟨⟨(R u71 Z327 71),(R Z1391 u92 92),Z2388,Z3670⟩,⟨Z541,Z1600,Z2646,Z3886⟩,⟨Z774,Z1870,(R u57 Z2955 57),(R Z3980 u86 86)⟩,⟨(R Z1020 u92 92),Z2218,(R u120 Z3298 120),Z4064⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2225677 ok2225677)
