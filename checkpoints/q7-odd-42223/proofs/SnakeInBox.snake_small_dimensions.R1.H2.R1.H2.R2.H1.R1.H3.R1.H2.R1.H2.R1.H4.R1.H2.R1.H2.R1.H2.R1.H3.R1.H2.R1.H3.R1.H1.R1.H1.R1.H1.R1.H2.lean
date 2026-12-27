import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s2478404 : Store4 := (node (node (node (node (node (lf 286739) (lf 8523341879) (lf 1859795) (lf 286739)) (node (lf 14295408787) (lf 14027423888) (lf 2105473) (lf 14295408787)) (node (lf 11208532131) (lf 14967070875) (lf 3424585) (lf 11208532131)) (node (lf 7449468967) (lf 57731273498665) (lf 126455112319016) (lf 7449468967))) (node (node (lf 1122313) (lf 117111747322053) (lf 17114800375) (lf 1122313)) (node (lf 118209782161559) (lf 12544200348022960848916) (lf 3260687) (lf 118209782161559)) (node (lf 125905424130181) (lf 8523603999) (lf 3359067) (lf 125905424130181)) (node (lf 450611) (lf 128108474212521) (lf 1638472) (lf 450611))) (node (node (lf 139277) (lf 15436677319) (lf 13872528070710125199416) (lf 139277)) (node (lf 7969822190145161576596) (lf 12618104419007622332438) (lf 3440925) (lf 7969822190145161576596)) (node (lf 819750800968704162) (lf 15772475619) (lf 3285391) (lf 819750800968704162)) (node (lf 3825655849) (lf 7315693645) (lf 136354743648356) (lf 3825655849))) (node (node (lf 14027202705) (lf 876635) (lf 2105565) (lf 14027202705)) (node (lf 6375596059) (lf 136903762026697) (lf 3473719) (lf 6375596059)) (node (lf 8560118009301034123400) (lf 1892455) (lf 3383707) (lf 8560118009301034123400)) (node (lf 16711622825) (lf 958515) (lf 16711622825) (lf 16711622825)))) (node (node (node (lf 1335443) (lf 139650795946142) (lf 7852564565) (lf 1335443)) (node (lf 14295408773) (lf 6107619411) (lf 17249067257) (lf 14295408773)) (node (lf 1017906985415508131) (lf 761947) (lf 3342667) (lf 1017906985415508131)) (node (lf 11745452199) (lf 66527500738633) (lf 109963377180726) (lf 11745452199))) (node (node (lf 22541666164741) (lf 125907571875973) (lf 17114783975) (lf 22541666164741)) (node (lf 819742003801809042) (lf 119311307530437) (lf 3490065) (lf 819742003801809042)) (node (lf 30239321546787) (lf 122610177982622) (lf 3408225) (lf 30239321546787)) (node (lf 1351829) (lf 1925227) (lf 125358553464916) (lf 1351829))) (node (node (lf 1302673) (lf 57729796874311) (lf 1153058410315055288) (lf 1302673)) (node (lf 1269787) (lf 119311441649815) (lf 3211559) (lf 1269787)) (node (lf 26940786663433) (lf 107598678076773038304280644) (lf 3506547) (lf 26940786663433)) (node (lf 66524279136281) (lf 69826438324327) (lf 2031736) (lf 66524279136281))) (node (node (lf 5570207763) (lf 1925339) (lf 69826438225983) (lf 5570207763)) (node (lf 12819112095) (lf 1117012018962530504) (lf 3522875) (lf 12819112095)) (node (lf 876587) (lf 108203214755541699262988326) (lf 3506559) (lf 876587)) (node (lf 1414197357364789290) (lf 974899) (lf 1414197357364789290) (lf 1414197357364789290)))) (node (node (node (lf 1409359877) (lf 175930450886712) (lf 8121147479) (lf 1409359877)) (node (lf 30238650343447) (lf 14295916691) (lf 3252619) (lf 30238650343447)) (node (lf 6778298403) (lf 14832804045) (lf 3391829) (lf 6778298403)) (node (lf 16040583343) (lf 136904835916005) (lf 126456051843126) (lf 16040583343))) (node (node (lf 40133852274697) (lf 1026932878649892996) (lf 16577781943) (lf 40133852274697)) (node (lf 10330428896601853558792) (lf 990910679573217428) (lf 3277079) (lf 10330428896601853558792)) (node (lf 56628540203047) (lf 193522637193296) (lf 3375461) (lf 56628540203047)) (node (lf 93696104730989123407855638) (lf 16040960235) (lf 139652204838996) (lf 93696104730989123407855638))) (node (node (lf 1187857) (lf 110514274869385) (lf 8523833435) (lf 1187857)) (node (lf 745499) (lf 9076770979996205891734) (lf 3375401) (lf 745499)) (node (lf 89464347790445215167578120) (lf 107598678076773038304034852) (lf 3424633) (lf 89464347790445215167578120)) (node (lf 66524279021593) (lf 1648386740300103726) (lf 66524279021593) (lf 66524279021593))) (node (node (lf 945840594210685075) (lf 14027432133) (lf 115457138711701987074490430) (lf 945840594210685075)) (node (lf 12819095703) (lf 8255152219) (lf 3440961) (lf 12819095703)) (node (lf 7315267621) (lf 9076870068535266394278) (lf 116558433779736) (lf 7315267621)) (node (lf 516151) (lf 811059) (lf 516151) (lf 516151)))) (node (node (node (lf 11074084997) (lf 1613893) (lf 8523800631) (lf 11074084997)) (node (lf 100615582834835) (lf 981902380739747986) (lf 3547567) (lf 100615582834835)) (node (lf 125905424130211) (lf 8523604059) (lf 3539285) (lf 125905424130211)) (node (lf 401449) (lf 136904835915945) (lf 116561655005256) (lf 401449))) (node (node (lf 92919001391241) (lf 179226167279687) (lf 113643749955258445950943288) (lf 92919001391241)) (node (lf 119307280507029) (lf 1761367) (lf 3473689) (lf 119307280507029)) (node (lf 127005875314855) (lf 6913024035) (lf 3359079) (lf 127005875314855)) (node (lf 1107989974287311014) (lf 16040943787) (lf 136353804124246) (lf 1107989974287311014))) (node (node (lf 11879456905) (lf 8560226109437932765320) (lf 2056427) (lf 11879456905)) (node (lf 156136825372684) (lf 119311441764505) (lf 3522861) (lf 156136825372684)) (node (lf 128104447402149) (lf 1062977070778040484) (lf 3187075) (lf 128104447402149)) (node (lf 101717107875993) (lf 974965) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 5704458261) (lf 5436448785) (lf 9445881521099733975230) (lf 5704458261)) (node (lf 1335331) (lf 14832853203) (lf 3547567) (lf 1335331)) (node (lf 1351139265060618252) (lf 9076870067985174806694) (lf 109962437656616) (lf 1351139265060618252)) (node (lf 4228309023) (lf 2023651) (lf 4228309023) (lf 4228309023))))) (node (node (node (node (lf 141839281831940) (lf 8523341855) (lf 137455464104146) (lf 141839281831940)) (node (lf 10268876933) (lf 1728595) (lf 8658083961) (lf 10268876933)) (node (lf 15235063971) (lf 9224371956933029675162) (lf 3162443) (lf 15235063971)) (node (lf 7449600047) (lf 66527500755017) (lf 1376296) (lf 7449600047))) (node (node (lf 13745036271621) (lf 125907840344261) (lf 16712130791) (lf 13745036271621)) (node (lf 100615985488019) (lf 12544308438262509879316) (lf 3293455) (lf 100615985488019)) (node (lf 15369281669) (lf 12913288357382577635358) (lf 3318163) (lf 15369281669)) (node (lf 3691405347) (lf 136904835670185) (lf 136352864600136) (lf 3691405347))) (node (node (lf 106501) (lf 15436792007) (lf 141303956185305) (lf 106501)) (node (lf 7969822186296669536392) (lf 12618104422856248573974) (lf 3522845) (lf 7969822186296669536392)) (node (lf 1035923583082487970) (lf 15504007331) (lf 3309935) (lf 1035923583082487970)) (node (lf 3825655833) (lf 15906726117) (lf 1884262) (lf 3825655833))) (node (node (lf 1204243) (lf 181426532859980) (lf 140754267504860) (lf 1204243)) (node (lf 6375596055) (lf 119311307448473) (lf 3506487) (lf 6375596055)) (node (lf 8560118009301034107016) (lf 61029942616103) (lf 3408255) (lf 8560118009301034107016)) (node (lf 16711622809) (lf 1007735) (lf 16711622809) (lf 16711622809)))) (node (node (node (lf 10872832132) (lf 4228325425) (lf 2023543) (lf 10872832132)) (node (lf 954846693886673028) (lf 5839151123) (lf 3187075) (lf 954846693886673028)) (node (lf 1351717) (lf 761941) (lf 3178833) (lf 1351717)) (node (lf 12819226795) (lf 66527500738601) (lf 116560447045686) (lf 12819226795))) (node (node (lf 40133852209157) (lf 125908377247941) (lf 17114783959) (lf 40133852209157)) (node (lf 963857191877664914) (lf 117112149942421) (lf 3227925) (lf 963857191877664914)) (node (lf 30239724216359) (lf 139652943790238) (lf 3440993) (lf 30239724216359)) (node (lf 12349374612) (lf 7449960547) (lf 126458065109076) (lf 12349374612))) (node (node (lf 1433745) (lf 44535120437257) (lf 1121531562716496056) (lf 1433745)) (node (lf 2080595987) (lf 9076798002144061571270) (lf 3227943) (lf 2080595987)) (node (lf 57727649128487) (lf 107598678076773038304280612) (lf 3252619) (lf 57727649128487)) (node (lf 3825541145) (lf 69826438324271) (lf 2080894) (lf 3825541145))) (node (node (lf 5570256915) (lf 15705260236) (lf 115457138711704186634747966) (lf 5570256915)) (node (lf 14966595743) (lf 977398781112287384) (lf 3350935) (lf 14966595743)) (node (lf 11678343330) (lf 128108608643271) (lf 3539327) (lf 11678343330)) (node (lf 1414197357364789274) (lf 1007699) (lf 1414197357364789274) (lf 1414197357364789274)))) (node (node (node (lf 2483101701) (lf 175930450886704) (lf 8121147447) (lf 2483101701)) (node (lf 47832447000599) (lf 14698602707) (lf 3350935) (lf 47832447000599)) (node (lf 6778331173) (lf 121510666338508) (lf 3424597) (lf 6778331173)) (node (lf 1450033) (lf 128108608659657) (lf 1490998) (lf 1450033))) (node (node (lf 40134926082057) (lf 1026937276964839556) (lf 16577650871) (lf 40134926082057)) (node (lf 1261038683667218440) (lf 972894631594852500) (lf 3375385) (lf 1261038683667218440)) (node (lf 10846928735012546469922) (lf 193522637176912) (lf 3391845) (lf 10846928735012546469922)) (node (lf 93696104730989123407757334) (lf 15906726115) (lf 125358687682646) (lf 93696104730989123407757334))) (node (node (lf 5435957257) (lf 119310502125705) (lf 1040507) (lf 5435957257)) (node (lf 14631026843) (lf 9076798002144061472918) (lf 3424553) (lf 14631026843)) (node (lf 89464347826477860678582280) (lf 128108474425509) (lf 3449251) (lf 89464347826477860678582280)) (node (lf 12416639145) (lf 140203773485287) (lf 12416639145) (lf 12416639145))) (node (node (lf 1220629) (lf 14832738501) (lf 141304358887615) (lf 1220629)) (node (lf 14966579351) (lf 6376087579) (lf 3473729) (lf 14966579351)) (node (lf 7315267597) (lf 8781695141208057757862) (lf 1245208) (lf 7315267597)) (node (lf 516143) (lf 679987) (lf 516143) (lf 516143)))) (node (node (node (lf 11074183301) (lf 55530505183301) (lf 7986798679) (lf 11074183301)) (node (lf 118207768879251) (lf 1744981) (lf 3162383) (lf 118207768879251)) (node (lf 15369281699) (lf 6376087583) (lf 3359063) (lf 15369281699)) (node (lf 401425) (lf 128108608430249) (lf 117661166649416) (lf 401425))) (node (node (lf 110512261243017) (lf 179227241136199) (lf 13872528070710259515448) (lf 110512261243017)) (node (lf 119307280507017) (lf 52232641372183) (lf 3490073) (lf 119307280507017)) (node (lf 100617059360931) (lf 15504023779) (lf 3457383) (lf 100617059360931)) (node (lf 1107989974287310998) (lf 9224444023324234498218) (lf 139652339056726) (lf 1107989974287310998))) (node (node (lf 14026940553) (lf 8560262138234951729288) (lf 2056411) (lf 14026940553)) (node (lf 156136825323532) (lf 136903762043081) (lf 3359031) (lf 156136825323532)) (node (lf 6789194545579406164104) (lf 1044961022799544484) (lf 3219847) (lf 6789194545579406164104)) (node (lf 136901614297257) (lf 1007733) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 5704425477) (lf 5436416017) (lf 9445881521099197104318) (lf 5704425477)) (node (lf 2886000675) (lf 16846135515) (lf 3227975) (lf 2886000675)) (node (lf 3288719399) (lf 1908841) (lf 116559507521576) (lf 3288719399)) (node (lf 8523341879) (lf 2023635) (lf 8523341879) (lf 8523341879))))) (node (node (node (node (lf 1204357) (lf 140200551833775) (lf 8121131109) (lf 1204357)) (node (lf 117108257235077) (lf 5839167571) (lf 1056895) (lf 117108257235077)) (node (lf 11476983971) (lf 1810525) (lf 3195211) (lf 11476983971)) (node (lf 11879702695) (lf 66527500754985) (lf 136350717116456) (lf 11879702695))) (node (node (lf 22541129293829) (lf 112713432342661) (lf 16712130775) (lf 22541129293829)) (node (lf 118209782145171) (lf 12544308434414017740820) (lf 3326223) (lf 118209782145171)) (node (lf 1026913085091496068) (lf 140202699612375) (lf 3342687) (lf 1026913085091496068)) (node (lf 3691405331) (lf 1049465172316979368) (lf 139651399532616) (lf 3691405331))) (node (node (lf 630797) (lf 44535120453701) (lf 1153058410315186392) (lf 630797)) (node (lf 7969822190145161576584) (lf 122610110882003) (lf 3359011) (lf 7969822190145161576584)) (node (lf 1035927981531652258) (lf 1053968771944571042) (lf 3482023) (lf 1035927981531652258)) (node (lf 8120639543) (lf 15906676941) (lf 136354877866086) (lf 8120639543))) (node (node (lf 1812111379) (lf 1794253) (lf 2089087) (lf 1812111379)) (node (lf 6375858207) (lf 136903762026649) (lf 3522871) (lf 6375858207)) (node (lf 385067) (lf 108203214782563847118798918) (lf 3441023) (lf 385067)) (node (lf 136901614182553) (lf 974947) (lf 136901614182553) (lf 136901614182553)))) (node (node (node (lf 1089541) (lf 175926021652528) (lf 8523817079) (lf 1089541)) (node (lf 1237015) (lf 14430150867) (lf 3195139) (lf 1237015)) (node (lf 2751766563) (lf 761933) (lf 3211601) (lf 2751766563)) (node (lf 12819226791) (lf 57731139051561) (lf 117659958689846) (lf 12819226791))) (node (node (lf 40134925950981) (lf 125908377182341) (lf 17114783927) (lf 40134925950981)) (node (lf 1253401) (lf 119311307415701) (lf 3326229) (lf 1253401)) (node (lf 56628540153895) (lf 1585337443887579216) (lf 3490145) (lf 56628540153895)) (node (lf 93694038668630720082395158) (lf 8255299691) (lf 1736788) (lf 93694038668630720082395158))) (node (node (lf 1433759) (lf 12101532526851584983048) (lf 1153058409375531192) (lf 1433759)) (node (lf 253979) (lf 8191327264458147414166) (lf 3309863) (lf 253979)) (node (lf 89462576903014139050622984) (lf 107598382910851810972958756) (lf 3375481) (lf 89462576903014139050622984)) (node (lf 8120639529) (lf 69826438291503) (lf 139654620758136) (lf 8120639529))) (node (node (lf 10134659219) (lf 6241787981) (lf 115457138711704186634616894) (lf 10134659219)) (node (lf 12819095707) (lf 6376104027) (lf 3375425) (lf 12819095707)) (node (lf 3288686629) (lf 131407277777063) (lf 92369177608216) (lf 3288686629)) (node (lf 1414197357364723738) (lf 1007667) (lf 1414197357364723738) (lf 1414197357364723738)))) (node (node (node (lf 4630585349) (lf 1441222253663944752) (lf 8523800679) (lf 4630585349)) (node (lf 47832447049751) (lf 14430134419) (lf 3449251) (lf 47832447049751)) (node (lf 6778298373) (lf 1826911) (lf 3473749) (lf 6778298373)) (node (lf 401455) (lf 128108608659625) (lf 136351656640566) (lf 401455))) (node (node (lf 110510650499205) (lf 1630279) (lf 2039929) (lf 110510650499205)) (node (lf 1261038683667202056) (lf 990909030104334484) (lf 3408153) (lf 1261038683667202056)) (node (lf 100616656707747) (lf 1859683) (lf 3424613) (lf 100616656707747)) (node (lf 105015642742935) (lf 16040943843) (lf 126458199326806) (lf 105015642742935))) (node (node (lf 10035389090457605734408) (lf 128106595147913) (lf 1007707) (lf 10035389090457605734408)) (node (lf 156132396138508) (lf 9076798001593970114710) (lf 3457321) (lf 156132396138508)) (node (lf 89464347826477860678565896) (lf 128108474179749) (lf 3506553) (lf 89464347826477860678565896)) (node (lf 12416639129) (lf 131407344877742) (lf 12416639129) (lf 12416639129))) (node (node (lf 5704425491) (lf 15906480325) (lf 9445881521099734106334) (lf 5704425491)) (node (lf 14966841503) (lf 104576584825608357357961242) (lf 3506497) (lf 14966841503)) (node (lf 7315169293) (lf 9076843046387410583718) (lf 136349643374616) (lf 7315169293)) (node (lf 516127) (lf 111830139851395718072385586) (lf 516127) (lf 516127)))) (node (node (node (lf 13221666949) (lf 55531042054213) (lf 7986798647) (lf 13221666949)) (node (lf 100615985504407) (lf 46734814781461) (lf 3211535) (lf 100615985504407)) (node (lf 11342749829) (lf 8523604055) (lf 3424599) (lf 11342749829)) (node (lf 3288670225) (lf 136904835899593) (lf 125357748158536) (lf 3288670225))) (node (node (lf 900803498022609028) (lf 127008023060679) (lf 13872496543863466164280) (lf 900803498022609028)) (node (lf 6789122479188201341064) (lf 12618104422856248672326) (lf 3522841) (lf 6789122479188201341064)) (node (lf 127005875298467) (lf 15772459235) (lf 3211631) (lf 127005875298467)) (node (lf 1107986675685179542) (lf 1941613) (lf 126459138850916) (lf 1107986675685179542))) (node (node (lf 11879587985) (lf 8560262142083443769480) (lf 17114816747) (lf 11879587985)) (node (lf 1302559) (lf 119311441666201) (lf 3408183) (lf 1302559)) (node (lf 8560118009301034123428) (lf 1062975421309026468) (lf 3416479) (lf 8560118009301034123428)) (node (lf 136901614297241) (lf 958563) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 10182981044251920580612) (lf 1513254010118275088) (lf 9445881518900173848766) (lf 10182981044251920580612)) (node (lf 3422871587) (lf 14967070931) (lf 3342663) (lf 3422871587)) (node (lf 7449485359) (lf 66527500755045) (lf 117659019165736) (lf 7449485359)) (node (lf 8523341871) (lf 2056419) (lf 8523341871) (lf 8523341871))))) (node (node (node (node (lf 1335429) (lf 140200551833759) (lf 8121131093) (lf 1335429)) (node (lf 14295441557) (lf 6107603027) (lf 1056889) (lf 14295441557)) (node (lf 15235080355) (lf 6241869909) (lf 3244363) (lf 15235080355)) (node (lf 12819243183) (lf 57731273269289) (lf 139649252048936) (lf 12819243183))) (node (node (lf 40133315338245) (lf 125908377215173) (lf 16712130743) (lf 40133315338245)) (node (lf 118209782210711) (lf 12544308438262509764628) (lf 3457297) (lf 118209782210711)) (node (lf 1368103) (lf 140202699579551) (lf 3375457) (lf 1368103)) (node (lf 417827) (lf 1117020816129196200) (lf 117661971955796) (lf 417827))) (node (node (lf 148437157003280) (lf 40136939708425) (lf 1153058410315186360) (lf 148437157003280)) (node (lf 7969822190145161560200) (lf 122610110881943) (lf 3391779) (lf 7969822190145161560200)) (node (lf 1384489) (lf 59930162274341) (lf 3359091) (lf 1384489)) (node (lf 31339772715033) (lf 1957999) (lf 139653412798566) (lf 31339772715033))) (node (node (lf 3422724115) (lf 1925325) (lf 69827243663423) (lf 3422724115)) (node (lf 10805829787) (lf 136903761928345) (lf 3359035) (lf 10805829787)) (node (lf 352291) (lf 108203214782563847118798886) (lf 3473791) (lf 352291)) (node (lf 1414164371210584090) (lf 974931) (lf 1414164371210584090) (lf 1414164371210584090)))) (node (node (node (lf 872488965) (lf 1441222253663944752) (lf 8121147495) (lf 872488965)) (node (lf 30238247673875) (lf 14698586323) (lf 3227907) (lf 30238247673875)) (node (lf 55528088969251) (lf 14832853205) (lf 3375445) (lf 55528088969251)) (node (lf 16040452263) (lf 66527500509225) (lf 125356540198966) (lf 16040452263))) (node (node (lf 22541666230281) (lf 954875284611965060) (lf 16577781975) (lf 22541666230281)) (node (lf 1261038683667218452) (lf 990910679573217476) (lf 3211543) (lf 1261038683667218452)) (node (lf 56628540137507) (lf 193522637193308) (lf 3514795) (lf 56628540137507)) (node (lf 93696104730989123407855654) (lf 7449960491) (lf 136353669906516) (lf 93696104730989123407855654))) (node (node (lf 11678236816) (lf 128106595147973) (lf 8523833451) (lf 11678236816)) (node (lf 221203) (lf 9076798002144061571222) (lf 3326247) (lf 221203)) (node (lf 89464347826477860678582308) (lf 107598678058756990325784612) (lf 3408249) (lf 89464347826477860678582308)) (node (lf 8120639513) (lf 1648378493627318318) (lf 8120639513) (lf 8120639513))) (node (node (lf 14161207443) (lf 5167947789) (lf 115457138711704186097745982) (lf 14161207443)) (node (lf 14966579355) (lf 6241869907) (lf 3408193) (lf 14966579355)) (node (lf 3288637453) (lf 9076870068535266394310) (lf 100065759117336) (lf 3288637453)) (node (lf 1564735) (lf 811091) (lf 1564735) (lf 1564735)))) (node (node (node (lf 10000343173) (lf 175930450837552) (lf 8523800663) (lf 10000343173)) (node (lf 10256777031044749778962) (lf 14698569875) (lf 3514795) (lf 10256777031044749778962)) (node (lf 11342749859) (lf 6376087639) (lf 3490133) (lf 11342749859)) (node (lf 3288719401) (lf 136904835915977) (lf 139650191573046) (lf 3288719401))) (node (node (lf 92919001325701) (lf 56630687899719) (lf 13872528070710259515496) (lf 92919001325701)) (node (lf 84122774184073) (lf 990910679573102740) (lf 3424537) (lf 84122774184073)) (node (lf 100617059377319) (lf 6913040483) (lf 3457381) (lf 100617059377319)) (node (lf 855785096552431766) (lf 16846282987) (lf 1753174) (lf 855785096552431766))) (node (node (lf 10805715081) (lf 128106595131529) (lf 2089211) (lf 10805715081)) (node (lf 156136825372692) (lf 136903762043093) (lf 3522857) (lf 156136825372692)) (node (lf 92919941079177) (lf 1062977070778040516) (lf 3539321) (lf 92919941079177)) (node (lf 16711622839) (lf 139654017663150) (lf 16711622839) (lf 16711622839))) (node (node (lf 1677893637) (lf 5436448841) (lf 9445881521099734106302) (lf 1677893637)) (node (lf 10805821584) (lf 14967087323) (lf 3522881) (lf 10805821584)) (node (lf 1351106279309082636) (lf 9076870068535266164902) (lf 100066832859176) (lf 1351106279309082636)) (node (lf 1040447) (lf 2056439) (lf 1040447) (lf 1040447)))) (node (node (node (lf 13221798021) (lf 55530236715013) (lf 7986667575) (lf 13221798021)) (node (lf 118208171548823) (lf 12544308438262509879364) (lf 3244303) (lf 118208171548823)) (node (lf 15369314469) (lf 6376054815) (lf 3490135) (lf 15369314469)) (node (lf 11879694480) (lf 136904835899561) (lf 126457259802696) (lf 11879694480))) (node (node (lf 900812294115631236) (lf 14362935495) (lf 13872528070710259417144) (lf 900812294115631236)) (node (lf 7969714099905612644488) (lf 12618104422856248672278) (lf 3391773) (lf 7969714099905612644488)) (node (lf 127005875364007) (lf 15369789603) (lf 3244399) (lf 127005875364007)) (node (lf 1515577) (lf 7315742821) (lf 1867876) (lf 1515577))) (node (node (lf 14027071633) (lf 8560262142083443753096) (lf 2105581) (lf 14027071633)) (node (lf 4228112411) (lf 136903762043033) (lf 3424567) (lf 4228112411)) (node (lf 8560118005452542083208) (lf 1062977070777794724) (lf 3359103) (lf 8560118005452542083208)) (node (lf 12416524441) (lf 958547) (lf 12416524441) (lf 12416524441))) (node (node (lf 10268876947) (lf 114912724066449) (lf 9408965512754617893054) (lf 10268876947)) (node (lf 87650737709102135901454371) (lf 16846151899) (lf 3408201) (lf 87650737709102135901454371)) (node (lf 4228243495) (lf 57731273498697) (lf 125355600674856) (lf 4228243495)) (node (lf 8523341855) (lf 2056403) (lf 8523341855) (lf 8523341855))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20c2e7c1170015 0xdf42e145d180fe 0xfcc0d845d38b7e 0x25418f81f9057e) (w 0xa841ef82a6812b 0xc7e03f800a8543 0x175608b811d0015 0x98c247854b0a0d)) (q (w 0x157428845d78006 0xc3c188826a8bb3 0x13de24c84f68bb7 0x123a29bc5450a6d) (w 0x1272247c0030922 0xc023848d0ab6 0x10c06780cd0923 0x13c2021c0db01ae))) (q (q (w 0x177e2a885dd8aa6 0x178e21e85e18422 0x492081c1030689 0x178a2f2c0050012) (w 0x136a2f3c407090e 0x17ae27685e98ac2 0x664096820d035e 0x14e22f6c41d0382)) (q (w 0x78422345398ac2 0x17c60eb84468bdf 0x145a2f9c2e50891 0x124c2524497892e) (w 0x129627e8493808e 0x8ba27ec54707e9 0xd6c1ac827584ea 0xa341654517867e)))) (q (q (q (w 0x17d62b084ec8a8f 0x9aa2fbc28f0805 0x154c28e45f9878a 0xf5a2fdc5650a3b) (w 0xdd41bb83410322 0x137a2fec1390372 0x17fe2b284df8aa6 0x180604080890015)) (q (w 0x180e08d81230015 0x181619d839506e1 0x1542303c2910015 0x15842af46098aa6) (w 0x1836185832e8c17 0x157a272c49909c9 0xa34168455f8bea 0x183e2ae85288beb))) (q (q (w 0x78c308c2e50895 0x110c1aa82b28c27 0x110e297852c86ab 0x14b62118391088d) (w 0xaa620082a906b5 0x2aa30ac2190565 0x185e0dc81bd01e2 0x98c24e855b0a09)) (q (w 0x15842594619808e 0xb5c22444db89b6 0x17a4268461b884a 0x1876305852689a3) (w 0x84a2f6c1f10bd9 0xe7c226461f8abe 0xe44222462183c2 0x109c22446238846))))) (q (q (q (q (w 0xf0c2fc462583ae 0xb9c16e85b88bf3 0x21c17180c28c4f 0x14d62a985348c53) (w 0x16ba315c29100e1 0x1672316c2e705c6 0x45c18f462f823e 0x18ce1d185c88c63)) (q (w 0x153a226c2e70899 0x130406d46358bb2 0x183c28844c1892a 0x1fc06145118666) (w 0x18aa307c5d505ce 0xc2c15346378102 0xc2c2438510854f 0x8ca153c407054e))) (q (q (w 0x8ce12e825b04e2 0x13c424a85510875 0x144c18584c084e3 0x157429942a5854a) (w 0x130624c84c2892b 0x61c261c0e9009d 0xcdc1be834e8a67 0x18e609a81bc8aa3)) (q (w 0x18aa31dc22706b5 0x30a31ec5d50352 0x18c60ef862d0c62 0x183e0b1860f0b81) (w 0x18fe0ef811f02c5 0x17460b185d10185 0x174431382850549 0x18c431f860f0812)))) (q (q (q (w 0xa962d081df02c6 0x17460af8185033d 0x2f40cf804d01ed 0xa940ef85d10352) (w 0x440288027011a 0x34010800f002a 0x108c2128242801b 0x3431985a0801f)) (q (w 0xa9c2d6400d804e 0x85a026c1df0c52 0x10bc168419f8bbe 0x8402642a5847a) (w 0x2340298011002a 0x7c4106404d801a 0x21c31e81aa8ba3 0x1fc0d5460f83be))) (q (q (w 0x18ce007844a8c63 0x57a31ec45708c5 0x81c0dd463f8272 0x157425f4641885a) (w 0x190e08c815e897f 0x13a322c4270895 0x4040b14647826e 0x104c21d464982c2)) (q (w 0xe8c226464b880e 0xc74236444d83ca 0x193e243843a8c9b 0x714328c19f0875) (w 0x47c0d546538826 0x39e07380f68cab 0x1664043860f017a 0x8402681df054e)))))) (q (q (q (q (q (w 0x9c0288011002a 0x15cc006808d00a6 0x1414131400d8046 0x5621981ba8023) (w 0x160a011c22706ad 0x6c2006c025001a 0x144a012c4190402 0xe3c22040278aa6)) (q (w 0xfa41f6846c809b 0x14e22981e880a3 0xa9e23883e308dd 0xcaa237c285057d) (w 0xdd2077c0ef0602 0x11c611e82a50802 0x144e20283370695 0x183e050823d05a1))) (q (q (w 0x122e245850304c5 0x10ea042c0850565 0xd6a281c40d0906 0x9aa32bc121045a) (w 0xe4c1ad422b8456 0xad232cc33b044e 0x196e13585db051e 0x146a32ec3c3078a)) (q (w 0x4b40a7451b8ac2 0x4b40d7465f8702 0xe5c2384661883a 0xe4c1ba44718846) (w 0x198e19d842f047a 0xf6621f83d90881 0x12da21fc0a10379 0x2bc10684418bba)))) (q (q (q (w 0x6f40dc808d03de 0x12ee29784ba8ccb 0xd62333c1350371 0x63c1eb4669872a) (w 0x2d2335c37506de 0xe74222466d8066 0x19c616f84488cdf 0xc2c339c21d0541)) (q (w 0x19de22b85ca8ceb 0x12e233cc3370691 0x175a25cc4d50a8a 0x98a26ac111077e) (w 0x177426945078a0e 0x177603c866c8baf 0x1360e6819f0099 0xa8a269c55309a5))) (q (q (w 0x1044142843d0c6a 0x67e0cf83d8887b 0x4e40dc467b890e 0x19fe27b82128cfb) (w 0x11122f6c1a10bd9 0x6640264681872e 0x127624e8046809b 0x12da24cc4990979)) (q (w 0x8dc1b444b78aa6 0x24c20f81b0897b 0x1a1609a86168d07 0x124233cc21d0cf1) (w 0x1a0a047c091011e 0x7c40d0820d0bd6 0xec12d40918386 0xcaa248c2e70746))))) (q (q (q (q (w 0x634261468785ee 0xc0a261c1bd0376 0x7842254303861e 0x1a2e0eb81ba8d13) (w 0x1a3634185eb0421 0x98a347c5d50355 0x107c2cb45098a12 0x10742cb46918b76)) (q (w 0xa4c19545978b8e 0xaf22e3c2d105a6 0x2f2144c289062e 0xfdc23d43178032) (w 0x81c02743f788fa 0x4e41ea447b840a 0xfdc23c83b70372 0xe142cf43b7885a))) (q (q (w 0xe0c2c043f78af2 0x191a1fbc3f7071e 0x2760dd81b9013a 0xd3a23ec2850545) (w 0xda214ec3ef053a 0x150425042bb8576 0x10bc11e82d28943 0xb341fd82d28a83)) (q (w 0xb4e2178604859b 0x11e214ec29d053d 0x6ea17dc2fb05ee 0x1532302c433014e) (w 0x156c29e46478c16 0x98e13183cf0a0a 0x4221e7c56109f9 0x17429944fd867e)))) (q (q (q (w 0x139e2b084e680bb 0x16fa274c4f909d1 0x123400145058716 0x123625080468007) (w 0x1542250c4270d15 0x6840124533880a 0x144e1be8512804b 0xc0a238c2db08e1)) (q (w 0x107c04a4303851e 0x2760ec809c812b 0x172a2a8c1d30bf9 0x127c02345fd8912) (w 0x126e24d8046893f 0x152023c4a3008d 0x129c02a44a38952 0x129e26380fe80ab))) (q (q (w 0xbd207fc4c501fd 0x15241fa42f58a42 0x3fe2b080fe87eb 0x14ea17ac56105e9) (w 0x151402a44a98a8a 0x1316297851e80ab 0x129a251c52f0945 0x154c28044a78aba)) (q (w 0x136627c84d8898f 0x126a26bc4f909ad 0x156c001449b8ab2 0x462ad80108007) (w 0x12aa27cc54b09f5 0x152c26544ab8a96 0x11e29180468997 0x133a256c4eb0959))))))) (q (q (q (q (q (q (w 0x116c18144cf89d6 0x10f6203843c8607 0xdda275c4310aa1 0x2a1b9c37307f2) (w 0xcf420144fb827a 0xb3c21782408a03 0xd041dd451f859a 0xf4c1b7452187a6)) (q (w 0x9ec25145238852 0xf8c0f444a38082 0x6840958165035e 0x128c03b808e8a5f) (w 0x71c01980b50166 0x14ee20c81ae80ef 0x1dc094810d0299 0x44c0aa414d8066))) (q (q (w 0xb6c0a685988a8b 0x12dc26985a70a5e 0x13d404885e909ce 0x8440cc84ed09e2) (w 0x129a048c1c703e2 0x4340b381af07ca 0x14bc0d0808f0252 0x2bc05a8029005e)) (q (w 0x13c42f484e7096e 0xa610884ed09de 0x16d2017c07903e2 0xa2086c423084a) (w 0x70c2b6402980f2 0x129411d414d8382 0x71e0e3802e8477 0x1662107c199041d)))) (q (q (q (w 0x13d4017819900ee 0x17a429784f1096e 0x7c410784ed09ce 0x2460e3809080ef) (w 0x6840d7812900ed 0x7c410784ed0bd2 0x7a40b380768253 0x139c0d0812907c6)) (q (w 0x4a60f8820f09da 0x4a41cb80290b55 0x1984341810d088a 0x68410784ed0bd2) (w 0x5342b9809103e2 0x169c23885aa8123 0x234093802f00ee 0x14c01281af02ce))) (q (q (w 0x198434184e70832 0x68410784ed0bd2 0xbc2d8407783e2 0x2442b9848900ee) (w 0xb6c222402f829a 0x5340144077872e 0xbc0f885750b5e 0x59c19c80fe8053)) (q (w 0xc641908618805f 0x3fe16d866e8123 0x112a094c33706d1 0x19320a6c2db072e) (w 0x9dc04841c7882e 0xb6c22541e984f6 0x75c2254339873a 0xcec1c8835887c7))))) (q (q (q (q (w 0x129622981c688e3 0xa8a253c18d0285 0xb2a297c0790616 0x12ca053c0a70656) (w 0xa1405782bf0a36 0x15262ec852e8967 0x12dc2ee454b89de 0x15460e5821109e2)) (q (w 0x134c0a781270cc9 0x13c40cc811300f2 0x170c2df83810422 0x72c213814d0672) (w 0x7dc2a885a103ae 0x13dc10743398b96 0x16dc0e3856b0aa3 0x72c22981f70672))) (q (q (w 0x15cc24485930b96 0x1b405543398052 0x1cc04680b08aa7 0x42c09381ab037a) (w 0x71a058c15502a6 0x16822acc45303ee 0x12dc26980b10066 0x109c0e5821709e2)) (q (w 0xb6c0cc837b03ae 0x109c0eb8449088e 0xa142a582168163 0x16fc2db84090332) (w 0x2c40e582eb073a 0x109c0eb8449088e 0xd3a058c5730b26 0x152e10e85150a6e)))) (q (q (q (w 0x142a2adc1690c31 0x2c2245c27d0916 0x127a014c0290672 0xb42058c1fd03fe) (w 0x7dc10840a7814e 0xa601485ac8673 0xd5a2aec4170b71 0x11b22b0c2230726)) (q (w 0xa42e4464d8406 0x2340f784a08053 0x19be0fb846c8ccb 0x160a345c3c706e1) (w 0xc8432640298052 0xc6417a464d88a6 0x14ba143c287060e 0xcba17ac43b07ce))) (q (q (w 0xc1c19746938636 0x83e0fb820e860f 0x4e0a7801302a5 0x194427783e70a91) (w 0x7440cc8407042e 0x155c27b8338829f 0x15cc0a7802883a3 0x177c28140298b5a)) (q (w 0xf9e19f800a829f 0x11aa014c0290b05 0x191c23643cb8796 0x34606882868a93) (w 0xf3a143c2970805 0x75c0d543ab8756 0x29414a82a48d2b 0xf8e21383e28d2f)))))) (q (q (q (q (q (w 0x17c22eec1cb0bb9 0x63c0a045f1884e 0x108c1ba836f0d33 0x1a761e383648d37) (w 0xa1f9c3f30579 0x6f20d1c1a3034a 0x74118469f83aa 0x121410846a18562)) (q (w 0x6340c784768d47 0x109416b8546831f 0x1a261d186888d4b 0xdd2353c1f90421) (w 0x175c0a946a98676 0x175e34e847482a7 0x112234ec4890891 0x1aae21381d708c2))) (q (q (w 0xcc0aa84b90165 0x13c41064155871a 0x1ab60f086548973 0x1abe21084570805) (w 0xc7a358c1d30d09 0x116c2fc431f8106 0x1ad62ec82a28d67 0x1a0621182e10d01)) (q (w 0x111a35bc31508e9 0x8ba35cc4230732 0xd04201422f803e 0x1af622886188d77) (w 0x1af235fc28d055d 0x8bc1ab46bd889e 0x3d4302422f88e2 0x2a166c2cd0b8e)))) (q (q (q (w 0x1b405443578106 0x1b616882cb01e6 0x11c616d83a30895 0xdda294c6b50a51) (w 0x6c0af43778732 0x110405945c7802e 0x7fc30c40b38422 0xcdc2a5460583fa)) (q (w 0x1ad61cf84468a97 0x175a360c42703b6 0x12a428a45d7862a 0xe4422546c386d2) (w 0xe7c22546c58846 0x11c621284708d8f 0x1b407986870561 0xb5c21286a50bea))) (q (q (w 0x18741974687851a 0xe5c175461d88da 0x536211814c8d93 0xac2365c3c90c31) (w 0xd9a366c28d05ae 0x1b3e330812d07e2 0x1b4620783850871 0x5f60be817b06cd)) (q (w 0x152231fc1d90c7d 0x10340e2850303f6 0x3c40c382088a93 0x61e09c81b9037a) (w 0x5842758253047d 0x1ae40528489030e 0x4e40de83990896 0x94e2ea863e830f))))) (q (q (q (q (w 0xe6422586170176 0x13aa05dc139037a 0x2ec164837708e6 0x4e40de81b9030e) (w 0x2ee1cc844b0d72 0x48609081190015 0xd040dc847307ad 0x57a0c3c6b90272)) (q (w 0x6f202cc15d00b2 0x72c336415d827a 0xdde24281c68593 0x71a1ebc1c30b25) (w 0xc2c30e44738bfe 0x512369c31d0c2f 0x14a419746498c92 0x108424484468a53))) (q (q (w 0x6fc23885b68dab 0x114c0fb86168daf 0x105c24082e10b5a 0x164a30bc6d7063a) (w 0xe8c0e1861707c6 0x172a30bc5fd0ae6 0xf5c2b946d78842 0x185e1d186170be2)) (q (w 0x1902294c30b0a51 0xf3423540a38146 0x6f20fec41503fa 0x42c0d546418272) (w 0x19cc1a786d980e6 0xcdc10e80270a6a 0x8140dc453586fe 0x9cc1184137826e)))) (q (q (q (w 0x1a3a118c2b30562 0x102433c42738522 0xb0c1e386b68cf3 0x3cc2a946b786ca) (w 0x108409b84a1076e 0xede04082ea826f 0xbaa36dc2990805 0x4d41db800b0112)) (q (w 0x4dc1038553037a 0x11d209bc4210892 0x9a41dbc3b50652 0x2ac0378403068a) (w 0x45c0dc81bd040e 0x1ad409b81ab02b2 0x108422b86b9088e 0x4de189846280df))) (q (q (w 0xc4e1a282670766 0xb140de8403026a 0x1ae435a82c7064a 0x108422482d708ae) (w 0x9a41d881368aa7 0x11d40c883d504ce 0x154c09bc45708f2 0x70c2c9806f05ae)) (q (w 0x108422485730c2e 0x1be0df84890d72 0x6e22a9c5d90ce9 0x1872078c1bd01e2) (w 0xcdc25e46dd87d6 0x9ec19844bd86fe 0x1b8613d83328dbf 0xb5614a80a505a9)))))))) (q (q (q (q (q (q (q (w 0x4a2342c0090d09 0x1e433a412986fe 0x512288c30b0a22 0x58c1ad81850676) (w 0x1c00b85c7003a 0xd641568274828b 0x1ab41fc814506b6 0xe7c31086b5023e)) (q (w 0x16401e815e828b 0x99c1d8822e807b 0x61619d836f0cd6 0x4e421883950d51) (w 0xcdc1bf834a845f 0x9d6039861484cf 0x20c156c11d0355 0xec6182829e8697))) (q (q (w 0x14821a0c3410a45 0x109407f452188ba 0xb5621982d481ff 0x156203bc42500ed) (w 0xcec2b04523890a 0x2ee0ed80ba8ab3 0xba2b0c37f0cf1 0x1154068402f834e)) (q (w 0x69e208864e81a3 0x183a0a2c6c10289 0x10cc053445585ba 0x183e00486b0814f) (w 0x1b3a28bc0070a2d 0x102429a4615883a 0x2ee21880ba8a6b 0x11520a2c1e10289)))) (q (q (q (w 0x108c0c244558866 0x19dc1878462830b 0x1886093868a88c7 0x3cc11880050151) (w 0x16146854700da 0x1982036c38d0a89 0x134c25c40a980a2 0x136e26d81b08973)) (q (w 0x6e4084818b0411 0x7341ec410981e2 0x150e02385428a8b 0x1ae229dc2010a75) (w 0xb9c11f464f83c2 0xe342d0466b85be 0xf940d746798b7e 0xfa40d643e587e2))) (q (q (w 0x134432f41ad8366 0xfa621286708367 0x440ca819b0939 0x13460d0853a87e3) (w 0x8420d6c12d0359 0x2640de453b83e2 0x19c60ea81aa8cbf 0x502345c08d0585)) (q (w 0xc742944105820a 0x48c3034141850a 0x6ac1aa86a98236 0xd5604381e30c26) (w 0x962356c2370579 0x76c32242598432 0x108c0f286108c8b 0x9b419846118732))))) (q (q (q (q (w 0xe5c2d0426d865e 0x1b3e11a85f48d63 0x582322c3990c89 0xac202dc05b00c2) (w 0x97a0b0c2af003a 0xd601a822504fe 0xb42112c5250645 0x170a002c28d000a)) (q (w 0x16da12fc593083a 0x6da13fc593083e 0x16820dbc12703de 0xcfc20142af871e) (w 0xe3c1c5859c8dc7 0x1b9e14a84028dcb 0xcec113865d0045 0x1ba619d84028cbb))) (q (q (w 0xdcc0dc8191030d 0xe8c120418786ea 0x105c2c641918732 0x1642348c6910832) (w 0x165e2cb84150832 0x3da23fc32908fd 0x4d432140f78096 0x27623d809c8c87)) (q (w 0x11ee2e584170b6d 0x1512042c22d0109 0xd41354545871e 0x4f4193800b009e) (w 0x15041a08293027e 0x115434b83930cc6 0xd616e80a1047a 0x1732027c6390015)))) (q (q (q (w 0x105c2d342938aba 0x116435d43278b62 0xd0c08b81088683 0x8c222ac1d30272) (w 0xb522a0c1ab023a 0xa54052807101de 0x8442af852281df 0x6161c881848abb)) (q (w 0x10c43358399030d 0x1a7a0c3c1d90272 0x1fc04180b909f6 0x3a418b46638862) (w 0x4fc09e8209024a 0x1a54218869f0942 0x17ec237412583aa 0x16dc18bc31d094a))) (q (q (w 0x12140fb8125011a 0xb940c282df0cc6 0xb942d682e70cd6 0x6401f41258b96) (w 0x6602480e9017a 0x12618f81ab0412 0x1a7c0dd813f027a 0xa6c17480a1030b)) (q (w 0x148a237c1d50862 0x12140fb81990c3e 0xb6430fc5b90bf7 0x17342c2846f0b5e) (w 0x182c291446f824a 0x1a5e19785270cc7 0x1bae18e86bb8616 0x11bc316c6270c5a)))))) (q (q (q (q (q (w 0x49609285cd090a 0x11be04c80b90d1d 0x75409281390d3e 0xa7433941258862) (w 0xa7610e84950bb2 0x13ee21884fb0379 0x9aa0aec43102b9 0x65c10a45cd8682)) (q (w 0x123a376c49f0162 0xa7403a807b021e 0x1d618585d90cea 0x1ee0fb85e107b1) (w 0x6e2087c1ff0421 0x4e421881c703de 0x6600c81aa838f 0x1260ea80490375))) (q (q (w 0x7540ae82dd0142 0x10c4050869f027e 0x1bbe291857c83ff 0x1bc60e68199042d) (w 0x153430584870dde 0x4940ff855709ee 0x166c17185a68ddf 0x844276860b06ee)) (q (w 0x140c1c783db080e 0x1bce24381cd07b2 0xc2c2bd82e30091 0x15f418e84530c3a) (w 0x57409f81ef0de6 0x754218869f0376 0x7dc3794049890e 0xf7c1248436827f)))) (q (q (q (w 0xb0c15f83310af2 0x15ec262844305c6 0x148c0fb83170ad2 0x23409f857d063a) (w 0x7fc37784870092 0x121c3784049824a 0x16c209fc55709ee 0xe3c20385a505c6)) (q (w 0x73409f83d9034e 0x121c02485870b76 0x19c2024c1ff024a 0x10c409c869f0172) (w 0x4e434f80990baa 0x16aa024c4310092 0x10ec1ec8407070a 0xcc40ce848a824b))) (q (q (w 0x98a09fc21504da 0x9b409f8197046e 0x110c2ab84f7042a 0x66433d41ff8aaa) (w 0x16e417285a68493 0x12140e881248587 0x10a092c29b039a 0x110c0e8c1fd0dc2)) (q (w 0x13bc27a860b097e 0x1cc0cc821309da 0x8240a1801901f2 0x6ec0c681ef08a6) (w 0x10cc05085a30d3e 0x12140ea85b90c4e 0x49418585fb0b8a 0xfdc12441258092))))) (q (q (q (q (w 0x1ea18bc1cd05ba 0x121418b85b5070a 0xe14124407b839a 0x16e416c85ae862f) (w 0xc5c2d5407b80f6 0x161e043848b839a 0x12409285fb00f5 0xccc1e481e880f7)) (q (w 0x182c22181fd08d6 0x66410984ed09ea 0x16d42cd830b0c3a 0x114c17382df090a) (w 0x114c0fb86d303ee 0x17ec1614125890a 0x1ec21a82df024a 0x1cc0e8407b8092))) (q (q (w 0x6430584c10886 0x15342ab855501f2 0x10dc22981430412 0x6ec1fb8579031a) (w 0x10cc05082dd0d3e 0x1242c0848503aa 0xc7434b401980f6 0x121418580190afa)) (q (w 0x10da00cc40700f6 0x131430482bd07be 0x148c07cc5690aca 0xfdc2bc831d046e) (w 0x15ec16c82e30afa 0x1ec2c084850032 0x159429140198092 0xa1411b82bd0a3a)))) (q (q (q (w 0x15f42bc857b063a 0x161416f82e705ca 0x12403d85810032 0x1ee253869e8033) (w 0x19ba00cc0190b95 0xf24048412588a6 0x746242846b03fa 0x492161c31d0b6d)) (q (w 0x114c23641258c16 0xe0c11b80f887ef 0x11b40db836881f3 0x14e415e83eb07de) (w 0x12141fb41b78a36 0x15a4221860c87df 0x1872253c48507de 0x182c1fb451d88a6))) (q (q (w 0x1b2a1fbc4850a9a 0x1b7c1b3817d01ba 0x110c25482130412 0x159c186830909ee) (w 0x11b430e856b0ad2 0xfdc21b83db07ba 0x129c2d585990706 0x6aa06ec1ef090a)) (q (w 0xb542ea800b0106 0x49c0c680dd062a 0x18e40de81bb0482 0x12421982d905ba) (w 0x18ba06ec01903b2 0x16f20bec38306fa 0x5f60be859f0712 0x153430581f707dd))))))) (q (q (q (q (q (q (w 0x16cc07c8522831b 0x63421b84050c5e 0x6ac08f817d090a 0x37417481d9010e) (w 0x15320c6c0490032 0x10141f7c4370cc6 0x12142da85bd07ef 0x12b403e80d68acf)) (q (w 0xefc15a8509060a 0x99c10c821b043e 0x153c26084950a66 0x101406484370aae) (w 0x16cc03182910c56 0xc6418e859b0016 0x47c0be8567031a 0x6ac0858117023a))) (q (q (w 0x2b4174829b010e 0x121400c81d90092 0x18342d3406381ba 0x35c092852681af) (w 0xc7c0d540d7890a 0x1aea092c11f0c86 0xb8c06b85ad090a 0x49206bc0dd0586)) (q (w 0x101c20285a90742 0x18a06ec03b03b2 0x3bc347406381ae 0x7642198639063e) (w 0x13141f981ea81af 0x114c2b5856909d2 0x18ac06481f7094a 0x8dc04381ab0baa)))) (q (q (q (w 0x35c2dc82e9063a 0x12140ec82410b46 0x18c242862d0b8a 0x76423780190092) (w 0x182c0db40498032 0xc264813280c7 0x3a407b820881af 0x1a7c0ab80bd01d3)) (q (w 0x1a542ea80990942 0x13a077c42703b2 0x3bc03f80830172 0x12400c842703b2) (w 0x4429e83d08033 0x6600c85ca8093 0x2fa027c319060d 0xbdc128832b01d6))) (q (q (w 0x90416782b10566 0x2fe21985f5051a 0x1214291864707b1 0x2fe05080be81df) (w 0x30c06080570985 0x3de21980a100af 0x4961c281cd0491 0x15f422981f70da5)) (q (w 0x15ea0abc485024a 0x6407b81570916 0x3dc30f417d86c2 0x75400c817d0b0a) (w 0xe140e680ee82fb 0x15ea0c6c57b0b4e 0x7342f341b78b0e 0x1b0c1514267870a))))) (q (q (q (q (w 0x15fc185833706fa 0xb3c1ad828304ce 0x31407a825504a2 0x4040f780e90412) (w 0x2c09381070276 0x1fc041869f0376 0x90411a8073080e 0x640508433059a)) (q (w 0x3d61b081b706c2 0x3d607a81570319 0x134c1c0811302a1 0x84c1ad84f10b82) (w 0x664010825504a2 0x41c08080e9018a 0xc7c34f81bb024e 0x10cc05082cd0482))) (q (q (w 0x161424283610032 0x7540be80f503ee 0x8437585b88043 0x12140ea80f50b5e) (w 0x14cc2bf402182fa 0x15e415b8219044e 0x158c07c8305092a 0x7dc291831d0c3a)) (q (w 0x42c092857d08a6 0xd8400c80bf0356 0x21c010848503aa 0x2fc30f40f58042) (w 0x161404383610032 0x16ca010c02101ea 0x101c28140bf8cba 0x13dc24286f081eb)))) (q (q (q (w 0xe2c05f40f98aae 0x83a05fc59b06f6 0x169c29181518abe 0x2fc2da4157890a) (w 0x15140e681a70872 0x5f61c9865c817f 0x148c2da859b0b66 0x7dc10884ed0c16)) (q (w 0x3d40ab80bf080a 0x3dc2428545039a 0x8400c80f903aa 0xafc046815c831b) (w 0x7c14182910016 0xc2c2bd82b70562 0x15a430e84c5060a 0x6ac22981f70a46))) (q (q (w 0x3dc2be831d090a 0x640c6858103aa 0x28427d418d8042 0x3d42d58157036f) (w 0x21c0ea81cd01f2 0x634010807f0106 0x15f4203814081f3 0x20c04381b70af6)) (q (w 0x3e42c081d500fe 0x1214010818d00e6 0x3dc0ae831e81f3 0x55e0ea80a10283) (w 0xc7424286bb0b5d 0x187a0aec1570b72 0x3e42e2858502ae 0xb32010c0210032)))))) (q (q (q (q (q (w 0x109c0ee80f98142 0x146c3458062831b 0x110c30685ac80c7 0x16dc18e83770ad2) (w 0x1204120818d036f 0x6da107c1f708a6 0x1124240820f02ae 0x7dc229842703ba)) (q (w 0x312107c0210032 0x634250825501d2 0x6dc1f181dd0142 0x120422981f7041e) (w 0x109c0ee80190892 0x95c01f41b78042 0x824074804b018e 0x2c08080f10372))) (q (q (w 0xadc158801f0522 0xf8c04386ab0356 0x6dc00fc42703ba 0x1532010c0210032) (w 0x17c261403f80c6 0x8a40058099018a 0xe84321825d04b6 0x10da031c03b03b2)) (q (w 0x8dc18e803f807e 0x8a400540c58706 0x48431f40e98c86 0xfac0e341b7872a) (w 0xc7428d860b057e 0xe0c11b803e838f 0x167420380c4807f 0x3162e085a90b66)))) (q (q (q (w 0x42c33a80730355 0x153c2ec8495069e 0x166c202821d086e 0x12140ec85b90b4e) (w 0x1fc04c80c28413 0x8a6202803e841f 0x2c09a833f0211 0x76408f81ab0106)) (q (w 0xdf419b8208846b 0x1722104c5b90b6a 0x170c2d0831d0452 0x121411a85bf0412) (w 0x76412080f9041e 0x168a07cc0190042 0xfa104c48507ee 0xc742e485ad080e))) (q (q (w 0x8a624281d90b42 0x3e421985b70b86 0x18e41ab40f98042 0x8d60ec80a101ee) (w 0x10242e485d307dd 0x16dc2df85ad090a 0x83c11a824300c6 0x3e400c802103b2)) (q (w 0x8cc0ec80e880c7 0x3a60ec820f04b6 0x37624280dd07dd 0x102414280730a51) (w 0x17542d785c10356 0x8ce18e848503b2 0xdec10785b701ba 0x7641a580e90742))))) (q (q (q (q (w 0x3e403184330486 0x173a031c0190042 0x37604381ab0696 0x31c2ec80730ce9) (w 0x56c21b805d0a9e 0x166c2ea85b30812 0x10142d4405d8b4e 0x71c2a68437080e)) (q (w 0x374242815d00ba 0x2340dc820f036e 0x8fc275837b0d3e 0x764218813902ae) (w 0x1741cd825280bb 0x6410780dd00c6 0x1a3a02ec02103b2 0x7640058639016e))) (q (q (w 0x3142de4063806e 0x84031805c816f 0x26426180c080c7 0x76400c806300fe) (w 0x18e010805d0072 0x16ac14284070a51 0x16dc18e82290b8a 0x47c0d58073090a)) (q (w 0x316219803b03b2 0x10dc03985530a9d 0x166c2ea837d0356 0x3a620285b50b4e) (w 0x12141be803f0411 0x159a01fc31d080a 0x3a401f859f0712 0xfe0ec8485016e)))) (q (q (q (w 0x31401f82330b71 0x30201fc4330076 0x1fc04c807101ce 0x6403183fb007e) (w 0x8402e803903b2 0x47c3038230807f 0xdc04381ab022e 0x115400540638076)) (q (w 0x10c409c869f0132 0x17401b8063007e 0xde01081d90032 0x764031820f01b9) (w 0x14ac29a85a0807f 0x16b418e830b0c1a 0x16fc2db85c30902 0x19141208449031a))) (q (q (w 0xdc21386890d8e 0x6401081d9007e 0x19fa010c5cb0033 0x674009403783de) (w 0x12bc25881a3091a 0x1441e68321012e 0x19840d68615034a 0x14e42f48485025a)) (q (w 0x155c26b854d0c16 0x1654203858a8027 0xe140fd801280bb 0x17a430580a88027) (w 0x2de09582628153 0xb40a481a3035d 0x6b41f282ba805b 0x17a409683850152))))))))) (q (q (q (q (q (q (q (q (w 0x40434c40c18a72 0x1652062c37506de 0x164a073c1c1039a 0x1342c440e98382) (w 0xc742c682dd009b 0x3d42aa84430c1a 0x12142ca858b00ba 0x155a02ec02101ce)) (q (w 0x121421d80f98aa2 0x84073805d03f6 0x17420385ac80bb 0x13dc221813e80bb) (w 0x155c2aa844f08a2 0x7ec242843b0a92 0x6bc0a583d8822f 0x13dc2728609042a))) (q (q (w 0x4ae1bb856b0aca 0x45e08b83db07c2 0x183202ec05d0b91 0x1a8c27a84430586) (w 0x164a09fc5ad090a 0x4fe16f813f03f6 0x7042c586eb0b19 0x17416f8485027e)) (q (w 0x13dc108405d8042 0x3d62f080f4827f 0x7ec2428585038a 0x14720a4c57b0aee) (w 0x52416f857d063a 0x15dc2bd81fb0616 0x176010848500ba 0x11440d78277016d)))) (q (q (q (w 0x144153832d089e 0x182c2f4846d0152 0x9e28780270a56 0x1342054c19d0429) (w 0xe3c07740b78bd6 0x39c2ca858d0b12 0xaf40ff82a681df 0x113c228851b0c16)) (q (w 0x15142a4854d07d6 0xdda0a4c31d03f6 0x5242a683db0c16 0x12142db85c90a8a) (w 0x4fc2b5414983f6 0x45a09fc3db06ee 0x5242d1859b063a 0x121407781fb01ce))) (q (q (w 0x17417282d905c6 0x5ec35e40ef8042 0x25410a86df04da 0x146c27b8443035e) (w 0x15342ab85550bd2 0x7ec2a4843b07da 0x71409f831d038a 0x16142be857903f6)) (q (w 0xb6401080ef0aee 0x174172848505c6 0x3be010859280bb 0x3d208bc0130da1) (w 0x7ec242802101ce 0x3d62e485ad01de 0x137427f802d0499 0xb61c68075043a))))) (q (q (q (q (w 0x71403ac5e10875 0x15ec2c281fb080e 0x121401080f50aee 0x13442ff846c81eb) (w 0x78c224413f88a6 0x7ec096813e8293 0x1b7414f413f8382 0x9e204821d004e)) (q (w 0x9c21186b10895 0x170c0f186c50b7e 0x7ec242830b027e 0x842013c5ad0382) (w 0x121409680b7816e 0xb209fc1c103f6 0x65c24f849d0476 0x10240e082150152))) (q (q (w 0xa7436c8672805b 0x102401684ef0bb2 0x170c36286b10b7e 0x4340f1844b06f6) (w 0x7ec242830b027e 0x16b4013831d0642 0x160c07a805d01de 0xb61c58438804f)) (q (w 0x45c36880c10a99 0x132060c1fb090a 0x13604382b3044e 0x10e42ab84f70de1) (w 0x1214026858f0716 0x10bc1a0404d851a 0x3e624280f881eb 0x21c1598227055d)))) (q (q (q (w 0x7ec14680f90872 0x3e2086c485009a 0xc3c195411781ce 0x8f4158809f0a8e) (w 0x16f4043842f054a 0x45c21c86e50716 0x1340fd80c1021a 0xa34242805d015a)) (q (w 0x13601080e7004e 0x171204fc5ed0b29 0xac42ed809f01ea 0xcca04fc28d010e) (w 0x110c0fe832f03d2 0x15342aa85910c16 0x16242808545085e 0x176c11383a908b2))) (q (q (w 0x21c15882b3060a 0x3d614684850b1e 0x8e419084f90dd9 0x15941b480a908da) (w 0x17a426f84a909da 0x4c330854509c2 0x7ec242812d070a 0x167c21785008027)) (q (w 0xc3c115822708b2 0x151404382b10566 0x2a6146848501f2 0xac418783110b99) (w 0x2a42de8087085e 0x101407a81fb0026 0x1341ed83dd07c2 0x8405680e7013e)))))) (q (q (q (q (q (w 0x9c02e828d0572 0x12140a8404d8b06 0x16342918595039a 0x27e02680210aee) (w 0x30404385e1017d 0x1342428027015a 0x84073809f03f6 0x198423980128153)) (q (w 0x166a009c1fb090a 0xddc2a285b502fa 0x13b4278860b0c12 0x2b404380130422) (w 0x8407381fb090a 0x4e1f083dd07b6 0x1014009812b0b65 0x9c05483db07c2))) (q (q (w 0x27c0fd804d090a 0x1572009c02101ce 0x4c2e440a9890a 0x2fe0e280a88027) (w 0x7ec00985850afa 0x1b32009c04d013e 0x1094043814908c2 0x4c013805d009b)) (q (w 0x7dc05485b68027 0x840748013004f 0xf741a840138b06 0xec28f405d869a) (w 0x1fc14a809b0186 0x644168409f83be 0x109414a809b0896 0x125c1fa409b83ca)))) (q (q (q (w 0x30e0e285c88183 0x152074c321065d 0x11413c800d0336 0x12c40088003091a) (w 0x59c0b48097095e 0x14c32680cf02ca 0x182c068802503d6 0x13b427985e909ce)) (q (w 0x114c0d080a90422 0x30c0fd8485015a 0xb4c2d4400d81de 0xf1c1b184050b56) (w 0x11ac28183d9024e 0x17a4305860909a2 0x114c10884ed09e2 0x2a40e281fb0b4e))) (q (q (w 0x7140fd84850026 0x3600680ef0b5e 0x1161cc84230895 0xb7c02ac2c3094d) (w 0x30433a409783f6 0x170c2df8409066e 0x1cc2d081a108a6 0xb2c14185d50356)) (q (w 0x1b1c12084a7062a 0x7ec21284710136 0x25c022805503ca 0x7ec009800d03ca) (w 0x192402d400d81de 0x116140804b00c2 0x16b2025c1910c65 0x1a8435f400d801a))))) (q (q (q (q (w 0x3cc1958265061e 0x11c435285f50d8e 0x156025828d084a 0x124412e82210089) (w 0x794172803b0746 0x16e0fd80a8808b 0x1b7c0ca80cd0ab5 0x110c10981eb00a6)) (q (w 0xc3418484f709d2 0x148c30e856b0ad2 0x7142d184530342 0x7ec2db831d00b6) (w 0x8416c82e30b26 0x31a029c00d090a 0x1860ef808700c6 0x18e0d5811f0a81))) (q (q (w 0x37204bc0eb0655 0x18404b809f03be 0x21c14682b1061e 0x49c1b985b480c3) (w 0x11ac0d78383078e 0xf6c1f0837b0b36 0x8fc28183d900b6 0x1824276860b0bd2)) (q (w 0x12140fd821109e2 0x16c05485b880b7 0x184010859303f6 0x14e006801300a6) (w 0x84427685e90049 0x14c01d8629011a 0x842c981fb090a 0x30c006801303be)))) (q (q (q (w 0x18a01dc0210b26 0x11404380dd0522 0xb940f286110096 0x3400980210076) (w 0xee1ca835a801b 0x172a022c1b30cc1 0x1aa4159400d801a 0x85a025c2270cb2)) (q (w 0x352029c6a707e2 0x5fc1b3405b82e6 0x18e006857280c3 0x4424d844f0795) (w 0x92c13e850d0a16 0x3a4199826f0082 0x36c15080b5009e 0x12fc2ec84b70886))) (q (q (w 0x13bc27884f50c16 0x1e4242821109da 0x25e0fb804f8616 0x7f4021804101b5) (w 0x13bc305802f097e 0x1722017c45309da 0x18c04b8043839e 0x10242a586748137)) (q (w 0x27e1bd839f0b7e 0x49c0c9802f0425 0x5c04f815f02c6 0xb542ea86950116) (w 0x16dc2d082410b86 0xf5c2c186170176 0xc7404b81bf0396 0x1e4185861d062a))))))) (q (q (q (q (q (q (w 0x121404d845303ee 0x119414d8063001a 0x340e58572802f 0x1194031402f88ca) (w 0xbc04dc09700c7 0x9ec13b81d0805f 0x27e29a85110aca 0x1ad41cf845f06bd)) (q (w 0x2a404f85be8153 0x90416a808b003a 0x2ec2d085b70b86 0x109c24285830c2e) (w 0x114c185831d062a 0xa6c1eb84a70d2a 0x42c232800d00c6 0x26c01781f7002e))) (q (q (w 0x5c0df8096802f 0x10c027401780c6 0x5e0fb801700c6 0x182c268862108d5) (w 0x10c433e401d8bd2 0x13e14286ac805f 0x11201ec5c70079 0x1160cc81130342)) (q (w 0x18e2ee84410671 0x6aa04bc3b30689 0xe7c0f0811f007a 0x26e219843e807b) (w 0x56a04fc079015d 0x62408240a98072 0x30e210869c8183 0x12f2063c1df0695)))) (q (q (q (w 0x106c02740cf8836 0x346203847c809f 0x43a01dc33b0075 0x10c437440dd890a) (w 0x15616b805481d3 0x272075c4090539 0x61c322409d885a 0x70c26d809e81df)) (q (w 0x560e98014813f 0x3d60e984310c81 0x502017c1d3005d 0x16dc2e180a105be) (w 0x75c2b740f98ae6 0x3e42c9410583c6 0x106420b8415020a 0x3d40c240f9802e))) (q (q (w 0x2840ab82dd03aa 0x15d414985c50b2a 0x102c20a841901f2 0x6aa07cc465002e) (w 0x32082c0830246 0x55a086c465082a 0x43e2d5832705be 0x4c08782e5003d)) (q (w 0x51c07c8465021a 0xa4c009410f8ae6 0x3208bc46505b2 0x171408b81570526) (w 0x15cc08785af021a 0x43607c8465028e 0x3bc2d584150041 0x7a010c4650af6))))) (q (q (q (q (w 0x119401082e5007e 0x7e2b9810d01f2 0xfc16c82930031 0x15cc00f85af0b0a) (w 0x6607c8465021a 0x162c00fc4190019 0x3e42b9801908ca 0x4c02686908043)) (q (w 0xb9400c8465028e 0x15da009c5730042 0x3420c85970c22 0x6423280210026) (w 0x7c2ca40138ae6 0x119400c85730026 0xb2413a824c8027 0x6601984b7098e))) (q (q (w 0x7e00b84190b25 0x100a00ec4190039 0xbdc17f816107ce 0x17d435280a7014a) (w 0x1a52010c427051a 0x1b2026c11f0c02 0x9a036c1990972 0x29e00985830396)) (q (w 0x72c2d080630b59 0x1b3c00c4063890a 0x84405984f1011a 0x12140e584250066) (w 0x18c2d082d7051a 0x4c05381f70cf2 0x18c00940198b06 0x84362824080c7)))) (q (q (q (w 0x164a010c2d703ae 0xcec35184ed003a 0x8434382410722 0x2b4232848508a6) (w 0x18c00981cb03ee 0x160c05384250032 0x105405d85c28033 0x642d68017003e)) (q (w 0xd3c1ef82bc803b 0x170c19b837f046e 0xad408582190176 0x131430082730d2a) (w 0xc14213860f092a 0x18741eb85630ad2 0xc7422980270a46 0x168423d85b70b7e))) (q (q (w 0x7dc0568465090a 0x4c00c801d03c2 0x109c307804c8043 0xf5c05b8592809b) (w 0xf42408127009a 0x4c0568021028a 0x15400c801d03ee 0x7400c846503c2)) (q (w 0xcc03640198b92 0xc8402881ea803b 0x160a010c453019a 0x185c013403d8396) (w 0x6400980ad014e 0x182c20a846c809b 0x72c35184ed0b86 0x93c35283150b06)))))) (q (q (q (q (q (w 0xe5c23080290d7e 0x13416d83e30c4a 0x7dc00980ad0032 0x16b2028c48508a6) (w 0x164a00fc051003e 0xc54167808d004a 0x1a1c11e859708da 0x17a4305801f051a)) (q (w 0x1441eb86a309da 0x11940fb8453090a 0xb6c2128013015a 0xb6c3448019009a) (w 0x172400c804d084a 0x4c4097808e8027 0x15c200cc1af0362 0x1034232800d002e))) (q (q (w 0x103400b400d8026 0xb1c31240178026 0xf5200fc4a108f2 0x3cc1b6832904d2) (w 0x11e423b85f1031e 0x960eb81b90942 0x7e2158489003d 0x5c33b85930b92)) (q (w 0x121c20382f4809b 0x12ec2ec855500a3 0x6ac03980af096a 0x234052800b023a) (w 0x10ac00a81d30cce 0xa6c056802880ab 0x7c4026859300aa 0x7c4026848703de)))) (q (q (q (w 0x1224012402983de 0xa42db4025885a 0x41c00486da8053 0x69c31a852e809b) (w 0x18e049859280ab 0x11e403c83150965 0x5c33b85c90bfa 0x1b60f782b904fe)) (q (w 0x18c03684210b91 0x100c17e829880c7 0x1722036c009020e 0xae40f78063004a) (w 0x152031c0170cee 0x1560318407050a 0x1b5406183a305d5 0x154014406383b6))) (q (q (w 0x172400f80248053 0x19dc1eb81cf03de 0x5c2e580170052 0xa60a9820c803f) (w 0x66018802b0031 0x121c10885df0c95 0x126400c80b48057 0x68404f40198bd2)) (q (w 0x142018c093083e 0x13c430484ef0bb2 0x172400f84870422 0x7c01840438086) (w 0x40404586948063 0x8140a18009000e 0x1e0eb84a1037a 0x62028c4890085))))) (q (q (q (q (w 0x19d428785190342 0x1ad403c801f0b7e 0x107400b81e10dae 0x11c402885930b42) (w 0xa200cc04303c2 0xcc1c3812d0332 0x7c2c985a10b06 0x1142df40298032)) (q (w 0x122407f85930b06 0xa400c8043003e 0xc42db40198b86 0x6600c80298b26) (w 0x6402180510c9d 0x13c40cc820c8063 0x7c2c1866d096e 0x1da019c5a100f2))) (q (q (w 0x10c01880330912 0x1aba00cc0290032 0xb1c16286390626 0x1ad433b8137064a) (w 0x75c36b829b0c4a 0x10c00c80170912 0x189416381368053 0x12dc27882110902)) (q (w 0xa4003808d015e 0x1e400f829b015a 0x6400b80430dae 0x75c0a68032803f) (w 0x10c00c801f0176 0x241a286ae803f 0xca4055826905fa 0x81c00382eb073a)))) (q (q (q (w 0x18c06186d5026e 0x2b433b8489004a 0x7c00b86d70536 0x1e021801903ae) (w 0x122431286c90be1 0x10c14d80ad000e 0xf2003c01f0032 0x10c00380ad00de)) (q (w 0x1ada003c0170b96 0x138427184a9098a 0x24c11b81a10d06 0xcdc2d085b703e2) (w 0xdec1d182d70b7e 0x1ad42d6825f0b86 0x78432785ef0186 0x1b5c22b80070b26))) (q (q (w 0x160c2e4848908ca 0x7e00385ac8033 0x7c00c81d70c35 0x118c1db40258b92) (w 0x100c07880970206 0x180434a827302b2 0x76c22386c108ca 0x1a1405d8457085a)) (q (w 0x6421681db015a 0x160c01285c9003e 0x9aa00cc5c90912 0x150c1e840258446) (w 0x73c0e6856c8053 0xce0e982ac8063 0x31201ec1990b05 0xb5c11f40438852)))))))) (q (q (q (q (q (q (q (w 0x14617280c2808b 0x84202ac18b02d5 0x18e0098483029e 0x100a03bc1d30ca9) (w 0xd9a03cc42f051a 0xcec334408b87a2 0x1be0378018811b 0x76409a80a90139)) (q (w 0x861018020811f 0x2404c807b0375 0xb9c1d2400983aa 0x17ca03dc149088e) (w 0x27e1aa809783c6 0x32053c1e50d69 0x14b42e1400d800e 0x2ae1b083a68153))) (q (q (w 0x90a057c3610481 0xcec2e140b386c2 0x2de1b08102816b 0x174a05dc36b0b85) (w 0xdc42e140c386c2 0x3be1bc85c2819b 0x170a078c36107a9 0x10c42e140f38726)) (q (w 0x3fe1ca85c281f3 0x170a080c4230b85 0x10a42e14103885e 0x43e1c885c2821b) (w 0x170a08bc1390b85 0xf4c2e1411d8686 0x4b609e85c28257 0x170a097c6230b85)))) (q (q (q (w 0x15642e141318a42 0x4e634d85c2826f 0x170a09ec6b90b85 0x3a42e1413f8d02) (w 0xd601a85c281d3 0x170a062c0c50b85 0x12c2e1403b8076 0x50611785c28097)) (q (w 0x170a017c02f0b85 0x1e42e140f581ea 0x23604685c280f3 0x22021c0430b85) (w 0xd8403d400986c2 0x4c00c85ca80f7 0x10d40df81e50ae6 0x145c09c4019828e))) (q (q (w 0xb9c0ee81e50086 0x4bc054810f0cd6 0x41c0dc4043816a 0x73c03a410787f2) (w 0x4160ea810480eb 0x1ba097c42d0011 0x2d4201406f828e 0x5160c183d08287)) (q (w 0x6aa025c2e30095 0x114222414b83a6 0xf1409b4045827e 0x1be056806e826f) (w 0x72021c4890085 0x78c03d401d8396 0x3cc05a802280f7 0x3ce08f86308047))))) (q (q (q (q (w 0xad20a6c0810569 0xffc00d826b0622 0xd7200dc45b08b2 0x116422d822b0236) (w 0x5320a7c6b307fa 0x53c005826b0622 0xff4359835d0036 0x116422d822b07fe)) (q (w 0x6c00686768037 0x100a00dc01b0b5a 0x1b5c20140f981f2 0x3c60788474829b) (w 0x3c2031c1f700c5 0x3ca036c06d04d2 0xf0426a40f183be 0xae0f8802a81e7))) (q (q (w 0x53e0f881a10d19 0x3320a8c3a10c75 0x21c0d540cd816a 0x55e05a835882a7) (w 0x33205fc201017d 0xdec1e383630206 0x7c2b940cd824e 0xcf401285a08207)) (q (w 0x55c1ac835f0706 0x16da012c37b0bf2 0x103c20881170136 0x20c019409b83b2) (w 0x3b418080d28067 0x28414a807105aa 0x1c4063800a80e3 0xc7c07b82dd015e)))) (q (q (q (w 0x28431c80f5002a 0x562db81d90866 0x1c60f383ed03d9 0x76408c80590139) (w 0x20e00985ca80b3 0xba202bc1d500ad 0x17e4098826b026e 0x15414882970086)) (q (w 0x6ec02b80f90dce 0x2c0978099016a 0x6ac08f81050236 0x10e22b842d03aa) (w 0x16fc29d840504e1 0x11fa02ac1c50826 0x34c31b81b5014a 0x100c05b8269076a))) (q (q (w 0x15e148842d08ae 0x1802050c33f02a1 0x17540d580870d0a 0xa3414883fb03a6) (w 0xda40c08132815f 0x6c0a140b786ca 0x10dc075854e81a7 0xee407740ed8712)) (q (w 0x45e1d683aa81ef 0x46620981c90875 0x2ac09680f709f9 0x89c116800b047e) (w 0x180c1ac835d0456 0xfec1468291051e 0x17bc2c140ab8802 0x14f418d801081ef)))))) (q (q (q (q (q (w 0x60404883d10052 0x24619b812906ca 0x36c179806501e5 0xd3c08a817501b2) (w 0x103c2028091048a 0xf041df83370712 0x155c2608333065e 0x153429c854f092a)) (q (w 0x10dc2aa84430dc2 0x121c2078389080a 0xefc00880658612 0x125419b83490782) (w 0x101424384370a9e 0x22a06cc40f0712 0x22e0fb81f30266 0x22a06dc17f0265))) (q (q (w 0x194c06c84c90a7a 0x14e42ab84f70426 0x5c408881130a9a 0x12541a483bf069e) (w 0x101424384370a9e 0x22e19b8389081e 0x1ab2030c18300c1 0xa2c02382c101c6)) (q (w 0x60405b80d7099a 0x11e207823706ca 0xc0d1828b022d 0x71404a8053093a) (w 0x155c27b85e9008e 0xd940c0851b0512 0x10dc2a68539046e 0x1a9a001c40f090e)))) (q (q (q (w 0x892023c487038a 0x91405b40538926 0x25607281f90662 0x9ec06cc2ed0661) (w 0x2c41e840e38dc2 0x3f409440b18a7e 0xbc41778245079e 0xc6c04a832f0662)) (q (w 0x110c2a68539066e 0x101424384370aaa 0x2da04ac40f0712 0x9141e7812901fa) (w 0x7ec197833105de 0x254014846908ce 0x153429c80b10996 0x110c0718261066e))) (q (q (w 0xe2420284370aaa 0x844014c487081e 0x121c21b855709ee 0x22c2078389080a) (w 0x3f40d18132812b 0x36606c83328163 0xcc4079c24506c9 0x186430280e5028a)) (q (w 0x36c07d81770082 0x19400884c90a7a 0x125426c8513077e 0x86c2aa84430a9e) (w 0x18432986f10116 0x14e42ab84f70426 0x101424384370a9a 0x1961c4840f066e))))) (q (q (q (q (w 0x91c28483af06c9 0x10425180e302f2 0x132c26781f5093e 0x1941a381110266) (w 0x86c2aa844309b2 0x18432986f10116 0x14e42ab84f70426 0x101424384370a9a)) (q (w 0x1061c4840f066e 0x128c072846900a5 0x91412380290662 0x10409480cf06ce) (w 0x1554221821300c2 0x22c19b854d0a72 0x10dc2ab84f70de2 0x121c2078389080a))) (q (q (w 0xcc423483228083 0x33c1b38245012a 0x22c2aa84430252 0x82c2ab84f70de2) (w 0x66c0ca84930a4a 0x10dc2a685390082 0xe242078405090e 0x1ac06a4053866e)) (q (w 0x9141b2811700d2 0xc0fd83230662 0x4440b78133091e 0x130430c83bf0a26) (w 0x1554221854f092a 0x2c424985250436 0x155c27b86f100a6 0x66c24f84cb093a)))) (q (q (q (w 0x22c10f8041032a 0x121c21b854d0a72 0xcdc1c4840f080a 0x36401480f28007) (w 0x110c2a68539066e 0x101424384370aaa 0x42014c40f0712 0x13240338069022e)) (q (w 0x5bc09980d701aa 0x14f40a240538222 0x14c28983bf0022 0xcc4122812906ca) (w 0x37402380e501be 0xcdc10580290006 0x1254260854d0a72 0x86c2aa84430a9e))) (q (q (w 0x13dc378808b043e 0xe2420284370aae 0x1040ca8487081e 0x14f401083d08007) (w 0x32c06b40218022 0xefc289811100a6 0x14e427381290042 0x1254260854d0c16)) (q (w 0x8440e286f1043e 0x6542ab84f70006 0x153c045821b0082 0x121c2078389086e) (w 0xebc0f64021880a 0xc840708049075a 0x139c01082450662 0x86c2aa84430a9a))))))) (q (q (q (q (q (w 0xc02081950116 0xe242028487086e 0x16c2894021881e 0x4cc000811100fa) (w 0x4428384c90956 0x144c0b680708003 0xcc40708001077e 0x841b28367048a)) (q (w 0x153429c84e7066e 0x110c2a784950982 0x87c10d821d0aaa 0x1040ca86f10116) (w 0xc10881cf038a 0x121c21b855709ee 0x62078389080a 0x110c00083090d25))) (q (q (w 0x101424384370aaa 0x144a000c40f0712 0x186405b83bf0222 0xcbc1988309048a) (w 0x1554221854f092a 0x14e424f84cb0436 0x103c20284370a9a 0xc8a008c3370712)) (q (w 0x4cc06783670792 0x18641df85130222 0x127c26584930a4a 0x8619b8389081e) (w 0x98406c82450121 0x71400080110042 0x6540cd80030422 0x22c10d86f10082)))) (q (q (q (w 0x14e427b84950886 0x15342ab854f0aaa 0x10141c48487086e 0x175c0274001881e) (w 0x106c11b851b0a72 0x4608e800a8007 0x181c11f81210141 0x10da010c28d0522)) (q (w 0x14c2014c4950a9e 0x10619b85610006 0x2bc03b86e30c01 0x18f428783b0808f) (w 0x87419b83bd0006 0x16fc14280410812 0xdec2d685a10b6e 0x4f422683e9014e))) (q (q (w 0x17f407b845700a2 0x10840098019028e 0x10d4041806f0ae6 0x30c20285e28007) (w 0x440f7840f0b7e 0xf62008c107067e 0x18240d7846b019a 0x13b427885e90c16)) (q (w 0x68405f853b0b6e 0x17242068487038a 0x660fb84530006 0x15cc21981cf004d) (w 0x21c09a833f0212 0x164c0e9814b0c02 0x172408f85cb0032 0x115c02340198006))))) (q (w 0x3241814027885a 0xf6c01281eb064a 0x53c08c83d90b6e 0x139c0f881a1023e) (w 0x14ec278860909da 0xc2e48487038a 0x12c0270b26 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66527366520905),(1,2039977),(2,4990037328446152376214733440073880),(3,696345),(4,9076622335366153789543),(6,14228119637),(7,16712130759),(8,4604562597277756749712624930725944),(9,1040504),(10,100616656592982),(11,1040469),(12,139653346402473),(13,2056421),(14,454903698699919385),(15,1736729),(16,8449568168491437334660),(17,1062975420436652134),(18,1148543813356429337),(20,13171551795909296554088),(21,66526158192695),(22,930969599633477189229926088745),(23,104465886945382),(24,92369178271801),(25,100616656593029),(26,77077470577602801947582566),(27,238057086255152),(29,1031432078150107238),(30,1376305),(31,972894629782691993),(33,1148543811343032468),(34,77380440041898040515682406),(37,8449568162990792015974),(38,75566940505900969257918627),(42,125352916492343),(43,5172579013971142246513742412144743),(44,631419546182514626101343707289),(46,13134568226422339960868),(49,8523776056),(54,348491517940618164388775205165525001068647),(58,4722911483303528218649),(59,125906363687060),(60,1126024166086713446),(61,77380440041895838472151143),(66,8449581680390569140357),(70,1062975417483559014),(71,77075773301490041740353689),(75,1153058410315030681),(77,824251650809995383),(78,1148518521636069520),(79,1121531562515144857),(81,1148519072331456659),(84,1153058409173942374),(85,74962108710751226557817000),(87,117112149827753),(89,14362927207),(90,15369789542),(93,128108339978342),(95,69827109249079),(96,100067035119783),(97,125352446599271),(98,609136625364764877852272533606),(99,11342651525),(104,12544330956260780974100),(105,135255299866726),(115,136351656124457),(116,1126025815018365030),(117,126034354072506568654004260),(118,2596448046424512654462580626628644),(119,9076870065234516426854),(120,125905424031891),(122,100616656568422),(124,1126024165750923366),(127,128108473950310),(128,16712130662),(129,1736856),(130,125906363555973),(134,17114783846),(135,136904835899494),(142,15235047526),(146,8121016361),(149,140203773485158),(156,616564265600477159501667254374),(159,1153058408100339814),(160,1031433178601300070),(164,1153058410315055257),(165,100616656683156),(166,1126036811208605822),(169,117110337732761),(170,250085952898106314092049539094),(207,576527279736684592),(277,1053968221517553861),(292,66527433261097),(300,8560226109437932273733),(323,1126035161941237907),(340,8560320693827207323812),(343,109959283810345),(381,9445881518899032973502),(395,66527366152233),(491,12214280217),(500,1153058408234418329),(542,36573843380488864300204052),(642,125352446599209),(667,3481957),(744,175925618991152),(746,11342749842),(749,15705284821),(754,125355601207443),(758,6912663593),(760,140754200363191),(763,1126035161941237973),(764,15906676954),(766,17249017982),(768,14295515285),(769,15369281682),(771,117112149655684),(772,3449209),(777,1121531562716471449),(786,140754200232119),(792,101166076862611),(798,140754603049180),(808,4722911483303528169520),(810,125906430795924),(811,8560320698775009304709),(813,1053959424484868244),(815,9076626847212990832787),(818,136901479096343),(819,9076653869361651851427),(827,2056318),(829,66527433261104),(842,136901479923860),(847,1107986124788408470),(874,140204444549304),(875,16712130686),(881,1126035162142490787),(883,1126035161941205139),(888,175930451370025)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2478404,get4 s2478404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2478404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x942b981df02a5 0x16200cc11f0032 0x10f4005837b026a 0x1dc00a803300e6) (w 0x3c4185802b0b26 0xc2e480070ae6 0x14640c98036804b 0x2c068808f0cce)) (q (w 0x540198073004f 0x7142c9842d00ee 0x172c0ef80f1004a 0x1c185800d0ae6) (w 0x121c08f80190b5a 0x9a00cc0030b92 0x77c039807f0352 0x5421680030b92))) (q (q (w 0xd3a012c0070ae6 0xcdc02f802904b2 0x2f40ac80b30186 0x26432f85a101ea) (w 0x52c08585d501da 0x31c15c8039004a 0x10b400a809d0136 0x172c02a81df0b26)) (q (w 0x1c185800d0ae6 0x16fc20284870b5a 0x5600185c90032 0x168404c800101e9) (w 0xfc0a582e30baa 0x600185c9010e 0x10b407a80570379 0x960e980a30296)))) (q (q (q (w 0x7bc01780570371 0x2942db841100ea 0x52c2ea80a3004a 0x17240e985bf080a) (w 0x1802012c42d0006 0x9404480810022 0x10b422b80af0806 0xc2e481cf03a6)) (q (w 0x4403185ca8023 0x121c0008573039e 0xc2e485bf080a 0x402a85928003) (w 0x17242438019002a 0x4942c140018006 0xd42db40038002 0x194415785930822))) (q (q (w 0x734203867b0056 0x141424380010b06 0x121c01e85cb033e 0x160c001800d039a) (w 0x7c2b985ad0002 0x13409d806c801b 0x41405c800b0d3e 0x17b42c980430012)) (q (w 0x52400085830152 0x342e481e307d2 0x164c0e0820c8013 0xbe417d80f903de) (w 0x1742008c0010b06 0x179431840158382 0x542c980f90532 0xcd41de863d0022))))) (q (q (q (q (w 0x145429b834f00ba 0x874075829f09de 0x16fc03d84090226 0x1b541bd830b0012) (w 0xa140a482e70b42 0x17240f183e90b6e 0x160c14d8199001a 0x17f433b85cb0002)) (q (w 0x342e480170dae 0x1c2b940098536 0x362d680098012 0x82008c0010b05) (w 0x3fc05a80e90cae 0x2fc2be40158282 0xa3c22d80f8802f 0x7e06083ba8033))) (q (q (w 0x8620082ab06b9 0x42012c4830025 0x3c0224027839a 0xa622e85ca801f) (w 0x172a015c10d0b95 0x1894002402f8256 0x100a002c42505ae 0x7142ba4033823a)) (q (w 0xb201ac3d70ade 0x13c430485bf080a 0x103401280110de2 0xb600980270026) (w 0xbc014801f01dd 0x17f42e4401f8056 0x172436b80968053 0xbe0148573001a)))) (q (q (q (w 0xbc013838b0491 0x2ec00740278b7e 0x24c2db800500f2 0x16fc09f85a102aa) (w 0x6640e585ed015a 0x16fc33b80290226 0x554332801c800b 0x164c31282e10b42)) (q (w 0x44c0cc81cb000a 0x16b42e485bf0052 0x922002c027000e 0x2b4002838b0062) (w 0x400885bf004e 0x160e785728003 0x1952000c02d0001 0x1e000808703be))) (q (q (w 0x7600080870095 0x2d41ae801f0455 0x47c00040278002 0xbe19f8000805b) (w 0x2018c3530001 0x46c0004037878a 0xf609180008073 0x201fc3c30001)) (q (w 0x17e400040418cae 0x11611580008087 0x2023c0850001 0x180c00040498552) (w 0xee01d80008097 0x2026c10f0001 0x2d4000404f813e 0x14e046800080a3)))))) (q (q (q (q (w 0x202ac0ff0001 0x2ac000401b8036 0x8e011800080af 0x202cc0d30001) (w 0x54000405b8dc6 0x860108000802b 0x2a000c0e90001 0xabc008400b80b6)) (q (w 0x14403c85b680bb 0x17242c980bf0036 0x166147805880bf 0x922011c0230086) (w 0x8c02e8011006a 0xa1c00540238056 0xec01f8045051e 0x154020802d00a6))) (q (q (w 0x8a016c01b00a2 0x2011c5c900be 0x600d801500ae 0x6413540158046) (w 0x5401f803700a2 0x10c00040158046 0xca000c0510032 0x3c06281390092)) (q (w 0x17f401685f1088a 0x134080801b0026 0x3e0288015086a 0x1e200ac0170aed) (w 0x92200bc01b00a2 0x1c00a80e700ba 0x560078017003a 0xa3402386e70015)))) (q (q (q (w 0x6c007805105b2 0x7a005c0150056 0x9a00cc051007e 0x196c148804b006e) (w 0x1640228087056a 0x3c00380190056 0x6611f80190bb6 0x3c005801d000e)) (q (w 0x62005c001002a 0x740038013002e 0x6000800b001e 0x402681010c25) (w 0x67a000c00d001e 0x73c0088199070a 0x4c2b980250002 0x4418b8000800f))) (q (q (w 0x2e2e48005800a 0xf401886070299 0x164c34a85f10072 0x1c014801b0bda) (w 0x2c00080050022 0x17dc0218020800b 0xe4017801b00b6 0x2c36b80050c02)) (q (w 0x13a002c103000e 0x1421a80130dae 0x17240018000800b 0x485ad000a) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h44 h48 h56 h62 h89 h90 h94 h120
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u126 := (R (R (R Z4163 u56 56) u62 62) u120 120)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1539 90) 94) 126)
  have u86 := (R u126 (R u94 (R u90 Z1544 90) 94) 126)
  have u78 := (R u126 (R u94 (R u90 Z1545 90) 94) 126)
  have u122 := (R u126 (R u121 (R u90 Z2979 90) 121) 126)
  have u14 := (R (R (R Z3976 u56 56) u78 78) u120 120)
  have u22 := (R (R (R Z4013 u56 56) u86 86) u120 120)
  have u29 := (R (R (R Z4061 u56 56) u93 93) u120 120)
  have u32 := (R (R (R Z4075 u56 56) u96 96) u120 120)
  have u16 := (R u48 (R u32 (R u14 Z774 14) 32) 48)
  have good : Claims4 f s2478404 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u29 Z1566 29),(R u121 Z2942 121),(R u1 Z15 1)⟩,⟨(R u90 Z476 90),(R (R (R Z2061 u103 103) u112 112) u120 120),Z3264,(R u90 Z476 90)⟩,⟨(R u65 Z840 65),(R u101 Z2317 101),Z3654,(R u65 Z840 65)⟩,⟨(R u7 Z1148 7),Z2651,Z3994,(R u7 Z1148 7)⟩⟩,⟨⟨Z141,Z1749,(R u121 Z3026 121),Z141⟩,⟨Z529,(R Z2139 u44 44),Z3386,Z529⟩,⟨Z906,(R u48 Z2392 48),Z3733,Z906⟩,⟨(R u57 (R u29 Z1248 29) 57),Z2689,(R (R Z4110 u56 56) u120 120),(R u57 (R u29 Z1248 29) 57)⟩⟩,⟨⟨(R u22 (R u14 Z261 14) 22),(R (R (R Z1814 u67 67) u97 97) u103 103),(R Z3078 u44 44),(R u22 (R u14 Z261 14) 22)⟩,⟨Z595,(R Z2194 u44 44),Z3454,Z595⟩,⟨(R Z964 u67 67),(R u121 Z2525 121),Z3823,(R Z964 u67 67)⟩,⟨(R u32 Z1399 32),(R u22 Z2772 22),Z4155,(R u32 Z1399 32)⟩⟩,⟨⟨(R u71 Z370 71),(R u37 Z1885 37),(R u126 (R u94 Z3200 94) 126),(R u71 Z370 71)⟩,⟨(R u7 Z720 7),Z2263,Z3577,(R u7 Z720 7)⟩,⟨Z1021,Z2594,Z3881,Z1021⟩,⟨(R u90 Z1435 90),(R u57 Z2918 57),(R u90 Z1435 90),(R u90 Z1435 90)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1603 u93 93) u96 96),(R u57 Z2954 57),(R u65 Z31 65)⟩,⟨(R u90 Z486 90),(R u57 Z2076 57),(R u126 Z3291 126),(R u90 Z486 90)⟩,⟨(R Z859 u89 89),(R u48 (R u14 Z2333 14) 48),Z3670,(R Z859 u89 89)⟩,⟨(R u71 Z1167 71),Z2661,Z4038,(R u71 Z1167 71)⟩⟩,⟨⟨Z155,Z1754,(R u121 Z3036 121),Z155⟩,⟨(R Z540 u67 67),Z2145,Z3397,(R Z540 u67 67)⟩,⟨Z919,(R (R Z2430 u103 103) u112 112),Z3759,Z919⟩,⟨(R u94 (R u90 Z1331 90) 94),Z2700,Z4134,(R u94 (R u90 Z1331 90) 94)⟩⟩,⟨⟨(R u71 Z320 71),Z1824,(R Z3101 u122 122),(R u71 Z320 71)⟩,⟨Z599,Z2205,Z3500,Z599⟩,⟨Z976,Z2562,Z3840,Z976⟩,⟨Z1404,Z2817,(R (R Z4162 u56 56) u120 120),Z1404⟩⟩,⟨⟨(R u1 Z396 1),(R u101 Z1901 101),Z3231,(R u1 Z396 1)⟩,⟨(R u71 Z739 71),(R Z2270 u112 112),Z3596,(R u71 Z739 71)⟩,⟨(R u29 (R u22 Z1032 22) 29),Z2618,Z3885,(R u29 (R u22 Z1032 22) 29)⟩,⟨(R (R u29 Z1469 29) u30 30),(R u57 Z2922 57),(R (R u29 Z1469 29) u30 30),(R (R u29 Z1469 29) u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u32 (R (R Z1629 u16 16) u30 30) 32),(R u57 Z3002 57),(R u1 Z37 1)⟩,⟨Z499,(R u121 Z2100 121),Z3322,Z499⟩,⟨(R u22 Z871 22),(R u126 Z2372 126),Z3708,(R u22 Z871 22)⟩,⟨(R u71 Z1175 71),Z2675,Z4045,(R u71 Z1175 71)⟩⟩,⟨⟨Z159,(R Z1761 u97 97),(R u121 Z3040 121),Z159⟩,⟨(R Z570 u44 44),(R Z2166 u122 122),Z3427,(R Z570 u44 44)⟩,⟨Z935,(R u48 (R (R Z2460 u16 16) u44 44) 48),Z3775,Z935⟩,⟨Z1364,(R u101 Z2729 101),Z4139,Z1364⟩⟩,⟨⟨Z334,Z1848,(R u57 Z3117 57),Z334⟩,⟨(R u29 (R u14 Z609 14) 29),Z2220,Z3508,(R u29 (R u14 Z609 14) 29)⟩,⟨Z993,Z2567,Z3860,Z993⟩,⟨Z1414,(R (R Z2830 u39 39) u56 56),Z1414,Z1414⟩⟩,⟨⟨(R Z436 u89 89),(R u101 Z1932 101),Z3236,(R Z436 u89 89)⟩,⟨(R u71 Z748 71),(R u37 Z2284 37),Z3616,(R u71 Z748 71)⟩,⟨(R u22 Z1089 22),Z2642,Z3951,(R u22 Z1089 22)⟩,⟨(R u32 (R u29 Z1554 29) 32),(R u57 Z2927 57),(R u32 (R u29 Z1554 29) 32),(R u32 (R u29 Z1554 29) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1712,(R u57 Z3012 57),(R u65 Z64 65)⟩,⟨Z522,(R Z2112 u97 97),Z3339,Z522⟩,⟨Z894,(R u48 Z2385 48),Z3715,Z894⟩,⟨(R u32 (R u22 Z1193 22) 32),Z2682,Z4105,(R u32 (R u22 Z1193 22) 32)⟩⟩,⟨⟨Z184,(R (R (R Z1787 u3 3) u33 33) u39 39),Z3074,Z184⟩,⟨Z576,Z2170,Z3436,Z576⟩,⟨Z952,(R u57 Z2503 57),Z3784,Z952⟩,⟨(R Z1389 u89 89),(R u101 Z2742 101),Z4144,(R Z1389 u89 89)⟩⟩,⟨⟨(R u71 Z366 71),Z1867,(R u126 (R u121 Z3136 121) 126),(R u71 Z366 71)⟩,⟨(R (R (R u14 Z676 14) u16 16) u30 30),Z2253,Z3534,(R (R (R u14 Z676 14) u16 16) u30 30)⟩,⟨Z1000,(R Z2589 u122 122),Z3866,Z1000⟩,⟨Z1428,(R u57 Z2914 57),Z1428,Z1428⟩⟩,⟨⟨(R u14 Z453 14),(R u48 Z2026 48),Z3260,(R u14 Z453 14)⟩,⟨Z811,(R u101 Z2307 101),Z3620,Z811⟩,⟨(R (R u22 Z1100 22) u30 30),Z2646,Z3987,(R (R u22 Z1100 22) u30 30)⟩,⟨(R u32 Z1559 32),(R u121 Z2936 121),(R u32 Z1559 32),(R u32 Z1559 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u29 Z1569 29),(R (R u121 (R Z2945 u89 89) 121) u122 122),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨(R u90 Z480 90),Z2064,(R u32 Z3271 32),(R u90 Z480 90)⟩,⟨(R u65 Z847 65),Z2325,Z3661,(R u65 Z847 65)⟩,⟨(R u7 Z1149 7),Z2655,(R (R Z3995 u56 56) u120 120),(R u7 Z1149 7)⟩⟩,⟨⟨Z152,Z1750,(R u121 Z3027 121),Z152⟩,⟨Z531,(R Z2140 u44 44),Z3388,Z531⟩,⟨(R u90 Z910 90),(R Z2408 u39 39),Z3756,(R u90 Z910 90)⟩,⟨(R u57 Z1250 57),Z2693,Z4111,(R u57 Z1250 57)⟩⟩,⟨⟨(R u22 (R u14 Z264 14) 22),(R (R (R Z1817 u67 67) u97 97) u103 103),Z3095,(R u22 (R u14 Z264 14) 22)⟩,⟨Z596,(R Z2195 u44 44),Z3458,Z596⟩,⟨(R Z966 u67 67),(R u121 Z2529 121),Z3824,(R Z966 u67 67)⟩,⟨(R u32 Z1400 32),(R u126 Z2784 126),(R (R Z4158 u56 56) u120 120),(R u32 Z1400 32)⟩⟩,⟨⟨Z387,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u126 (R Z3205 u122 122) 126),Z387⟩,⟨(R u7 Z723 7),Z2264,Z3578,(R u7 Z723 7)⟩,⟨Z1022,Z2601,Z3882,Z1022⟩,⟨(R u90 Z1436 90),(R u57 Z2919 57),(R u90 Z1436 90),(R u90 Z1436 90)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u32 Z1611 32),Z2999,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R Z488 u78 78),(R u57 Z2080 57),Z3318,(R Z488 u78 78)⟩,⟨Z864,(R u48 (R u14 Z2342 14) 48),Z3689,Z864⟩,⟨(R u71 Z1169 71),Z2662,Z4041,(R u71 Z1169 71)⟩⟩,⟨⟨Z156,Z1755,(R u121 Z3037 121),Z156⟩,⟨(R Z541 u67 67),Z2152,Z3415,(R Z541 u67 67)⟩,⟨Z922,(R (R Z2432 u103 103) u112 112),Z3760,Z922⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),(R u37 Z2712 37),Z4135,(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩⟩,⟨⟨(R u71 Z321 71),Z1831,(R Z3102 u122 122),(R u71 Z321 71)⟩,⟨(R u14 Z600 14),Z2217,Z3501,(R u14 Z600 14)⟩,⟨Z977,Z2563,Z3854,Z977⟩,⟨(R u32 Z1411 32),Z2821,(R (R Z4164 u56 56) u120 120),(R u32 Z1411 32)⟩⟩,⟨⟨(R u1 Z405 1),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3233,(R u1 Z405 1)⟩,⟨(R u71 Z740 71),(R Z2271 u112 112),Z3613,(R u71 Z740 71)⟩,⟨(R (R (R Z1070 u69 69) u86 86) u93 93),Z2623,Z3886,(R (R (R Z1070 u69 69) u86 86) u93 93)⟩,⟨(R (R u29 Z1470 29) u30 30),(R u57 Z2924 57),(R (R u29 Z1470 29) u30 30),(R (R u29 Z1470 29) u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u32 (R (R Z1630 u16 16) u30 30) 32),(R u57 Z3003 57),(R u1 Z38 1)⟩,⟨Z503,(R u121 Z2102 121),Z3328,Z503⟩,⟨(R u22 Z877 22),(R (R Z2377 u78 78) u112 112),Z3710,(R u22 Z877 22)⟩,⟨Z1182,Z2676,(R (R Z4046 u56 56) u120 120),Z1182⟩⟩,⟨⟨Z161,(R Z1763 u97 97),(R u121 Z3041 121),Z161⟩,⟨(R (R Z571 u16 16) u44 44),(R Z2167 u122 122),Z3432,(R (R Z571 u16 16) u44 44)⟩,⟨(R Z938 u3 3),(R u48 (R (R Z2461 u16 16) u44 44) 48),Z3776,(R Z938 u3 3)⟩,⟨Z1366,(R u101 Z2732 101),Z4141,Z1366⟩⟩,⟨⟨(R u7 Z341 7),Z1853,(R u57 (R u29 Z3118 29) 57),(R u7 Z341 7)⟩,⟨(R (R (R Z649 u69 69) u78 78) u93 93),Z2221,Z3510,(R (R (R Z649 u69 69) u78 78) u93 93)⟩,⟨Z995,Z2571,Z3861,Z995⟩,⟨(R u90 Z1422 90),Z2843,(R u90 Z1422 90),(R u90 Z1422 90)⟩⟩,⟨⟨Z440,(R u101 Z1936 101),Z3246,Z440⟩,⟨(R u71 Z749 71),(R u37 Z2291 37),Z3617,(R u71 Z749 71)⟩,⟨(R u22 Z1092 22),Z2643,(R (R Z3956 u56 56) u120 120),(R u22 Z1092 22)⟩,⟨(R u32 (R u29 Z1555 29) 32),(R u57 Z2928 57),(R u32 (R u29 Z1555 29) 32),(R u32 (R u29 Z1555 29) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1724,(R u57 Z3013 57),(R u65 Z69 65)⟩,⟨Z523,Z2117,Z3382,Z523⟩,⟨(R u90 Z899 90),(R u48 Z2386 48),Z3716,(R u90 Z899 90)⟩,⟨(R u32 (R u22 Z1196 22) 32),Z2683,Z4106,(R u32 (R u22 Z1196 22) 32)⟩⟩,⟨⟨Z187,(R (R (R Z1791 u3 3) u33 33) u39 39),(R Z3075 u44 44),Z187⟩,⟨Z581,Z2188,Z3437,Z581⟩,⟨Z954,(R u121 Z2516 121),Z3789,Z954⟩,⟨(R Z1390 u89 89),Z2748,Z4146,(R Z1390 u89 89)⟩⟩,⟨⟨(R u71 Z367 71),Z1868,(R u126 (R u121 Z3137 121) 126),(R u71 Z367 71)⟩,⟨(R (R (R u14 Z678 14) u16 16) u30 30),Z2257,Z3572,(R (R (R u14 Z678 14) u16 16) u30 30)⟩,⟨Z1017,(R Z2591 u122 122),Z3868,Z1017⟩,⟨Z1429,(R u57 Z2915 57),Z1429,Z1429⟩⟩,⟨⟨(R u14 Z458 14),(R u48 Z2029 48),Z3261,(R u14 Z458 14)⟩,⟨(R u1 Z823 1),(R u101 Z2310 101),Z3645,(R u1 Z823 1)⟩,⟨(R u7 Z1135 7),Z2647,Z3990,(R u7 Z1135 7)⟩,⟨(R u32 Z1560 32),(R u121 Z2937 121),(R u32 Z1560 32),(R u32 Z1560 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1597,(R u57 Z2948 57),(R u65 Z21 65)⟩,⟨Z481,(R u57 Z2067 57),(R u48 (R u32 Z3274 32) 48),Z481⟩,⟨(R u65 Z849 65),Z2329,Z3663,(R u65 Z849 65)⟩,⟨(R u71 Z1161 71),Z2656,Z3996,(R u71 Z1161 71)⟩⟩,⟨⟨Z153,Z1751,(R u121 Z3028 121),Z153⟩,⟨Z535,(R Z2141 u44 44),Z3390,Z535⟩,⟨(R Z913 u86 86),Z2420,Z3757,(R Z913 u86 86)⟩,⟨(R u57 Z1251 57),(R Z2696 u120 120),Z4113,(R u57 Z1251 57)⟩⟩,⟨⟨(R u22 (R u14 Z267 14) 22),Z1819,(R Z3099 u122 122),(R u22 (R u14 Z267 14) 22)⟩,⟨Z597,Z2197,Z3477,Z597⟩,⟨(R Z969 u67 67),(R Z2537 u97 97),Z3830,(R Z969 u67 67)⟩,⟨(R u32 Z1401 32),(R u126 Z2796 126),Z4159,(R u32 Z1401 32)⟩⟩,⟨⟨(R u1 Z392 1),(R u101 Z1891 101),Z3211,(R u1 Z392 1)⟩,⟨(R u7 Z725 7),Z2265,Z3579,(R u7 Z725 7)⟩,⟨(R u29 (R u22 Z1025 22) 29),Z2615,Z3883,(R u29 (R u22 Z1025 22) 29)⟩,⟨Z1440,(R u57 Z2920 57),Z1440,Z1440⟩⟩⟩,⟨⟨⟨Z35,(R u32 (R (R Z1627 u16 16) u30 30) 32),(R u57 Z3000 57),Z35⟩,⟨Z493,(R u121 Z2093 121),Z3319,Z493⟩,⟨(R u22 Z865 22),(R u48 (R u14 Z2344 14) 48),Z3690,(R u22 Z865 22)⟩,⟨(R u71 Z1172 71),Z2663,Z4042,(R u71 Z1172 71)⟩⟩,⟨⟨Z157,Z1758,(R u121 Z3038 121),Z157⟩,⟨Z546,Z2158,Z3420,Z546⟩,⟨Z926,(R u48 (R Z2456 u44 44) 48),Z3762,Z926⟩,⟨Z1362,(R u37 Z2714 37),(R (R Z4136 u56 56) u120 120),Z1362⟩⟩,⟨⟨(R u71 Z330 71),(R Z1842 u44 44),(R Z3104 u122 122),(R u71 Z330 71)⟩,⟨(R u29 (R u14 Z602 14) 29),Z2218,Z3505,(R u29 (R u14 Z602 14) 29)⟩,⟨Z991,Z2564,Z3858,Z991⟩,⟨(R u32 Z1412 32),Z2824,Z4166,(R u32 Z1412 32)⟩⟩,⟨⟨(R u65 Z415 65),(R u37 Z1907 37),Z3234,(R u65 Z415 65)⟩,⟨(R u71 Z745 71),(R u37 Z2278 37),Z3614,(R u71 Z745 71)⟩,⟨(R u22 Z1077 22),Z2627,Z3940,(R u22 Z1077 22)⟩,⟨(R (R u29 Z1471 29) u30 30),(R u57 Z2925 57),(R (R u29 Z1471 29) u30 30),(R (R u29 Z1471 29) u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u32 (R Z1631 u16 16) 32),(R u57 Z3010 57),(R u1 Z39 1)⟩,⟨Z512,(R u121 Z2106 121),Z3333,Z512⟩,⟨(R u22 Z883 22),Z2382,Z3712,(R u22 Z883 22)⟩,⟨(R u32 (R u22 Z1184 22) 32),Z2677,Z4047,(R u32 (R u22 Z1184 22) 32)⟩⟩,⟨⟨Z180,Z1765,Z3052,Z180⟩,⟨(R (R Z572 u16 16) u44 44),(R Z2168 u122 122),Z3433,(R (R Z572 u16 16) u44 44)⟩,⟨Z945,Z2488,Z3778,Z945⟩,⟨Z1384,(R u101 Z2738 101),Z4142,Z1384⟩⟩,⟨⟨(R Z360 u16 16),Z1854,(R u57 (R u29 Z3124 29) 57),(R Z360 u16 16)⟩,⟨(R (R (R u14 Z673 14) u16 16) u30 30),Z2222,Z3512,(R (R (R u14 Z673 14) u16 16) u30 30)⟩,⟨Z996,Z2583,Z3863,Z996⟩,⟨(R u90 Z1423 90),(R (R Z2855 u103 103) u120 120),(R u90 Z1423 90),(R u90 Z1423 90)⟩⟩,⟨⟨(R u14 Z447 14),(R u101 Z1937 101),Z3258,(R u14 Z447 14)⟩,⟨(R u71 Z751 71),Z2299,Z3618,(R u71 Z751 71)⟩,⟨(R u22 Z1095 22),Z2644,Z3957,(R u22 Z1095 22)⟩,⟨(R u32 (R u29 Z1556 29) 32),(R u57 Z2929 57),(R u32 (R u29 Z1556 29) 32),(R u32 (R u29 Z1556 29) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1726,(R u57 Z3014 57),(R u65 Z70 65)⟩,⟨Z525,Z2126,Z3384,Z525⟩,⟨(R u90 Z904 90),(R u48 Z2388 48),Z3719,(R u90 Z904 90)⟩,⟨(R u32 Z1199 32),Z2687,Z4108,(R u32 Z1199 32)⟩⟩,⟨⟨(R Z189 u67 67),Z1799,(R Z3076 u44 44),(R Z189 u67 67)⟩,⟨Z593,(R Z2191 u44 44),Z3439,Z593⟩,⟨Z958,(R u121 Z2519 121),Z3820,Z958⟩,⟨(R Z1391 u89 89),Z2753,Z4153,(R Z1391 u89 89)⟩⟩,⟨⟨(R u71 Z368 71),Z1869,(R u121 Z3142 121),(R u71 Z368 71)⟩,⟨Z705,Z2258,Z3574,Z705⟩,⟨Z1018,(R Z2592 u122 122),Z3875,Z1018⟩,⟨Z1430,(R u57 Z2916 57),Z1430,Z1430⟩⟩,⟨⟨(R Z464 u26 26),(R (R Z2034 u39 39) u56 56),Z3262,(R Z464 u26 26)⟩,⟨(R u1 Z825 1),(R u101 Z2313 101),Z3651,(R u1 Z825 1)⟩,⟨(R u7 Z1139 7),Z2649,Z3991,(R u7 Z1139 7)⟩,⟨(R u32 Z1562 32),(R u121 Z2939 121),(R u32 Z1562 32),(R u32 Z1562 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1598,(R u57 Z2949 57),(R u65 Z22 65)⟩,⟨(R u90 Z482 90),(R u57 Z2070 57),(R u48 (R u32 Z3283 32) 48),(R u90 Z482 90)⟩,⟨(R u65 Z853 65),(R u48 Z2330 48),Z3665,(R u65 Z853 65)⟩,⟨(R u71 Z1163 71),Z2657,Z3998,(R u71 Z1163 71)⟩⟩,⟨⟨Z154,Z1752,(R u121 Z3029 121),Z154⟩,⟨Z538,(R Z2143 u44 44),Z3395,Z538⟩,⟨Z917,Z2427,Z3758,Z917⟩,⟨(R u57 (R u29 Z1253 29) 57),(R Z2698 u120 120),Z4132,(R u57 (R u29 Z1253 29) 57)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1822,(R Z3100 u122 122),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z598,Z2203,Z3479,Z598⟩,⟨Z970,Z2560,Z3833,Z970⟩,⟨Z1402,Z2806,Z4161,Z1402⟩⟩,⟨⟨(R u1 Z395 1),(R u101 Z1892 101),Z3226,(R u1 Z395 1)⟩,⟨(R u71 Z733 71),Z2269,Z3589,(R u71 Z733 71)⟩,⟨(R u29 (R u22 Z1028 22) 29),Z2616,Z3884,(R u29 (R u22 Z1028 22) 29)⟩,⟨(R (R u29 Z1468 29) u30 30),(R u57 Z2921 57),(R (R u29 Z1468 29) u30 30),(R (R u29 Z1468 29) u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u32 (R Z1628 u30 30) 32),(R u57 Z3001 57),(R u1 Z36 1)⟩,⟨Z496,(R u121 Z2096 121),Z3321,Z496⟩,⟨Z868,(R u126 Z2361 126),Z3707,Z868⟩,⟨(R u71 Z1174 71),Z2667,Z4044,(R u71 Z1174 71)⟩⟩,⟨⟨Z158,(R Z1760 u97 97),(R u121 Z3039 121),Z158⟩,⟨(R (R Z569 u16 16) u44 44),(R Z2164 u122 122),Z3424,(R (R Z569 u16 16) u44 44)⟩,⟨Z932,(R u48 (R (R Z2458 u16 16) u44 44) 48),Z3763,Z932⟩,⟨Z1363,(R u37 Z2716 37),Z4137,Z1363⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1847,(R u57 Z3116 57),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u29 (R u14 Z605 14) 29),Z2219,Z3506,(R u29 (R u14 Z605 14) 29)⟩,⟨Z992,Z2565,Z3859,Z992⟩,⟨(R u32 Z1413 32),(R (R Z2829 u39 39) u56 56),(R u32 Z1413 32),(R u32 Z1413 32)⟩⟩,⟨⟨(R u65 Z428 65),(R u37 Z1912 37),Z3235,(R u65 Z428 65)⟩,⟨(R u71 Z746 71),(R u37 Z2281 37),Z3615,(R u71 Z746 71)⟩,⟨(R u22 Z1088 22),Z2641,Z3943,(R u22 Z1088 22)⟩,⟨Z1553,(R u57 Z2926 57),Z1553,Z1553⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u32 (R (R Z1632 u16 16) u30 30) 32),(R u57 Z3011 57),(R u65 Z63 65)⟩,⟨(R Z515 u3 3),(R u121 Z2109 121),Z3337,(R Z515 u3 3)⟩,⟨(R u90 Z892 90),(R u48 Z2383 48),Z3713,(R u90 Z892 90)⟩,⟨(R u32 Z1187 32),Z2681,Z4049,(R u32 Z1187 32)⟩⟩,⟨⟨Z181,Z1773,(R Z3073 u44 44),Z181⟩,⟨Z574,(R Z2169 u122 122),Z3434,Z574⟩,⟨Z948,(R u57 Z2490 57),Z3780,Z948⟩,⟨(R Z1388 u89 89),(R u101 Z2740 101),(R (R Z4143 u56 56) u120 120),(R Z1388 u89 89)⟩⟩,⟨⟨(R u71 Z365 71),Z1860,(R u126 (R u121 Z3132 121) 126),(R u71 Z365 71)⟩,⟨(R (R (R u14 Z675 14) u16 16) u30 30),Z2252,Z3515,(R (R (R u14 Z675 14) u16 16) u30 30)⟩,⟨Z999,(R Z2588 u122 122),Z3864,Z999⟩,⟨(R u90 Z1424 90),(R (R Z2856 u103 103) u120 120),(R u90 Z1424 90),(R u90 Z1424 90)⟩⟩,⟨⟨(R u14 Z451 14),(R u48 Z2022 48),Z3259,(R u14 Z451 14)⟩,⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R u101 Z2304 101),Z3619,(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨(R (R u22 Z1097 22) u30 30),Z2645,Z3982,(R (R u22 Z1097 22) u30 30)⟩,⟨(R u32 (R u29 Z1557 29) 32),(R u121 Z2935 121),(R u32 (R u29 Z1557 29) 32),(R u32 (R u29 Z1557 29) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1728,(R u57 Z3015 57),(R u65 Z71 65)⟩,⟨Z526,(R Z2138 u44 44),Z3385,Z526⟩,⟨(R u90 Z905 90),(R u48 Z2389 48),Z3722,(R u90 Z905 90)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),Z2688,Z4109,(R (R (R Z1232 u86 86) u96 96) u120 120)⟩⟩,⟨⟨(R Z190 u67 67),(R (R (R Z1813 u67 67) u97 97) u103 103),(R Z3077 u44 44),(R Z190 u67 67)⟩,⟨Z594,(R Z2193 u44 44),Z3452,Z594⟩,⟨Z961,(R u121 Z2523 121),Z3821,Z961⟩,⟨Z1394,(R u22 Z2760 22),(R (R Z4154 u56 56) u120 120),Z1394⟩⟩,⟨⟨(R u71 Z369 71),Z1870,(R u126 (R u94 Z3199 94) 126),(R u71 Z369 71)⟩,⟨(R u7 Z719 7),Z2259,Z3575,(R u7 Z719 7)⟩,⟨Z1020,(R Z2593 u122 122),Z3880,Z1020⟩,⟨(R u90 Z1434 90),(R u57 Z2917 57),(R u90 Z1434 90),(R u90 Z1434 90)⟩⟩,⟨⟨(R u90 Z469 90),Z2050,Z3263,(R u90 Z469 90)⟩,⟨Z833,(R u101 Z2316 101),Z3653,Z833⟩,⟨(R u7 Z1146 7),Z2650,Z3993,(R u7 Z1146 7)⟩,⟨(R u32 Z1563 32),(R u121 Z2940 121),(R u32 Z1563 32),(R u32 Z1563 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
