import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s1797782 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 9076798002144061472918) (lf 3178833) (lf 141839281831940)) (node (lf 8117414157133615939732) (lf 1013430876934635680) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 3557187619) (lf 9150666052579048063144) (lf 3557187619) (lf 3557187619)) (node (lf 954875284611965060) (lf 1121531562716496056) (lf 954875284611965060) (lf 954875284611965060))) (node (node (lf 110512261243017) (lf 66526426767385) (lf 3539301) (lf 110512261243017)) (node (lf 1351717) (lf 128108474425541) (lf 1351717) (lf 1351717)) (node (lf 3825639449) (lf 139104127639725) (lf 3825639449) (lf 3825639449)) (node (lf 7969930299079227113608) (lf 991345) (lf 7969930299079227113608) (lf 7969930299079227113608))) (node (node (lf 46732801187861) (lf 136904298930329) (lf 3539321) (lf 46732801187861)) (node (lf 125906229502117) (lf 62129454243941) (lf 125906229502117) (lf 125906229502117)) (node (lf 1116994424494424216) (lf 132507057856721) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1712209) (lf 3211535) (lf 1712209) (lf 1712209))) (node (node (lf 14429642899) (lf 139103322218701) (lf 123159664394326) (lf 14429642899)) (node (lf 1417261) (lf 136904835916005) (lf 1417261) (lf 1417261)) (node (lf 16980091037) (lf 2023543) (lf 16980091037) (lf 16980091037)) (node (lf 1744981) (lf 3473717) (lf 1744981) (lf 1744981)))) (node (node (node (lf 10000343173) (lf 66526426882133) (lf 3490133) (lf 10000343173)) (node (lf 6375596055) (lf 6778806307) (lf 6375596055) (lf 6375596055)) (node (lf 11363464596172608782356) (lf 16040960235) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 56630687899719) (lf 2072827) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 1319049) (lf 136904298930391) (lf 3178861) (lf 1319049)) (node (lf 55528088969221) (lf 1062975421309026468) (lf 55528088969221) (lf 55528088969221)) (node (lf 8120639529) (lf 139104396091597) (lf 8120639529) (lf 8120639529)) (node (lf 745549) (lf 3227907) (lf 745549) (lf 745549))) (node (node (lf 117108525670547) (lf 14967087323) (lf 3416479) (lf 117108525670547)) (node (lf 56628003282983) (lf 62129454243913) (lf 56628003282983) (lf 56628003282983)) (node (lf 4094074925) (lf 974947) (lf 4094074925) (lf 4094074925)) (node (lf 132506252353737) (lf 3424537) (lf 132506252353737) (lf 132506252353737))) (node (node (lf 84626873552489231146975240) (lf 139103053652125) (lf 131956697071716) (lf 84626873552489231146975240)) (node (lf 7449468967) (lf 136904835915977) (lf 7449468967) (lf 7449468967)) (node (lf 139100905906333) (lf 16712130791) (lf 139100905906333) (lf 139100905906333)) (node (lf 12544200348022960848916) (lf 3440961) (lf 12544200348022960848916) (lf 12544200348022960848916)))) (node (node (node (lf 1122313) (lf 66526426882073) (lf 3277149) (lf 1122313)) (node (lf 53328528777241) (lf 15772475619) (lf 53328528777241) (lf 53328528777241)) (node (lf 846777897163456660) (lf 62129722662989) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14362935495) (lf 139105000063196) (lf 14362935495) (lf 14362935495))) (node (node (lf 936845490254872712) (lf 136903762043033) (lf 3309935) (lf 936845490254872712)) (node (lf 99517413499043) (lf 108203214782563847118798886) (lf 99517413499043) (lf 99517413499043)) (node (lf 12416622745) (lf 139104127590573) (lf 12416622745) (lf 12416622745)) (node (lf 15705260236) (lf 3416479) (lf 15705260236) (lf 15705260236))) (node (node (lf 117110136316053) (lf 53332555767837) (lf 1277980) (lf 117110136316053)) (node (lf 15503515811) (lf 62129454227529) (lf 15503515811) (lf 15503515811)) (node (lf 8389107757) (lf 811091) (lf 8389107757) (lf 8389107757)) (node (lf 5839167571) (lf 3408169) (lf 5839167571) (lf 5839167571))) (node (node (lf 119307280507029) (lf 15034212570) (lf 2031736) (lf 119307280507029)) (node (lf 3288703017) (lf 132506789388489) (lf 3288703017) (lf 3288703017)) (node (lf 55531042054213) (lf 2023655) (lf 55531042054213) (lf 55531042054213)) (node (lf 972894631594852500) (lf 3342663) (lf 972894631594852500) (lf 972894631594852500)))) (node (node (node (lf 1188989886728839172) (lf 48933972287513) (lf 3375461) (lf 1188989886728839172)) (node (lf 15100813465) (lf 13134568226422340206628) (lf 15100813465) (lf 15100813465)) (node (lf 1515687) (lf 132507057873125) (lf 1515687) (lf 1515687)) (node (lf 99135754527527676485877828) (lf 139104060407996) (lf 99135754527527676485877828) (lf 99135754527527676485877828))) (node (node (lf 29139004497941) (lf 136903762026697) (lf 3408249) (lf 29139004497941)) (node (lf 99517145063557) (lf 9076870068535266394278) (lf 99517145063557) (lf 99517145063557)) (node (lf 16711622809) (lf 16108085482) (lf 16711622809) (lf 16711622809)) (node (lf 15906513101) (lf 3547567) (lf 15906513101) (lf 15906513101))) (node (node (lf 1237015) (lf 139103053766869) (lf 1409068) (lf 1237015)) (node (lf 89464347826477860678582280) (lf 57731139051561) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 12685058221) (lf 2056419) (lf 12685058221) (lf 12685058221)) (node (lf 14698586323) (lf 3522857) (lf 14698586323) (lf 14698586323))) (node (node (lf 7969822190145161576584) (lf 1013431976714764496) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11879686313) (lf 136905372803273) (lf 11879686313) (lf 11879686313)) (node (lf 125907840344261) (lf 136904835801273) (lf 125907840344261) (lf 125907840344261)) (node (lf 103367511432038939215151126) (lf 3490121) (lf 103367511432038939215151126) (lf 103367511432038939215151126))))) (node (node (node (node (lf 1335429) (lf 1777753) (lf 3375445) (lf 1335429)) (node (lf 8117414157133615939724) (lf 1859683) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 3557187603) (lf 1925227) (lf 3557187603) (lf 3557187603)) (node (lf 1026932878649892996) (lf 136904768684216) (lf 1026932878649892996) (lf 1026932878649892996))) (node (node (lf 11611119757) (lf 123709622509781) (lf 3359079) (lf 11611119757)) (node (lf 29140078370853) (lf 130307766132933) (lf 29140078370853) (lf 29140078370853)) (node (lf 8120639541) (lf 139104396091621) (lf 8120639541) (lf 8120639541)) (node (lf 8560262138234951729288) (lf 991329) (lf 8560262138234951729288) (lf 8560262138234951729288))) (node (node (lf 99516071190675) (lf 136903761928345) (lf 3187075) (lf 99516071190675)) (node (lf 125906229436549) (lf 66527500755045) (lf 125906229436549) (lf 125906229436549)) (node (lf 1548459) (lf 1085498367919587536) (lf 1548459) (lf 1548459)) (node (lf 1513271053890756684) (lf 3293455) (lf 1513271053890756684) (lf 1513271053890756684))) (node (node (lf 117657945956498) (lf 139103322218653) (lf 1753174) (lf 117657945956498)) (node (lf 8707709976289488486540) (lf 128108608659625) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 103915996946589) (lf 8121147495) (lf 103915996946589) (lf 103915996946589)) (node (lf 12544200349672429731908) (lf 3506485) (lf 12544200349672429731908) (lf 12544200349672429731908)))) (node (node (node (lf 13221568645) (lf 48934106603545) (lf 3539285) (lf 13221568645)) (node (lf 1318945) (lf 15504023779) (lf 1318945) (lf 1318945)) (node (lf 11363446580124630417428) (lf 1941613) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 179226167279687) (lf 2056411) (lf 179226167279687) (lf 179226167279687))) (node (node (lf 1450121) (lf 123709622509721) (lf 3244397) (lf 1450121)) (node (lf 55528894341157) (lf 1062977070777794724) (lf 55528894341157) (lf 55528894341157)) (node (lf 8120639513) (lf 139104396091565) (lf 8120639513) (lf 8120639513)) (node (lf 876635) (lf 3252619) (lf 876635) (lf 876635))) (node (node (lf 117110136283283) (lf 14967070931) (lf 3383707) (lf 117110136283283)) (node (lf 11342766243) (lf 66527500755017) (lf 11342766243) (lf 11342766243)) (node (lf 4094074909) (lf 974931) (lf 4094074909) (lf 4094074909)) (node (lf 15101206729) (lf 3473689) (lf 15101206729) (lf 15101206729))) (node (node (lf 84628054252200188107210772) (lf 1826911) (lf 1867876) (lf 84628054252200188107210772)) (node (lf 1450033) (lf 136904835915945) (lf 1450033) (lf 1450033)) (node (lf 1441184869865881632) (lf 16712130775) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 12544200349672429617172) (lf 3547567) (lf 12544200349672429617172) (lf 12544200349672429617172)))) (node (node (node (lf 40134925950981) (lf 53332287332425) (lf 3318163) (lf 40134925950981)) (node (lf 6509830169) (lf 15504007331) (lf 6509830169) (lf 6509830169)) (node (lf 103366442524836) (lf 62129722662957) (lf 103366442524836) (lf 103366442524836)) (node (lf 15436677319) (lf 139105000063164) (lf 15436677319) (lf 15436677319))) (node (node (lf 1204243) (lf 123709622493385) (lf 3482023) (lf 1204243)) (node (lf 125905692565667) (lf 108203214755541699262988326) (lf 125905692565667) (lf 125905692565667)) (node (lf 16711622837) (lf 139104127393965) (lf 16711622837) (lf 16711622837)) (node (lf 7315497029) (lf 3449251) (lf 7315497029) (lf 7315497029))) (node (node (lf 99516339626117) (lf 68725718556701) (lf 1376296) (lf 99516339626117)) (node (lf 89462576903014139050622984) (lf 62129454227497) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 8389107741) (lf 811059) (lf 8389107741) (lf 8389107741)) (node (lf 6107603027) (lf 3424553) (lf 6107603027) (lf 6107603027))) (node (node (lf 6789122479188201341064) (lf 14967062742) (lf 2064508) (lf 6789122479188201341064)) (node (lf 62125695672361) (lf 132506789388457) (lf 62125695672361) (lf 62125695672361)) (node (lf 55531042086981) (lf 2023639) (lf 55531042086981) (lf 55531042086981)) (node (lf 990910679573102740) (lf 3375433) (lf 990910679573102740) (lf 990910679573102740)))) (node (node (node (lf 11342520453) (lf 66526426865689) (lf 3391845) (lf 11342520453)) (node (lf 1335331) (lf 13134550210374361710628) (lf 1335331) (lf 1335331)) (node (lf 135252279607446) (lf 139104396091627) (lf 135252279607446) (lf 135252279607446)) (node (lf 99135754527523827993837576) (lf 1024121) (lf 99135754527523827993837576) (lf 99135754527523827993837576))) (node (node (lf 46731190542357) (lf 136903762026649) (lf 3449251) (lf 46731190542357)) (node (lf 125906229469349) (lf 9076843046387410583718) (lf 125906229469349) (lf 125906229469349)) (node (lf 101716973658265) (lf 1974385) (lf 101716973658265) (lf 101716973658265)) (node (lf 14832738501) (lf 3178761) (lf 14832738501) (lf 14832738501))) (node (node (lf 47830836387863) (lf 139103053766813) (lf 1474612) (lf 47830836387863)) (node (lf 89464347826477860678565896) (lf 62129453998121) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 16980091061) (lf 2056403) (lf 16980091061) (lf 16980091061)) (node (lf 14295916691) (lf 3375413) (lf 14295916691) (lf 14295916691))) (node (node (lf 7969822190145161560200) (lf 1013431976714764448) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 132503030833321) (lf 136905372803241) (lf 132503030833321) (lf 132503030833321)) (node (lf 125908377215173) (lf 136905708339416) (lf 125908377215173) (lf 125908377215173)) (node (lf 103367511405016791359471638) (lf 3195211) (lf 103367511405016791359471638) (lf 103367511405016791359471638))))) (node (node (node (node (lf 1335443) (lf 53332287348821) (lf 3391829) (lf 1335443)) (node (lf 8117414155484147122316) (lf 6913040483) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1482805) (lf 7449976939) (lf 1482805) (lf 1482805)) (node (lf 1026937276964839556) (lf 16980599019) (lf 1026937276964839556) (lf 1026937276964839556))) (node (node (lf 95118293049477) (lf 136903762043093) (lf 3408231) (lf 95118293049477)) (node (lf 55528357437477) (lf 1062977070778040516) (lf 55528357437477) (lf 55528357437477)) (node (lf 31339638497305) (lf 132507057823949) (lf 31339638497305) (lf 31339638497305)) (node (lf 8560262142083443769480) (lf 925793) (lf 8560262142083443769480) (lf 8560262142083443769480))) (node (node (lf 117108257235091) (lf 8265118743802991411352) (lf 3219847) (lf 117108257235091)) (node (lf 1368103) (lf 57731273498697) (lf 1368103) (lf 1368103)) (node (lf 137451571331226) (lf 1085498367650955440) (lf 137451571331226) (lf 137451571331226)) (node (lf 123709085556937) (lf 3326223) (lf 123709085556937) (lf 123709085556937))) (node (node (lf 1253401) (lf 139103053717709) (lf 126458870415456) (lf 1253401)) (node (lf 8707709974640019669132) (lf 136905372803303) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 139100905971885) (lf 8121147479) (lf 139100905971885) (lf 139100905971885)) (node (lf 12544200349672429731860) (lf 3522869) (lf 12544200349672429731860) (lf 12544200349672429731860)))) (node (node (node (lf 13221666949) (lf 66526426882121) (lf 3359063) (lf 13221666949)) (node (lf 2214846489) (lf 15772459235) (lf 2214846489) (lf 2214846489)) (node (lf 11363464596172608667668) (lf 62129722712165) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 179227241021511) (lf 2072701) (lf 179227241021511) (lf 179227241021511))) (node (node (lf 1712265) (lf 136903762043081) (lf 3162479) (lf 1712265)) (node (lf 95119098552483) (lf 1892455) (lf 95119098552483) (lf 95119098552483)) (node (lf 66524279021593) (lf 132507057627309) (lf 66524279021593) (lf 66524279021593)) (node (lf 181426532859980) (lf 3285391) (lf 181426532859980) (lf 181426532859980))) (node (node (lf 99516339658901) (lf 1810525) (lf 1245208) (lf 99516339658901)) (node (lf 127004935774371) (lf 66527500754985) (lf 127004935774371) (lf 127004935774371)) (node (lf 8389107765) (lf 974899) (lf 8389107765) (lf 8389107765)) (node (lf 16174948553) (lf 3490073) (lf 16174948553) (lf 16174948553))) (node (node (lf 84628054252196339615170568) (lf 1576312652513886238) (lf 1884262) (lf 84628054252196339615170568)) (node (lf 3288719405) (lf 128108608430249) (lf 3288719405) (lf 3288719405)) (node (lf 1613893) (lf 2040055) (lf 1613893) (lf 1613893)) (node (lf 990910679573217476) (lf 3211591) (lf 990910679573217476) (lf 990910679573217476)))) (node (node (node (lf 40134926082057) (lf 53332287332377) (lf 3342687) (lf 40134926082057)) (node (lf 123705863938201) (lf 1876069) (lf 123705863938201) (lf 123705863938201)) (node (lf 103366442524820) (lf 68726792429613) (lf 103366442524820) (lf 103366442524820)) (node (lf 15436792007) (lf 139104999932092) (lf 15436792007) (lf 15436792007))) (node (node (lf 1220629) (lf 136904298930389) (lf 3252619) (lf 1220629)) (node (lf 125906229436579) (lf 135805726941383) (lf 125906229436579) (lf 125906229436579)) (node (lf 12416524441) (lf 1648379043718709294) (lf 12416524441) (lf 12416524441)) (node (lf 7315628109) (lf 3482023) (lf 7315628109) (lf 7315628109))) (node (node (lf 117108525670533) (lf 105181121531399715726917660) (lf 125355869110316) (lf 117108525670533)) (node (lf 89464347826477860678582308) (lf 66527500738633) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 33538661785629) (lf 679987) (lf 33538661785629) (lf 33538661785629)) (node (lf 5704933395) (lf 3457321) (lf 5704933395) (lf 5704933395))) (node (node (lf 7969822190145161576596) (lf 1843297) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 7583703085) (lf 136904835899593) (lf 7583703085) (lf 7583703085)) (node (lf 55531042021381) (lf 8121032793) (lf 55531042021381) (lf 55531042021381)) (node (lf 1761367) (lf 3408201) (lf 1761367) (lf 1761367)))) (node (node (node (lf 13490135177) (lf 53332287234073) (lf 3457381) (lf 13490135177)) (node (lf 11208532131) (lf 13134568224772871192612) (lf 11208532131) (lf 11208532131)) (node (lf 1515577) (lf 132507057873069) (lf 1515577) (lf 1515577)) (node (lf 99135754527527676485877768) (lf 1024113) (lf 99135754527527676485877768) (lf 99135754527527676485877768))) (node (node (lf 46732801155093) (lf 136904298930377) (lf 3473785) (lf 46732801155093)) (node (lf 125905424130181) (lf 9076870068535266164902) (lf 125905424130181) (lf 125905424130181)) (node (lf 136901614280873) (lf 7584211053) (lf 136901614280873) (lf 136901614280873)) (node (lf 15906480325) (lf 3227913) (lf 15906480325) (lf 15906480325))) (node (node (lf 10268893331) (lf 139103322218709) (lf 1638472) (lf 10268893331)) (node (lf 11611234467) (lf 66527500509225) (lf 11611234467) (lf 11611234467)) (node (lf 12684992669) (lf 1859795) (lf 12684992669) (lf 12684992669)) (node (lf 14698602707) (lf 3391797) (lf 14698602707) (lf 14698602707))) (node (node (lf 10537361555) (lf 1013431976714698912) (lf 10537361555) (lf 10537361555)) (node (lf 16174686381) (lf 132506789159081) (lf 16174686381) (lf 16174686381)) (node (lf 125908377247941) (lf 136905708339384) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076798002144061571270) (lf 3244363) (lf 9076798002144061571270) (lf 9076798002144061571270))))) (node (node (node (node (lf 10872832132) (lf 48934106603593) (lf 3473749) (lf 10872832132)) (node (lf 8117414157133615890572) (lf 7181475939) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 11363464596172608782372) (lf 7449960547) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 1630279) (lf 16980599003) (lf 1630279) (lf 1630279))) (node (node (lf 18119770142) (lf 123709622509769) (lf 3457383) (lf 18119770142)) (node (lf 55528894308389) (lf 1062977070778040484) (lf 55528894308389) (lf 55528894308389)) (node (lf 3825541145) (lf 132507057823917) (lf 3825541145) (lf 3825541145)) (node (lf 8560262142083443753096) (lf 3195139) (lf 8560262142083443753096) (lf 8560262142083443753096))) (node (node (lf 99516339626131) (lf 6376104027) (lf 3391869) (lf 99516339626131)) (node (lf 56627600613411) (lf 57731273498665) (lf 56627600613411) (lf 56627600613411)) (node (lf 1548349) (lf 1085497268139327664) (lf 1548349) (lf 1548349)) (node (lf 15101206733) (lf 3408153) (lf 15101206733) (lf 15101206733))) (node (node (lf 18143619768341) (lf 139103053717661) (lf 1835104) (lf 18143619768341)) (node (lf 7449485359) (lf 132506789404873) (lf 7449485359) (lf 7449485359)) (node (lf 139100905971869) (lf 7986798679) (lf 139100905971869) (lf 139100905971869)) (node (lf 12544182333624451366932) (lf 3408193) (lf 12544182333624451366932) (lf 12544182333624451366932)))) (node (node (node (lf 13221798021) (lf 48934106505241) (lf 3408215) (lf 13221798021)) (node (lf 2214830105) (lf 15369789603) (lf 2214830105) (lf 2214830105)) (node (lf 103915996881045) (lf 68727060930661) (lf 103915996881045) (lf 103915996881045)) (node (lf 127008023060679) (lf 14020088513050138345532) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 1712289) (lf 119311441666201) (lf 3244399) (lf 1712289)) (node (lf 99517145063587) (lf 108203214782563847118798918) (lf 99517145063587) (lf 99517145063587)) (node (lf 12416622761) (lf 139104127590605) (lf 12416622761) (lf 12416622761)) (node (lf 1925325) (lf 3350935) (lf 1925325) (lf 1925325))) (node (node (lf 99516071190661) (lf 51133398294557) (lf 94568469331996) (lf 99516071190661)) (node (lf 15503532199) (lf 57731273269289) (lf 15503532199) (lf 15503532199)) (node (lf 4094009373) (lf 1007699) (lf 4094009373) (lf 4094009373)) (node (lf 1728595) (lf 3375401) (lf 1728595) (lf 1728595))) (node (node (lf 84628054252200188107194376) (lf 123710025195735) (lf 1966192) (lf 84628054252200188107194376)) (node (lf 3288719401) (lf 136905372803301) (lf 3288719401) (lf 3288719401)) (node (lf 46734412161093) (lf 16577781975) (lf 46734412161093) (lf 46734412161093)) (node (lf 990910679573217428) (lf 3227975) (lf 990910679573217428) (lf 990910679573217428)))) (node (node (node (lf 1188989885655097348) (lf 66526426865737) (lf 3514795) (lf 1188989885655097348)) (node (lf 15100813469) (lf 13134568226422340206660) (lf 15100813469) (lf 15100813469)) (node (lf 101167217803412) (lf 110016824881924623630434348) (lf 101167217803412) (lf 101167217803412)) (node (lf 1646665) (lf 1139548160517701820) (lf 1646665) (lf 1646665))) (node (node (lf 46731190509587) (lf 123709622493337) (lf 3375481) (lf 46731190509587)) (node (lf 95119098552453) (lf 9076870068535266394310) (lf 95119098552453) (lf 95119098552453)) (node (lf 16711622825) (lf 132507192090855) (lf 16711622825) (lf 16711622825)) (node (lf 14027432133) (lf 3514795) (lf 14027432133) (lf 14027432133))) (node (node (lf 117110136283269) (lf 139103322218715) (lf 131952938975276) (lf 117110136283269)) (node (lf 89464347826474012186542088) (lf 66527500738601) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 68723570745373) (lf 2056439) (lf 68723570745373) (lf 68723570745373)) (node (lf 14430150867) (lf 3506473) (lf 14430150867) (lf 14430150867))) (node (node (lf 7969822186296669536392) (lf 53332690051153) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 7583703081) (lf 136904835899561) (lf 7583703081) (lf 7583703081)) (node (lf 117111747322053) (lf 13872496543862660726840) (lf 117111747322053) (lf 117111747322053)) (node (lf 103367511432038939215151174) (lf 3457353) (lf 103367511432038939215151174) (lf 103367511432038939215151174)))) (node (node (node (lf 13490266249) (lf 66526963769369) (lf 3506533) (lf 13490266249)) (node (lf 1017906985415508131) (lf 13134568226422339960868) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 3825639465) (lf 139104127639781) (lf 3825639465) (lf 3825639465)) (node (lf 8560262142083443769540) (lf 1024097) (lf 8560262142083443769540) (lf 8560262142083443769540))) (node (node (lf 46731190509573) (lf 123709622395033) (lf 3506553) (lf 46731190509573)) (node (lf 99517413499013) (lf 1908841) (lf 99517413499013) (lf 99517413499013)) (node (lf 136901614280857) (lf 62129856946257) (lf 136901614280857) (lf 136901614280857)) (node (lf 15906611405) (lf 3162383) (lf 15906611405) (lf 15906611405))) (node (node (lf 14429659287) (lf 123709890928797) (lf 1736788) (lf 14429659287)) (node (lf 15772000427) (lf 132506789404901) (lf 15772000427) (lf 15772000427)) (node (lf 16980091053) (lf 137455464104146) (lf 16980091053) (lf 16980091053)) (node (lf 14430134419) (lf 3424565) (lf 14430134419) (lf 14430134419))) (node (node (lf 14698127515) (lf 1013431976446263456) (lf 14698127515) (lf 14698127515)) (node (lf 16174686377) (lf 136904835670185) (lf 16174686377) (lf 16174686377)) (node (lf 125908377182341) (lf 136905708208312) (lf 125908377182341) (lf 125908377182341)) (node (lf 9076770979996205891734) (lf 3260747) (lf 9076770979996205891734) (lf 9076770979996205891734))))))
set_option maxRecDepth 65536 in
private def p1797782 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a23ac17b03d9 0xf7223bc0af0172 0x11ee21c84798892 0xf7a23ec4490871) (w 0x9741c843b38766 0xea421a83fc87bf 0x6c21fec001035a 0x101223fc25704c2)) (q (w 0x9940d844818892 0x10cc20e426584b2 0xa64242c3e10907 0x41d583a8890f) (w 0xe9c22283c08753 0xfa2000c001004e 0xbec1be43a78876 0xf0622584228757))) (q (q (w 0xdf2211c13d06f9 0x8ec1bf44898266 0x1124223448b8272 0x108e17d8422888f) (w 0xa9a1dbc3b70811 0x3ac1a34409864e 0x10261778408891b 0xf12247c0a3020d)) (q (w 0xfc41d7c027075e 0xefc22183ba878b 0x7ba00cc0270032 0xf8a022c04503b6) (w 0x11241e343bb876e 0xee41f243dd87ba 0xfc61c4835e8773 0x7fa248c04b0229)))) (q (q (q (w 0xb841be449383ae 0x9740f7449586d2 0x12661338394892f 0xdfa031c0630235) (w 0xdfa24dc36b044a 0x127e099849d86da 0xf9a250c4810871 0xcc41c943e788f2)) (q (w 0x129602181148947 0x824253c1d103cd 0x68c0db81848953 0xcac1c94185834a) (w 0x2be0578112836f 0x106a255c4490835 0xed41f0447d88fa 0x10742198406895b))) (q (q (w 0x12be242829a883b 0xb0c14d44b18216 0xdac0ca44b3850a 0xdbc0ff419586d2) (w 0xed421e44b5831e 0x6f40dd8390896f 0x3ec19583468973 0xc2c12683908977)) (q (w 0x12fe19182a6897b 0xe0a260c28b0549 0xdb41c044c38486 0x131e1dd81e6898b) (w 0xe14264c3870361 0x133617c837a8997 0x11ca267c1610729 0x3740a244d18712))))) (q (q (q (q (w 0xfee1fd81ac828b 0xa6c269c485020d 0x4241aa81e689ab 0x7e226bc03d0432) (w 0xc1c14b41f983a2 0xca42644305860a 0xc1e1cc83950636 0xa92264c2850531)) (q (w 0x7f218cc319051a 0xd0a0fec26f03ba 0x5f40d843438636 0xd7c0f68385070e) (w 0x112c206417d83ae 0xe1e01e810c870b 0x132a206c47b020d 0xc1e18383930376))) (q (q (w 0x392225c05f0235 0xf2206fc15f01be 0x11fc1c840e5874e 0xf321d3c359051a) (w 0xeb41ff43c9882e 0xb2c1bb41ad835a 0x79a165c363042e 0x28408543ad807a)) (q (w 0xffe1b1846c879b 0x86423dc01500dd 0x136609b84528997 0x7aa26dc2f506f5) (w 0x24423d44dd82da 0x137e118837e88f7 0x129a270c17103d5 0x84c27044e382e2)))) (q (q (q (w 0xa6c1a881e689c3 0x139e00880da89cb 0xb460b882d1053d 0x1392274c285052d) (w 0x11ba20dc4050836 0x10740f344e58742 0xddc1a4834b0536 0xec620d83b10872)) (q (w 0xa9a20dc03b08f5 0x10ec1e944eb85be 0xddc25081e487a7 0xf5221dc36503a2) (w 0x12dc1ea43b5876a 0x12de174837a8943 0x1ba206c40d06ed 0x87423d44ed87ba))) (q (q (w 0x13be0c482b288f7 0x11aa031c0cb00c5 0x8a41bf40cb814e 0xf5625683d489e3) (w 0xd540f244ad870e 0x13a60b884e889e7 0x46a27ac1210219 0xd3c0f244f7818a)) (q (w 0x79c20e8296869f 0x13e60e8820702e2 0x424034c3dd00d1 0x4241dd81e489f7) (w 0x13fe09e811089fb 0x7fc10081dd04e1 0x9c621a83bc8403 0x27a1dec05903f5)))))) (q (q (q (q (q (w 0x2f4153450181ba 0xd341a584fc817b 0x141617882a48a07 0x1e2283c1d103f5) (w 0xc240d8450980be 0x142e1a28347037e 0xaaa286c1d103c9 0x143e0b682ab864e)) (q (w 0x1014279c4f30211 0x10e41f5844907ca 0xb741bb43e58882 0x11261a9810a880b) (w 0x10f621e8483053d 0x14461b7818f056d 0x37a264c2c30991 0x82421d40df8642))) (q (q (w 0x84e109841a8877 0x9a1dfc3bf004d 0x10cc1fb40278786 0xfde21984268787) (w 0xf621fcc41707f1 0x110c21643d987d6 0xefe22183be87d7 0xfba1fdc44507f5)) (q (w 0x104c01343ef886a 0x38c18e81b0804f 0x6e00d8030863b 0xc61ff80d1000d) (w 0x40608081030751 0x40e226822108b9 0x36a110c35b03dd 0xb941bd43a9814a)))) (q (q (q (w 0x105e1b484b68827 0x44a20dc0470229 0x8b41bd44278162 0x42601e8108885b) (w 0xb6e00a82db01b5 0xaca219c32b0731 0x5c414d4435850a 0x111619c82b68887)) (q (w 0xa9a289c1330225 0x792170c28b05c2 0x145610a803b04a2 0x138228bc0a50531) (w 0xfd2270c3c70902 0x14660cd829b0956 0xec12884e10425 0xa1416382988427))) (q (q (w 0xabc1fb83e089c3 0xfbc080818b0216 0xe1c1ee84ca8203 0x42c1aa83ac87bb) (w 0x108420f83b9076e 0x59c1ca43558536 0x14160bc850487df 0xc3618682870531)) (q (w 0x44228dc23d09b5 0xdac278451d817e 0xa7c0b983fa89e3 0x91c0f24173861a) (w 0x11c003451f83a6 0x11a61988468808f 0x115622b832308a9 0x11a20fcc36503f1))))) (q (q (q (q (w 0xccc0d844578656 0x148602c84f688d3 0xc8c1c8452381ae 0xaa60b682a88a4b) (w 0xc340b9831107f5 0x7760ee835e82e7 0x39e07480e701a9 0x118c0e482270501)) (q (w 0xd94186c46708ba 0xcdc0bc81b08623 0x63c15b81fd033e 0x118c14581c9044e) (w 0xd841b283ff08ba 0x2fc058804682f3 0x4cc023c513022a 0x1436105850c87f7))) (q (q (w 0x45a293c3c3080d 0x82c25345298266 0x1840ef84b4894f 0xec04784ca896b) (w 0x8f4140452b824e 0xdb4244452d8392 0xdac114837a8913 0xc5618a85168a5f)) (q (w 0x46a023c163008d 0x340c141638262 0x3241e2818a8a63 0xd520c5c2b1055e) (w 0x131c08542b1814e 0x29c158835306a2 0x120426b42b1824a 0xcfc0cc435588f2)))) (q (q (q (w 0x101c1e083c3055e 0x62427c84a70806 0x5c4142821906ce 0xb9417c8192878b) (w 0xbcc25f44c786f6 0x135e1c48524897f 0x13e609380f705b5 0xa92299c3e902d5)) (q (w 0xc8c1c9830706b2 0x18e0978062860f 0xe1a1acc23d06f5 0xf415845358776) (w 0x14de1ea82da8563 0xb6a20ec41d03c5 0xdac216453981e6 0xda411c84b686d7))) (q (q (w 0xda4175837c885b 0x14ee0078180896f 0x11ea270c0a709c1 0xbe41b5447b8072) (w 0xf7601e83dc86d7 0x7b212cc25903dd 0x5b4152453d83ae 0xb8429d82a48a7f)) (q (w 0xd6617c835885c3 0xe02256c4ad09f1 0x14ee17f83818472 0xdf22a0c1710561) (w 0x4dc25b454385de 0x4dc17b837c8a8b 0x8e4266454786da 0xdb409b83aa899b))))))) (q (q (q (q (q (q (w 0x122e1b6848a8a93 0x23c276c4ed09e9 0xcd22a5c1210072 0x1a427a40e781ce) (w 0xfde1fb840680d3 0x142a203c3690825 0xac296827f0492 0x8f40e481a50052)) (q (w 0x9260b681ec8057 0x9fe0eb822503dd 0x1442209c47d06ed 0xe5a148c3370522) (w 0x1302288c2690652 0xd4c14d452d85be 0x12bc086454d820e 0x7bc0f6803502da))) (q (q (w 0x153e23e8298895f 0x5b401a84490535 0xdda224c1ed03de 0xdda250c0d50942) (w 0x153e1a683530a9e 0xa5e0f38351052d 0x1ba2a8c0410875 0xaf2037c015043a)) (q (w 0xaf61b782ed031e 0x14940a3824d09f9 0xb642a04307860e 0x2403c45418432) (w 0x34408d400980ea 0x125e11184968aa7 0x1be049812700dd 0xa622aac12108b5)))) (q (q (q (w 0x155214cc2850582 0xbfc2abc44d0912 0x3d607a84588ab3 0x14e02980b909fd) (w 0xe0a27fc49108ed 0x33c08d455b847a 0x7bc0dd81828abb 0xec1e2418383e2)) (q (w 0x7c617d85568377 0x13be162828509dd 0xaea21ac2c50869 0xc4c14c4557818a) (w 0xc2417042998156 0xa2c15b8445035e 0x2bc0298006835f 0x53423940538836))) (q (q (w 0xb8617d8382856f 0x1da20dc03908a1 0x79c02c8011006a 0xfe41db81fb0336) (w 0xa6c20c841f070a 0x74414282c502e2 0x79a222c2070312 0x81c0b882b307ee)) (q (w 0x79e14281d10312 0xa921fbc3d5020d 0x1a26ec24d09ba 0x21c040802500fa) (w 0x115c22a402582ba 0x21e19084688103 0xa4222ac3230a59 0x8240fc429185ce))))) (q (q (q (q (w 0xc96192850483f3 0x13a222bc28b09d5 0xbe40154469858a 0xb2616483c48057) (w 0x152a002c00500c5 0x4941ee40638296 0x6ee16081ba878b 0x1112160c1210959)) (q (w 0x75c24b43dd86ce 0x125e0ca84c6888b 0xdea0d7c369035d 0x81427e436986da) (w 0x816128804103a2 0xd1c0d380eb09cd 0x138414d830b02da 0xa1405383b50906))) (q (q (w 0xb641d440eb858e 0xa4c056850085b3 0x2c405f8006815b 0x12b61e985328753) (w 0x104e14284130a2d 0x10c21c0c2f90701 0x85c14b4027804e 0xe241ca429782e2)) (q (w 0xf40f2443184c6 0x139e2a7810a898f 0x57403f838b0289 0xe4c0df8394828b) (w 0xe2e09e84b6837f 0xc72242c4850219 0x6c2071c0e3065a 0xe7c233431d8642)))) (q (q (q (w 0x1132274c473065b 0x1be22e845300de 0x8c0a280fd01c5 0x126206ec0dd02ba) (w 0x11f425940e38712 0x2b606680ac81fb 0x11ca066c1d706bd 0x150422e4087810e)) (q (w 0x5741c4839288fb 0x21e0a2808708e6 0x3740a2c39d08dd 0x8a40c84087810e) (w 0x98c1ca40dd847a 0x29c26984e082bb 0x5c421e83768323 0x56c08a443d842e))) (q (q (w 0x134e09881148933 0x442275c0a30219 0x29c2734111809e 0x7de0c481f689cf) (w 0xeb2262c1370989 0xfdc06d450182e2 0x7240cf43f7869a 0xf5427c450585ce)) (q (w 0xf56092834d0216 0x145a27cc2ef0a5d 0x14b61a4831305a6 0xf241da852300d9) (w 0xd8408583e307c2 0x12c2036c125069a 0x7b4085c03502da 0x75c1a4834d04fe)))))) (q (q (q (q (q (w 0x42c0f7427f844a 0x42e1a4834d03da 0x12c61a58219098d 0x7b40f784b90a61) (w 0x7b400681ee8a47 0x38e0b080e2801b 0xccc228807f0361 0x13441cb84590642)) (q (w 0x9a422841ef871a 0x12402a800684d3 0x21c13381ef010a 0xee41e6408588a2) (w 0x131c0d8840b01be 0xd34126826904b6 0xe5401e84510696 0x8c042845f042a))) (q (q (w 0x51c08e845108ce 0xe34268814b0292 0x113a042c14908b2 0x57412b81b10642) (w 0x13441ca81bf0726 0x51c0a4814b010a 0xc72042c2b7071a 0x121c08341ef84b6)) (q (w 0x11ac23780a705a6 0xe4c251830b0656 0x4740af8349069a 0x512083c453010a) (w 0x14fa134c36905ca 0xa2c0d783ad064e 0x15041f1846b076e 0x8f422f845d0212)))) (q (q (q (w 0x80c1bc823501ba 0x4741a5834d04d2 0x29c13f41af810a 0x14f41af82a108d6) (w 0x8a41b0825f03ae 0xbbc0a24269857e 0x11bc1ac845c8543 0x11ac1ce82d38a82)) (q (w 0x9a41bcc45f0542 0x11b41b384630a5e 0x4741b0832d035e 0x164249845e84d3) (w 0x117400a84fb0a82 0xbbc1ac849708d6 0x118c2978229028a 0x119c0d7846d06ce))) (q (q (w 0x114401c808f073e 0xd84083847304d2 0x114c042811d069a 0x9a61c484e8820f) (w 0x14bc1c482a108e5 0xa86236836708c6 0x7fc00a805909f5 0x125c01c808f08ba)) (q (w 0x97c237845106b2 0x29c0c8827f061e 0xd341b082a108d6 0x11cc1ad8085023a) (w 0x14bc15f82290712 0xde4236836708c6 0x11b41b384630a5e 0xe242398269035e))))) (q (q (q (q (w 0x4dc2298361020e 0x99c20d806e820f 0xe9423784d7099a 0xf8c1e4806506c2) (w 0x4741a68453091e 0x64607882d880df 0x11bc266845d002a 0xd84037846b0a5a)) (q (w 0x123c1f08483076a 0x41c22c811d08a6 0x1142037c34d010a 0x13f428a824d099e) (w 0x1bc22f803d042a 0x114c24783e3076e 0x21408e834b069a 0x4dc1c4810708b2))) (q (q (w 0x6be1cf847280df 0x14e4237406f80de 0x11ac28d852508ba 0xc2c1b482bf0a2e) (w 0xd841ef823504ba 0x11ba10ac3890692 0x12c41ea824d0a4a 0xe241b0851b08ba)) (q (w 0x14b41694267807a 0x99c235426986c2 0x120c10a845f04d2 0xf8c1f083b7076a) (w 0x4741a680a3091e 0x119c0838459010a 0x146c22e421580de 0xc5406d846b002a)))) (q (q (q (w 0x155a133c34906c2 0x11b423580d30516 0x11741b38269002a 0x37411e846308be) (w 0xafc1bd852f046a 0xed424180f104ce 0x123c10a83e108e6 0x119c09b84530146)) (q (w 0xd84083845900de 0x1be042811d069a 0x2160f982a30721 0x34e232836708c1) (w 0x1402083c1690945 0x8f406942158432 0xd9c23140d3845a 0x11ba134c46d04cf))) (q (q (w 0xdf4172827f874a 0xa8e1b0806f0543 0xd84037854304fd 0x8b423e845e85a7) (w 0x11ac1b384630936 0x1bc1bf845308da 0x8b615182d306c2 0x8b4151c3ab04fd)) (q (w 0x1142116c36100de 0xe54169c46704c6 0x51c0a6814b09a2 0xc3e0a68473045a) (w 0x1bc1be82e908b9 0x34c22e42e986c2 0xd84037837f05d2 0x29c1fb40d3845a)))))))) (q (q (q (q (q (q (q (w 0x11bc235801501ee 0xb9424a812108a6 0x1bc1be82bf05d6 0x34e069830f06c2) (w 0x119c236822904cd 0xd84037837f01a6 0x150422f406f845a 0x34e22e845308d6)) (q (w 0x42a116c13705c1 0x11d423580a705ae 0xc940ee81b084cf 0x119a0eec2910516) (w 0xba623882e18746 0x974133430f80de 0xd9423181d7044e 0x5de0bb81b084cf))) (q (q (w 0x99c192c39b08e5 0x11c2133c06f08e2 0xac2196c06f0742 0x7740b6846b05ae) (w 0xe24196846f0a0a 0x89c1ff818f06c2 0x11c410d836508c6 0x99c22f832500de)) (q (w 0x32a0eec06f08e2 0xe241af806d0516 0xffc1b08445006a 0x11c41b2846303ae) (w 0x194081832500de 0x54037847105ba 0x1b618781dd08ba 0xcb423782df060d)))) (q (q (q (w 0xffc1a5834d0712 0xc9401e806f08e2 0x40c036845f01a6 0x11c4229830f03ba) (w 0x19403781050282 0x75c111810a80db 0x77c1af40cb84ba 0x42e145835e820b)) (q (w 0x6c06f81c70361 0x1fc03e8007016e 0x25c07c80230106 0x11441698459015a) (w 0x51c13a814b0292 0x6e15b830f00da 0x6c011c3ff08e1 0x7140d8401b80de))) (q (q (w 0xaf40cf81fd0612 0x1f611382ed031e 0xa4c00384b50a45 0x75c066800d0216) (w 0xc3c1b0825d0446 0x1bc238836508c6 0xc7c19c82b880ff 0x11ac171828b09ae)) (q (w 0xe4403e845d042a 0x9341db83ad02da 0x86c084850307c6 0xd8403f845f007a) (w 0x6c187834b069a 0xd94231806d019e 0x6e1c4806f08e2 0x6c037832508e1))))) (q (q (q (q (w 0x6e090806f0046 0x8e00d81390899 0x1352036c01b0899 0x7bc22c406f82e2) (w 0xe540df839308a2 0x51c1c4814b0292 0x47c053806e80fb 0x114c235845f08ba)) (q (w 0x122c15f8349069a 0x8c413484950486 0x8c1be837f00da 0x1be274807d06c2) (w 0x1b4120836106fd 0x5f2011c06f0046 0x8c238406f84ba 0x4dc25b82688047))) (q (q (w 0xbac17f819280fb 0x8c402f8201098a 0x1f61b0807d00da 0x1b4120813706fd) (w 0x1572036c36100fa 0x1b4238407d826a 0x96c0d840238046 0xd241a684d480db)) (q (w 0x20e06882ba80ff 0xda204bc15f0725 0x41c22c40ad85de 0xe8401140b788a2) (w 0x3c0828006819b 0xc8c22a838908ae 0xe8c01140cf8516 0x12e4001818081bf)))) (q (q (q (w 0x1bc22a8389019e 0x5e40cb83250516 0xd8416f80df08ce 0x334237836508c6) (w 0x37c23340038046 0x33e12b81b080df 0x1174188829108fd 0x37e13a836508c6)) (q (w 0xb4c22c80870049 0x52c0a4803508a2 0x85c0b8807f0762 0x118c065845f01be) (w 0x1bc13a812306ca 0x29c16b80cd08de 0xc94011800308d6 0x17c03e40038046))) (q (q (w 0xc11582e0804b 0x11341b0802508a6 0x8c1b284630036 0x113404c806e8007) (w 0x8c1ff80030036 0x20a00dc45b0007 0x2e40c140238526 0xea422c4025822e)) (q (w 0x1be05080db01e2 0x43203ec14b0219 0xdc4150407f8776 0x20e23884670272) (w 0x122205cc27f08cd 0x3c22b40cb85ca 0x33622a83230302 0x20a06fc3710aa5)))))) (q (q (q (q (q (w 0x1a041c4670746 0x134c07cc043009e 0xbc4153410582b6 0x120427941078646) (w 0xe2404b410988f2 0x1b618d806c812f 0xe4c1ca81bf08de 0x42e1c48161074a)) (q (w 0x103c15985210a0d 0x8140848353084a 0x11440a582510082 0xb3c0c482030216) (w 0x117422f845308da 0xdb4121823b08c6 0x20c23881390462 0x47c229408385c2))) (q (q (w 0x119c22d81af0106 0x58c04e81048107 0x56c08a811300e2 0x107414d41058262) (w 0x11c2084c28502e2 0xdb4082410b8746 0x119c1748105835e 0x13c08b40838106)) (q (w 0x11bc14c8458822b 0x5e61b682a28283 0x20c23382e9026a 0x1dc01480748107) (w 0x44a03ac05f0053 0x524275407782b6 0xa14163831482fb 0x6be0e681a48307)))) (q (q (q (w 0x212028c0510931 0xbf40d740858442 0xa3c0a1809e835f 0xba409c849c813f) (w 0x4e41bf40838106 0x7160ac84588287 0x3f6165817101f9 0xa6a0e3c1750535)) (q (w 0x2a40e341cd8142 0x61400781a28153 0x61618d81b0801f 0x6fc036c06d0725) (w 0x4fc1bf41bf872a 0x776027851c838f 0x920b4c1690865 0x962012c1170176))) (q (q (w 0x2f40c040bb83b2 0x6060218116817b 0x129423b8111000d 0x1312057c13b015e) (w 0xf9c27a411185fe 0x48407880a302d6 0xe240b081be8243 0x6fe1c484ce8277)) (q (w 0x77e0ac80c10225 0x12fa0f3c2c503cd 0x7da0f7c323074e 0x10d20fbc1d1040e) (w 0xa92100c3c109ee 0x8161798323074e 0xaa10ac2610721 0x6fa110c23d092e))))) (q (q (q (q (w 0xccc1cc41bf84c6 0x8f4088422384c2 0xe141de82008223 0x138c20182018312) (w 0x734294423183a2 0x8c410080350832 0x7440b8836d050a 0x80617f855a839b)) (q (w 0x105a118c16702b9 0xcac04b423b847a 0x9461b9844a8487 0x7a212cc0590a0d) (w 0x37424b425b86a2 0x8e1b8802281bb 0x6ba133c36709dd 0xd9c0fb401f803e))) (q (q (w 0x79e1b381e6835f 0x104a0fbc0030819 0x5240904299858e 0x40600181008243) (w 0x10f214cc3630531 0xb1408442a185aa 0x13c06181168213 0x30e0b281b6809f)) (q (w 0x6e120801b0105 0x4cc06584f104d1 0xefc20081c282cb 0x9a601c84ec8387) (w 0xa8e07884ad05b1 0x5ec0d1802d033d 0x68e05384f4805b 0xb20bbc17703d9)))) (q (q (q (w 0x62016c23905ea 0x5ac02d812101da 0x1f200cc4ed00d6 0xbcc05e405b8082) (w 0x1ae19183a7040a 0xc2c04082d709cd 0x206131816880fb 0x86415f81cd08c5)) (q (w 0x11b424484f108d6 0x594065854308ba 0x11b205ec1330442 0xbe40c783e101d6) (w 0x34c0d181c90056 0x13e4235822d08a6 0xae114803d03c2 0x1162065c0c503cd))) (q (q (w 0x28405183550a1e 0x117426583c5078e 0xdb401e851b05de 0x3b60e981e481d7) (w 0x7da0b2c1670861 0xcbc26041698a9e 0x8a424f41cd8972 0xdac19180d283a7)) (q (w 0x20423741e78a92 0x7de12b81848103 0x9f2102c28f0551 0x19c0e0850d049a) (w 0x6bc0fd819d04d6 0x22c0e883670312 0x6740b781c28117 0x364064816f8336))))))) (q (q (q (q (q (q (w 0x67616783d107ea 0x7ec13680670a3d 0xfcc20a8385035e 0x74410c816f075e) (w 0x22a033c3670312 0xf3c1eb838507f2 0x120403380c901b2 0x86413a808d033a)) (q (w 0x22e0c482cf002a 0x5c414b84bd03d5 0x39429540d985aa 0xca410a40e582d6) (w 0x660ba8018833b 0x39604780f701c9 0x19a05ec36d0179 0x22c077816f0a4e))) (q (q (w 0x82c13a82cf0312 0x9ca033c08d002a 0x46415d408b8496 0x3ac033846d0516) (w 0x117406982ef0a86 0x15241ac80dd08a6 0x118c19d836d03c2 0xae05e845b0056)) (q (w 0xac233813702f1 0x11c22c406788e2 0x5410982a308a2 0xdac2a1845d08d6) (w 0xac233809306da 0x79c04b40478266 0xe7c090847308b2 0x114c023845b007a)))) (q (q (q (w 0x119c04981e100ce 0x912023c4710056 0x194244849f05f2 0x116205ec02b03c2) (w 0xe7c09084730486 0x114c05e845b007a 0x119c0498067008e 0x33a015c4710056)) (q (w 0x11e1ca82230642 0x13c2033c1d308e1 0x2da05ec471026e 0x34c16080e50146) (w 0xe2422981e108ba 0xcf4046818a816f 0x120c1f484e102d6 0xf6c1f083b30782))) (q (q (w 0x11ac23681a3050a 0x2dc0cb851b0476 0x514239852f057e 0xf405e845301ee) (w 0x7d4033845b0006 0xac237847106da 0x236015814480cf 0x11ac22e81bb08d9)) (q (w 0x151c100838b08a2 0x4f4046847302ca 0x118c015846f08e2 0x8f424f40bd80ce) (w 0x59422880e508ba 0x2f4229808d08e6 0x236015846f08e2 0x1174164854708d5))))) (q (q (q (q (w 0x11c42a2811108da 0x116c01e802b08de 0x2f60338463011a 0x120c26384bd09c1) (w 0x68c1f183e1076e 0x136c11d846b08da 0x11cc1c480b7047a 0xf405e8453028a)) (q (w 0x744105808d08b6 0x11c41b6806708c6 0x14a033c02b08de 0x119a029c13d02ce) (w 0xac2378067074a 0x8c00580068057 0x63c25a8505034a 0x2e17381c9044e))) (q (q (w 0x362011c39b0055 0xddc21c84810956 0x7dc1ca406785aa 0x56c046c19d0726) (w 0xe8c1d0846708de 0xe9c17884dc816f 0xaa05ec5250646 0x8c2398389016e)) (q (w 0x8c0df8472816f 0x33e01583a308ce 0x1ac05085350179 0x67401e81e103de) (w 0x118c00c84a680d7 0xddc161846d0016 0xf241db83e90872 0xe1c1f183b308f2)))) (q (q (q (w 0xbf425d84590156 0x11ac033845d0392 0x11cc1c4821b00d6 0xe8c233803d0046) (w 0x11bc05b845b0006 0x1144047802b0742 0x57c22c400b819e 0x2c22981210033)) (q (w 0x2340678451011e 0xe8c23383a108de 0xe2405b845b007a 0x2e015802308e6) (w 0x49c22981f10289 0x2c095847100ca 0x74c233402388e6 0x11ac16483a508c6))) (q (q (w 0x151401d846d0a8e 0x1174011805308a2 0x11c40f8855908de 0x49c095855508a6) (w 0xd7a005c0650016 0xfec22c4023839e 0x2c0a3847302a2 0x1b41f7402b88e2)) (q (w 0x8c4233827f0a22 0x2c0a3802b0712 0x11ca01dc39b0057 0xac170803b02ca) (w 0x51c02380968057 0x11cc0a7845909a2 0x2c015845102a6 0x11cc061827e8077)))))) (q (q (q (q (q (w 0x53c22c815309a2 0x114401d84670016 0x6dc05c402b8056 0xadc1c4814702ba) (w 0x52422c814b08a2 0x2e005802b08b6 0xe8c1d0808108cd 0x9e01383348057)) (q (w 0x136a01dc0990105 0xb611c802d032a 0xf622f800b0899 0x137a023c28f0811) (w 0xaaa029c36d0272 0x12c012406785de 0x1ae17c84c2804b 0x1b600181fd0105))) (q (q (w 0x9a2040c09104d1 0x1422041c21d002a 0xb94236408d845e 0x2e616f846c816f) (w 0xc0205ec2ad0325 0xad423640c3855a 0x34e173846c819f 0x11b206cc37108d9)) (q (w 0xa4c23640dd86de 0x3ae19b846c81cb 0x11b2077c18f08d9 0x10b423640d181a2) (w 0x44622b846c81ef 0x11b208cc29108d9 0x37c23641218982 0x336066846c81bf)))) (q (q (q (w 0x11b2095c40708d9 0xd3c1c7413d839a 0x54e0aa84ea82a3 0x39607280d906bd) (w 0x9220aec26502ed 0x5960b4829f0406 0x12027c131009d 0x12ac0c1400586da)) (q (w 0x94c0a8416787a2 0x546223848102ae 0xd0a0abc12f022d 0x8cc23340eb81d6) (w 0x5de11a846682df 0x119a0c1c24108cd 0x8dc233418b84ba 0x25604a8466831f))) (q (q (w 0x119a0c9c25f08cd 0x724233419584c2 0x68e0e58466833b 0x119a0ddc23f08cd) (w 0x8ac23341bf844e 0x70e12b84668383 0x119a0e4c26f08cd 0xa0423340998132)) (q (w 0x73613c84668397 0x11ea0e7c27b08cd 0x5bc0ae41d3824a 0x20e092808282bb) (w 0xd1a092c18b0729 0xbc0e641e7833a 0x6fc0cf402f839e 0xc2c102419f81de))))) (q (q (q (q (w 0x94c240815103d6 0x68e0d181a082a3 0x58a0dfc5370219 0x1fc0f541cf80ba) (w 0xa94153816d0142 0x7be0bb836880ff 0x114c17b81f1874a 0x6fa0fac00b08be)) (q (w 0x5dc042845d006a 0xe940f8802d0316 0x117c22c81490146 0x4740fa80f50016) (w 0x216005845e805b 0x3d61b68183038d 0x3d4082836d038d 0x1f404b845881eb))) (q (q (w 0x1f601c812d02a6 0x11ac0bd83230241 0x117415f82cd05ae 0x11e421c840506ee) (w 0x117c096846f00fa 0x57203ec0030016 0x7340eb831b0392 0x6740c584630722)) (q (w 0x80c10f81030422 0x114204bc38900ca 0x11bc04b807d0276 0xc203ec00b08be) (w 0x17c03a80090086 0x118c0e0813104a2 0x264001836508b6 0xc617e81e68013)))) (q (q (q (w 0x942021c0d9039d 0x25403d4097818a 0x4160ce81a08207 0x3340d8819d01d5) (w 0x2e409e818b0386 0x36a05cc38909ae 0x6c400881bd091a 0x1b408c819f034a)) (q (w 0x67406980dd01de 0x85c104845d08c6 0x62c1c8406d8406 0x11aa06ec45f019b) (w 0x3ae16682d70172 0x76400680e5000d 0x114194831b0362 0x1b422f818b0722))) (q (q (w 0xf4421c83770406 0x1f422683890006 0x11ac05380eb0676 0xca40c2400d8172) (w 0x62c224839103b2 0xb4c04a830c808b 0x85c104805b08a2 0xe24101804508be)) (q (w 0x29c19d807d089a 0x48c00684790956 0x11cc07580b908d6 0x5a2036c3a30736) (w 0xe6422c830b0292 0x114416981610056 0xe6c23983a30246 0x117c0c780448057))))))))) (q (q (q (q (q (q (q (w 0x12ac036802b00b6 0x11ac053800d08f2 0x11341c481230172 0x11cc075833b00fa) (w 0x372006c3a30736 0x1324015830b00b6 0xe6c23983890746 0x11041dc84390956)) (q (w 0xae001812306ee 0x62c169805b08bd 0x34015846b09ae 0x48c1bb84410772) (w 0xe6c23980eb0006 0x1041f2402b8746 0x62c169814708be 0x116426b84a3049a))) (q (q (w 0xac05380a308d6 0xe24091800306ee 0xe8c1cd847301d6 0xa34083845c8057) (w 0x70c22f81b1042e 0x11ac26b81950316 0x7a2022c0a1014e 0xedc18c816d0046)) (q (w 0x11741f1837305e2 0x85c02d8463051a 0x117c2a880410362 0x6540c582d30386) (w 0xe2409184d7049a 0x11cc015804501d6 0x39a011c3a30736 0x10ac214810107d6)))) (q (q (q (w 0x10bc138801680db 0x6840c382af066a 0x35406d80c90022 0x6cc036831701e2) (w 0x132425980a902da 0xc0c1e083b50906 0x16c0d883db07c2 0x65416981c30082)) (q (w 0x11cc03e83a30006 0x3f422e82850736 0xec18640178246 0x82422e819d002e) (w 0x1134091800301fa 0x80c075833b00fa 0xe6c239802b008a 0x34011846b0746))) (q (q (w 0x6c40ec84ae802f 0xe54194831b028e 0x5c22f818b0722 0x114011846b050a) (w 0x3ac006802b0406 0x11cc1c483a30246 0xd4242400d8736 0x6c40ec80bb02ca)) (q (w 0xc2c194831b028e 0xe240c58391072a 0xacc09a8096802f 0x12cc14284190782) (w 0x6940b6818701de 0x67417e8021034e 0x824226845d08c6 0x5c22f800b042e))))) (q (q (q (q (w 0x11cc1d181230006 0x80c00684530736 0x3fc285401786ea 0x85c22e819d0043) (w 0xbcc0c581c308be 0xe6c23983a309ae 0x148a011c00d08a6 0x117c231818b03ae)) (q (w 0xc422e8217041a 0x2ac22c80fb0656 0x80c011846b002e 0xe6c23983890746) (w 0xfc200bc00d08a6 0xa7400f8283019e 0x4341a283e10906 0x7b401a816d01fe))) (q (q (w 0x11740ce816f0176 0x5a415f82c305aa 0x11640d880ab03b2 0xc2c194832b0636) (w 0x62c1ca8391028e 0xc01d401f8712 0x72c0e180208047 0x860ce82fd0046)) (q (w 0x934169804103d5 0x2ac0a4854c8047 0xcac0af83988057 0x12ac011802b08b2) (w 0x110421c83b90902 0xc16a817106ee 0x114c00b801f08be 0xe8c1cd8473001a)))) (q (q (q (w 0x6ec01040038246 0x2c226800308ba 0xe8c091801f08be 0x34229839b08e6) (w 0xa3403f4003802e 0x51c22f80410362 0x6540c582d30386 0xc8c1798393049a)) (q (w 0x5c001846b09ae 0x11cc1c4800d08a6 0xe09183a30736 0x71c211827f0305) (w 0x56c057400d86da 0x34238839b08e6 0x5e01d807a801b 0xff200fc03b0119))) (q (q (w 0x3b40f2809b03aa 0x8600b803501f2 0x9a011c04d0205 0x2240748305067e) (w 0x99c15784690332 0x12ac1fc81af0a0e 0x10e421f83850782 0x6241428171086e)) (q (w 0x56c27f8076804f 0x11c424d80048057 0x12c003812f0736 0x2c22f815700ae) (w 0x5da002c00d089a 0xdb429d802502f2 0x117c002847703b6 0x4bc006844d0016)))))) (q (q (q (q (q (w 0x11ca002c39b08e2 0x2c22f80050056 0x16006844d025e 0x1a001c00309c9) (w 0x56425281dd084e 0x96c054400b827e 0x9ca006c03f02ea 0x148c0e681d903ae)) (q (w 0x1132012c1770316 0xdfc08e82db0286 0xf64079836d014a 0xc60c1803c8057) (w 0x117c16884210056 0xba015c313014a 0x62c29181d70116 0xa541c4802b02ee))) (q (q (w 0xae239846f032e 0x6e422c81d90639 0x9401585230722 0xe240c58197052a) (w 0xd041c8402b88e6 0xa54012802b06d2 0x11cc1c4818b032e 0xb14221402582ee)) (q (w 0x50422d402b850a 0xee001845a805f 0xa2005c00b08b1 0x32c06f40298262) (w 0x1c01a80710236 0x4c40c08115022e 0x4404c8072807f 0x36408d80c501ae)))) (q (q (q (w 0xdc1cd82548083 0x4c0d683fd0822 0x1740fc806f048e 0xa24143804100b2) (w 0x12ac0f1829b036a 0x7441c283d90902 0x118c21b84410872 0x240e084050542)) (q (w 0xd407e81310216 0xb5c09482170762 0xde23881710142 0xf640378011002d) (w 0x1741b284050882 0xdc03a802908c6 0x85c0b883b1006a 0x11c416b81290262))) (q (q (w 0x5cc23740178142 0x11740c680d307da 0x10607a810a806f 0x94c185839708e5) (w 0x82421d8299049a 0x58c22c846306ae 0x27405880df04a2 0x13407c810f08a2)) (q (w 0xa416b8131006a 0x114c07a84710252 0x30c0b68104808b 0x82025c2950966) (w 0x6a40d5824f001a 0x3c228804b006e 0x1bc0c380110046 0xf6424084ab0a0e))))) (q (q (q (q (w 0x10dc2208439070a 0x17c231820906ee 0x24022805900ba 0x78409481310082) (w 0x28423882d7052a 0x114c07a801708ba 0x3e1d181ba801b 0x114c00b845d001a)) (q (w 0x1172006c0f508e2 0x36401f400f801e 0x7041bb8463004e 0x80c007810b0012) (w 0x3e23882d70252 0x4c42548035022d 0x94c23940118902 0x7ac228801780ee))) (q (q (w 0x118c03a8035009a 0x101421c84810022 0x4a4098821702e2 0x4c400e801e8043) (w 0x1e40c38258803f 0x5b400e80990346 0x10dc21c83850022 0x7c231820906ee)) (q (w 0x4c4004802108ba 0x3c23882d70252 0xe8c22980f5001a 0x1d2006c0f508e2) (w 0xa2007c1310382 0x224000401180ba 0x32406380130a0e 0x10c06d8189035e)))) (q (q (q (w 0x1104062838507b2 0xb7420284a1086e 0x82400881bb08ba 0x3c4019800f08c6) (w 0x2d422c80f9000e 0x13c09480a10182 0x5c21d40018012 0x45c01a8129059a)) (q (w 0x44c068809e801f 0x54422c40118262 0x1dc0ef843908e6 0x7c22e8217080a) (w 0x1144008800f08c6 0x45c0038035009a 0x10400480010302 0x4c4006846b009e))) (q (q (w 0x114c07a84710252 0xc9409880508003 0x3d4238800108be 0x260ad81248003) (w 0xdfa006c02f08d5 0x59c0c8400f82ee 0x4e03384588023 0x116200bc0b308b1)) (q (w 0x2fc22c401d864e 0x861988458803f 0x1162011c08708b1 0x102422c4027836e) (w 0xbe02384588053 0xb2019c42708b1 0x384006402d81c2 0x3c018837e801b))))))) (q (q (q (q (q (w 0x7c003400f86da 0x4cc28980330922 0x2c01e401f838a 0x9dc084400b803e) (w 0x7440d781830332 0x5c40c483dd040e 0x107c1fc8419070a 0xba00fc0a70056)) (q (w 0x5240134017802e 0x4e40354027828e 0xbe02984628057 0x6a018c48b08bd) (w 0x6e09c83830912 0xbec05b801f08a5 0xc409c801b057e 0x3d4017845d08b6))) (q (q (w 0x6a00fc02b08d6 0x150a00dc01f05de 0x9c040401f86da 0x6c2268127014e) (w 0x5aa013c13b08a2 0x116c00580f1029e 0x24c10e8451004e 0x11cc01283890276)) (q (w 0x11ac2268015024e 0xf41c0845d003e 0x114a015c36d0036 0x2a017c36d0756) (w 0x9c1e9845b0322 0x11cc015838907d2 0xbc0938015073e 0x7c235800f043a)))) (q (q (q (w 0xdb4226838108ba 0x20a00fc01b007a 0x9e051809102aa 0x2b2015c01b0899) (w 0xbe00d803d02ee 0x133422e80150021 0xdb4235803d08a6 0xac00f811d0036)) (q (w 0x7bc01e4011805e 0x44018c01b05f6 0xce0bb812a8023 0x4600d8011007a) (w 0x9401ac4cd08b9 0x11ac01e836d08a6 0xc400d802f0022 0x23c01c80688023))) (q (q (w 0x12bc02c819308a2 0x1a01bc1d70926 0x7cc02a80490046 0x1464228816d0326) (w 0x118c107818900c6 0x54012814d006e 0x29c14280bd08ba 0x5dc01984cd058e)) (q (w 0xbc1b6845308d6 0x7c08e801b007a 0x2c22d80310056 0x11cc1cf800b8022) (w 0x4cc00f40118276 0xf401380348047 0x8c22d800b06da 0x44228801b089a))))) (q (q (q (q (w 0xdb4266803c804f 0x1840ff402b8036 0x66c0c48463044a 0x1c1ae80bd059e) (w 0xa4088816d02fe 0x11ac00e80170026 0xf2c05080a70786 0x8740e980150106)) (q (w 0x52c013802b08ba 0xf41b6802308b6 0x2c00d844d0126 0x7c26c801108a2) (w 0x2e0018470800f 0xe240044011800e 0x4422d80850013 0xe8c0038471064a))) (q (q (w 0x9fa008c00708e2 0x562388013800e 0xf4004814508e5 0x11c4003801500ca) (w 0x2407a844c8013 0x14000400988e2 0x113400884e48003 0x1132000c0090002)) (q (w 0x122c1bf8021005a 0xdb4000845b019a 0x161c4800708de 0xee4071841b02f9) (w 0x117407b800d0842 0x5dc002846b004a 0x3c09c844d007a 0x11bc0a283a508e6)))) (q (q (w 0xc08f8471000e 0x116a002c00108b6 0x2600980010016 0x4e401e80190249) (w 0x240028389001e 0x141ce8472800b 0x116c005800708de 0x4dc00740058002)) (w 0x422d800308e2 0xea001c00508a6 0xe9400140018002 0x4238800708de))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1797782 : (runProg 5 (evenMask 217) (s1797782,get4 s1797782 0) p1797782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h63 h64 h91 h93 h95 h122
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u31 := (R u95 Z1553 95)
  have u96 := (R u95 (R u93 (R u91 Z1580 91) 93) 95)
  have u87 := (R u95 (R u93 (R u91 Z1590 91) 93) 95)
  have u79 := (R u95 (R u93 (R u91 Z1591 91) 93) 95)
  have u127 := (R u95 (R u93 (R u91 Z1592 91) 93) 95)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3937 u63 63) u127 127)
  have u67 := (R (R Z3938 u63 63) u127 127)
  have u32 := (R (R (R Z4078 u63 63) u96 96) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u39 := (R (R Z4130 u63 63) u127 127)
  have u103 := (R (R Z4131 u63 63) u127 127)
  have u72 := (R (R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u87 87) u103 103)
  have u8 := (R u72 Z334 72)
  have u89 := (R u121 (R u93 (R u91 Z1274 91) 93) 121)
  have good : Claims4 f s1797782 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z2221,Z3689,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z701,(R Z2487 u128 128),Z701,Z701⟩,⟨(R u57 Z1244 57),Z2695,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z1760 u97 97),(R Z3102 u122 122),(R Z1760 u97 97),(R Z1760 u97 97)⟩⟩,⟨⟨Z187,Z2243,Z3783,Z187⟩,⟨Z864,Z2570,Z864,Z864⟩,⟨(R u32 Z1406 32),Z2788,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z1866,(R u64 (R u32 Z3282 32) 64),Z1866,Z1866⟩⟩,⟨⟨Z459,Z2268,Z3864,Z459⟩,⟨Z908,Z2648,Z908,Z908⟩,⟨(R Z1446 u96 96),Z2897,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2011,Z3384,Z2011,Z2011⟩⟩,⟨⟨(R u91 Z535 91),Z2369,Z4140,(R u91 Z535 91)⟩,⟨Z1076,Z2675,Z1076,Z1076⟩,⟨(R u93 Z1536 93),Z2999,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2117,Z3568,Z2117,Z2117⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2226,Z3713,(R u65 Z63 65)⟩,⟨(R u7 Z723 7),(R u57 Z2497 57),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1311 u58 58),(R u101 Z2729 101),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z1773,(R u121 (R u93 Z3138 93) 121),Z1773,Z1773⟩⟩,⟨⟨(R u72 (R u71 Z365 71) 72),Z2255,Z3810,(R u72 (R u71 Z365 71) 72)⟩,⟨Z880,(R Z2592 u122 122),Z880,Z880⟩,⟨(R u32 Z1412 32),Z2793,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u37 Z1875 37),Z3321,(R u37 Z1875 37),(R u37 Z1875 37)⟩⟩,⟨⟨Z473,(R u101 Z2304 101),Z3875,Z473⟩,⟨Z924,Z2653,Z924,Z924⟩,⟨(R u32 Z1511 32),(R u57 Z2920 57),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2054,Z3434,Z2054,Z2054⟩⟩,⟨⟨Z567,Z2375,Z4154,Z567⟩,⟨(R u7 Z1148 7),Z2681,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1546,(R u121 Z3027 121),Z1546,Z1546⟩,⟨(R Z2142 u58 58),Z3616,(R Z2142 u58 58),(R Z2142 u58 58)⟩⟩⟩,⟨⟨⟨Z141,Z2233,Z3746,Z141⟩,⟨Z771,(R u121 Z2525 121),Z771,Z771⟩,⟨(R Z1335 u89 89),Z2765,(R Z1335 u89 89),(R Z1335 u89 89)⟩,⟨(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R Z3205 u122 122) u128 128),(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R (R Z1813 u67 67) u97 97) u103 103)⟩⟩,⟨⟨(R u72 Z386 72),Z2259,Z3824,(R u72 Z386 72)⟩,⟨Z895,Z2616,Z895,Z895⟩,⟨(R u91 Z1423 91),Z2797,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3331,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103)⟩⟩,⟨⟨Z482,Z2342,(R (R Z3979 u63 63) u127 127),Z482⟩,⟨(R u91 Z958 91),Z2659,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u32 Z1515 32),(R u57 Z2926 57),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u57 Z2067 57),Z3509,(R u57 Z2067 57),(R u57 Z2067 57)⟩⟩,⟨⟨Z576,(R (R (R Z2432 u79 79) u103 103) u127 127),(R (R Z4166 u63 63) u127 127),Z576⟩,⟨(R u32 Z1193 32),Z2685,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z1726,(R u121 (R u91 Z3040 91) 121),Z1726,Z1726⟩,⟨(R Z2167 u122 122),Z3651,(R Z2167 u122 122),(R Z2167 u122 122)⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u8 8),Z2238,Z3775,(R (R Z164 u3 3) u8 8)⟩,⟨(R u72 Z802 72),(R Z2563 u58 58),(R u72 Z802 72),(R u72 Z802 72)⟩,⟨(R u95 (R u91 Z1372 91) 95),Z2780,(R u95 (R u91 Z1372 91) 95),(R u95 (R u91 Z1372 91) 95)⟩,⟨Z1839,(R (R Z3210 u122 122) u128 128),Z1839,Z1839⟩⟩,⟨⟨Z452,Z2263,Z3859,Z452⟩,⟨Z904,Z2642,Z904,Z904⟩,⟨(R u91 Z1430 91),(R (R (R Z2856 u87 87) u103 103) u127 127),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 Z1934 101),Z3339,(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩,⟨⟨Z493,Z2361,(R (R Z4016 u63 63) u127 127),Z493⟩,⟨Z995,Z2663,Z995,Z995⟩,⟨(R u93 Z1531 93),(R u121 Z2939 121),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u121 Z2096 121),Z3515,(R u121 Z2096 121),(R u121 Z2096 121)⟩⟩,⟨⟨Z597,(R Z2482 u128 128),Z597,Z597⟩,⟨(R u72 Z1220 72),Z2690,(R u72 Z1220 72),(R u72 Z1220 72)⟩,⟨Z1750,Z3098,Z1750,Z1750⟩,⟨Z2193,Z3658,Z2193,Z2193⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2223,Z3707,(R u65 Z22 65)⟩,⟨Z702,Z2488,Z702,Z702⟩,⟨(R u57 Z1245 57),Z2700,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z1761 u97 97),(R (R Z3104 u122 122) u128 128),(R Z1761 u97 97),(R Z1761 u97 97)⟩⟩,⟨⟨(R u72 Z287 72),Z2250,Z3784,(R u72 Z287 72)⟩,⟨Z875,Z2579,Z875,Z875⟩,⟨(R u32 Z1407 32),Z2790,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z1868,(R u64 (R u32 Z3283 32) 64),Z1868,Z1868⟩⟩,⟨⟨Z469,Z2269,Z3866,Z469⟩,⟨Z910,Z2649,Z910,Z910⟩,⟨(R u95 (R u93 Z1475 93) 95),(R Z2906 u128 128),(R u95 (R u93 Z1475 93) 95),(R u95 (R u93 Z1475 93) 95)⟩,⟨(R (R Z2035 u8 8) u39 39),Z3388,(R (R Z2035 u8 8) u39 39),(R (R Z2035 u8 8) u39 39)⟩⟩,⟨⟨(R (R Z541 u67 67) u79 79),Z2371,(R (R Z4146 u63 63) u127 127),(R (R Z541 u67 67) u79 79)⟩,⟨Z1126,Z2677,Z1126,Z1126⟩,⟨Z1543,(R u57 Z3001 57),Z1543,Z1543⟩,⟨(R Z2138 u58 58),Z3569,(R Z2138 u58 58),(R Z2138 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2227,Z3715,(R u65 Z65 65)⟩,⟨Z758,(R u121 Z2516 121),Z758,Z758⟩,⟨(R Z1312 u58 58),Z2753,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R (R (R Z1787 u3 3) u33 33) u39 39),(R u121 (R u93 Z3150 93) 121),(R (R (R Z1787 u3 3) u33 33) u39 39),(R (R (R Z1787 u3 3) u33 33) u39 39)⟩⟩,⟨⟨(R u72 (R u71 Z366 71) 72),Z2256,Z3813,(R u72 (R u71 Z366 71) 72)⟩,⟨Z882,(R Z2593 u122 122),Z882,Z882⟩,⟨(R u32 Z1413 32),Z2794,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u37 Z1885 37),Z3322,(R u37 Z1885 37),(R u37 Z1885 37)⟩⟩,⟨⟨Z476,(R u101 Z2313 101),Z3881,Z476⟩,⟨(R u91 Z945 91),Z2655,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u32 Z1512 32),(R u57 Z2921 57),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u72 Z2055 72),Z3436,(R u72 Z2055 72),(R u72 Z2055 72)⟩⟩,⟨⟨Z569,Z2382,(R (R Z4157 u63 63) u127 127),Z569⟩,⟨Z1182,Z2682,Z1182,Z1182⟩,⟨(R u32 (R Z1627 u31 31) 32),(R u121 Z3028 121),(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨(R Z2143 u58 58),Z3620,(R Z2143 u58 58),(R Z2143 u58 58)⟩⟩⟩,⟨⟨⟨Z157,Z2234,Z3756,Z157⟩,⟨(R u32 Z777 32),(R u121 Z2529 121),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R (R Z1336 u89 89) u122 122),Z2766,(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R Z3206 u122 122) u128 128),(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R (R Z1814 u67 67) u97 97) u103 103)⟩⟩,⟨⟨Z387,Z2260,Z3830,Z387⟩,⟨Z897,Z2618,Z897,Z897⟩,⟨(R u91 Z1424 91),Z2799,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u37 Z1911 37),Z3333,(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩,⟨⟨Z483,Z2348,(R (R Z3998 u63 63) u127 127),Z483⟩,⟨Z991,Z2660,Z991,Z991⟩,⟨(R u32 Z1516 32),(R u57 Z2927 57),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u57 Z2070 57),Z3510,(R u57 Z2070 57),(R u57 Z2070 57)⟩⟩,⟨⟨Z593,(R (R (R Z2434 u79 79) u103 103) u127 127),(R (R Z4167 u63 63) u127 127),Z593⟩,⟨Z1195,Z2686,Z1195,Z1195⟩,⟨Z1729,(R u121 (R u91 Z3041 91) 121),Z1729,Z1729⟩,⟨(R Z2169 u122 122),Z3652,(R Z2169 u122 122),(R Z2169 u122 122)⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z2239,Z3776,(R u72 Z179 72)⟩,⟨Z811,(R Z2565 u58 58),Z811,Z811⟩,⟨(R u91 (R Z1391 u89 89) 91),Z2781,(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,⟨Z1842,(R u64 (R u32 Z3277 32) 64),Z1842,Z1842⟩⟩,⟨⟨Z453,Z2265,Z3861,Z453⟩,⟨Z905,Z2644,Z905,Z905⟩,⟨Z1434,Z2859,Z1434,Z1434⟩,⟨(R u101 Z1936 101),Z3351,(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩,⟨⟨Z500,Z2365,(R (R Z4033 u63 63) u127 127),Z500⟩,⟨Z996,Z2666,Z996,Z996⟩,⟨(R u93 Z1533 93),(R u121 Z2940 121),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u121 Z2100 121),Z3563,(R u121 Z2100 121),(R u121 Z2100 121)⟩⟩,⟨⟨Z598,(R Z2484 u128 128),Z598,Z598⟩,⟨Z1221,Z2691,Z1221,Z1221⟩,⟨Z1752,(R (R Z3099 u122 122) u128 128),Z1752,Z1752⟩,⟨Z2194,Z3663,Z2194,Z2194⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2224,Z3708,(R u65 Z31 65)⟩,⟨Z703,(R u57 Z2490 57),Z703,Z703⟩,⟨Z1288,(R u37 Z2703 37),Z1288,Z1288⟩,⟨(R Z1763 u97 97),(R u121 Z3136 121),(R Z1763 u97 97),(R Z1763 u97 97)⟩⟩,⟨⟨Z290,Z2252,Z3786,Z290⟩,⟨Z877,(R Z2588 u122 122),Z877,Z877⟩,⟨Z1408,Z2791,Z1408,Z1408⟩,⟨Z1869,(R u64 (R u32 Z3284 32) 64),Z1869,Z1869⟩⟩,⟨⟨Z470,Z2271,Z3868,Z470⟩,⟨Z917,Z2650,Z917,Z917⟩,⟨(R u93 (R Z1498 u89 89) 93),(R Z2910 u128 128),(R u93 (R Z1498 u89 89) 93),(R u93 (R Z1498 u89 89) 93)⟩,⟨Z2048,Z3390,Z2048,Z2048⟩⟩,⟨⟨Z546,Z2372,Z4148,Z546⟩,⟨Z1127,Z2678,Z1127,Z1127⟩,⟨Z1544,(R u57 Z3002 57),Z1544,Z1544⟩,⟨(R Z2140 u58 58),Z3570,(R Z2140 u58 58),(R Z2140 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2231,Z3716,(R u65 Z70 65)⟩,⟨(R u32 Z764 32),(R u121 Z2519 121),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨(R Z1314 u58 58),Z2754,(R Z1314 u58 58),(R Z1314 u58 58)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u39 39),Z3158,(R (R (R Z1788 u3 3) u33 33) u39 39),(R (R (R Z1788 u3 3) u33 33) u39 39)⟩⟩,⟨⟨(R u72 (R u71 Z367 71) 72),Z2257,Z3818,(R u72 (R u71 Z367 71) 72)⟩,⟨Z891,Z2594,Z891,Z891⟩,⟨Z1414,Z2795,Z1414,Z1414⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3324,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39)⟩⟩,⟨⟨Z478,Z2329,(R (R Z3959 u63 63) u127 127),Z478⟩,⟨Z947,Z2656,Z947,Z947⟩,⟨(R u32 Z1513 32),(R u57 Z2922 57),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u72 Z2056 72),Z3437,(R u72 Z2056 72),(R u72 Z2056 72)⟩⟩,⟨⟨Z570,(R (R Z2406 u39 39) u63 63),(R (R Z4161 u63 63) u127 127),Z570⟩,⟨(R u32 Z1184 32),Z2683,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z1712,(R u121 (R u91 Z3029 91) 121),Z1712,Z1712⟩,⟨(R Z2164 u122 122),Z3644,(R Z2164 u122 122),(R Z2164 u122 122)⟩⟩⟩,⟨⟨⟨Z161,Z2236,Z3757,Z161⟩,⟨Z797,Z2541,Z797,Z797⟩,⟨(R (R Z1337 u89 89) u122 122),Z2771,(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R Z3207 u122 122) u128 128),(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩⟩,⟨⟨Z440,Z2261,Z3854,Z440⟩,⟨Z899,Z2637,Z899,Z899⟩,⟨(R u91 Z1428 91),(R (R Z2830 u39 39) u63 63),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u37 Z1913 37),Z3335,(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩,⟨⟨Z484,Z2353,Z4011,Z484⟩,⟨Z992,Z2661,Z992,Z992⟩,⟨Z1517,(R u57 Z2928 57),Z1517,Z1517⟩,⟨(R u57 Z2074 57),Z3512,(R u57 Z2074 57),(R u57 Z2074 57)⟩⟩,⟨⟨Z595,Z2435,Z595,Z595⟩,⟨(R u32 Z1197 32),Z2687,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1732,(R u64 Z3069 64),Z1732,Z1732⟩,⟨Z2170,Z3653,Z2170,Z2170⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),Z2241,Z3780,(R u72 Z185 72)⟩,⟨(R u65 Z840 65),(R Z2566 u58 58),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1394,Z2783,Z1394,Z1394⟩,⟨Z1843,(R u64 (R u32 Z3279 32) 64),Z1843,Z1843⟩⟩,⟨⟨Z456,Z2266,Z3862,Z456⟩,⟨Z906,Z2645,Z906,Z906⟩,⟨Z1435,(R u64 Z2861 64),Z1435,Z1435⟩,⟨(R u101 Z1937 101),Z3353,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨(R u91 Z522 91),Z2367,(R (R Z4113 u63 63) u127 127),(R u91 Z522 91)⟩,⟨(R u93 Z1054 93),Z2667,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u93 Z1534 93),(R u121 Z2942 121),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u121 Z2102 121),Z3564,(R u121 Z2102 121),(R u121 Z2102 121)⟩⟩,⟨⟨(R u93 Z631 93),(R Z2485 u128 128),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u72 Z1224 72),Z2692,(R u72 Z1224 72),(R u72 Z1224 72)⟩,⟨Z1755,(R (R Z3100 u122 122) u128 128),Z1755,Z1755⟩,⟨Z2217,Z3665,Z2217,Z2217⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z2225,Z3712,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z704,(R u57 Z2493 57),Z704,Z704⟩,⟨(R Z1310 u58 58),(R u37 Z2712 37),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z1765,(R u121 Z3137 121),Z1765,Z1765⟩⟩,⟨⟨(R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u39 39),Z2254,Z3789,(R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u39 39)⟩,⟨Z879,(R Z2589 u122 122),Z879,Z879⟩,⟨(R u32 Z1411 32),Z2792,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨Z1870,Z3319,Z1870,Z1870⟩⟩,⟨⟨Z472,(R u37 Z2278 37),Z3874,Z472⟩,⟨Z921,Z2651,Z921,Z921⟩,⟨Z1500,(R Z2911 u128 128),Z1500,Z1500⟩,⟨(R u72 Z2052 72),Z3433,(R u72 Z2052 72),(R u72 Z2052 72)⟩⟩,⟨⟨Z547,Z2374,(R (R Z4152 u63 63) u127 127),Z547⟩,⟨(R u7 Z1139 7),Z2679,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1545,(R u57 Z3013 57),Z1545,Z1545⟩,⟨(R Z2141 u58 58),Z3615,(R Z2141 u58 58),(R Z2141 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2232,Z3718,(R u65 Z71 65)⟩,⟨(R u32 Z770 32),(R u121 Z2523 121),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1331,Z2764,Z1331,Z1331⟩,⟨Z1799,(R Z3183 u58 58),Z1799,Z1799⟩⟩,⟨⟨(R u72 (R u71 Z369 71) 72),Z2258,Z3821,(R u72 (R u71 Z369 71) 72)⟩,⟨Z892,Z2615,Z892,Z892⟩,⟨(R u91 Z1422 91),Z2796,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z1892 101),Z3328,(R u101 Z1892 101),(R u101 Z1892 101)⟩⟩,⟨⟨Z480,Z2336,Z3961,Z480⟩,⟨(R u91 Z952 91),Z2657,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u32 Z1514 32),(R u57 Z2924 57),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2064,Z3508,Z2064,Z2064⟩⟩,⟨⟨Z572,Z2409,(R (R Z4164 u63 63) u127 127),Z572⟩,⟨(R u32 Z1187 32),Z2684,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z1723,(R u121 Z3039 121),Z1723,Z1723⟩,⟨(R Z2166 u122 122),Z3645,(R Z2166 u122 122),(R Z2166 u122 122)⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u8 8),Z2237,Z3763,(R (R Z163 u3 3) u8 8)⟩,⟨(R u72 Z799 72),(R Z2562 u58 58),(R u72 Z799 72),(R u72 Z799 72)⟩,⟨(R (R Z1338 u89 89) u122 122),Z2777,(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,⟨Z1818,(R Z3209 u122 122),Z1818,Z1818⟩⟩,⟨⟨Z447,Z2262,Z3858,Z447⟩,⟨Z902,Z2641,Z902,Z902⟩,⟨(R u91 Z1429 91),Z2833,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z1932 101),Z3337,(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩,⟨⟨Z486,Z2358,Z4013,Z486⟩,⟨Z994,Z2662,Z994,Z994⟩,⟨Z1520,(R u121 Z2935 121),Z1520,Z1520⟩,⟨(R u121 Z2093 121),Z3514,(R u121 Z2093 121),(R u121 Z2093 121)⟩⟩,⟨⟨Z596,Z2437,Z596,Z596⟩,⟨(R u32 Z1200 32),Z2688,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z1749,(R Z3076 u58 58),Z1749,Z1749⟩,⟨Z2191,Z3656,Z2191,Z2191⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z2242,Z3782,(R u72 Z186 72)⟩,⟨(R Z859 u89 89),(R Z2567 u58 58),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R u32 Z1405 32),Z2784,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z1865,(R u64 (R u32 Z3280 32) 64),Z1865,Z1865⟩⟩,⟨⟨Z458,Z2267,Z3863,Z458⟩,⟨Z907,Z2647,Z907,Z907⟩,⟨Z1436,Z2862,Z1436,Z1436⟩,⟨(R u101 Z1939 101),Z3382,(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩,⟨⟨(R u91 Z529 91),Z2368,(R (R Z4139 u63 63) u127 127),(R u91 Z529 91)⟩,⟨(R u93 Z1058 93),Z2674,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u93 Z1535 93),(R (R u121 (R Z2945 u89 89) 121) u122 122),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u121 Z2106 121),Z3566,(R u121 Z2106 121),(R u121 Z2106 121)⟩⟩,⟨⟨(R u93 Z635 93),(R Z2486 u128 128),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u72 Z1227 72),Z2693,(R u72 Z1227 72),(R u72 Z1227 72)⟩,⟨Z1758,(R (R Z3101 u122 122) u128 128),Z1758,Z1758⟩,⟨Z2220,Z3666,Z2220,Z2220⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1797782 ok1797782)
