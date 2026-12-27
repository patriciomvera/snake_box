import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2287717 : Store4 := (node (node (node (node (node (node (lf 1161964988953313284) (lf 15033221216) (lf 1161964988953313284) (lf 1161964988953313284)) (lf 16711622837) (lf 139103322218715) (lf 3473717)) (node (lf 98966516727957) (lf 7084401006900703232156) (lf 66528037642341) (lf 3424633)) (node (lf 18144022470681) (lf 128106595147973) (lf 991333) (lf 138548935098396)) (node (lf 4228243495) (lf 12617996333166656798742) (lf 141304359002361) (lf 12885549120))) (node (node (node (lf 109961364504713) (lf 139654083887216) (lf 109961364504713) (lf 109961364504713)) (lf 136901614182553) (lf 53332690034775) (lf 3457353)) (node (lf 84626873552489231146975240) (lf 17114341567) (lf 7449960491) (lf 3539327)) (node (lf 106113677910169) (lf 5436448837) (lf 140754200363192) (lf 136350717116456)) (node (lf 62126769446953) (lf 66526426882073) (lf 141303956250849) (lf 16107044931))) (node (node (lf 1433759) (lf 33539064504365) (lf 1843297) (lf 3473751)) (node (lf 32437539397651) (lf 96718788228421268288176160) (lf 138554371571884) (lf 94568200896536)) (node (lf 29140078370853) (lf 1695943) (lf 70927023726687) (lf 138550008840236)) (node (lf 7084346957107568115856) (lf 136904298930391) (lf 3178765) (lf 14228774996))) (node (node (lf 1812127763) (lf 103916399665325) (lf 59930162274341) (lf 3408231)) (node (lf 8117414157133615939732) (lf 117111747322053) (lf 1974385) (lf 92369446043676)) (node (lf 58827831877675) (lf 8855378520966094717072) (lf 70927023841345) (lf 139650057355316)) (node (lf 12752191638) (lf 1794139) (lf 3473689) (lf 117661971955796)))) (node (node (node (node (lf 319495) (lf 139653010145376) (lf 319495) (lf 319495)) (lf 12416524441) (lf 139103322218709) (lf 3375425)) (node (lf 47830433718291) (lf 35738356244511) (lf 66527500738601) (lf 3539321)) (node (lf 53330676293663) (lf 8560262142083443769540) (lf 1024085) (lf 102265856147496)) (node (lf 16040468655) (lf 122060287959190) (lf 141304358969585) (lf 123158187999296))) (node (node (lf 24740957888517) (lf 1414164371881811994) (lf 69825498701855) (lf 3195211)) (node (lf 84628054252200188107210760) (lf 12819325087) (lf 68727060930661) (lf 12482723847)) (node (lf 106113677893785) (lf 14027432133) (lf 1153058409375531192) (lf 102266124582956)) (node (lf 106114751783085) (lf 66526426865737) (lf 9482770504547611443392) (lf 13422420040))) (node (node (lf 1187857) (lf 68723570860061) (lf 106390194929471084095537184) (lf 3318163)) (node (lf 120409073885339) (lf 141300197744817) (lf 62129856929839) (lf 109961363914776)) (node (lf 55528088969221) (lf 53331750395977) (lf 1720445434923434046) (lf 12080144436)) (node (lf 33538661720085) (lf 123709622493385) (lf 3244303) (lf 15034081376))) (node (node (lf 29138736029715) (lf 139100906021037) (lf 1612345848116068390) (lf 3539303)) (node (lf 4228112407) (lf 56630687899719) (lf 111225898279995991730552880) (lf 105563585773596)) (node (lf 90673421238059478307602444) (lf 121510599237781) (lf 70927023743041) (lf 12482895930)) (node (lf 35737953542169) (lf 122060556427418) (lf 3522845) (lf 131955623329876)))) (node (node (node (node (lf 22541666230281) (lf 16912449636) (lf 22541666230281) (lf 22541666230281)) (lf 106115288703129) (lf 139103322218653) (lf 3506497)) (node (lf 14429659287) (lf 69823216705583) (lf 62129453998121) (lf 3391869)) (node (lf 35736342732817) (lf 745551) (lf 696373) (lf 11274936360)) (node (lf 35737416622125) (lf 53332287348821) (lf 141304358904001) (lf 136352327729216))) (node (node (lf 112160656195725) (lf 104466222637210) (lf 123710025162911) (lf 3178833)) (node (lf 88520954929289) (lf 9371810785588751483038) (lf 68727060930605) (lf 15033171975)) (node (lf 123705863905425) (lf 13758931085) (lf 141304224522429) (lf 13892943916)) (node (lf 132504104607919) (lf 53332287234073) (lf 3227907) (lf 123158724870216))) (node (node (lf 82209907429036952849055752) (lf 35738221912093) (lf 141302345490653) (lf 3473761)) (node (lf 33537319477269) (lf 9445602263833815416992) (lf 69826438324327) (lf 117657945423896)) (node (lf 89464347826477860678582308) (lf 62128917192721) (lf 140754603065566) (lf 116560312827956)) (node (lf 12617973941) (lf 119311307448473) (lf 3490065) (lf 16107044943))) (node (node (lf 29138736029701) (lf 139101174472885) (lf 57731273498697) (lf 3375473)) (node (lf 14966595743) (lf 14362984647) (lf 132507192074417) (lf 13892812828)) (node (lf 129754989985965) (lf 118761551593620) (lf 70926889590849) (lf 123157785346106)) (node (lf 66524279119897) (lf 53332555816989) (lf 3457321) (lf 123159664394326)))) (node (node (node (node (lf 110511187435657) (lf 16912449638) (lf 110511187435657) (lf 110511187435657)) (lf 136901614280857) (lf 139103053652125) (lf 3227973)) (node (lf 18143619768341) (lf 106115691405487) (lf 132506789159081) (lf 3383707)) (node (lf 53328528744465) (lf 1794253) (lf 141303956185273) (lf 123156577386536)) (node (lf 26941055115281) (lf 66526963769431) (lf 141304224751809) (lf 14227767363))) (node (node (lf 9961593105864873607174) (lf 35738222026805) (lf 8265145767599913156766) (lf 3424597)) (node (lf 7969822190145161576584) (lf 70922862583841) (lf 139104396091565) (lf 16912449543)) (node (lf 8264866511433774596240) (lf 647239) (lf 140754468700348) (lf 11543543852)) (node (lf 106114751733905) (lf 119311441764553) (lf 3449251) (lf 136352864600136))) (node (node (lf 11879587985) (lf 68723570810925) (lf 9445746397716005191840) (lf 3391845)) (node (lf 85837127663781805736230924) (lf 55530505183301) (lf 110621361578709332567638062) (lf 131951596797976)) (node (lf 127555698294953) (lf 132506252353741) (lf 2105473) (lf 12080431156)) (node (lf 12752191638) (lf 136904298930329) (lf 3277079) (lf 16912449615))) (node (node (lf 99516339658901) (lf 103915996946589) (lf 62129454243881) (lf 3506545)) (node (lf 12819095703) (lf 99135754527523827993837576) (lf 9445818464107209818288) (lf 10469802012)) (node (lf 3288719399) (lf 52232641372183) (lf 70926621089889) (lf 136351925076026)) (node (lf 66524279021593) (lf 68725987057693) (lf 3391789) (lf 136353804124246))))) (node (node (node (node (node (lf 2483134469) (lf 131956428636256) (lf 2483134469) (lf 2483134469)) (lf 12953526441) (lf 139103053766869) (lf 3359035)) (node (lf 116558702772373) (lf 9298023808194401632412) (lf 62129454227529) (lf 3449251)) (node (lf 35736342749213) (lf 110514274869385) (lf 991317) (lf 139648446742556)) (node (lf 7449468967) (lf 122610110881943) (lf 141304359002353) (lf 13893107776))) (node (node (node (lf 109962438312073) (lf 138555109113976) (lf 109962438312073) (lf 109962438312073)) (lf 9150449853405299277976) (lf 69825498701915) (lf 3490121)) (node (lf 84628054144109948558278664) (lf 140200686117039) (lf 1941613) (lf 10469212167)) (node (lf 123705863954585) (lf 6241787981) (lf 140754200232120) (lf 138549740404776)) (node (lf 62125695639569) (lf 53332287332425) (lf 141303956250817) (lf 16643981379))) (node (node (lf 1695903) (lf 33539064504349) (lf 53332690051153) (lf 3490135)) (node (lf 50031738724379) (lf 96718788228421268019740704) (lf 1957999) (lf 98966247473176)) (node (lf 24741763391493) (lf 1827023) (lf 70927023595583) (lf 139649520484396)) (node (lf 8855301943827497320592) (lf 123709622509721) (lf 3244301) (lf 14362001487))) (node (node (lf 1234000593027235859) (lf 103916399665309) (lf 13134568226422339960868) (lf 3424615)) (node (lf 8117414157133615890572) (lf 13691846853) (lf 62129856946225) (lf 94568469331996)) (node (lf 1342130966965370923) (lf 1744981) (lf 70927023808609) (lf 105565599039546)) (node (lf 1556630) (lf 14967087323) (lf 3490073) (lf 123159530176596)))) (node (node (node (node (lf 581639) (lf 835684) (lf 581639) (lf 581639)) (lf 16711622825) (lf 123709890928797) (lf 3408193)) (node (lf 47830836387863) (lf 69823350956091) (lf 57731139051561) (lf 3187075)) (node (lf 18143888220177) (lf 8560262138234951729288) (lf 1024053) (lf 105564391079976)) (node (lf 16040583343) (lf 118761685827734) (lf 141304358969569) (lf 12885721152))) (node (node (lf 42334217805837) (lf 105016045559963) (lf 123710025195735) (lf 3244363)) (node (lf 84628054252200188107194376) (lf 17114325179) (lf 62129722662989) (lf 13422362631)) (node (lf 106113677893777) (lf 14832771277) (lf 2072701) (lf 105564659515436)) (node (lf 132503030849709) (lf 48933972287513) (lf 3162371) (lf 13893173320))) (node (node (lf 1140957193) (lf 35738221977645) (lf 106390194929471083827036192) (lf 3375457)) (node (lf 102265185861787) (lf 9445602264933595545776) (lf 69826572574823) (lf 10201194520)) (node (lf 55528894341157) (lf 62128917192781) (lf 1720445434923302974) (lf 109963242962996)) (node (lf 11363464596172608667668) (lf 136904298930389) (lf 3260687) (lf 819279))) (node (node (lf 15944596496389) (lf 139100906021021) (lf 1908841) (lf 3211631)) (node (lf 6375858207) (lf 98530627489893313900199942) (lf 111225898279994892218925104) (lf 10469531676)) (node (lf 130304812916909) (lf 120960776315076) (lf 70927023611969) (lf 13893058618)) (node (lf 66524816023605) (lf 1810525) (lf 3375401) (lf 136353669906516)))) (node (node (node (node (lf 40133852274697) (lf 17046683748) (lf 40133852274697) (lf 40133852274697)) (lf 136902151184565) (lf 139103053717709) (lf 3522881)) (node (lf 14429708439) (lf 69823216705567) (lf 66527500509225) (lf 3416479)) (node (lf 53328528777233) (lf 876623) (lf 2039929) (lf 13892911144)) (node (lf 35737416622121) (lf 66526426882133) (lf 141304358772929) (lf 138551351017536))) (node (node (lf 647185) (lf 12617998490) (lf 140202833862815) (lf 3211601)) (node (lf 119307280507017) (lf 1581121) (lf 68726792429613) (lf 819207)) (node (lf 123708011454617) (lf 15906611405) (lf 139104127525053) (lf 116559775957036)) (node (lf 97318390276241) (lf 66526963769369) (lf 3252619) (lf 13422592072))) (node (node (lf 9731940489) (lf 68723839311917) (lf 123710025179297) (lf 3490145)) (node (lf 51131384569877) (lf 565315) (lf 69826438324271) (lf 123155503644696)) (node (lf 89464347826474012186542088) (lf 101553310987325458780586000) (lf 140754603065534) (lf 117659824472116)) (node (lf 103366442524820) (lf 136903762026649) (lf 3391763) (lf 16107823216))) (node (node (lf 46732801155093) (lf 106115557073053) (lf 57731273498665) (lf 3441009)) (node (lf 10671579287) (lf 1646665) (lf 141303419347177) (lf 116558702215196)) (node (lf 129754184654988) (lf 120960574849172) (lf 70926889525345) (lf 12483067962)) (node (lf 35737953443865) (lf 53332555767837) (lf 3506473) (lf 14362116182)))) (node (node (node (node (lf 110512261177481) (lf 17046683750) (lf 110512261177481) (lf 110512261177481)) (lf 106115288604825) (lf 8265136760400524181660) (lf 3342663)) (node (lf 13745439023113) (lf 106115691405471) (lf 136904835670185) (lf 3441023)) (node (lf 53330676293657) (lf 1794255) (lf 141303956054201) (lf 11275108392)) (node (lf 62125695672361) (lf 53332287348761) (lf 141304224686305) (lf 14362001475))) (node (node (lf 1302673) (lf 35738222026797) (lf 9371954918371161129118) (lf 3539285)) (node (lf 7969822190145161560200) (lf 96716463925156082222497824) (lf 132507057627309) (lf 17046683655)) (node (lf 8265006124671624773784) (lf 778319) (lf 1153060608667254972) (lf 11543560236)) (node (lf 132504104607913) (lf 136903762043093) (lf 3482023) (lf 138551887888456))) (node (node (lf 14027071633) (lf 68723570810909) (lf 9445746397716005126304) (lf 3457381)) (node (lf 121506572230805) (lf 55531042054213) (lf 140203907735727) (lf 136349643374616)) (node (lf 127555698237576) (lf 132506252353737) (lf 70927023841401) (lf 131953475846196)) (node (lf 1556664) (lf 136903761928345) (lf 3375385) (lf 16913129596))) (node (node (lf 117108525703317) (lf 139100905971885) (lf 66527500755017) (lf 3539313)) (node (lf 14966579351) (lf 99135754527527676485877768) (lf 9445818464106941382832) (lf 10469818396)) (node (lf 4228259887) (lf 1540282755513507910) (lf 70926621089857) (lf 138550948364346)) (node (lf 12953526453) (lf 68725718556701) (lf 3522861) (lf 138552827412566))))) (node (node (node (node (node (lf 73735) (lf 136354475212896) (lf 73735) (lf 73735)) (lf 12953526425) (lf 139103053766813) (lf 3522875)) (node (lf 116560313385109) (lf 1564735) (lf 62129454227497) (lf 3473785)) (node (lf 35736342749209) (lf 128106595147913) (lf 991285) (lf 94569274638376)) (node (lf 7449600047) (lf 122060287959238) (lf 141304359002337) (lf 116561118134336))) (node (node (node (lf 1155085) (lf 139654620758136) (lf 1155085) (lf 1155085)) (lf 1531963) (lf 69825498701911) (lf 3539273)) (node (lf 84628054252200188107210772) (lf 140200686117023) (lf 62129722712165) (lf 11274616839)) (node (lf 123708011454623) (lf 7315529805) (lf 136904768684216) (lf 139649252048936)) (node (lf 62126769446929) (lf 66526963769429) (lf 141303956119745) (lf 16912449603))) (node (node (lf 1695919) (lf 68723570860085) (lf 70925010214945) (lf 3539287)) (node (lf 50029859659795) (lf 96718788228420168508112928) (lf 62129856929895) (lf 102264782405656)) (node (lf 55528357437477) (lf 1958095) (lf 69826438225983) (lf 102266661453876)) (node (lf 8855301943827497287824) (lf 136903762043081) (lf 3162383) (lf 14362992726))) (node (node (lf 1220629) (lf 139100906021045) (lf 1612349146718330950) (lf 3457383)) (node (lf 4228128799) (lf 14228750533) (lf 111225898279995991999184976) (lf 98966515908636)) (node (lf 1417261) (lf 51132995510293) (lf 70927023808577) (lf 12482797626)) (node (lf 1515577) (lf 14832853147) (lf 3522841) (lf 14227898452)))) (node (node (node (node (lf 1122313) (lf 16107044964) (lf 1122313) (lf 1122313)) (lf 16711622809) (lf 139103322218701) (lf 3440961)) (node (lf 10256777031044682629126) (lf 69823350956079) (lf 66528037642313) (lf 3219847)) (node (lf 35736342732825) (lf 8560262142083443769480) (lf 827477) (lf 11274838056)) (node (lf 1450033) (lf 122060220711062) (lf 141304358969537) (lf 12885737536))) (node (node (lf 9887797112474236461060) (lf 12752224443) (lf 140202833862875) (lf 3260747)) (node (lf 84122774184073) (lf 17114325167) (lf 62129722662957) (lf 14227767303)) (node (lf 123705863938193) (lf 14832738501) (lf 14020102025498287898684) (lf 109962706092076)) (node (lf 106114751783081) (lf 66526426865689) (lf 3187075) (lf 116561655005256))) (node (node (lf 2214731785) (lf 35738221977629) (lf 106390194929469984315408416) (lf 3408225)) (node (lf 119857371906203) (lf 9445602264933595545760) (lf 62129856897071) (lf 13892780056)) (node (lf 56628003282983) (lf 62128917192777) (lf 14093889002892771967038) (lf 12080242740)) (node (lf 103916265447573) (lf 123709622493337) (lf 3293455) (lf 1695844))) (node (node (lf 29139004497941) (lf 106115557138605) (lf 62129454243941) (lf 3285391)) (node (lf 10805829783) (lf 98531217821735768159698950) (lf 132507192107241) (lf 109961632350236)) (node (lf 130304812884109) (lf 990910679573102740) (lf 70926889590897) (lf 116560715481146)) (node (lf 31339638497305) (lf 53332555817045) (lf 3408169) (lf 138552693194836)))) (node (node (node (node (lf 40134926082057) (lf 16107044966) (lf 40134926082057) (lf 40134926082057)) (lf 101716973658265) (lf 121510330736797) (lf 3547567)) (node (lf 117658348617879) (lf 11732696719070832476190) (lf 136905372803273) (lf 3473789)) (node (lf 53330676293661) (lf 12175328519692063703106) (lf 13872528070709319761976) (lf 116559507521576)) (node (lf 62126769446959) (lf 48934106603545) (lf 141304224751857) (lf 139650862661696))) (node (node (lf 647199) (lf 12752216218) (lf 140202699612375) (lf 3244369)) (node (lf 101715631349897) (lf 35738356260897) (lf 59930162339885) (lf 16107044871)) (node (lf 123708011454609) (lf 15906480269) (lf 140754468831452) (lf 117659287601196)) (node (lf 106114751766673) (lf 66526426767385) (lf 3285391) (lf 13422608456))) (node (node (lf 10805715081) (lf 68723839311901) (lf 141302345441441) (lf 3514795)) (node (lf 85835946946058649289785356) (lf 581699) (lf 69826438291503) (lf 10201366552)) (node (lf 89464347826477860678565896) (lf 101553901283135817486237712) (lf 140754602934462) (lf 123157382692916)) (node (lf 12349513876) (lf 136904298930377) (lf 3195157) (lf 16643981391))) (node (node (lf 46732801187861) (lf 139101174472877) (lf 66528037642343) (lf 3457393)) (node (lf 12819095707) (lf 44535120437257) (lf 141303419314353) (lf 117658213859356)) (node (lf 1062952877965025420) (lf 990910679573102740) (lf 70926889525313) (lf 12483084346)) (node (lf 66524816023593) (lf 68725987057741) (lf 3522857) (lf 14362132566)))) (node (node (node (node (lf 110512261243017) (lf 136355548954736) (lf 110512261243017) (lf 110512261243017)) (lf 136902151184553) (lf 9298154428528259072156) (lf 3375433)) (node (lf 31337759301641) (lf 12953575599) (lf 136355549880520) (lf 3473791)) (node (lf 106113677910173) (lf 14631420108) (lf 136904835801273) (lf 11275124776)) (node (lf 62126769446957) (lf 66526426882121) (lf 141304224686273) (lf 15033172035))) (node (node (lf 1433745) (lf 35738222026781) (lf 9371954918370892693662) (lf 3359063)) (node (lf 1269787) (lf 96718788228421268288241712) (lf 139104127393965) (lf 85772107743256)) (node (lf 8265006124671624773776) (lf 909391) (lf 139104060407996) (lf 131952938975276)) (node (lf 132503030800529) (lf 119311441764505) (lf 3547567) (lf 139651399532616))) (node (node (lf 7674638256168252833928) (lf 68723570745373) (lf 9445746397715736690848) (lf 3539301)) (node (lf 103914654638229) (lf 55530236715013) (lf 131957436039342) (lf 138548666662936)) (node (lf 1044936280432255112) (lf 132506252353681) (lf 70927023841393) (lf 136351522422836)) (node (lf 12752191638) (lf 9150593986187843240136) (lf 3408153) (lf 17046683727))) (node (node (lf 117110136316053) (lf 139100905971869) (lf 66527500754985) (lf 3252619)) (node (lf 14966841503) (lf 99135754527527676485861384) (lf 9445818463007429755056) (lf 131951865233436)) (node (lf 7449485359) (lf 1540282755513507862) (lf 70926620958785) (lf 139650460008506)) (node (lf 12416622761) (lf 105181121517887267174711324) (lf 3359023) (lf 139652339056726))))) (node (node (node (node (node (lf 188423) (lf 138553498501216) (lf 188423) (lf 188423)) (lf 16711688377) (lf 123709890928845) (lf 3277119)) (node (lf 1237015) (lf 35738356244527) (lf 66527500738633) (lf 3506553)) (node (lf 53328528793625) (lf 128106595131529) (lf 1024101) (lf 98967321215016)) (node (lf 91277957943850287122169894) (lf 999917878962077846) (lf 141304359002305) (lf 117660629778496))) (node (node (node (lf 24740957921293) (lf 139654889193596) (lf 24740957921293) (lf 24740957921293)) (lf 1414164371881812010) (lf 53332690001951) (lf 3162443)) (node (lf 84628054252196339615170568) (lf 12819325103) (lf 68727060930667) (lf 12080021511)) (node (lf 88521223381137) (lf 5167947789) (lf 1153058409375531192) (lf 98967589650476)) (node (lf 97318524526761) (lf 53332287332377) (lf 9482770506746634698944) (lf 17046683715))) (node (node (lf 113261375897744) (lf 33539064438813) (lf 106390194929471084095537232) (lf 3277149)) (node (lf 102815008792731) (lf 106115691421873) (lf 69826572574827) (lf 105563317338136)) (node (lf 55528894308389) (lf 1712209) (lf 1720445434923434078) (lf 105565196386356)) (node (lf 1482805) (lf 136903762043033) (lf 3211535) (lf 15033172047))) (node (node (lf 15944596496403) (lf 103916399599773) (lf 1612349146718330918) (lf 3506535)) (node (lf 2080595991) (lf 1630279) (lf 111225898279995991999184944) (lf 102265050841116)) (node (lf 90673421238059478307651620) (lf 12544200349672429617172) (lf 70927023743073) (lf 109963645616186)) (node (lf 35737953542185) (lf 14967070875) (lf 3391773) (lf 14227914836)))) (node (node (node (node (lf 22541666164741) (lf 16643981412) (lf 22541666164741) (lf 22541666164741)) (lf 106115288703145) (lf 123709890863261) (lf 3473729)) (node (lf 10671562903) (lf 69823350956063) (lf 66528037642281) (lf 3375485)) (node (lf 53328528777241) (lf 647245) (lf 827445) (lf 109962437656616)) (node (lf 26941189365801) (lf 1777753) (lf 141304358904033) (lf 131954281152576))) (node (node (lf 112711552966797) (lf 104466222637210) (lf 140202833862871) (lf 3342667)) (node (lf 119307280507029) (lf 17114325151) (lf 68727060930637) (lf 14362001415)) (node (lf 106113677861009) (lf 15906480325) (lf 141304224653501) (lf 11543371820)) (node (lf 132503030849705) (lf 66526963769417) (lf 3195139) (lf 117661166649416))) (node (node (lf 5435957257) (lf 68723839311925) (lf 123710025212121) (lf 3440993)) (node (lf 1286173) (lf 9445602264933327044768) (lf 69826572574767) (lf 116558433779736)) (node (lf 1384489) (lf 53331750363153) (lf 141304358756543) (lf 13893009460)) (node (lf 103366442524820) (lf 136903762026697) (lf 3326223) (lf 1695846))) (node (node (lf 46731190542357) (lf 106115557138589) (lf 66527500755045) (lf 3309935)) (node (lf 12819112095) (lf 13826064583) (lf 132507192074449) (lf 10469629980)) (node (lf 103365905588364) (lf 120960776315028) (lf 70926889590881) (lf 117660227125306)) (node (lf 66524279119913) (lf 68725987057755) (lf 3424553) (lf 139652204838996)))) (node (node (node (node (lf 92919001391241) (lf 16643981414) (lf 92919001391241) (lf 92919001391241)) (lf 136901614280873) (lf 139103053717661) (lf 3178821)) (node (lf 1253401) (lf 12953575611) (lf 136905372803241) (lf 3359103)) (node (lf 35736342700049) (lf 1695949) (lf 141303956185305) (lf 117659019165736)) (node (lf 35737416605737) (lf 53332287348809) (lf 141304224751841) (lf 13422362691))) (node (node (lf 647215) (lf 1548349) (lf 140202699579551) (lf 3391829)) (node (lf 7969714099905612644488) (lf 70922862583869) (lf 139104396091597) (lf 16643981319)) (node (lf 7084274890716363292816) (lf 663631) (lf 140754468831420) (lf 123156845821996)) (node (lf 132503030833297) (lf 123709622509781) (lf 3350935) (lf 131954818023496))) (node (node (lf 11879456905) (lf 33538661785629) (lf 9445746397716005191888) (lf 3539297)) (node (lf 85837127663781805736280084) (lf 1613893) (lf 110620845065368920025317422) (lf 10201382936)) (node (lf 101166882300040) (lf 101553901350691461298487312) (lf 1153061708313116862) (lf 12080414772)) (node (lf 12617949332) (lf 123709622395033) (lf 3211543) (lf 16644694136))) (node (node (lf 83418980840616371454885892) (lf 139101174472861) (lf 62129454243913) (lf 3482023)) (node (lf 14966579355) (lf 99135754527527676485877828) (lf 9445818464107210014928) (lf 123155772080156)) (node (lf 129754989961356) (lf 1761367) (lf 70926889394241) (lf 131953878499386)) (node (lf 66524816023577) (lf 53332555702301) (lf 3162411) (lf 131955757547606)))) (node (node (node (node (lf 92369178460297) (lf 138554572243056) (lf 92369178460297) (lf 92369178460297)) (lf 136902151184537) (lf 1826911) (lf 3424585)) (node (lf 31338296188937) (lf 12953575583) (lf 131957033337000) (lf 3506559)) (node (lf 123705863954589) (lf 1679437) (lf 140754200363224) (lf 131952670539816)) (node (lf 35737416572945) (lf 48934106505241) (lf 141304224555201) (lf 819267))) (node (node (lf 1695889) (lf 68723839311931) (lf 9371950412022486253726) (lf 3424599)) (node (lf 32437673631771) (lf 96718788228421268288241696) (lf 131957301805228) (lf 92369177608216)) (node (lf 8265006124671490523280) (lf 1712335) (lf 2089087) (lf 136350985551916)) (node (lf 132504104607889) (lf 123709622509769) (lf 3383707) (lf 14227767375))) (node (node (lf 1543675923) (lf 139101174472891) (lf 9445746396616225063072) (lf 3359079)) (node (lf 121508719730837) (lf 97926090784102505085681668) (lf 139654017433774) (lf 139648178307096)) (node (lf 32438747504683) (lf 8855446076609906966728) (lf 70927023841377) (lf 138550545711156)) (node (lf 1507478) (lf 8265118743802991411352) (lf 3424537) (lf 17047347326))) (node (node (lf 117110136348821) (lf 139100905906333) (lf 57731273269289) (lf 3375481)) (node (lf 1318945) (lf 114912455614661) (lf 1024121) (lf 136349911810076)) (node (lf 7449468971) (lf 1540279456911376406) (lf 70926084087873) (lf 109964048269376)) (node (lf 12416622745) (lf 123709890978005) (lf 3391797) (lf 15033204832))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20a6240846f1029 0x20a440584751019 0x1f841cc87e29053 0xfc421084489057) (w 0xd2c1fb844c905b 0x101420c831c87ef 0x20c626d8552905f 0x14da419c6930bfd)) (q (w 0x102429a483584e2 0x16c433e862a906f 0x75a41cc001062a 0x1a4c31b483b80ca) (w 0x20fe23787b2907b 0x100c420c4130639 0x184e2de86129087 0x1d2c422c50f0f65))) (q (q (w 0x196e33b865a908f 0x16c600085b30b61 0xe42d7868d0b8d 0x30405f85b38002) (w 0xa606c80d70052 0x1a04424c6830c19 0x213624b85209097 0x197a427c1ff03a9)) (q (w 0x85c29048518d32 0x215606583e890a7 0x75242bc2010a41 0x216e0ff885980fa) (w 0x83442ec3d30a45 0x218628387b290bf 0x182c431c6930d21 0x219e349860a90cb)))) (q (q (q (w 0x1eea434c49710a5 0xfe4224486190c2 0xe42db85ce90d7 0x75a2e7c61b0b6f) (w 0x31c117461b80fe 0x17fc34985dc90db 0x1822437c0a70bff 0x1a0c31f48718d32)) (q (w 0x21d61be869b10e7 0xb1243bc4170a79 0x18f41be4879821a 0x1a0c340487b8b7e) (w 0x140410087b88d03 0x21f6422874b0f66 0x1a6a43fc28503b5 0x1ed2440c6630d06))) (q (q (w 0x16fc34b85490996 0x1cb40ce82c10c12 0x21fc0e8823704f6 0x143c3a5887d0ab2) (w 0x16043de85950f6e 0x1dfc2cb87b10236 0x1ecc28087b90b32 0xdc420982e290fb)) (q (w 0x220e1e9807d06de 0x1d2c441887d0d91 0x1ee428687ad0a1e 0xb0a43ec7b30a02) (w 0x21c0ef488383e6 0x221e34c8696910b 0x1122444c1150581 0x198a445c3f3022a))))) (q (q (q (q (w 0x21c434b46638d06 0x2236443867090e3 0x1932447c4e70a8e 0x1a4634888918d26) (w 0x194a449c3d30a49 0x225630886538caa 0x21f443048978892 0x21f6204836e90c3)) (q (w 0x21f244cc4170a71 0x102c1b7489b8796 0x77c07c80948817 0x8040ea489d83b6) (w 0x171c3468628913f 0x1314450c039062a 0xeec44e44c5899a 0x19c2451c523099b))) (q (q (w 0xeec29148a58d32 0x22a607b80cc914f 0xb02455c8870c95 0x80429148ad90e2) (w 0x22c60dd84fa915f 0x22ce10c82150e41 0x1f8c3f7858b0fd5 0x1d7c2cc875c916b)) (q (w 0xd6c22f48b78e8e 0x88410d87909173 0xf6c1e887ea9177 0x22fe2cc8528917b) (w 0x179a294c3db0a51 0x9b40e848c190ce 0x72c419860a9187 0x219e4338658918b)))) (q (q (q (w 0x18de22688910c6d 0xb0a2fcc6930bf1 0x16e432748919096 0xc2c19482e48b73) (w 0x12e429b430b861a 0x232624d8524918f 0x742465c21507b6 0x1a4c32c48cd84e2)) (q (w 0x233e0d680468cb3 0x22fa2f4c5bd0bd1 0x16ec30048bf87b6 0x234e14e81d891a3) (w 0x154a14dc29b008d 0x166429148d58542 0x236610481de91af 0x78246dc3cf0a49))) (q (q (w 0x3bc0ec48dd8542 0x238642582c491bf 0x1f92471c21510b1 0x239e28788e58a22) (w 0xf3c474c20b0a49 0x23b610b852491d7 0x14d2477c27b03a1 0x4da478c32f065a)) (q (w 0x23ce22b845f01e2 0x14d247ac23703a1 0x179a47bc4a307d6 0x9ec0eb45e78d26) (w 0x23ee286875691f3 0x23fe47388fd8ea2 0x24063ae85110fd5 0x240e125824f0e81)))))) (q (q (q (q (q (w 0x1444482c50b0fd9 0x242615581dc920f 0x1482452c8a50cbd 0xa94023490b8b32) (w 0x8e439442a58546 0xa140ec490d8496 0x244620b836e921f 0x244e20b82770a71)) (q (w 0xb02476c49b11d9 0x1fc0ea4915850a 0x246610b81d0922f 0x104448dc27d0a71) (w 0x247e2088538923b 0x203a490c4950a3d 0x1a5c2a549238a1e 0x9ac29c45bf8b7e))) (q (q (w 0x69e0d380468d2f 0xa6a492c4250a95 0x1ec48842998532 0x249e21785548537) (w 0x231416249298b0a 0x24b62c085389257 0x8b2497c0c90465 0x9f40e84931854e)) (q (w 0x74249ac1fd1267 0x18a418a493783fa 0x24ee0fe815a9273 0x1b5249ec08303ad) (w 0x7940e8493f8a02 0x250e26584e49283 0x8ba4a2c20f1199 0x75a063c0c70552)))) (q (q (q (w 0x252603c894784fa 0x1f8a31cc6830c71 0x203a4a5c7e90b36 0x10ea4a6c75d028e) (w 0x4fa07bc0f707ce 0x32a09dc13b0076 0xd44275413f81ea 0x10942a6494f834a)) (q (w 0x189c18a49518996 0x62402345ad8b5a 0x12dc18e418980b2 0x6fc0d880468c4f) (w 0x254e0d780468363 0x14e24aac42b08ad 0x140437c495784e2 0x3c402c804692b3))) (q (q (w 0x172c336860692b7 0x33214ac039052a 0xa5c117460787ca 0x18f634c863c92bb) (w 0xdd620483cb06e9 0x14524afc40306e5 0x2440ef4961876a 0x12441a682fa92c7)) (q (w 0x259e42485de92cb 0xa1405289698576 0x25ae0ef81db010e 0x1a1c2f1c6550bc5) (w 0x18b24b6c515014a 0xaf22dac3150b6a 0x50c0aa462d8476 0x2c605881568287))))) (q (q (q (q (w 0x8344b7c3d90a45 0x25ce00a80aa92e3 0x43c4b949758756 0x25e61e3852292ef) (w 0xb6c1b3497b843e 0x25fe1f9897d8746 0x46c052407580ea 0x2441c54981874e)) (q (w 0x261613e87029307 0x261e2f886770bc1 0x540aa89898156 0x262e08d81a103e6) (w 0xc524c6c10d057d 0x8f44c6462b8c56 0x263e1a6844c931b 0xbf416188490c3d))) (q (q (w 0x17ba4c8c34d0236 0x55416188499092 0x26562cb88089327 0x25da4cbc59510d1) (w 0x1a0c2f7499980de 0x212642481548bdf 0x454470c8e10a29 0x184c160499b8afa)) (q (w 0x267e2bd88e0933b 0xe4318868b0b89 0x16ec2f849a186aa 0x268e1d2899a8b77) (w 0x74a4d2c07f03a5 0x87c42e49a780fa 0x26ae17484649353 0x17fe0e585ff0155)))) (q (q (q (w 0x1e522e3c5c70071 0x7dc4cf49ad83d2 0x16f42f2499f833a 0x177e34185de8b7b) (w 0x263a2f2c3b112ed 0x6a402349778762 0xba423449af836a 0x26ce1e085229363)) (q (w 0x23442f849b58b4a 0x234613c81d08be3 0x26de24a83d50a4d 0x73a183c3070041) (w 0x193c22649b984de 0x26f614281e29377 0xfa24dfc34f05f5 0x3b446f49c18806))) (q (q (w 0x270e1dc836e91bf 0x24624e2c0ed03b1 0x259c16249c784fa 0x8040ee49c98152) (w 0x12541ea851e9397 0x51c2428154939b 0x18be3178314939f 0x17aa4e8c20f039d)) (q (w 0x85c0e749d390a2 0x234e10188d293ab 0x18fa4ebc4b70a69 0x18fe22485b98b72) (w 0xbdc1bd863d0c39 0x18624ecc47705d2 0x16ac00046198cfa 0x157c2a545ab8d16))))))) (q (q (q (q (q (q (w 0x276e210837a8cfb 0x2776043841f0711 0x76a4efc2ab0aa9 0xd3427549e18542) (w 0x78604781e093c7 0x12ce25984b11019 0xb3a4f2c1b9008d 0xcfc27d49e78542)) (q (w 0xabc02349e9868a 0x6e446749eb855a 0x27be23e87b493db 0x11ec38e49f18e1e) (w 0x1c6a4f8c9f10926 0x11a4f9c14b0282 0xc224fac29f053a 0x1ed2195c32d0656))) (q (q (w 0xc72246c475091a 0x1dba27ec4fd0666 0x27de3b8877d084a 0x1fc24fcc3e5045d) (w 0x1ce24fdc3a50726 0xeb436949fd828e 0x19b42e543a5874a 0x19b62d686168b97)) (q (w 0x107618b831b0839 0x27fe1a1833f08b9 0x1dd2500c4c309d1 0xa644364a038996) (w 0x6d40d48273008e 0x9ce155822c8353 0x51c406486d84ce 0x281e24c8158940b)))) (q (q (q (w 0x28260f881ef0d7d 0x197e34c865f08c9 0x2082505c20903b5 0x76a2adc56d0ab6) (w 0xf8c2aa456d83ca 0x283e08e8046941b 0x151c508c41f0709 0x2856443867e9427)) (q (w 0x135c314868d0cd5 0x3241184315862a 0x6dc0d5804689af 0xd6c1df84568357) (w 0xa9c0ed41b7885e 0xefe0f28158854f 0x1812301c6990c05 0x123c40646058c2a))) (q (q (w 0x16bc00046298912 0x16be2e580388003 0xb3a2e5c1470df1 0xb3a2c9c2a10b26) (w 0x3da335c2a10b22 0x36c30340f78686 0x137e1a284de81b7 0x10e221ec3430879)) (q (w 0xd0c21f44398686 0x10ee1a1843a887f 0x1372415c9fb1055 0xcfc1af44dd868a) (w 0xd8619f836086bf 0x6224adc34312b5 0x16844db4189868a 0x236003808c936f))))) (q (q (q (q (w 0xd4a1abc33706ad 0x2c1754353866e 0xbb600582ec85d7 0xd5216fc2d305bd) (w 0xcf426c4355866e 0x22fe10f88be89b3 0x253a4a8c56712a1 0xe8c4cc494f8afe)) (q (w 0xc5619e83149333 0x13f24c5c4911315 0x91c01444fd93d2 0x91e2e480388053) (w 0xe22e2c5c50071 0x174402840398b9a 0x18e2e9806280a3 0x61e34c85fd030d))) (q (q (w 0x19922e4c6770c41 0x19dc33a45cd8cee 0x174e32a86228ba3 0x1422fec6550c85) (w 0x1a4c03140518caa 0x187e341861e80c7 0x17d22fdc6150bf5 0x1a2c2fb45f58c2a)) (q (w 0x171634585c48bef 0x22eac68d0ba9 0x1a3449c40018d1a 0xe632480388c2b) (w 0xbb2175c2d505d5 0xce417542ed85aa 0xbb619c82ec85d7 0xbc2177c34105dd)))) (q (q (q (w 0xec44c542f18682 0x172e2e586e08c43 0x1c7a311c3e50465 0xdca321c71b0952) (w 0x8d2324c333065e 0x6cc0d346558556 0x6ce0a28154834f 0x199611e82510e51)) (q (w 0x1994371823b0dcd 0x19d60ce84ea8ccb 0xbb619c85cf05d9 0x19de27585ef0ce5) (w 0x26ea341c19b09d5 0x1552345c34d0bbe 0x2592346c285083e 0x2662349c0150762))) (q (q (w 0x43c1f983a70d16 0x18b60cb862c8d17 0x1cf408d81a10585 0x113234cc62d0e6e) (w 0xd344ba82fd06ca 0xd961d380150922 0x194c1b249398236 0x172417c43658c3e)) (q (w 0x23bc3aa49658bc2 0x25964b280aa9317 0x540d084911321 0x26ee1e2851e9323) (w 0x1e524f4c27b0a71 0x14e24fdc5990b02 0x189c39e4a17846e 0x9c0b44a198e62)))))) (q (q (q (q (q (w 0x12440aa4a1b8332 0x10a44504a1d802a 0x12e429d4a1f8846 0x1a6a511c2751443) (w 0x187c3394a258c3e 0x28a62658548944f 0x287a515c50d0da9 0x28a21a4c34f0692)) (q (w 0x28be15e8a2d90e2 0x9dc0714a318516 0x28d610081d09467 0x46c3aa82011315) (w 0x16542cb86990586 0x7cc49c469983e6 0x194c306861f0bbe 0x21c434c49398c22))) (q (q (w 0x1d64265828b0a92 0x262e0d085810ec2 0x1bc0e9827d0df5 0x28de400898100ca) (w 0x194037898503a5 0x28dc51488091302 0x221c2ef81df010e 0x165c34c86090c1a)) (q (w 0x8040f981a10b02 0x262c100887f1316 0x261610085248d33 0x19e234cc6991455) (w 0x10ec1c2498b8ca6 0x14343c54a378126 0x1a6634c85991473 0x19cc33c85bd06c9)))) (q (q (q (w 0xd961a684e90cf6 0x176a51dc50d0ee5 0x1a6451d4a3d8c7a 0x28fe51a875a8d33) (w 0x65c520c06f12d5 0x9ec13e873d0dfa 0x8040f98a3f046e 0x200c1d3811b0eb6)) (q (w 0x165c2ca86990f1e 0xb0a34cca2b0b32 0x7cc0d0811b1272 0x46c08686f69273) (w 0x290e43f82bc947f 0x7cc376810d1481 0x19404380a6948b 0x1be2053c1d503be))) (q (q (w 0x28fc5208a478a1a 0x29061c7820103e6 0x5452083d51489 0x290c30685df014e) (w 0x80413e8523071e 0x14e411b81f30342 0x290e3a7831c9483 0x23ea524c28b1249)) (q (w 0x29a520ca2b1482 0x9c451c4a4b8b7a 0x23fc5208a4d8a72 0x545224a418d32) (w 0xb1430685df014e 0x25f2522c20103e6 0x1ce4527c5dd107a 0x1b8c4cc806f07e6))))) (q (q (q (q (w 0x29140cb87370e5a 0x8dc13d827d147e 0x7cc1e083c50a72 0x29461008523071e) (w 0x1254529c50d1019 0x4345234a5587be 0xba44b24a45948a 0xb6c00a810d00de)) (q (w 0x1cb439a86e30e76 0xf5452281970e72 0x8dc13d827d14aa 0xe3c2358a510a72) (w 0x7cc10085230a42 0x26624b2ca4d1456 0x266603783f3149e 0x1a64520896511fd))) (q (q (w 0x25960a0892a8d33 0xe2a520c90d0e52 0x9fc29c4a37946e 0x2936270849e948b) (w 0x16ca4fec14113f9 0x3c2d9c08b0112 0x29462868738949f 0x148252ac7830639)) (q (w 0x18642e14a57840e 0x296604381e28b87 0x1f9a34cc5110d31 0xb0c30488871452) (w 0x7cc08d828b0342 0x1e143f187ef0fd2 0x16642cb85810b2a 0x19b633682de94b7)))) (q (q (q (w 0xfdc0b3846302c2 0x1f8c2568145105a 0xf141ea87e50fc2 0x29c00780150f5a) (w 0x17e432c85df0ca6 0xb14305860d0c22 0x1e1437981f3021a 0x8dc138827d0336)) (q (w 0x11ac3df87990a72 0x804291838f0a42 0x1b3c52d89e90e66 0x246c37943f78eda) (w 0x16ec30782c5021a 0x7cc0cb823b02aa 0x1e1252ec9e90e66 0x540a28a5d12ae))) (q (q (w 0x1fa424a87ad0fca 0x11ac4f4873307ee 0x1db41008a5b0a42 0xa2c4c643f78d9e) (w 0x1a641fb88fe93d3 0x18bc04585b687ef 0x296e44684e68d33 0x71252ec4cb1452)) (q (w 0x203a0e2c0410076 0x29863f58a5f8a1a 0x223a531c4b90a79 0x742447c4790996) (w 0x299e1388a6583f6 0x139a149c2930a95 0x151a534c4c7094a 0xfdc5304a6b8996)))))))) (q (q (q (q (q (q (q (w 0x29b61ea852287ef 0x272a537c5110ebd 0x28d2538c087050a 0x9b451a4a73846e) (w 0x29de03281d494eb 0x75253cc50d1021 0x29e43f64a7b8106 0x28a21fbc3f714fb)) (q (w 0xa2c2a54a7f8516 0x2a0e28887149503 0x1c6a542c4ab0c55 0x2a2638a8a878a1a) (w 0x2a22545c7130639 0x133c2a443f787ee 0x10a41494a898522 0x68c1a880508527))) (q (q (w 0x1f42028c1190022 0x145208cc7c70b36 0x68e24781a11122 0x224613d827d0dc5) (w 0x2a36191832106cd 0x2a3e19b833d09d1 0x2a462c285831005 0x2384549c23703ad)) (q (w 0x1c00280a8952b 0xfb61f68448952f 0xfda316c28b0c59 0x13243154a998a06) (w 0x600085b10b8e 0x132611e8115057d 0x2a6e00881170155 0x41e08380e912d9)))) (q (q (q (w 0x2a760cd81a10e55 0x189a54fc4b91019 0xc72550c80d0f9a 0x2a8e25c84bd0fa6) (w 0x42e008810b0155 0x2a9652a84b70f1d 0xc72553c19902a9 0x14043f24aa98f82)) (q (w 0x68411c82bc9557 0x14143a84aad8516 0x2ac608d82be955f 0x2aaa559c4890fc9) (w 0xc721fbc3f71532 0x140c3f64a998fb6 0x2ade0fd89e0956b 0x55255cc4891021))) (q (q (w 0x2a20a4c00f0292 0x7ec4dc4a5994b2 0x50e00781429373 0x1c5255dc63d06fd) (w 0x6743824abd8a06 0x1e7c35988a0957f 0x5417d4ac18f96 0x67c08b82c49587)) (q (w 0x2b1e2698548958b 0x2b2611f82450e8d 0x64e0c9828d0579 0x1a8e35186eb1141) (w 0x1bae0c1817d02a1 0xb3416881b50549 0x81c4fa82cc9597 0xd441a584c4959b))))) (q (q (q (q (w 0x35a1a5c4eb09ce 0x21e205fc0bf0202 0x9e451a41018342 0x13161368aca86a3) (w 0x7cc037810d12e9 0xd6c1ea845e90f3 0xf0428f4acb8b42 0x80444280a8959f)) (q (w 0x2b4e212854695a3 0x131256ac4c308c9 0x223427244c58426 0x2b5e0ff81de911b) (w 0x1ae007806b0155 0x2b66203835908bd 0x29256dc2e306d5 0x173c1754add910a))) (q (q (w 0x173e103852285d7 0x194c05289dd0891 0x53417545e38bc6 0x1d7a175c46708ca) (w 0x7942914adf915e 0x2b8e13081d095c3 0x119422586530ccd 0x2ac2572c2e9084a)) (q (w 0x12541774ab18ad6 0x254a573c5a10a3e 0x162c4d94953837a 0x2b8e10b8ae295d3) (w 0x183a575c3bb0709 0x2bbe2758aed8ba2 0x8fc3a24af18582 0x42415f4af3849e)))) (q (q (q (w 0x2bd628087728213 0x1542424c8490589 0x18742c0885115aa 0x276417b841f13ee) (w 0xba43b8834d08ee 0x23c417149d98ede 0x27643bb859515ab 0x2bd43bc8377072e)) (q (w 0xb5c3b885070ef6 0xb8a4ecc7670ee6 0xeec196c36f065a 0x2bdc4ec876e95ef) (w 0x141c3bd889b0eea 0x226e57a87790ee6 0x27660f981a11439 0x148a4c8c3b11321))) (q (q (w 0x100c18e4af78b02 0x226c1e782e106de 0x1dcc283877b0ed6 0x13aa44dcaf50ef2) (w 0xdca4c5c44d1316 0x1dac44d895f1082 0x21063b985070ef6 0x2a244dca5b15a5)) (q (w 0x544c3c155130e 0x165c29c4af98916 0x183415d4afb8812 0x25be10c896e95fb) (w 0x1db257fc5810aa5 0x21064208b019476 0x82421c76b1085 0x5640ad83cf00ae)))))) (q (q (q (q (q (w 0x85c420807d0a4a 0x14343b6850f0e8a 0x221c5094b038ee6 0x139457286710ede) (w 0x1dc426583b1069a 0x15642c085970efa 0x27417d4a138a46 0x184c30f837f058a)) (q (w 0x19c433d86730c7a 0xba42bf834d09d6 0xeec1e5876f0ee2 0x4340ce8a13071e) (w 0x8dc13884ad0ec6 0x1b1447781d10e52 0x85c03f807d0dce 0x14343bd87450eda))) (q (q (w 0x1d9c17785070a1e 0x126c3ba87730eee 0x2104581846b092e 0x284e0fe889c813b) (w 0x274572caf50ef1 0x2c0e2838772813b 0x165c5674b058ef6 0x2c1e1c78984959f)) (q (w 0x2c263a2850f0ee5 0x2bd657a8779160e 0x2c1e29082011611 0x2c0e581877b0b2a) (w 0x2902583c581160d 0x15a452287710236 0x1d8c20b83cb0342 0x295c3a28081010a)))) (q (q (q (w 0x2104032851f10ae 0x2c1c3be809d0e12 0x290604b8b030eee 0x29161be8a3d0149) (w 0x2ac54d828d149d 0x1a8430985bd0586 0x6845228a030a8e 0x1dc44fb87630236)) (q (w 0x29042ac85970b32 0x1d943b48b070efa 0x1c2442080650d52 0x2c0c3bb8af5013a) (w 0x16643b146a98ede 0x1c240f281f30a42 0xeec5804765813a 0x24cc04149f78a3e))) (q (q (w 0x146c1dd80851407 0x112a520c0971082 0x193c27482c30a8a 0x17842ef85d10c1a) (w 0x541a684910156 0x2c222f0c11b0342 0x1aa44fb8a41130a 0x1aa65728b050eca)) (q (w 0x1b14580807d1611 0x14e2354c8410d52 0xe7c4c447659086 0x4340cb876f02aa) (w 0x1d8c453814503e6 0x9ec13881cd0e52 0x1b9c36280150eca 0x1d143b6807f00fa))))) (q (q (q (q (w 0x1dcc3b3850f0a1a 0x1c244208065092a 0x1d96354846b013a 0x1d9c31081450ee5) (w 0x148c1e583cf0ee2 0x9c40e687290ec6 0x274384806504f6 0x1ddc420807d0d8a)) (q (w 0x18865848a350eca 0xe8c2bf81151315 0x2c023b2c3f3069a 0x7cc2f046218c42) (w 0x210e57684e68bc3 0x1ca40f984ad0202 0x23bc37386650d8a 0x132c3a2807f00fa))) (q (q (w 0x1db43b987750a1e 0x1d8c3be81a11476 0x16542cc85810eee 0x210431085590a32) (w 0x1aa4235809d0e12 0x146604380a0813b 0x2c12310c3cb0a45 0x10fa04ecae5013a)) (q (w 0x62c26e46a981e2 0x4ac0dc82d08eeb 0x47446782ca9083 0x8744208acd13ea) (w 0x21062b38942823b 0x199c467c5fd06f5 0x16642e7494388ca 0x262e179849e9313)))) (q (q (q (w 0x220a4fbc8a508c9 0x9ec51a48838236 0x290620185389477 0x1482527c4ad09cd) (w 0x22541614acd8416 0x107c142844b15cb 0x13a257ac5510aa6 0x1dd42aa4b0193ee)) (q (w 0x21ec3044b038aa2 0x179243dc39b1562 0x12544dd45e580da 0x2c1e14282ba960b) (w 0x12e4584c27b0a6d 0x2c36201836e9617 0x1872542c4a51509 0x2c3e17b846510a2))) (q (q (w 0x17062e285c10059 0xa1404388750a99 0x112a588c1db03be 0x7240aa4b13912a) (w 0x2c562f785df0156 0x195c3278613058a 0x2c661a6844a962f 0x102456acad506d5)) (q (w 0x14e4279853c9637 0x29961368a64963b 0x77a58fc58d0a45 0x153c0ed4b218402) (w 0x2c9626589aa9647 0x2c9e23684cb08c9 0xbea2dcc5b906f5 0x2322594c47705d2))))))) (q (q (q (q (q (q (w 0x19444f4b2b878a 0xd3423b8840965b 0x2cbe105889c9083 0x228233ec8870cf9) (w 0x236a263c4cf098e 0xa3c45044cf8936 0x76a599c28d1663 0xe0c0ee4b358402)) (q (w 0x13c446a4b378aaa 0x24861e7892089e3 0x228259cc20b1099 0x2172210c4270842) (w 0x16244344b3b8b1a 0x2cf62c4852090d3 0x1522205c07f0815 0x22ac2244a5b94b6))) (q (q (w 0x16f43504b3f8a96 0x2d0608d89250152 0x2b2c22e83e309f9 0xc3400f805500ae) (w 0x7e1ea85a106b6 0x2c7a02ac6130c89 0xb5c1b5445d8426 0x2c7e4388ab089fb)) (q (w 0x29725a1c4971679 0x256c2aa4b4588da 0x8742c682a5059a 0xbba5a3c1b9035a) (w 0x15dc1624b498936 0xeec1b74b4b8236 0x2d3e1dd8524969b 0x112a5a8c2a10aad)))) (q (q (q (w 0x622026c04f009a 0xa8416682cb138a 0x27161dc83848313 0x14f2095c12b141d) (w 0x119a507c419096e 0x260a0bcc17d02f2 0x12e441b417d877a 0x16ac30b82de96a7)) (q (w 0x344069844c8b57 0x34e2c3855481a3 0x11225aac0af03bd 0x186a5abc3f10846) (w 0xa841654b5984f2 0x22e61e488b896b7 0x9263be82490e05 0x1df600a83b10155))) (q (q (w 0x28c2313c7d70c4d 0x102456d4a318ad2 0x16744584b5d876e 0xe5c21289429163) (w 0x1bc418e494385d2 0x96c12687928de3 0x56402b815a84b7 0x15dc2bf881e80af)) (q (w 0x79c0f686c696bf 0x1c2c0f486be96c3 0xedc43e4b6196c2 0x2d8e079809490fb) (w 0x1df608d81f30ef9 0x9c43bc828b0f21 0x15ac492477984ca 0x1b4c1c886d096cb))))) (q (q (q (q (w 0xe543f84b678d9e 0xe6c3f04b69874e 0x2d9e5b38b690fc6 0xb3a5b5c46d08cd) (w 0xd0c2a841398272 0x9e40e74b6d868a 0x1e1c0f4875296df 0x2dce1f98b3e96e3)) (q (w 0x168c4104b75884a 0x26b43b04b778b1a 0x1e3c0f4875a935b 0xefe24d83be96f3) (w 0x1482151c2a31061 0x7a43c248318b02 0x1e142cc87ec96f7 0x2dfe283875696fb))) (q (q (w 0x16943c74b818a16 0x16243c74b838b42 0x1e4a5c2cb770f2a 0x207a5c3c78f0b2a) (w 0x2e1e5c385a30b32 0x2e263c5819d0e71 0x2e2e3c6819d0e75 0x1094588c4cb1621)) (q (w 0x1d042c08742971b 0x1fb42ca87e8971f 0x207c2c088209723 0x7945958a129727) (w 0x201c2ca8802972b 0x2e6615581da972f 0x8ba5cdc49b10a5 0xa2c4564b9d84ca)))) (q (q (q (w 0x8dc132809d1492 0x28b651682c0973f 0x20425d0c26303a5 0xd443994ba3895a) (w 0x2e9e28387e4974b 0x2ea63ca88310f25 0x14825a2c4a91689 0x1b3a5d5c1e50936)) (q (w 0x2e5436184cf0a22 0x13542a44bad83ca 0x143c36a44d5851a 0x226a5d8c6c3175f) (w 0x149244dc46d0996 0x7a43c54bb387aa 0x21fc5a24bb58eae 0x126c0f28bb2968b))) (q (q (w 0x2ede14b81da9767 0x1d545dcc5110fc5 0x1e325d9cb951766 0x2eca5ddc75903d2) (w 0x1d425d9c1e5099e 0xb242b64b7b96f6 0x2dc21dfcbab077e 0x14245bd4bbd9656)) (q (w 0x2f060f284cf177f 0x2cac5b88b8d0f19 0x15640f48bc1170e 0x7942678b7b074e) (w 0x2eb45d98bab077e 0x2e345dd4bc1972a 0x14243af85950eb6 0x133c1df8b7b074e)))))) (q (q (q (q (q (w 0x2eb45d9855903ca 0x2ef45e08b951756 0x2eb45ca81e5077e 0x2ece2848750877f) (w 0x2ef65ca81e5099e 0x1d7a452c8a509cd 0x2efa5decb95177a 0x16343c981db0542)) (q (w 0x7942678b951756 0x2eae5d68bbd03d2 0x2eac3f78509104d 0x2eae0f284cf077e) (w 0x242c29085811359 0x2e545d683bf1756 0x1e221dfc1e50936 0x22724d6c75503d2))) (q (q (w 0xeec5df4b9583ca 0x16040f4875f172a 0x2e560f285250b1a 0x163429f850b1751) (w 0x2e542c6874703ca 0x187c0068b28972b 0x1dfc0f4874a9753 0x18e453b897c9757)) (q (w 0x25f615681da8c73 0x70e0ac80570385 0x16242c68a7b04f2 0x149426681d112fa) (w 0x2eb65b18654899b 0xfe422686910a59 0x13345ca4691821e 0x153c1c244cd83ca)))) (q (q (q (w 0x145c0f281db113a 0x133626683bf05de 0x1b52196c32d06e1 0x2e5636e85178a0e) (w 0x1b3a266c581099a 0x2efe1e58bbd8a1a 0x154c2a880fd0871 0x2f0e28786c29783)) (q (w 0x2d1c5ad4bc584e2 0x1b1c5e2cbc516b7 0x1b345df86d30afe 0x148c42686d90daa) (w 0x1b543668bc4978f 0x2efe5df8522978b 0x27dc2724bc983ca 0x1745d4864e89cb))) (q (q (w 0x4ec08a89eb1632 0x9fc0b5816d0d7a 0x100c1af8535097e 0x3f420f84390632) (w 0x139426185530aa2 0x1b3c45386d105d2 0x148423586cd0a1a 0x1b540f28523071e)) (q (w 0x1b64369834d0d8e 0x24542a940fd8d92 0xba423284c309c6 0x1d436788a70da2) (w 0x19344288613107a 0x454226864b0cae 0x9ec13f86c30d7a 0x12b429a86c107d6))))) (q (q (q (q (w 0x1b4c1a680fd0946 0x148423586c91792 0x794291838f0db2 0x2f0203ac6c70daa) (w 0x1b4417484e50986 0x143436788a70806 0x3f60f28441069a 0x3f4369844f1605)) (q (w 0x1d429c85370946 0x145c36e8bc7178a 0x11ac36a83bf0d92 0x148c42686d90a42) (w 0x1d60f284cd0dae 0x2745a382ab0595 0x1b3412782450d8e 0x7942668075046e))) (q (q (w 0x5ac0e886c282d7 0x5ae0f28075046e 0x14e429b84a301f9 0x1484235816b0dba) (w 0x1d45df86d3046e 0x1b5442686d90dae 0x79426683bf0d92 0x15fc5ad86c681fb)) (q (w 0x8dc5df86d301fa 0x1b3442686d900ea 0x1d60f284cd0daa 0xec41a685730d21) (w 0x5ae26e88d481fb 0x6e402380fb03b1 0x1040d6813882db 0x4e6150816b007a)))) (q (q (q (w 0x114c21989e50b25 0x25f415085550686 0x5b4167416b8a46 0xd0c0b581390256) (w 0x4ae150897d0aaa 0x4e60f284cd09c2 0x15fc08d834d15e1 0x155407d809482d7)) (q (w 0x2540ef416d9396 0x2dea0b6c16d055e 0x2c0a0dcc3cb0a1a 0x1d1a122c4cd09c2) (w 0x2c642bf835f8a1e 0x17243258b29013e 0xd3420f86410c7a 0x107c0dc837b135a))) (q (q (w 0x2eac5dd82e9048a 0x1d41df837702da 0x7942668523071e 0x6e620f8b02813f) (w 0x148c5b883bb11fd 0xe0c0ef424583ca 0x13742a844538a46 0x5b44be845309c7)) (q (w 0x1d404f824502db 0x4e40f284cd09c2 0x1d40b68bb4813f 0x794266809f09c2) (w 0x13840f284cd0256 0x4e61558552813f 0x2de2122c5090fc9 0x133404f807502da))))))))) (q (q (q (q (q (q (q (q (w 0x13340f2812b03ca 0x2ce203ac1e51686 0x3e40ed409f8b46 0x840ad40f983be) (w 0x5b623889b08257 0x4aa229c34f0895 0xefc0f2805780ae 0x9940e8412b892e)) (q (w 0x18dc037897e899b 0x250a2c9c10f07e6 0x2b6a31bc4770996 0x2bac51b831907c6) (w 0x1a461dd82ef0c9b 0x4762cc82770239 0x245604b83bf108d 0x26c638781ed0e95))) (q (q (w 0x7b44f2c50f0e35 0x28de1b188fe93ef 0x7942918b7f116d 0x27dc38381f30a26) (w 0x2e343ac4af1922a 0x2bc41c783c50ea6 0x79448a89b113ee 0xbcc52649158ace)) (q (w 0x2c624d8c915029e 0x194c58c49f7884a 0x1d4c31b875895e3 0x14243a88b4f1653) (w 0x1d1c485875f122a 0x7944d881ed03e6 0x14fc34888fe9363 0x245459482f30882)))) (q (q (q (w 0x2d1e04b889c9653 0x2d1a5adc50f0fe5 0x47437d4b7183ca 0x159c28485931032) (w 0x202c3e7834d0762 0x14fc5dd86910fce 0x2dc448a82f30882 0x2dc634888e6823b)) (q (w 0x2de6220853f0fe6 0x2de25d4c50d0f09 0x2de631b82f30a1e 0x2ca25d5c50b1021) (w 0x279408e891516f2 0x1c1a08ec9b11652 0x1d7248ac72103e2 0x1d5a4d8c1f903da))) (q (q (w 0x2de63ae8b298a02 0x7c44914bb5823a 0x40208ec11d176a 0x18dc3f9410183e6) (w 0x18dc3a94bb58f66 0x1f7c18e4bbb8e96 0x29455d85da977f 0x14e255dc2e9073e)) (q (w 0x259c0524bc184ca 0xd3423b82f6978b 0x2f262b9852c978f 0xc725e5c595118d) (w 0x1cc418e4bcd8fae 0x288e2ce8a228e63 0x2cea54fca9f0e71 0x26c448a4b3b843e))))) (q (q (q (q (w 0x26c65518a18922b 0xdf2176c00b05d9 0x15a453f43938726 0x29262b58a489433) (w 0xa8a4e6c5a11399 0x7cc54d42a38b22 0x29fe0f98ac48b23 0x2c9200fc495003d)) (q (w 0x53c1fb4a9b88da 0x2ab62b48aac958b 0x68a351c6ef0d45 0x15fc49c41a383ea) (w 0x13162c684c49273 0x164a2d5c2d30b55 0x80c5db45938756 0x287e19d8a1e964b))) (q (q (w 0x41a4c8c57f1321 0x1c2d941078766 0x17862bf85e08b67 0x131a210c33b0841) (w 0x159c44d44c7867a 0xd2619d83489137 0x13c243dc42510f5 0x7b458a44f189ea)) (q (w 0x2c562b58b9e89eb 0xd92000c33d0001 0x2a3c1a543658922 0x2e362b38b8c8697) (w 0x68a556c1e71559 0x7cc4c841a38af6 0x17861d885e09323 0x14d25c6c3911719)))) (q (q (q (w 0x3241f44b9f8806 0x2f4625d8a98979f 0x2b7c5e9c50f1021 0x6ce24581b297ab) (w 0x236a57ec5ef15f9 0x1e45d048db892a 0x2ac433e86089743 0x16bc2ec808c8cfb)) (q (w 0xe601c866e8bb3 0x604580890001 0x1c92044c267125d 0x2032337c71f0c6e) (w 0x2072497c8130b12 0x2f5e41288050b1e 0x2f663ca858b0f11 0xcce29b83330a71))) (q (q (w 0x4344954bdb8b02 0x10541b54bdd80da 0x122c3db441585c2 0x12443d94bdf901a) (w 0x1c725efcbdf090a 0x2f8638d871f08da 0x2f8e23984851029 0x2f8c40584791019)) (q (w 0x28a43ac4be197c2 0x19bc38e4be38eb6 0x1c64387866f8e2e 0x2f9e25e831c97cb) (w 0x22413384170a7a 0x1e5431b878c97d3 0x2fae3c4878f0efe 0xbe044802f0639)))))) (q (q (q (q (q (w 0x13845ef84830e35 0x2fbe28387fe97db 0x6844014bf1900e 0x6843834bf38e32) (w 0x141c3914bf58eb6 0x141c3c54bf78e36 0x2fee5e9875e97f3 0x12a44114bfd9702)) (q (w 0x1d6a5ffc80f103a 0x1c1a502c71f140a 0x2d645fe4c018a0a 0x69c0b74be997d2) (w 0xbc0d4816e9807 0x132c40c41a984ce 0x5dc5f38a7c980b 0x2fa41338089005e))) (q (q (w 0x301e106896297cf 0x2c9c53582e71421 0x8b2508c851110e 0x15743ca4c09850a) (w 0x21c4b64c0b8aea 0x226044831c981b 0x2974607c5071015 0x304e28388129823)) (q (w 0x141c4064c119822 0x2072608cc11182b 0x128c608855b1816 0x5bc0bb8a35031a) (w 0x2fa45f081a911fe 0x31c601827317ce 0x5d20bbc267005e 0x1d6a0bac1ab0976)))) (q (q (q (w 0x30240bb41a98a22 0xbc04480c702ea 0x14245d3402f84ce 0x5d628787608113) (w 0xd0c3ef85810aa1 0x2ed43ff4177868a 0x143c5dd41ab9016 0x99c287875484cf)) (q (w 0x156e28687e684cf 0x247a5dac50d0ea1 0x14343e64be98b2e 0x2f3a605c7c11807) (w 0x143c3c54c11880a 0x74260cc747182f 0x82c0ac4c1b8426 0x307e287874e983b))) (q (q (w 0x14043eb4c2184ca 0x143c49b874e9847 0x36e06d81d2984b 0x308a610cc211849) (w 0xcfc1a288b1092e 0x308e15881da9163 0x143c3a781fd16da 0x22c402280430a5e)) (q (w 0x309e2c18b6c9163 0x2a8461088b11849 0xc5c26087d30636 0x140455087da9163) (w 0x1c4a610c31b09fe 0x98411948b19162 0x30a65b687de984b 0x2f44615c5070f99))))) (q (q (q (q (w 0x1f4c458831b1546 0x2f462838bd09163 0x295a616ca350e9d 0x2a8c5e84c2f8b46) (w 0x702551c7d30636 0xcfc1a284fb14ae 0x16540a78045007e 0x8ca27dc3170982)) (q (w 0x36e1328b1d01b6 0x36c51a82711845 0x13ec6138c1f0402 0x10c18b8aa30982) (w 0x36e45887d3008a 0x1f3202ac05506f5 0x4cc4ff40db81b6 0x130620484568267))) (q (q (w 0x36e06d8c210fad 0x13ee1a1834516a1 0x1f5e3eb85010f99 0x2d2a458c07f1371) (w 0x7fc0e749b9832e 0xe124ffc079039f 0x9940e94aa3876e 0x2d2e132822c963b)) (q (w 0x72a5a8c1ff03a1 0xd0c1c24bd18282 0x141c3ed4c218682 0x70227bc4f70b2a) (w 0xd142ca84f91612 0x1f4c022803f067e 0x1f6a0e0c7d701b6 0x10c6114c279856)))) (q (q (q (w 0xe02022c2b3008a 0x70460f4c23810e 0xacc3e68c2b0fb6 0x70424b84f68383) (w 0x36c3e9833f068a 0x307a0e0c7cd0fae 0x168c3e6853704e2 0x1f5c06d81c10f06)) (q (w 0x1f3428387db0fa6 0x4ce1ec813281b7 0x1f320e0caed09d1 0x18dc3e744f78a1e) (w 0x30c65c687ce8fa7 0x36a619caeb1815 0x30c43e047d38fa6 0x1f4c3d583cf1863))) (q (q (w 0x30a40f2852301b6 0x30ce61987c4986b 0x30d61a08343186a 0x25ec3e287d31851) (w 0x1f240f28a6c8fa7 0x293406d497b986a 0x25ec0a78a4d90ae 0x29324bdc4f70e9e)) (q (w 0x1d3c2e7814f07aa 0x9bc51a4a4d89ee 0x292e525865694db 0x2bac3e284251632) (w 0x1eac00a868b0f82 0x84c4bd83410686 0x29343e48567071e 0x1bc427d87df01b6))))))) (q (q (q (q (q (q (w 0x13dc3a785cf14da 0x1f12345c3170636 0x36c1e283cf1862 0x1f14087868a8f8b) (w 0x29343e48a6d0de2 0x173c109831b062e 0x13ec3ef84f70e9e 0x1f243e987aa89f7)) (q (w 0x13ec366813307b6 0x37c0ea41338b9e 0xcfc1a1845b03a2 0x75206fc4f70e9e) (w 0x1d3c06f81d101ba 0x13dc3a7820109ee 0x2c641008a4a81bf 0xd942ab87df0a8a))) (q (q (w 0x5449c811b050a 0xf141e387ab0d9a 0x2bac3e08c21071e 0x1d3c1a08343068a) (w 0x15fc0d0897b09ee 0xd1606d81330f06 0xf7c1b2c07f113d 0x1f2427b874f068a)) (q (w 0x2c0c3ef434581be 0x13841a183450f8a 0x80406f87c901b6 0x1f6a06fc4f70e9e) (w 0x1f040e7827d0a12 0x1d3c06f885f00f2 0x13dc3a788af09ee 0x95429d87da81bf)))) (q (q (q (w 0x195c30982c5046e 0xd343b2844d0946 0x1eac2bf811507e6 0xf6c3e487c10836) (w 0x1bc406d896f10be 0x215c23583170636 0xd161008523071e 0x302a27dc4f71859)) (q (w 0x29c00a87ab079e 0x8dc162860d0bbe 0x148c1c7857f09f6 0xd14366810d0402) (w 0x1d3c4bd80db0342 0xc6c06f86f109ee 0x1a2e0998783062e 0x10741328b6d0089))) (q (q (w 0x1f24310845b09f6 0x8041a281370d16 0x10c01f833f0686 0x6844bd84f70e9e) (w 0x37c06d81330f06 0xfc2cc8c26807f 0x4541458a2c8087 0x1bc43e487df0ed6)) (q (w 0x9f42cb858104ca 0x8dc3e78c2b0fb6 0x10c3c181a1146a 0x156406d831b062e) (w 0xfe3e68c1f007e 0x14f2021c26b0459 0x2c5c58c404584fe 0x6840f68491002a))))) (q (q (q (q (w 0xfc3eb40df8236 0x4ce03e81ce807f 0x1c4a18bc2e906f5 0x1ec1b7403f807e) (w 0xd16134822c8637 0x1f6a20ec1fd11dd 0x287a0bbcc2b02ee 0x6940ca84a50956)) (q (w 0x13ee2cb852289ef 0x704161468b87b2 0x1b362cb89b28383 0xd061a083431865) (w 0xd0401f820b1719 0x1f02389c0db02ee 0x1eac24d871311d6 0x5dc01f80db0c6e))) (q (q (w 0x130201fc7cf0682 0x165c60187c10796 0xcfc1a1803f0f92 0xfe3eb8c2b0fb6) (w 0x205206dc239057d 0x36a0bbc817092e 0x298c40e40db8516 0x1bc219fc8230e7e)) (q (w 0xd0620b84030826 0xc8e22483230895 0x2a7c29b85951019 0x1bfc20b88228687) (w 0x2d343f944c18fd6 0x1d3e28687e88e27 0x2f523b5c55917a9 0xf043fd47838b42)))) (q (q (q (w 0x210a3d5c823100e 0x143440547c18986 0x10342008bcc8f8b 0x1d3c40647c98a72) (w 0x1ed410584ce8e9f 0xeac3d847cd8e3a 0x104c5e643ab874e 0x277458c47cf8806)) (q (w 0x9ac44c47d3814a 0x1f6e134873e8faf 0x1bc23efc405177d 0xccc5f488158802) (w 0x93c37448438a72 0x1caa12dc25b0e02 0x966481879304b2 0x11a017c03f005d))) (q (q (w 0xfc14c4047807e 0x6c601f81b08533 0x27aa152c03f0549 0xfc4fa48eb807e) (w 0xc7601f831c9273 0x26ba0d3c03f034d 0xfc4a9496f807e 0x131601f84c492a7)) (q (w 0x27b24bdc03f17cd 0xfc41749af807e 0x20be1058724807f 0x1c124eec02f0139) (w 0x22624f5c9f313fa 0x104c18e49ed84fe 0x46c58982be93eb 0x292e2018ad4943f)))))) (q (q (q (q (q (w 0x293624584730f69 0x293438784710e39 0x46c2bf82c4949b 0x1fb2536c19d14c7) (w 0x201a589c7ef0b02 0x209a58bc5810b16 0x20224cacb17132a 0x2baa58bc5a50b1a)) (q (w 0x2db626782ef1646 0x2f62074c0e90151 0x231c3964b17962e 0x26c41f18550977f) (w 0x138429b853909da 0x263e2bf898e9363 0x14e45eac4051551 0x1f8c20886f297b3))) (q (q (w 0x300e28687fe97cf 0x204c605c50d0fdd 0x308627688d4983f 0x2cda0c4c18911a9) (w 0x136c02348d58542 0x23ac2aa8553086e 0x136e24788e0886f 0x1c2259bc4031799)) (q (w 0x68426d4c278472 0x1fe42178aa289b7 0x101c1ff8bcc9547 0x16142c7881e9853) (w 0x116406e80809857 0xedc204887d0a72 0x2cda06ec585085e 0x244a43ec5390666)))) (q (q (q (w 0x124c4f74b378b0e 0x10561dc841493df 0x8ba616c4050a71 0xaac0f14c3184d6) (w 0x203424387b69867 0x160c29c4487891a 0x101420c8bcc986b 0x1cfc4bd809c986f)) (q (w 0x93412582390dfe 0x1d8c12186e892f7 0x30ee11c877a9873 0x30e412682390dcd) (w 0x30ee61d87929873 0x30ec564824f0ec5 0x15d440e4763838e 0x30ee2c285509593))) (q (q (w 0x14f22e1c5c305bd 0x25ea61ec4bd0832 0x18b439f497b8a56 0x30fe135827f013a) (w 0x2441c58b4911d1 0x6409380ba9883 0x1f841cb87ac8033 0xe441d187ae8177)) (q (w 0x225416240bb8176 0x4f601e813c824f 0x1cfa621c4050639 0x8e44eec6ff13ba) (w 0x14da622c24d0496 0xef414d4c4784d2 0x312e14282be9893 0x173a626c4350aa1))))) (q (q (q (q (w 0x87c29148d591aa 0x4bc0908046989f 0x31461f58448825f 0x1c5a629c20912c5) (w 0x244262ac78703e6 0x189c29e491180fe 0x25960cb896498af 0x14f421e8bcf0c4d)) (q (w 0x105c44c85a9018e 0x316e3e7833e98b3 0x317641182c50342 0x112458c83eb067d) (w 0xcfe62e86110ca6 0x132462fc8711491 0x318e2ca852098c3 0x1fea632c5090e29))) (q (q (w 0x31a63f08c678a12 0x2922635cba70fd9 0x31a443ac42510ea 0x65c4568a4898db) (w 0x9ec132873f013a 0x31be11b856b0ef2 0x1d7a613cc270e0d 0x1c9a638caf30ec6)) (q (w 0x243648687450476 0x240c3af82530e4d 0x7ac0fa87069207 0x31d625c85a898e7) (w 0x29243944c778a7a 0x212c28a47298e6a 0x1fec524877a98f3 0x31de63b85388ef7)))) (q (q (q (w 0x1b9a63dc28b0991 0x1322373c6f51492 0x212e14585151096 0x1d7a63ec4ff0e01) (w 0x10941bd4c7f89fe 0x42614781089903 0xc8c225819f1341 0x44c229419f89b6)) (q (w 0x114e63287228227 0xb124d0c4ff1569 0x31960fa8ab5832e 0x13fc24983d10f75) (w 0xe3c0fa85151342 0x65c15e4c838afa 0x140c5574c858496 0x322628286e4990f))) (q (q (w 0xafc645cc390e89 0x321a646c1150992 0x140c5594c8f877a 0x12dc5214ab38a2a) (w 0x1d4c64287349923 0x324e2828752990b 0x2acc33f888716ca 0x30041c789bd0afa)) (q (w 0x321264acc8f18e6 0x184c33f888716ca 0x16a425c8c090d12 0x105c135853d0a72) (w 0x14143168744990b 0x31da64bc57d0e52 0x326e20b8c9984fe 0x15f42898c85192d)))))))) (q (q (q (q (q (q (q (w 0x1a24309867f110e 0x27c428a8c9b1802 0x144c1c78c9507a2 0x3256647857d18e6) (w 0xe0264bc5050eb1 0x266a64dc0070016 0x327e1288c9d832e 0x328637d82e90dd9)) (q (w 0x19fc651c88716c9 0x1bec18b86ec994b 0xc8c3174ca7884a 0x45426889db0b6e) (w 0x1b944a182e90226 0x1d243a687590e96 0x3294147828d0a0a 0x194c64984251936))) (q (q (w 0x145433f86870c7a 0xe3c64383d113e2 0x3254647857d18e6 0x18be28287608b6f) (w 0x14143aa45b78b6e 0x1d2a2dbc5b7191f 0xe4c174875107a2 0x145433f863d0702)) (q (w 0x1d643a9847d084a 0x21c639838f0a0a 0x30042be85b70122 0x1d1a1c9cc8f0c5e) (w 0xe4e1c985b78a0a 0xc5a317c02f0e65 0x32043cd4317884a 0x1340aa42d585aa)))) (q (q (q (w 0x31fe2828c7e809b 0x13fc3f643938726 0x329627f8792992b 0x25ec28883d30c5d) (w 0x18be11c824b013a 0xe4c1e383bd1201 0x1fe41e987e092f7 0x9ac62c83dc9953)) (q (w 0x32ae1e988e698b3 0x382656c8bd18b2 0xf742608c3f00f6 0x32ac45e80cf0a56) (w 0x36c11480ff017a 0x292435086130c0a 0x32a4656809d0516 0xe4c317897b0a22))) (q (q (w 0xa141a240e18ad6 0x1bfc1e986f2868b 0x1cfc134833e8c0b 0x154162433f8a56) (w 0x93408a856b032e 0x21c406d4055884a 0x25ee04e8a490c5f 0x10941748055067e)) (q (w 0x1fac3dc83bd0ff2 0x22f42b5838f102e 0x25ea19fc24d022a 0x15439984b9188e) (w 0x18dc17487e91722 0xf4c65487e70f5a 0x181408a833f078e 0xe3c0708511117a))))) (q (q (q (q (w 0x1562b5852b0726 0x38639083d31505 0x1fba02ac39300aa 0x15441283d30a22) (w 0x79c07040558726 0x208a02ac39300aa 0xf4c48340e18a16 0x14243f7433f81c2)) (q (w 0xe4c02a833e920f 0xcfe1e988fe80ab 0x1561c980550eba 0x14e44bdc3331885) (w 0x30fe13f8bca9507 0x310e4018bf31461 0x1d5440283d31771 0x1e1202ac39300aa))) (q (q (w 0x1d1c3c883d30a22 0x23d202ac39300aa 0x7fc266439383fe 0x311e0488ad69773) (w 0x311c37a8c7b0edd 0x1a2430989491772 0xd8c0fa856b1566 0x4546324c7b871e)) (q (w 0x9ec13287290dce 0x31ec1bb8b51046e 0x19fc34488870c26 0x15ac1c781f51566) (w 0x1fe2373c94906c6 0x31bc0e84c7b988e 0x1b9c37f811518f6 0x1b9e02a81ff1292)))) (q (q (q (w 0x15427f8c470ff5 0x32ae284882298f7 0x212a373c6e70a06 0x1fd437a876f08fa) (w 0x15ac1c78bb9188e 0x1faa425c1f51292 0x212c656c7f9077a 0x23bc12887329097)) (q (w 0x8dc0e9807d0de6 0x1ccc23e8c9c995f 0x256264ec1f50fce 0x23bc64e4cb19292) (w 0x221c3944cb380fa 0x266c394c67f032e 0x32741e889f10a2a 0x32cc0e7827b04ca))) (q (q (w 0x15ac1c781f51962 0x27c60ff8949195e 0x1f408a8c6f039d 0xddc4f887eb0c0a) (w 0x1fea425c9491096 0x212c63d49f189fe 0x1b9c65680550dce 0x9544ff86f298f7)) (q (w 0x8dc4d382370fda 0x98c04e49ff83fe 0x9843bd4cad9492 0x454632886b0e82) (w 0x1f40e78cad18fa 0x184c32989ff192a 0x19fc3448687110e 0xddc2b5838f1906)))))) (q (q (q (q (q (w 0x233c34f477b884a 0x27fe04e8a49119f 0x21aa641c42504c6 0x18142dcc1150b72) (w 0x1f417481cf1906 0x208c45e87eb0f72 0x31ec212877b102e 0x1541c786e71096)) (q (w 0x13441a446058ad6 0x194c26a8549089a 0xb043048611110e 0x2d4413d8735032e) (w 0x1bd408a83f3167e 0x1abc3cd87f50f5e 0xf1c2b5838f0726 0x274145894907b6))) (q (q (w 0x4545b943499772 0x1a7c2fe8c811942 0xa2c1a484251492 0xe3c4a48bb9013a) (w 0x319a1a4c3db0ad6 0xc5a1c9c349078e 0x1a7c40c87bb0bfa 0x2e8404e8a490a12)) (q (w 0x18fc640431783fe 0x1c04174811507e6 0xc5c28488190f76 0xe3c1a48393084a) (w 0x2c5218bc3db0ad6 0x1bcc3998115032e 0x27fa1a4c94904f6 0xe4e21281ff1742)))) (q (q (q (w 0x1fb41c985b90de5 0x1f9c21282e90692 0xc5c6548b510f5a 0x144c1e383db07a6) (w 0x15ac02a838f0c0a 0xd2627f8722862f 0x233c524870904ca 0x1c3c0e7842505d2)) (q (w 0xef41e8807d0e2e 0x1541c785030e2a 0x114a1c9c3170e3a 0x1a6c524809d1772) (w 0x1094174837b10e6 0xf6c1e987170e1e 0x1c741c98721078e 0xc5e02a838f062e))) (q (q (w 0x1f8a1c9c5031009 0x7fc1c9845390b2 0x2b5a18bc31700aa 0x1542dcc89f015e) (w 0x21643c24317862e 0xc5c02a81ff0a06 0x18fe51c87848c0b 0xc5c302879107a6)) (q (w 0xc5c2818824862f 0x1abe42c87ee8c0b 0xc5c02a81ff0c0a 0x240202ac0550b72) (w 0x15218bc3630a06 0x254c0ae45b991b2 0x1816498804682bb 0x2b4a373c5051651))))) (q (q (q (q (w 0xc8c14688a109a2 0xafc0848b570226 0x191431e86130c96 0xdec08a84250ad6) (w 0xba4467842505d2 0x243c5b2477b884a 0x109417488cf0412 0x22f43dc8055071e)) (q (w 0x1fac1de8ca9102e 0x13542688b308f37 0x44c1918ad30a96 0x192c2b5811516ae) (w 0xe04439869b0c7a 0x382089c2e9084a 0x27408986ff18b2 0xe04439869b1492))) (q (q (w 0xba4212879b010e 0x22f41de87b91952 0x1e8c35b88170fd6 0xc5c373875d0faa) (w 0x16dc3c844d5871e 0x140440844d589aa 0x21641ee479b89fe 0x212e2818aaa87bb)) (q (w 0x2be2dc80af03a9 0x135626a80550412 0x55a2dcc5010f15 0x323c40248a192a6) (w 0x15410480af09aa 0x1fcc13387f6815f 0x6ae0d5880c89ab 0x233e11e82390dc9)))) (q (q (q (w 0x3be077813d0561 0x249209ecbbb0eb5 0xcfc057490f850a 0x27fe5aa889e9263) (w 0x2bc02a89310412 0x24c60d38156815f 0x2b4e05785051049 0x1d841ee83d11095)) (q (w 0x314c104882515a6 0x2f1a1eec0af00aa 0x125c409882105b6 0xdfc32085c902b6) (w 0xe3c46c80870166 0xba41e987ef0412 0x318a059c3db0f7a 0x2cc1ee415b892e))) (q (q (w 0x202440d8c530ffa 0x2ad202ac055015e 0x108c1f640af8496 0xf761a086f28167) (w 0x31921f6c5010e35 0xbc3724ab584a2 0x1c9a569c2551206 0x94429c853d18ea)) (q (w 0x7fc3734b29846e 0x10ec07880b69663 0xdbc1b883e30606 0x2441c582ef0712) (w 0x292450a8514816f 0x31721b8c56b0732 0x1f6e29580af0fb6 0x1d723bdc3970ef5))))))) (q (q (q (q (q (q (w 0x2cc40ff8a159246 0x2dce285875c9663 0x182c419894d0395 0x3843ae80650fb6) (w 0xdba070c115049a 0x1f6e3f5852b0982 0x221c52480b70ff1 0x1f6c0678c8d0c12)) (q (w 0x27414587eb0ad6 0x25365b988228fb7 0x105c02247db8fb6 0x2ee62828790808b) (w 0x1faa18bc1c7062d 0xc5e0e38317155e 0x1d7458e85030ea1 0x258c3a94aaf963a))) (q (q (w 0x31cc3a2847d06e2 0x1ca44d14bbb8e0e 0x11f40fa8ab312b2 0x4545ba47298ad6) (w 0x1c2437087170516 0x1bca384c56b0e52 0x9ec3848715193a 0x258c0e9882b046e)) (q (w 0x31ba384cbbb1292 0x74c37f87f9022a 0x1c843ae894912c6 0x2cc418b8aaf0e12) (w 0x1c2665587ea862f 0x1c22394c5090e45 0x2f4218bc3171342 0x32bc65949a38496)))) (q (q (q (w 0x14143a889491962 0xc5c41585030e2a 0xc5e5308b3112c6 0xc5e18b87091342) (w 0x1b9408a8c511651 0x1c2634386530a0a 0x14546428c93084a 0x258c23e83170ad6)) (q (w 0x20ae5988b1d18e6 0x1dec08a819f1335 0x424282874d0dca 0x109464d882b0326) (w 0x184c3298c9305aa 0x1a243438c850c7a 0xc5c2b585150cfe 0x2cc458e8c7312c6))) (q (q (w 0xe64649410988fa 0x2cc458e89630212 0x4265988b1d1802 0x4544358c650e81) (w 0x194c4f8842518fa 0x145434486870c26 0x64e0fa847d0ad6 0x9840c9839913e1)) (q (w 0x31fc0e98ba1046e 0x2cc4084834912c6 0x42458e8a148213 0x141c40741939662) (w 0x4240c9819f9046 0x11f438485148213 0xd1439341938ad6 0x4542828c65057e))))) (q (q (q (q (w 0x1a2430981931912 0x1094639847d0a2a 0x2cc44b18c930732 0x42418b807d00f6) (w 0x42403e8c010ad6 0x42403e8c7f062e 0x79c0704193862e 0x64c390875d0dfe)) (q (w 0x15ac084807d00f6 0x11f41b840e1862e 0x14143a987450e0e 0x2dc0ea8c730213) (w 0x38418b8b3100aa 0x64e11e8c8a816f 0x1f463989630211 0x38418b8b31016e))) (q (q (w 0x1d740f387da816f 0x4260ea805506c6 0x258c0f38c610ff1 0x1f403d875d0dfe) (w 0x1c8404e828b0212 0x15ac18b80e1016e 0x66402640b79662 0x2cc40ea85b6809b)) (q (w 0x1e12070c0b70f22 0x3842db807d0a06 0x1ffa05bc0b70f22 0x140c3f140e18a02) (w 0x2dc07088048213 0x6664778806816f 0x1d0216ac0b7192d 0x213c16a431784c2)))) (q (q (q (w 0x1d145248752868b 0xdc6145809c8693 0x153233fc5030fcd 0x1f433f46878986) (w 0x205c1a280b705aa 0x68451840b7816e 0xd165c686fc85ab 0x1bec37e86370dd9)) (q (w 0x83424f88928cff 0x1812384c85f0b2a 0x1ec13580c70032 0x181628786f88033) (w 0x21c4162477b849a 0x1be40d08a6b022a 0x1dec287880b101a 0x15ac5ad84250032))) (q (q (w 0x1c240f3885f0b2a 0xb543fb4709841a 0x143c406477b8fea 0x1a843098aad0fb7) (w 0xa2c11c877b124a 0x15ac0f38709013a 0x8ca384c85f0b2a 0x139c251853d0c0e)) (q (w 0xaa44a8869d0ba2 0x15ac11b822d050a 0x132c5fa875308d6 0x4f400c88930eb6) (w 0x83442f85950eb2 0x221c43f89508553 0x1dee13487268c0f 0x139c14284ad045a)))))) (q (q (q (q (q (w 0x181c30486710582 0x6437281150552 0x2fd43a9846b0ad6 0x4f43ab875b0996) (w 0x224c42f85950eb2 0x233c4444019841a 0x12b439380450dca 0x1a8444786130946)) (q (w 0x6404e83490516 0x2fd43ad84250eae 0x15ac38487590ea6 0x23fc603885f0b2a) (w 0x1c1a00cc055016e 0x6600c804593ca 0x1d7a154c50f1755 0x645fe43499702))) (q (q (w 0x181e5c687868033 0xbbc5f589830f0d 0x6600c8c188e13 0x22b2415c2651469) (w 0x28640d08115047a 0xa2c3fa87f70dea 0x2e441a687ac9113 0x329c08a888b0896)) (q (w 0x2d9434f85fd0ca6 0x2f9405d8889084a 0xa2c2ac82ef1306 0x148c2ca89490a56) (w 0x64415809d041a 0x2e2456c0b700aa 0x260c4e5830501de 0x2464c2820d0122)))) (q (q (q (w 0x1bea05cc8890e2d 0x222a077c6f3068a 0x6845c843058722 0x8f416083050e2a) (w 0x184c32980ef022a 0x10945b286a10d3e 0xa2c45680910172 0x14ac2ac882b013a)) (q (w 0x6429185951292 0x2e605b820d00aa 0x1e321a2c20d10b1 0x1e1438480910c0e) (w 0xd1441580b9170e 0x148c29589490b2a 0x2dc10680550032 0x2744428c6c8123))) (q (q (w 0x2e605d820d1742 0x193a303ca470de5 0x1eec1f983050c72 0x181c04487ed1022) (w 0x156405c8c69084a 0x1e1205cc20d0a46 0x148c05c8b870a12 0xbbc4c18859041a)) (q (w 0x2442d384e1092a 0x15400c89850a46 0x1ffa00cc0b7041a 0x2e63aa80918a1e) (w 0x26ac3f848898032 0x132c3d882ef1306 0x5342e248ad9002 0xd4c3ff863116d6))))) (q (q (q (q (w 0x40c19288ad05e6 0x174416084e90222 0x1a8434e86130b9a 0x20042658a1914ba) (w 0x68423586b10f8e 0x20ac3b8823d0516 0x2e5c44489490dee 0x14ac29185250ab2)) (q (w 0x1c6405b820d00aa 0x114a081c0190f12 0x40c40388890a12 0x6605b820d0032) (w 0x1d5a05bc13d0eb1 0xc9640781038a0a 0xc9428785010eb9 0x1f1e61b853888a7))) (q (q (w 0x13543fa488984d6 0x125c14d85a689ab 0x114c47f885f1126 0x22b602a80190412) (w 0x6be24b81af1839 0xd3450c8a2505f9 0x1f843d787f705b6 0x6ac23588750fea)) (q (w 0xa9c04e81af0a4a 0x2364043808f008e 0x64629820908a6 0x2d2429241af80aa) (w 0x266e24d830a90eb 0x1ad43d087d10225 0x44e13386fd0f6e 0xa1432b8b8b1339)))) (q (q (q (w 0x9340ed844b1262 0x5dc37d834d022a 0x135421281130f9a 0x6ac46c8087011e) (w 0x224c2678c53092e 0x114c289814f11fe 0x22b42b580190412 0xbc44cd80ba8227)) (q (w 0x125c26a40bb9882 0x5de10484cf1126 0xe5c3da82670f6d 0x314c24b81ab02ee) (w 0x44c05d8893099e 0x64104845300aa 0x77c056832c8177 0x15405d801d11fe))) (q (q (w 0x57205dc0190412 0x2dc24b88d9011e 0x15462088c90412 0x2ec00c820908a6) (w 0x314c24b80b68227 0x2de1048893099e 0x743a583a3035d 0x1d44089800d002e)) (q (w 0x114c00c80bb016e 0x125c384401d8172 0x18fc1048893099e 0x6402a8453003a) (w 0x2de28087f8803b 0x82456b808f1141 0x18dc280881c8177 0x1eb45c687b68227)))))))))) (q (q (q (q (q (w 0x140440b41138226 0x2ec0d580b70226 0x8241778983003a 0x201205bc0550032) (w 0x2de05b80bb8212 0xc2a084c84b0ff1 0x2c4440641138932 0x212c3f5415d8412)) (q (w 0x15ac0ae850d02ef 0xe443f5415d884a 0x140440541af8732 0x6bc0ae8267902e) (w 0xbc408980bb0212 0x2dc02a801918a6 0x7400c820910b2 0x77c05681d4816f))) (q (q (w 0x172434240ad8412 0x2dc056801c8177 0x16e43c840ad8032 0x1f82056c0ad016f) (w 0x18e43db41098a1a 0xfcc1828b8d0c9e 0x18dc5c84113884a 0x156c2ac81130f5a)) (q (w 0x3be24b810901de 0x25240778c030fc5 0x1c242d381ab0a56 0xbbc29184971306) (w 0x238c05688ed130a 0x15400c8209003a 0x7628688128033 0x307a02ac5110ec1)))) (q (q (q (w 0x142c41340ad8032 0x1d84287881281df 0x209a00cc0190213 0x57640981138a0e) (w 0x66056885b0031 0xaf20d5cc3f0e6d 0x2c620d7c19704a2 0x27d2178c1a115ca)) (q (w 0x13c226430b8806 0x9f413f8726809f 0x1c9c5e5875a88a7 0xccc5ea44d588a6) (w 0x864291455b8a72 0x3d607a80cc8b73 0x1ba21d1c3a3131d 0x318231cc40504ae))) (q (q (w 0x95415f463f8ad6 0x3d41194709822a 0x94415f40f5845a 0xcec2a647b5822a) (w 0x225418247cd867a 0x1bb459586f4860b 0x12b41a686749127 0x125c2d346758906)) (q (w 0xc642018ada915b 0xe2c07d843b1193 0x21d643a8b2b15d6 0x229a33fc67f0de9) (w 0x2dba456cb4f115a 0xe9436748d980f2 0x108c2a543a58766 0x240664389009293))))) (w 0x152421484d30b5d 0xff432385b50a96 0x3fd9292 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,153826074712337990060693512703525806718980),(12,139653010686105),(14,17046683733),(15,75264524615074624495222936),(20,3166831055063687135480226230583240020671463430),(23,12550774941),(28,13540261456164526620678),(31,16980353181),(33,139100973129885),(34,12080971816),(35,11678236816),(38,3925334070533581607397241416710214727047086097),(39,871548476862218111508604395529),(40,129661463554701342867070988),(42,139650057355349),(43,1044945077062148248),(49,1878015339741216787),(53,693273020434064477219677478917),(58,1148554805519777849),(68,1736829),(70,1252047977422446610),(72,15033172021),(78,1523770),(79,136905372475561),(83,84631596590043082168410120),(86,1144037464883069081),(87,792320313167200004370482929696),(88,6789194545579070529687),(89,871548477969045275582340440096),(91,16644571200),(92,15033860192),(93,3088713),(95,703177749821822150881258446868),(99,103366643671197),(104,871548476862200092713994657813),(105,1148557008100139198),(109,792320315454636805206386843680),(110,77078356066362034874646680),(111,21269940085032647230299291603280666649),(112,15033376864),(116,693273020692386448246155976712),(119,139654889193525),(122,119859385426076),(123,139653010940059),(124,1507487),(126,309519165960682791220285775897),(128,792320314938127971691268382745),(129,12080586852),(131,2596448042192571138379996878544916),(132,17047126142),(133,693273020434064475570141560849),(137,139654889193573),(140,1157564199972110415),(142,6641399885817031630873),(147,106692426240240859199438880),(149,1121528809709043769),(151,106114550341785),(153,117110606307481),(156,140754603065531),(157,1008911880453062808),(158,594275903767840261855075115060),(159,105015843979419),(161,732891937394506636878170759173),(164,732891939054749633958316810245),(173,1139547611097137321),(174,17047715966),(181,18777536198219978401174215792364224537),(182,13208332683068834390054),(186,139650057355365),(187,16644735060),(188,1612345848115896367),(190,118211795796121),(195,124825649438156246720266278),(196,1153061705292939448),(201,58035302341031319535329309),(204,8264970106870728458336),(207,16913465464),(209,36574175403855696391118880),(211,97318390276254),(212,131953475846229),(213,76473745654664668692348972),(215,792320313167227027617514594333),(216,132504104607902),(217,732891031327367254858969456648),(219,77380661380305079072645321),(220,140754603081823),(224,21269940117222110271084279698156814368),(225,72544109330920246917562537),(226,1080969475564830879),(231,103366240968852),(240,104465953972377),(290,14228103268),(291,14610172612439680614406),(292,9371783744745506840637),(300,1135012670756855861),(301,1135012669683114037),(307,2031718),(313,17114300603),(329,14093889002891899265055),(330,311984466277949301900057903110),(332,106115691405456),(333,1139529467276009625),(337,140203907358895),(338,140200686117008),(339,12550865071),(340,2064437),(362,314470925933212749247818432553),(367,11953868503918762827780),(373,487302628425351562695454515688255405555718),(374,3763523139640452431888),(375,1638599),(376,174243349176587446110611796819024030277664),(386,794796194426533541117914783773),(387,1049447025274388617),(389,16980353237),(394,277332120402588647808542720046),(395,9298010296295671955500),(397,990910679572783257),(398,1786060),(401,106390194929471083827011616),(402,16644472932),(405,8560284664479895593158),(406,118761551626388),(409,140754468577468),(415,136903761756313),(416,139103053717532),(417,9335174000965858394156),(418,136903493329049),(420,16912908340),(421,4103511359879034376757658085426249045511487494),(424,136901345779869),(425,12396644407632368042000),(426,12396716465226405969936),(427,12396716473473078755344),(431,105565196689472),(432,1080978823225868432),(434,136903493329053),(440,102263104741439),(442,9335174021313602289812),(457,136354475016277),(465,871543943390394555002683662368),(466,8265096191713886347353),(469,1008916273667153945),(479,1121506819476488249),(494,1139532212229275676),(502,11275280424),(507,66498742336053757327966332),(510,285858029665092079856758399748787194435830288834756614),(517,1013428677709832349),(522,968391031631978653),(526,139100369035433),(528,2150175607069896720337866078683142),(539,1153061708514386064),(540,1008928926708973726),(541,1144037465621479582),(542,1144037465621446814),(543,1144036915530088606),(553,1139514620110077996),(558,1148554808674230453),(579,131954818097257),(582,109959283875945),(601,131949784834093),(608,9150580424255361155100),(610,9408960980014106779808),(611,2576145827663652890332513010057222),(612,792320314347832162433282539549),(614,139100771778741),(615,1121513418694000809),(618,76473745379908254762958892),(619,986392784616775837),(620,13503584177088541573166),(621,2596448044912322200128985705553952),(622,16108085422),(623,17047609518),(625,1153061708447334574),(626,316946806270231605805736132678),(632,1148550411768570033),(634,69952732866675862573834055676009324552),(635,21103786615272209641360240988515606534),(637,1139547610023657656),(638,120960776314949),(651,10201571352),(652,84630378541953475510697992),(660,9445854489603344892057),(685,9445872493005865459796),(694,1556537),(712,84628054292737532555853841),(713,316943179013053820014180933657),(725,25390246441303524050518020),(726,14352044320389790793794),(728,1787965337157812228),(729,215425143324316050159313223684),(731,105565196853312),(732,1153058408301502617),(733,3481897),(734,3547417),(735,1860057023371788350),(736,1582216129874555527191914881269764),(737,9924726655810712150020),(738,14351918195407746891782),(739,14462598659850004201478),(740,3481929),(741,756690502862282780),(742,3481959),(743,140754200232129),(744,3481969),(745,3514697),(746,3219733),(748,212949262507803467967247810566),(751,3449113),(752,314470925711887851907893633044),(753,583960435153251602786731150554450748448788),(754,693275741144415474181533311001),(755,3416349),(756,3547421),(759,3449129),(760,2531625),(762,3547433),(763,3186987),(764,3416365),(765,3547437),(766,3514711),(767,1785000614852978234564148115701768),(769,3383611),(770,10469416988),(771,14228357148),(777,3547457),(778,14499618272979467206722),(780,3252549),(781,117110606307485),(783,3449161),(784,1153058408905744568),(785,121510733250747),(787,9335169526511678734456),(788,131949516365865),(789,14610298737421724516418),(790,792320315454636805206386778153),(791,948300760404594719843676495904),(795,4685981958111478079561),(796,626464461110474757962564280365),(798,3383639),(799,314466089639638481471925583901),(801,1080956277935153192),(804,130306423758996),(806,628948803854358431068067528902),(809,3514721),(810,17114292378),(812,3416421),(813,3481957),(815,1860047126223708230),(817,3449191),(818,837764099160416317),(821,9408924951217289167008),(822,2150158272584468679683760567369732),(823,76775644946547018922795048),(826,911162558709686628011282538541),(827,89767464981835224367890480),(830,2576175533993502895218705243242521),(831,72543445284146994075148316),(832,3449209),(833,911162558709718157057434427433),(835,14094388903002306756670),(837,1139547610023395481),(838,140754601893951),(840,9372067508911399936200),(841,99136086609449551411879961),(843,1153060607593242781),(844,144294679154193265947890597661805279051782),(849,386269332112014665571836854288),(852,1144036915530088609),(855,9371774751291959394388),(870,1139547610023649464),(883,1474681),(885,89464606297072073175277604),(888,119860458913820),(900,792320315380993947398562054173),(905,9187469457733299503190),(916,138549740085288),(920,119860459044908),(935,16107864176),(945,1135012671696379957),(946,2292179711696774761222180664901661),(949,1135044009791594620),(954,16108085439),(956,76473708526965699136913471),(957,9334903784443023360044),(958,84628386370172851560062996),(961,9298280541963081678972),(973,2064505),(981,9298136362446528184406),(986,792320314347832162433081122845),(992,97025115144264106394845232),(994,835669),(995,9445872512797074759800),(996,9445872512799558041720),(998,1720445434923180094),(999,1139547059999383672),(1001,32156158419647349106226666402746739451501127868436),(1003,1153060607123480733),(1005,16107044917),(1007,9372085521659903320190),(1034,9335065932722917834780),(1044,16107118697),(1045,139104932552885),(1046,871548476862213607912668135453),(1047,1144051206965936168),(1048,1148557009912398008),(1049,3416373),(1050,1153060608667033781),(1051,1153060608667295957),(1052,262470492037476332790507159556),(1053,12617949205),(1054,3416405),(1055,900786452974854216),(1056,111225861386506744732852297),(1057,9445872513349313855516),(1058,13422362677),(1059,13423247432),(1060,21269757464107774800830190233114116104),(1061,1736825),(1062,1153058409979248809),(1063,12147957908),(1064,3383655),(1065,1153058409375244457),(1066,8191345281054069211292),(1067,140754200363189),(1068,117110337872025),(1069,14295670937),(1070,1153058408100200601),(1071,140754200207513),(1072,17248616520),(1073,3416445),(1074,3121473),(1075,2924865),(1076,1148554810351853737),(1077,871548477895258300936769241117),(1078,140200283316381),(1079,93392766444402401131790344),(1080,3137857),(1081,3449175),(1082,5152358512251300075353120095797417),(1083,1139540462392541341),(1084,84627943648315082530856985),(1085,2576106206327918440218564139098134),(1086,9445872512798752735352),(1087,1507391),(1088,3137895),(1089,792320314347832162432544219161),(1090,1507351),(1091,3383679),(1092,9445872512797007650936),(1093,871548476862227118711416299549),(1094,115759370103550851404333136),(1095,316951037621280720899744858153),(1096,1139514621720625180),(1097,75262421434023895944986652),(1098,2892097),(1099,97021019827457707991564320),(1100,1153060607123488925),(1101,314470926117851349313292787760),(1102,14362804376),(1103,16711590036),(1104,1085468676608737416),(1105,1153058408100200600),(1106,108505815185863076356096048),(1107,1153058408234655928),(1108,122610177507483),(1109,3137889),(1110,5152356036371221500087869749264553),(1111,140754200232117),(1112,117110941851805),(1113,833265447134494760),(1114,9482581286284998475860),(1115,9482437169997410730036),(1116,77380144799410671918325920),(1117,833258850064728128),(1118,977391630326628436),(1119,9335174025161087656089),(1120,2629917),(1121,106115221594285),(1122,11843079942089057009684),(1123,1153060609002537133),(1124,1139531116745236680),(1125,1121506820281933977),(1126,139101174431925),(1127,810733699196231739),(1128,101167217877149),(1129,106114617516182),(1130,9445881520547897548984),(1131,1139547609419489464),(1132,828761848849604761),(1133,1121528812662235320),(1134,140200686059670),(1135,12349350047),(1136,2596448042192239105996070062522400),(1137,117110136447129),(1138,14227898421),(1139,1736757),(1140,136904768684201),(1141,17114325136),(1142,1121515067961417897),(1143,139100570427565),(1144,140754468577477),(1145,5192853998051396058752934149816464),(1146,12349513789),(1147,140754467790941),(1148,139100369035412),(1149,12080291892),(1150,14228553780),(1151,1736884),(1152,16644735156),(1153,1135006073687121981),(1154,138552692867125),(1155,139652204839037),(1156,140200283406486),(1157,1139547610493231288),(1158,837768498280669245),(1159,14094172730220192997463),(1160,1139529467276206237),(1161,1153060607123529885),(1162,1116991674909138969),(1163,117110337872029),(1164,136901815607465),(1165,1153060607593193629),(1166,1153060607928737949),(1167,1153060607928795293),(1168,1153058409979486409),(1169,16643981365),(1170,14093889002891899494462),(1171,1153061707440644286),(1172,1148557008301646014),(1173,2596309379608474481973849087016980),(1174,1148557009912299708),(1175,1157562001888510052),(1176,828757450534666376),(1177,139100570427549),(1178,139100369002653),(1179,12617949353),(1180,12953575568),(1181,127555496910984),(1182,954866487243538584),(1183,10201538584),(1184,12617949241),(1185,38387453524891685003911241),(1186,139101174407337),(1187,139100368904340),(1188,14093889002891899527230),(1189,9482765981148183789652),(1190,138555109572728),(1191,111225344855152483302383633),(1192,115457101755155197662519358),(1193,132503030800542),(1194,77379554481081765521449168),(1195,1153060607593291957),(1196,10469974044),(1197,122607426191521),(1198,106115490078874),(1199,1139531116543770772),(1200,113643749955250746483474457),(1201,14429913241),(1202,2596309379608474481972200155119636),(1203,2629913),(1204,84929437183913447769112608),(1205,3732181264166080015189215277162516),(1206,2596448042192239065448278172811284),(1207,106114751766686),(1208,140754200305817),(1209,693273021061321334668216442900),(1210,693272114366956623696335413268),(1211,871548477452536442067221741593),(1212,1153058408234418329),(1213,1153060607660359837),(1214,17114267823),(1215,102762421346442267177754644),(1216,693275741587177865995402526740),(1218,136904768684213),(1219,17281748935912820717339926705188552712),(1220,139104932790465),(1221,131957033074761),(1222,792320313167227029267520135193),(1223,871543943390394556651951104032),(1224,279803768023152512159233417241),(1225,21269757464108379263739997547701469192),(1226,1157562001888608352),(1227,1139547611097112745),(1228,250093207523047756379608817689),(1231,2454451367926048846944040179204121),(1233,93089686439286747905204244),(1234,959370087072440477),(1235,959370087072440473),(1236,1153058408100274329),(1238,8265006135112823676953),(1239,106114751733918),(1240,77380661434357071566307372),(1241,1153058408905760952),(1242,1121520016703365304),(1243,1121528813467541688),(1244,6490680587497205353362951908958233),(1245,1153058409375523017),(1246,1228863),(1247,812120101421584147896101642248),(1248,1139532766214004890),(1249,990910129817329812),(1250,999917329072070854),(1251,1139547607070482589),(1252,21269432945554116374103402128552935432),(1253,136901949825174),(1254,136905372737737),(1255,732894659137843769623208861704),(1256,869298094323605652),(1257,2941225),(1258,1121499673456353428),(1259,1153060609002799309),(1260,89464679944441726964629529),(1261,12618009845614873600070),(1262,1116958682178224156),(1263,140754602934459),(1264,17114341560),(1265,911162558709718157058575507504),(1266,11274723368),(1267,9445881489759491457184),(1268,792320315454636805206386647065),(1269,94569274712101),(1270,1153060607123366045),(1271,109959283810345),(1273,92362533871653),(1274,139103053758677),(1275,7139725131523009220402489489694752),(1276,995415926924345531),(1277,1157564209166270528),(1278,94561557094437),(1279,1121515616576381081),(1280,111229993524735998929010736),(1281,9335007365585253367957),(1282,1080962877890625573),(1283,1085478023464353961),(1284,756688308402593845),(1285,12752068761),(1286,1153061707172241598),(1287,1139543210634739869),(1288,1022603762376659779316093870181),(1289,117659892261016),(1290,16644472952),(1291,140754468700221),(1292,14093884491596093202491),(1293,742796666782169733297973993489),(1294,732894658104826098746225098777),(1295,21269615559049534883946869228933939225),(1296,9445872508950931800237),(1297,1139543211641413805),(1299,3023177),(1300,14093889002892973367358),(1301,10201243672),(1302,2596462900193347027015595561713696),(1303,2596462900193347027015595561779248),(1304,314470925933212749247818432560),(1305,76472675527300427052908684),(1306,16711647413),(1307,1474645),(1308,12885598272),(1309,139104932503725),(1310,2810137),(1311,1008892082800304153),(1312,1153060607526346940),(1313,119860459110452),(1314,232759326963668701521337565204),(1315,10469679132),(1316,14093884482798926438459),(1317,9445872496856035664072),(1318,109962437927013),(1319,911162558709727164258098479149),(1320,11543420972),(1321,16107044949),(1322,119860459208768),(1323,140754200363201),(1324,84631817532119607540916232),(1325,316951037621289730848449871920),(1326,316951037621280721450104766512),(1327,16643981397),(1328,16644735096),(1329,792315780876008606474164371481),(1330,12953493677),(1331,16980123829),(1332,911162559226249510770317238320),(1333,14093889002892973367390),(1334,792315780876008606474164346905),(1335,138550545711189),(1336,136901344878615),(1337,16711589949),(1338,136902151151789),(1339,12349513749),(1340,16912449621),(1341,954864288220283032),(1342,16913170556),(1343,96718788228420167501291537),(1344,14093889002891697987643),(1345,140754468438173),(1346,119687825596956837415600194),(1347,11274985512),(1348,14093889002892973006895),(1349,119860459012136),(1350,12544182333624384331796),(1351,13577380161131920351280),(1352,1157565308946219104),(1353,12147916861),(1354,30076785518204285972091191675425521696),(1355,10330573028833030774791),(1356,138553096503420),(1357,108203546837467422882717769),(1358,864785694038827049),(1359,1139541005369638956),(1360,1139541012483276900),(1361,77078171598920197260378198),(1362,9335119974268373172288),(1363,732891937394493123879929782280),(1364,119860996178004),(1365,14228070484),(1366,96718751551107552183230505),(1368,792320012116377258776055971865),(1370,792320315233275868624284024861),(1371,17114341557),(1372,1134975283939319849),(1373,255041944922841808748360679444),(1374,116559507824680),(1375,6346436628220253446184),(1376,32040223973968166032490512),(1377,812120101089506725772310945817),(1378,66498742336044959624298537),(1379,14093889002892570378287),(1380,9150665995397396103233),(1381,9187564039927376715936),(1382,140754200363177),(1383,1139547610493493463),(1384,693321684310201666848174579720),(1385,76169226528721862144794676),(1386,9445872497405791477960),(1387,12147957910),(1388,77380144799408472895103136),(1389,990910679573168328),(1390,84631596171190723026296852),(1391,9445868009749081980980),(1392,140754200231993),(1393,1121499123700572329),(1395,1121528813467664583),(1396,1148554809278390456),(1397,1121518367436087494),(1398,3023169),(1399,97021019899522999416127536),(1400,1062191243502485005502205468704),(1401,837768495126552637),(1402,348491517696937058418797138045435510128672),(1403,1148557009912266936),(1404,16783288479585856710620094892066676758),(1405,1139547610023633084),(1406,89765140462371964467937312),(1407,1148557009912447166),(1408,316946806270213590855927250992),(1409,140754603081950),(1410,1153058409979502793),(1411,96721112518173455911616544),(1412,1153060608666935469),(1413,1153060609002479789),(1414,1139531116745236628),(1415,272378244514519280773090558020),(1417,9482747966750614061140),(1418,5131917625767301738456255799099424),(1419,1157562001888378944),(1420,871548477452536443167740338208),(1421,9445872500154570547400),(1422,1139513522411446420),(1423,948300457066335173413345624089),(1424,16711590038),(1425,141304358756536),(1426,12953542825),(1427,13208440776058035019846),(1429,1121514518205628585),(1430,16711589909),(1431,136903560339608),(1433,21103644591356310488466182758950109190),(1434,16711663797),(1435,1148557007496159389),(1436,140754200436905),(1437,1148554808472903833),(1438,1148554810352271544),(1439,316951037030921854098539528224),(1440,174245675325565214130391337595144587362312),(1441,1148554810351878313),(1442,455600624769283616101435744304),(1443,14362804249),(1444,136904835653801),(1445,139100973129909),(1446,1121517267924459668),(1447,1121523864994226360),(1448,12617949337),(1449,9445872508951267549357),(1450,119309360898197),(1451,871548477969045275582340005917),(1452,117110136479901),(1453,14362001461),(1454,9335065929424987324616),(1455,1135039056150536257),(1456,864783497632882741),(1457,117658147291287),(1458,14093884482798926438462),(1459,1008923978503487577),(1460,1008923970248548377),(1462,77682892871232035357130921),(1464,9372067508911399829557),(1465,136351522463864),(1467,1157562006384918640),(1468,16644472884),(1469,7822284277342989131801),(1470,9482747966750479515712),(1471,12080619572),(1472,1474685),(1473,1157562008532287552),(1474,1157562001888510016),(1475,1157562001754292288),(1476,864785694039244849),(1478,55615273684231053514563669),(1479,9482747944760381505580),(1481,9482747982143776850032),(1482,16912678936),(1484,17114292408),(1485,1153058407294869673),(1486,1139515171880214682),(1487,1153060608667246805),(1489,1134975283402481709),(1490,9187433411344698343468),(1491,14228103252),(1492,116561118273600),(1494,1148535565274251415),(1495,10200981528),(1496,12080840728),(1497,116560313163828),(1498,116560312967220),(1499,12953542840),(1500,136352327270453),(1502,116558433919000),(1503,77380587593315038190436396),(1504,1153060607593242805),(1505,98966247874584),(1506,97019543903250137147949076),(1508,114852565058374337016070204),(1509,1139547611097170093),(1510,136354073247864),(1511,999920078253678749),(1513,16912449589),(1515,9482743415871583944800),(1516,77380587462712848020643924),(1517,1148557009912176828),(1518,2596309379608474481973849086992409),(1519,131954817966121),(1520,16107503721),(1521,115461271021070776963416116),(1523,9335047913369357680668),(1524,1139547610023428253),(1526,900812292034994249),(1527,15033409632),(1528,16913268832),(1529,8855446054062535483441),(1530,8855247895676850700337),(1531,16912810024),(1532,12885925952),(1533,16912908412),(1535,1135043461646319725),(1537,15033172053),(1538,1134976933408153711),(1540,12617998399),(1541,139652204839013),(1542,3062960799375302653823828923457556),(1543,1024102),(1544,1139532766213791901),(1545,17046683773),(1546,16107151472),(1547,12885426229),(1548,12886376512),(1549,136902151209141),(1551,17047388286),(1552,9445881516151327760577),(1553,12618253041644019048518),(1554,102816485318810),(1555,6862999535716219199528),(1556,1117016417478811768),(1557,1157565307067269232),(1558,1153060607526142109),(1559,136905372795073),(1560,1139515171880018074),(1561,17114292374),(1562,1148557009375428796),(1563,1139547059998924920),(1564,864793393506000949),(1565,1148557009174143198),(1566,1139523418284466333),(1569,39881383549284934556411373321651183672),(1570,1116958682648125493),(1571,14429888665),(1572,1139528917520195737),(1573,96721112801902981483528224),(1574,1153061708313092311),(1575,1153058408301600921),(1578,7896071247040891789337),(1579,76473708761174326344384632),(1581,626472621138378246415778185260),(1583,11843381705806361141307),(1586,792320315233275876870889742368),(1589,16913170516),(1591,344406965225682645189204566764525659168800),(1592,9298023806544730660925),(1593,810740300024127545),(1595,628950013665657792779689361581),(1596,11843386222601269084216),(1603,14228553849),(1608,9335137999113988505652),(1612,628950013665657792779689238685),(1613,1540282755513507847),(1615,2454429082889721525771291916050461),(1617,15237582615368918638654),(1618,138551350992960),(1621,138555109081173)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2287717,get4 s2287717 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2287717 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26f2269cc770e7d 0x12f429e45af810e 0x191e116809c8b6b 0x2caa4c1c2850516) (w 0x10a4263499b8416 0x3245078730933b 0x3260178c310e7a 0x1bda398c49b11d1)) (q (w 0x6ae126824b0356 0x221c19183fd0891 0xff630886530c12 0x152a2adc26b0ab5) (w 0x2a92474c549133a 0x2f2c29b872b0c72 0x18e611b878f0a72 0x1e4a0c0c18108cd))) (q (q (w 0x126c4dd44678a12 0xccc1f2831c933b 0x26861328b9d0a72 0x2cd20e9c20103a5) (w 0x9940eb49ab850a 0x27c60fe84cc937b 0x289620c84b70a75 0x1b12557c0191455)) (q (w 0x140c39f46c5899a 0x2b962818a609567 0x1712588c1970365 0x18cc3188615158e) (w 0x304462b4ac786aa 0x2cc655085369653 0x23a617a88e9158d 0x94416288c101ad)))) (q (q (q (w 0x2a3416988e89183 0x2a5c3e680ab06ce 0x221c41e85df074e 0x2cc304860b0c1a) (w 0x2cfa059c3a7089a 0x2aa226c56b0852 0x18442ef8653009e 0x28d4572404f8c1a)) (q (w 0x113405947cd91fe 0x194c08d83a70ad6 0x13e3da804f0c22 0x1bfa059c34d0b25) (w 0x15ac027444d8a06 0xfcc037811b074e 0x113413d8ab306e2 0x2282027c27d04ca))) (q (q (w 0x79453d444d81f2 0x9f45578019009e 0x227a027c8ff0f9a 0x1f3413e804f0106) (w 0x1c62027c8ff0032 0x13c1c94593926e 0x1f3651d87368727 0x28d2450cbc50585)) (q (w 0x23fc1c986f704fa 0x131c40148e9809e 0x30c013802b092a 0x230405f80d910ae) (w 0xfdc2a483eb0a62 0x221c358879d0a56 0xaec30585e70c12 0x43438c819704a2))))) (q (q (q (q (w 0x1ac651a82650ee2 0x15a442b84951005 0x25d43d886b10ab2 0x65c15d860d0bbe) (w 0x1bc08687cd04a2 0x2d2c04e46b18e32 0x2723b8c2850516 0x9440ce8a311056)) (q (w 0x265c39b88011006 0x28b2358c6b1083a 0x20042b4819d04a2 0x265c47788030e6e) (w 0x1ac40f281f30e32 0xe4c474810d0ee2 0x6455788ff009e 0xe4e28486dc809f))) (q (q (w 0x208a358c4ff0e41 0x13fc36d479d8a06 0x23a60fe81da8f9b 0x15b24bac1f71955) (w 0x4ac3834a7b850a 0x4ae08e81f30eb6 0x29e2003c0070bb1 0xd8c02785d98a12)) (q (w 0x2b42027c53f0566 0x1b0a546c60d0bbe 0x7d436d412b8256 0x7dc4114aaf83e6) (w 0x23a43914ab38dba 0x2b1e20e86c091d3 0x1cfa455c8ab1631 0x2dae3908ad1883a)))) (q (q (q (w 0x1b0c09581f70eb9 0x1bc1f988c08257 0x82c43f48c18236 0xc5e132831696df) (w 0x2dd60f381f50eb9 0x2dd65ba8c730e41 0x3e45c5c95302b1 0x2e5e28488109723)) (q (w 0xf640f284fb0bb1 0x190a5d0c04f1456 0x190e2958bff03ea 0x2e862818ba114bd) (w 0x127a572c36315c9 0x2eae29285230b42 0x22725ddc19d149d 0x15a440f4bc59366))) (q (q (w 0x165c5e24bc78ac2 0x79404b804f0bb2 0x25d45d04bd19742 0x7945c8497597a2) (w 0x2e460f987210932 0x28b224cc4991715 0x28b62b4828b047a 0x25c0f283631405)) (q (w 0x1d744ba81e503aa 0x2e840fb8bd103d2 0x28be0d08a2e92eb 0x2e2e43c89670201) (w 0x2e86100850b0e0d 0x1be25e8c20d0d85 0x2f5639c835186a2 0x148a053c5df014d)))))) (q (q (q (q (q (w 0x29c3064be5841a 0xf54573801e814f 0xb941958aca803f 0x26dc184830d016a) (w 0x2d61ad83d5092a 0x1e0a172c5a112e1 0xc2628984410f56 0x17642cb89711455)) (q (w 0x1004521430d809e 0x1e0e20886968657 0xcae29c83330655 0x165c11b824d1085) (w 0x210e13f853a8f57 0xccc4b8c4010639 0x2fae1328acb8a72 0x165c5fec49f10ad))) (q (q (w 0x104434b83f697ff 0x14ac1b18b8b0dca 0x8dc1954b8b812e 0x1d6c2b48b8b0657) (w 0x14ea5c5cbff0b2e 0x14e229dc40d097a 0x199429d8815902a 0x2e2c0274c01846e)) (q (w 0x17625c5c30d0bb2 0x2e2c3a5804f17fe 0x21e40cb89689717 0x9ec37c8739021a) (w 0x165c2868acb04fa 0x165c5f5809d0516 0x8dc5f48c0092d3 0x2744b48bff847a)))) (q (q (q (w 0xd8c47f859717d6 0x25a602785d912ea 0x804291838f12d5 0x1cb4086806f032e) (w 0x165c13e827b0dda 0x8ec5df496b946a 0x2fac04e896b046e 0x25d45c589690e96)) (q (w 0xc3402785d90b2e 0x1bf416a86fa861b 0xc36288830c92d3 0x12fa4b5c26511fd) (w 0x25ac5654b8b82ca 0xb543ac496b8b2e 0x16e436b4acb8eb6 0xb542dc86d8977f))) (q (q (w 0xd8c4b54bbf977e 0xf545df8aca97d7 0x165c5ff809d0b2e 0x25d45f58511013a) (w 0x2efe2ec804f061a 0x2efc00f8ae70169 0x13c18683d506c6 0x202c16a880c816b)) (q (w 0x13ee10084fa95cf 0x13c1ea89751596 0xd8c4b5809d17fe 0xc3405a8097003e) (w 0x14442ec804f0b2e 0x14e42008a8a816b 0x12fa186c2690a76 0x2a6a29dc5370666))))) (q (q (q (q (w 0x2c82440ca291102 0x9f45f4496b810e 0x2d605a8a86977f 0x1c144f5819d17b9) (w 0x2fa63c1830d0dc2 0x1c045f5c5070df1 0x301e60a881e97ff 0x2062608c3d50e61)) (q (w 0x1b0a60ec8871432 0x2282618c221042e 0x28c261fc10d00de 0x1ce45c4809d0476) (w 0x85c159841d099a 0x14342ec80b512ea 0x31062888756899b 0x2032266c50d099a))) (q (q (w 0x143440584cd1672 0x2d402785d90b2e 0x133611f82d4816b 0x752468c1fd11a1) (w 0x1bc0524c5183fa 0x2b1c3614c53821a 0x23be0ff88ee958f 0x1dea62bc73f0eba)) (q (w 0xcc4171477b84ca 0x2fb61798bec8663 0xe9262cc2b318e1 0x9840b843a58882) (w 0x64e067819282e3 0x30f214dc3d30535 0x15843b54c3d84fe 0x2be0f380ae8ed7)))) (q (q (q (w 0x156a31fc28b0c7d 0x15dc384455b8fae 0x1f1e13f87c68e13 0x2f7262ec59b0f91) (w 0x15ec26d4bdd849a 0x2596125896489b7 0x32243ac3bb10e9 0x15fc06f40c984d6)) (q (w 0x26c62c189b081bf 0x2ca22aec55d1689 0xe6c5a04b2984d6 0x64e15981929683) (w 0x136a5a2c1e917b9 0x79c4b244db83ea 0x37e1d880de83cf 0x1b8a4b2c56b1681))) (q (q (w 0x8ca5a0c26b04d2 0x9c41d80d5017a 0xe8a06ac2650222 0xfcc08a82c1112a) (w 0x8ce05a8a5e8223 0x28a440b4bdd8a06 0x3022630c609110e 0x7f40ee4c6384ca)) (q (w 0x7cc0f4870683bb 0x40455f82c498cf 0x1840034c69821a 0x15041bd400781ce) (w 0x24234406188ca 0x311c3f940098016 0x39e23d883e8017 0x1584258887f14b5))))))) (q (q (q (q (q (q (w 0x168431044698996 0x65c23c84688a83 0x6842ae87e4907f 0x30522aec07d0fd2) (w 0x9840e9487f907e 0x3056283880f0e72 0x190a623c89f1039 0x6842668a5b113e)) (q (w 0x2741458c470996 0x53c5f0887f182a 0x8cc28b855d0ac2 0x157642c87ea899b) (w 0x145c00c84cd05ca 0xb96119853f0566 0x21643f344cd8dae 0xb9626682e50466))) (q (q (w 0x1b22266c3cb09f5 0xeec1e786d10c6e 0x45451686c48c87 0x68432189110d7a) (w 0x228a321c4cd0da6 0x1b5c32186d90b2a 0xb9436786db0dba 0x21643f646438466)) (q (w 0x14fc15980190d16 0x157432182e50466 0x1b42172c2330c86 0x1b4c43a86d70c6e) (w 0x1b744cb84cd0db2 0x1afc26786c90a2e 0x8cc29f86cf0db6 0x21645d3451785ca)))) (q (q (q (w 0x2b22aec2330a2e 0xd1429f87ed0d16 0x145c11982b30aba 0x1fac4718720815b) (w 0x8cc1728517015a 0xb9613d8bca815b 0x118c0aa82f509d5 0x183c32c85ef0ba2)) (q (w 0x12b40a2860b0c1a 0x6bc433846285eb 0x145e2428145095a 0x2c342cd8627106d) (w 0x8040ff86da8abb 0x3b404a40ad815a 0x1b160568bb08c87 0x8ce05682330ea1))) (q (q (w 0xacc00c868b1209 0x8cc05a820d0a7e 0x165c42f42338d8a 0x64283875f0d17) (w 0x1b5e3ab853f0566 0x2b436282330a16 0x8cc28786d690cf 0x204236bc0ad0d8a)) (q (w 0xacc00c88670d16 0x1b5c36282330a7e 0x10242cd8ad48033 0x1a2e287875c8467) (w 0x644078019015a 0x2b628388228033 0x1fb2362c0b518d5 0x9545ea46d78a0e))))) (q (q (q (q (w 0x2d43a8486784a6 0xec41cf87f090ff 0x241610089a49147 0x2eaa326c3bb0c99) (w 0x80444e4a5b8796 0x2eaa60ac09717ab 0x4025d5c14f0402 0x8042a0880d014e)) (q (w 0xf2c2054c4783e6 0xe7c2b08c470df2 0x1ecc00c80150fe6 0x1ce44358350988f) (w 0x27242ef81970c9e 0xa144e580870152 0x1ffc08d84250cfa 0x1fcc1cf8561188e))) (q (q (w 0x1ecc00c801503e6 0x2e24234435190ce 0x284a234c2b30e72 0xd4438d864f812e) (w 0x77a1a8c0190d8a 0x177c44f80650a32 0x203408681010c1a 0x29cc20585410df2)) (q (w 0x7cc1dd82010d22 0x6429f87b3002a 0x146636283510ac2 0x2b8c158803d060d) (w 0xdac23481db1262 0xe2c575809308a2 0x11ac5a4880b101a 0x22b45a788a70a82)))) (q (q (q (w 0xeec28c871b042e 0xacc283875706a2 0x1b1400c80970a7e 0x53c52d86c4860f) (w 0xd46183875f0402 0x2cd4142896b10f5 0x2122234c01903e6 0x11a43fd4519832e)) (q (w 0x8041a8880711ea 0x621a8c3070ebe 0xd4439184698c9e 0x1d021a8c3070ebe) (w 0xb045dd818d02e6 0x1a8434e86130ba2 0xcc4171854d065e 0x11440ed836b050a))) (q (q (w 0x206457584cb083e 0x29cc5d587231692 0x11ac40f8701021a 0x261445383090816) (w 0x204429f82010d22 0xd441dd876b06ee 0x1b1400c83070ebe 0x1b446282be860f)) (q (w 0x326a184c1e9021a 0x621a8ca97147a 0xc1a228c20b168e 0xc1e1838bd30a16) (w 0x1ec4451839b0f5d 0x308c0f1454d9146 0x18f442884650a8a 0xd5a2a2c28505d2)))))) (q (q (q (q (q (w 0x29621abc5c50c62 0xbec16c8357022e 0x15142ed861d05f2 0xe7c00a848b03e6) (w 0xa34147828505d2 0xa3e1988372851b 0x1462183c307033d 0x7f448b4331828a)) (q (w 0x188405a8b7a86af 0x1dc409587550b2e 0x25c15981e503d2 0x1e0c08686e48a33) (w 0x122c00a85970662 0x151638387570eaa 0x165c2b0c3cb1635 0x122c00a83308c63))) (q (q (w 0x2d1233ec7070eae 0x27cc38d86f9032e 0x46c33e476b8a1e 0xa14021876b0a8a) (w 0x1bb22a2c7710a32 0x65c4fe8043168a 0xa142a2870f0e96 0x78a2a2c1650ee2)) (q (w 0x8be117876b96c6 0x2bea3c1c0970ef6 0x1cd43f8886784d2 0x21ee31886f690d7) (w 0x1c6438285970619 0x1ffc4338738861b 0x37c1a148678a1e 0x1fcc39c842504d2)))) (q (q (q (w 0x23fc433850f0e36 0x6845a247838f06 0x9a45e586ed0f6e 0x1ecc39681470086) (w 0x15143c1870f0e96 0x8ba021c2850ee2 0x15161428097046e 0x1a9c3a9828d0eb1)) (q (w 0x1e0e38387570e9a 0x1be4377828d0df5 0xe7c1a885ff00da 0x1c62146c01516b6) (w 0x1f5c14683518ac2 0x150c28c89f311fe 0x15643b887830572 0x1514021856b0ad2))) (q (q (w 0x27f41348342851b 0xe7c03685ff028e 0x5447f886b10f6 0x1e0c146830d0192) (w 0x15a42b58519050a 0x151402187710572 0x1eb42b087b08193 0x15642b580b50192)) (q (w 0x1d42021c5450086 0x1df2064c8e717ba 0x172c2ef87ff00da 0xb14424860d028e) (w 0x2c6a146c015147e 0x68414642b98b2e 0xae4348428d97da 0x32429f82b98776))))) (q (q (q (q (w 0x10e5b780430ee2 0x1b32186cb390fd1 0x52c5a243438416 0x82c43a414b833a) (w 0x150e03681e68a33 0x6414580430139 0x239c3a84043860e 0x20ac2b0c0b50a8b)) (q (w 0x319c33e877a8b97 0xa344f246ef846e 0x8dc1358a3f0dde 0x27dc3aa46fb98ce) (w 0x72414647838ea6 0x177c32980ab0f06 0xb0c4c9860d0c22 0x6845f68c67147e))) (q (q (w 0x46c17841c9802a 0xa363a98755084a 0x51c27a816b0ffd 0x68416189930c1a) (w 0x46c04844f5802a 0x14f4251828d09ea 0x2fb463381c9082e 0x2c64651864a8393)) (q (w 0x1c5c38c84250236 0x1d6a0e4c6fb0392 0x15640e484f58fb6 0x264c00883fc8df7) (w 0x109408d8883168a 0x1ec45ef81a1028e 0x1aac3d987af0f6e 0x1c3c3a587a90f2e)))) (q (q (q (w 0xd8c29585590df6 0x20ac318854d18ce 0x93418443fd8b96 0x28143ad86fd0d57) (w 0x15a440141c98392 0x51c35546fb8ad6 0x1c3c3a587b30dda 0xff43eb86fb0392)) (q (w 0x172c41586310a9a 0x14e42018a428393 0x1bbe377833307fb 0x17bc37c8b111681) (w 0xafc4fe860d0612 0xc2600a823704d2 0x2f2c4fe86ab0681 0xd8c2ad83090a72))) (q (q (w 0x319c37789e50b2a 0x16541b1855b147e 0x172c41586310392 0x17fe03685fe8613) (w 0x1bdc0d58015028e 0x15ac38c87550ffe 0x28fc2a68c670612 0x7242ca83630ab6)) (q (w 0x6ae2e5882b0c62 0x1bb40a3856b0d55 0x1c3c3a587b30f62 0x7242ca855b0356) (w 0x172c1b1882b0c62 0xcc451d87328357 0x1f94379810d047a 0x122c5df871503e6)))))))) (q (q (q (q (q (q (q (w 0x2d438a87e5002a 0xc2605a87e88393 0x6ce0cb8afd0365 0x6cc0868bbf0de5) (w 0x5417287330476 0x2d438a87e503e6 0x7260e485690612 0x2592184c0b50f59)) (q (w 0x1f8c0f9801512d6 0x172e05a87150fc2 0x172a318c0b50fc5 0xd820e4c3090392) (w 0x115c1ba832900b6 0x2ac20f806508b2 0x183444385df0a96 0xf2c2cb82c30c12))) (q (q (w 0xd6417143618812 0x107c032845706ea 0x221c2ef854b0156 0xf2c2cb86090c1a) (w 0x9ec51045cb8812 0x1bbe26681c88d57 0x29e0f980a70585 0x2fcc3fb863f0df9)) (q (w 0x2a3416147838342 0x7cc37d8a3f0f06 0x9f44824783802a 0x15340e487830f2f) (w 0x46c45547838dde 0x1c7c38c84251492 0x153437d87830e2e 0xda40e947838dde)))) (q (q (q (w 0x804291827b0d56 0x18fc39a48678b2a 0x65c43387370dc6 0x28fc0f98201014e) (w 0x2262053c0150a9a 0x1cda371c59504fa 0x1bdc11e81b305ca 0x28fc053856b0ffe)) (q (w 0x29e0f980150dc6 0x276c1c084d10d31 0x1c7452682e91286 0xd3c11d82c10322) (w 0x1aac22583230e0a 0xfac30985fd0ca6 0x292459f86a10d3e 0x1c6408d856b084a))) (q (q (w 0x1c44352870d0e2e 0x1e0c2ca80a70e36 0x29e0e486ef0a9a 0x1bb20c8c27d1349) (w 0x13343d8863f0f2e 0x29c38787af03e6 0x143c3a940a78392 0x285c15e41c98fe6)) (q (w 0x107c2a586a10c26 0x6841b080ff08b2 0x13d420483cb0b2e 0x15a427a42e598ce) (w 0x23fc0e4839f05ca 0x29c02280a7002a 0x29244e787fe85cb 0x182430688870bde))))) (q (q (q (q (w 0x5414681a1155a 0x287a146c6fb0392 0x1c64613834d084a 0x1bec27a828d0e2e) (w 0x319c0d582e50a9a 0x285c15f428d814e 0xb9620485950b96 0x210a1a7c4d50dc9)) (q (w 0x18142878739153e 0x1a84309862d069e 0x43422c841f0a96 0x7241cf82e501fe) (w 0x319c47f83cb0812 0xa342ca84e1014e 0x2d4c14042e5802a 0x285c29c81b308a6))) (q (q (w 0xd8620482b30eae 0x2c34266c8f10639 0xdd61e5859506ea 0x176c31e885100c1) (w 0xba41ba80650156 0xd84287880b08fe 0x7241cf80150b2a 0x2b6a030c0b50a8a)) (q (w 0x102403080ff15b2 0x6ac17285450796 0x165405380b518ce 0x8ec33e4061851a) (w 0x1d4c3aa863f069e 0x29243ff42e598ce 0x1824443850f0fe6 0x36e63382e501b6)))) (q (q (q (w 0x138406d811b0171 0x36c2b580b881b7 0x18614680a700c2 0x36e2ca844106a1) (w 0x1c64172cb1f1491 0x1c5c38a8c2701b6 0x319c0d5828d00c2 0x29c42380a7016a)) (q (w 0xc1c00c81ab013a 0x1e5c37e40618086 0x29e3fb88030c7e 0x2b3a06dcbdd0f59) (w 0x6ae0308307093e 0x10a4211894f098d 0x70416c84610ba2 0x2644307899305e2))) (q (q (w 0x220c08d83b1069a 0x1f9435687990fc6 0x540f98bdd0342 0x1bec5ef80db0e9e) (w 0xc1c0d5853f0572 0x6ae00c80610086 0xc1c03082010d99 0x70458d88fe8383)) (q (w 0x6ac2ca80610782 0x9440d941c1860e 0x156c39983dd0236 0x540f987e50fc6) (w 0x99429c8bcb016a 0xcc4399428d8b2a 0x6ca15cc23704f6 0x2f2c39942d98476)))))) (q (q (q (q (q (w 0x122c08d82b905b2 0x7cc05a87e50fc6 0x18c215cc309002a 0xa3404e82b90ad6) (w 0x10c18380190612 0x229a146c1c10356 0x18414682b98402 0x6ae18381ab0b2a)) (q (w 0x322146c50d0fc5 0x14fc0e086910356 0x2c6c38a40c980c2 0x6ae2cb83c1016a) (w 0x7060f2849f169d 0xb9c1f584fd05ed 0x187c3298385131e 0x287c3068611083e))) (q (q (w 0x2fb41a681c1131a 0x1c641d8811b0e3e 0x2444370823d0e1e 0x165415c41c18776) (w 0x1c54415809d0382 0x6ac38c856b016a 0x64183804300c2 0x2dc438341c18192)) (q (w 0x14fc06481ab0382 0x2202030c061060e 0x1f9c18680c98ad2 0xc2405a87e10fca) (w 0x10c18385971366 0x13a20d5c061042e 0x174458c884109ee 0x28a434f869d0ca6)))) (q (q (q (w 0x1f9c241834d0996 0x1f8c3f4811b0762 0x2d43f286ad0f32 0x6ac4cb80db0df6) (w 0x18402183070032 0xda429c40438ac2 0x6ae1328b1d01b7 0xacc0f4812b1359)) (q (w 0x25c597412b812e 0xc2622880608383 0x1fd455888711431 0xd3450f434f8fe2) (w 0xc241a1851886a3 0xc1c29f80610086 0x2292030ca610087 0x68440b8a9b0996))) (q (q (w 0x14f440e85590946 0x1fe41328c5d0a72 0x203c3dc87210916 0xc1c02180610812) (w 0xc26021880f0d16 0x1fe440e80c9102d 0xa2c021880f0f72 0x6ca064c309013a)) (q (w 0x9f439f86ff021a 0x8dc00a81f30d56 0x3242cd8c5d0d16 0x1024184809d0516) (w 0x1ee400c8721101e 0x326183804300c2 0x1943ae877903ad 0xc1c2f080df05e2))))) (q (q (q (q (w 0x10c39081f30f72 0x37e2b580190236 0x25c142876b1739 0x264a178c3070032) (w 0x316c184c197028a 0x540f9852b05e2 0x37c2b5880f0916 0x1ee41cf8061084a)) (q (w 0x6408d87f918de 0x1c840648805060e 0x130426940df8086 0x274145863f05b2) (w 0x14ac1598c6f01be 0x540f9880f0ff2 0x1841b187b90e42 0x201408d83070a7e))) (q (q (w 0x1a2c00c80430192 0x1a2c2348043101e 0x28b2064c043101e 0xa2c17240df833a) (w 0x15c119849c85cb 0x1c844ba87eb076e 0x6404b81e503e6 0x8ce18380c90086)) (q (w 0x1de400c8c611319 0x9f437f8265013a 0x13e2178c043060e 0x115c02c841f0d0e) (w 0x20742cd8ad911e6 0xdac194832f05e2 0x18420483b716ba 0x8cc4c68609110e)))) (q (q (q (w 0x32400c80970566 0x1bfc132809d0ef2 0x166021830704fa 0x752030c01505b1) (w 0x1c8404b81fd1406 0x434407823300c2 0x9ec39f827d0dfe 0xc1c3bc8265013a)) (q (w 0xb6602180190f72 0xf40de84df09f1 0xdac1ac832f11e6 0xb6420483b716ba) (w 0x203c11980610e42 0x1ee404b853f0566 0x99404e87790192 0x1bfc086827b0e7e))) (q (q (w 0x156400c830704fa 0x10c02c8569103a 0x2d74197853c80b3 0x3241db840906d6) (w 0x1641838bdd0fd6 0x8422640598086 0x15c158849d007a 0x1c842b681df0126)) (q (w 0x14fc15981e503e6 0x3240218019012e 0x2b72010c30704ca 0x177c0fe81d500ca) (w 0x1ed4030860d0e42 0x15ac08d880f0042 0x1ee402c88050762 0x99404e87790032))))))) (q (q (q (q (q (q (w 0x9f437f827b0e7e 0x1faa010c043060e 0x13e0218059009e 0x222407b8b290b51) (w 0x27437f84c1173a 0xc2411d8251050a 0x15e29582b30662 0x1cfc064c7cf18ed)) (q (w 0x541b1848b00ae 0x15ac4a087210f72 0x8402788050236 0x64183804300b2) (w 0x10c40782b30a7e 0x10c50a8021126e 0x26dc10b801e8043 0x21fc27d86c48087))) (q (q (w 0x2fda027c02107aa 0x6404b81f3077e 0x20fc40540578042 0x166283871b0402) (w 0x1c8c2428c051775 0x183c2e880591022 0x2f1c02b819d058a 0x6404b80210086)) (q (w 0x10c60380211822 0x16600c80970042 0xc5c07bc5070e71 0x8dc00c810d00b2) (w 0x141c380405984c2 0x98c02c8bfe837b 0x594205828280b3 0x16401083d50566)))) (q (q (q (w 0x221c50c8c0e8467 0xb6600c89e90c12 0x141c39c82790df1 0x307430442d985b2) (w 0x1d0413c870113d2 0x10c02b8bc705b2 0x27400c80970042 0x10c603823300b2)) (q (w 0xd2400c80970042 0x2afc5184043809e 0xf5427d404f85aa 0x31a202bc0210086) (w 0x1dec3728bbb15da 0x2b2c04e826904d6 0x8dc00c8c670e0e 0x11b4608856909c2))) (q (q (w 0x15c3ac87570996 0x1d6a021c0210086 0x8402b8043139a 0x181202bc2a90087) (w 0x27ac02cc1a1168a 0x8dc134826b17d2 0x202a119c56903d2 0xb6602782d58a1e)) (q (w 0x2b9c0a38b4512d1 0x15a427081e90342 0x27416c827f13ca 0x10c0f482370466) (w 0x304402b85970032 0x7c3ed40578042 0x840218019012e 0x10e0108c1100ae))))) (q (q (q (q (w 0x125436283cf1309 0x14fc02182b30b4e 0x1d7a02bcb810042 0x169c24a8057130a) (w 0x10c36283cf0566 0x22ba02bc53f0042 0x1b140108233879e 0x15c56f80571702)) (q (w 0x15e01086c5079e 0x15e02b8bd30a16 0x1f8216cc0b50e29 0x99404e82e5016a) (w 0x640f98057046e 0xb642b080430c62 0xc1e0ce871e85e3 0x46c46d8705162a))) (q (q (w 0x319c62a871904f6 0x6415981e503e6 0xbc402b80430042 0xd3c17288008613) (w 0x27424a80a7009e 0x99413d89850ee2 0x15c02182370032 0xc2401082f1079e)) (q (w 0x29e02180b8809f 0x1d6c4a88a691665 0x11ac24a8759009a 0x1d24353874d0ad6) (w 0x1360cb8145084a 0x12b4534866d08c5 0x147c2ca875b090a 0x1ac4168323009a)))) (q (q (q (w 0x177c2f785d10ca6 0x183c30888870cb2 0xb14304860b0c1a 0x1dec3728145032e) (w 0xe6c212809d04d6 0x1d5c3a6874905ca 0x8dc17987070ea6 0x46c184836300ae)) (q (w 0x13c053856b0032 0x13601082f1079e 0x16439e85430df9 0x166134826b13d6) (w 0x16404e82e50391 0x15ac00c811b046e 0x15c24a806b93ca 0x8402780a70612))) (q (q (w 0x165403541c9809a 0x29c02681c90a3e 0xbc41e78057009e 0x272026c3090042) (w 0x2f7413287e105ca 0x1cc41e786310ac2 0xefc02b8043046e 0x8400c8097009a)) (q (w 0x12546218800809b 0x7345a68ac4809f 0x26ec29285590a62 0x8dc38c81f3009e) (w 0x8402683c50a56 0x25c02b8265013a 0x1c72027c0430032 0x1c14370871f01be)))))) (q (q (q (q (q (w 0x2ac42df860880d7 0x2bac20f806b03e6 0x14c41fb836b0602 0x8dc4c288af092a) (w 0x8402683c50a56 0x25c13e8a3f04f6 0x27414580430032 0x13c2b5805704ca)) (q (w 0x1ae2ca8920809f 0x2eea053c04f014d 0x29b457681c98996 0x1d5c3bd87590eb6) (w 0x1c7a178c56b046e 0x1c14370871b0296 0x9ac5f082f100b2 0x6408d812b04d2))) (q (q (w 0xb543ac40598ad6 0x18244438a1905e3 0x27414584f51562 0x64095823700b2) (w 0x2d42a2806b014e 0x8402b804f0086 0x8402683c50e62 0x2e04026ca350087)) (q (w 0x13c0268bfa809f 0x93c5698af2809f 0x166170831c80af 0x2f9c29c40a786d6) (w 0x51c2b481a1168a 0x2d443f87e90fca 0x165c57d82d9115e 0x25c22083d5003e)))) (q (q (q (w 0x13c02180210032 0x2d62ca8b04803f 0x272095c04d0ac1 0x25c142828b045e) (w 0x28a43fa422f8032 0x220c304888716ca 0x2e427a80190342 0x10c11780450df6)) (q (w 0x13c095806b009a 0x3d2117c01f0042 0x12fa127c081161a 0x105c20a853d005e) (w 0xb545f1424f849e 0x220c30488871432 0x93c04e84f50342 0x25c4c1804d0172))) (q (q (w 0x1bec09583cf0086 0x84027822f016a 0x28a2026c019003e 0x260c127809d0c5e) (w 0x1bec0108019012e 0x46c51a8c670e0e 0x13438c871d0e3e 0xf3c00f80430032)) (q (w 0x8bc010804f016a 0x266c228801f8256 0x1faa00fc021003e 0x63450340438a12) (w 0x13e00f80ac809b 0x203a056c40b0dfd 0x2982027c01f009e 0x14cc4aa412b803e))))) (q (q (q (q (w 0x191a117c59b0c4e 0x7c142828b0ef2 0x99429e424f809e 0x7c50c881685ab) (w 0x93c1618609110e 0xb6600c810d0ad2 0x24dc39084fd0a2d 0x272184c80f04ca)) (q (w 0xf24204830905b2 0x93c010804f0256 0x205a16cc569003e 0x128c24284e70996) (w 0x9ec20e853d0e42 0x183c2e882d90e7e 0x102400c810d0586 0x93c2b4804f0256))) (q (q (w 0x2daa127c01f101e 0x205a16cc1a1033a 0xc26132809d145a 0x7c16c824f1282) (w 0x93e0278019021a 0x1a2a194c0811619 0x93e00f880f049e 0x73413282b103b1)) (q (w 0x254027853f0566 0xf43458019012e 0x23cc22b822f01e2 0xd6c62e88371172) (w 0x93c40e855d0b36 0x25c15984090792 0x203c027812b0042 0x3c600c80cf003e)))) (q (q (q (w 0x9941608c5f0139 0x15ac027801f0ef2 0x1cfc13d887c845f 0x640868308849f) (w 0x7c40e804f05b2 0x17440e488168563 0x29b4390860f090a 0x9441588941126e)) (q (w 0x201440e856b0032 0xacc2d4824f003e 0x13c095801f0a7e 0x1c84026822e8393) (w 0x4340f281f31282 0xee43fc82510032 0x13600f812b0042 0x128c0b384a10a8d))) (q (q (w 0xfac31982d50c2a 0x2d5c191844906aa 0x17e432980d50896 0x182c30888870bce) (w 0x65c0a282c50c12 0x27413289370e42 0x1fe4212804d0c7e 0x84179838f0772)) (q (w 0x4ac00f87d50f46 0x15ac00c810d009e 0x62026c25109c2 0x35600f80211722) (w 0x8be1b582e11799 0x32c4e0824f8f9e 0x152c20f83890126 0x182417288870ff2))))))))) (q (q (q (q (q (q (q (q (w 0x1de413282bf013a 0x13c09580210032 0xac600f88050ad6 0xb5c40b847308c5) (w 0x1c8429e84a306d6 0x182c32c87cf126e 0x1c840cb8145058a 0x13406a82b1126e)) (q (w 0x33c027812b04a2 0x20142b58019021a 0x322026c1c9003e 0xacc026873f04f6) (w 0x7c027812b0a7e 0x7c40780f10d16 0x4ac1e480ad009b 0x2702056c021003e))) (q (q (w 0x1a2a064c0bd083e 0x2b600f880f015a 0x7c027827d0d15 0x2f3c1dc843c81ab) (w 0xb542d48627161a 0x31e03f87d7018e 0xb943fc83b91221 0x2504063809d0476)) (q (w 0x8400c853f0566 0x14ac09583630982 0x2b406a8805009e 0x7c407804d0dfe) (w 0x6600f880f0d16 0x2b400c8c990e7d 0xacc02686ff0982 0xd8c295801f0a7e)))) (q (q (q (w 0x1e6c00cc04f0256 0x8625b831c803f 0x2aaa026c5010031 0x1d7a027c01917ba) (w 0x1262056c255049a 0x162c49340c783fa 0x16444b38a7e81ab 0x4ae131822c81e3)) (q (w 0x8d40e4c3e71151 0x7cc4dc42b18aaa 0x15541c188ae85ab 0x2cd441242e19396) (w 0xc261008ae885cb 0x154a191c0871865 0x82c4be434389ba 0x25c03a8c66869f))) (q (q (w 0xccc4b88c3486ab 0x1d4c3fb876f04ca 0xd8661589270ff6 0x155419984350639) (w 0xdd6403858304ca 0x106a1dfc2650665 0x2f321eec435007e 0xdd42be8823077e)) (q (w 0xefe2ac8555086a 0xefc3ae857d0ea9 0xccc4fc831c877f 0x1dbc2c18265186a) (w 0xf72205c7fb0ea6 0x9942aa85390666 0x289452143dd8b06 0x41e55c8106882b))))) (q (q (q (q (w 0xa540bd8ab911c1 0x1ae408d80f1020e 0x142441188e90fb2 0xdd41ee828517ba) (w 0x2404284828506c6 0xa1428483bf06c6 0x2d2c095870081e3 0x9ac26b8414820f)) (q (w 0x41c3af86e50b06 0x142414280f100de 0x1b944cc875681e3 0x1c1c5218bdb04d6) (w 0x1d7c3aa874b086a 0xb8458285551672 0x102c04e80f10b12 0x1dda078c509050a))) (q (q (w 0x3c440f875b1696 0x3c6142850906c2 0x2743aa83751005 0xd8407883a716d2) (w 0x1fea078c509050a 0x16143ce41079696 0xa1408380d5124e 0x2f432a41078a12)) (q (w 0x98c0ce87011182 0x201c5af822d062e 0x318c2708509050a 0x41e04e80f1020e) (w 0x222a095cbdb1485 0x1dec3728a6d112a 0x107c21a812b04d6 0x1d542bf85810aaa)))) (q (q (q (w 0xa14284875f1252 0x41c3a987451202 0x208a078c0f106c6 0x3563fd880701aa) (w 0x24a43aa41079696 0x27406a81070ea6 0xa1407883ad074e 0x2cd441140d58a12)) (q (w 0x3c6284875f050a 0x78c0438ab912d9 0x41e39181d700ca 0x201a078c50301e1) (w 0xb820bdc701081e 0x179c01442e18b02 0x78c0438c530bba 0xfac37f873f00de))) (q (q (w 0x14dc29a827d04f6 0x155402484350c4e 0x207408d8583086e 0x20143ea87a30d6e) (w 0x1bfa014c92905c2 0x7f4043893318a6 0x246c37f41dd83ba 0x107c224888b07d6)) (q (w 0x5140a843178aaa 0x20ec0524151890a 0x46c13e81e3010e 0xb64531860d0bbe) (w 0xd861708929100a 0x314c06b810b000d 0xd8437f806f07e6 0x179c2ef81dd0e42)))))) (q (q (q (q (q (w 0x298c08d860b0c1a 0xb8416c88050faa 0xc72014c9290052 0x160c5078c35141a) (w 0xa1c28180288217 0x3c406a88fb050a 0x35613e810a8053 0x42e59a85030ff1)) (q (w 0x1d4a0eec585123d 0xa614280290216 0x1fec4118309100d 0xb84402410b8ebe) (w 0x1fe2170c9290eaa 0xb845b3875309f6 0xe3c1d683a70216 0xa141b180970052))) (q (q (w 0x1bc52240298a12 0x155437f841f021a 0xe542c18b3501aa 0x35459a881c81ab) (w 0x35614281e3010e 0xc5a085cc371235 0x4342bf8a63112a 0x78a085c10b0dfe)) (q (w 0x201421981e3812a 0xb641ca85550216 0x25c1428377166a 0x1944a3410b81aa) (w 0x16bc62980a50dfe 0x46c531860d0bbe 0xb640858585100a 0xe5414280d5166a)))) (q (q (q (w 0x42e13e822c81ab 0xb6613e897b1235 0x14e450683330639 0x35628180d485c3) (w 0x28da18bc34f09b9 0xa601480f101aa 0x35657b849b07bd 0x298a078c20b1062)) (q (w 0x1d6c5fa857f060a 0x1d7c5398028860b 0x41a1a7c5091046 0x14241428237126e) (w 0xa41d682b5056e 0x41e1a785090ebe 0xad604e82850216 0x24dc1a7c03f07ed))) (q (q (w 0x8942848363012e 0x41c15b8237056a 0x25c49e42258052 0x894014823706c6) (w 0xad62c082e0844b 0xa411b81071202 0xa61128363050a 0x41e2c08c2d0255)) (q (w 0x14e429b84050c4d 0x16143e4412b8b06 0x1c8a112c237100a 0xa215bcab300ea) (w 0xd543ae402994f6 0xc7e18f831c86c3 0xa21bacbad1865 0x12c00340298a22))))) (q (q (q (q (w 0x17a462980d701b2 0x2ac037810d0b7a 0xb92003c06f0b7a 0x2f7401482850a06) (w 0xa65ee802900aa 0x2012025c4190fbd 0xaf202ac3ad074e 0x2ae0d0848f18f2)) (q (w 0x9ca172c9370e3d 0x125459e427384c6 0xefe2b88ac8872b 0x1720dbc58f036d) (w 0x247452340238046 0x2f6c40a405d8b0a 0x17621eec5851122 0x15fc1a8405d80ba))) (q (q (w 0xbc1a74351883e 0x1cfc0a7852b012e 0xb642c08a5e869f 0xb642ec440b8bb2) (w 0x1a043148514881f 0xb9408d82bf0c1a 0x160c2ac827d1522 0x120449b871a85cb)) (q (w 0xafc30686810a2a 0xb9405585930236 0x102c1d6840f0ab2 0x1742ec802904fa) (w 0x6cc44889b085cb 0xe5437c86ed002a 0x21a410088570dc2 0x224c33a86f88367)))) (q (q (q (w 0x2c0a1d6c57f042e 0xccc20d840b87c6 0xddc1d6440f8a72 0x11221d6c6f701e2) (w 0xeb41fb83eb0372 0x194c20782651122 0xafc30786110ba2 0xd8c0d986fd0afe)) (q (w 0xe9c04b85d90a56 0x1bdc51f89590dfe 0x256437f85810052 0x28dc2ec805d05ca) (w 0x61e0af818680bb 0x9ac0d9c2ab05c1 0x1d7449986fe8373 0xd5416c86e084d7))) (q (q (w 0x142415b826b00ea 0x7a40f981e5012e 0xada16cc05d03ee 0x25c13582b78a12) (w 0x7dc0f481f303ca 0x160415b426b80ba 0x1740f982d904d6 0x8ac09f405d812e)) (q (w 0x189c21a83e90aaa 0x25209fc5390a6a 0x25c5908b35055e 0x28dc5728309012b) (w 0x9ae288874a8457 0x1e0bc80070c75 0xafa0bcc39507bd 0x263c3a542b7912e))))))) (q (q (q (q (q (q (w 0xd9c1fd819885b3 0x1ffc0cb82db0e6e 0xeac03787b10e32 0x154427780228333) (w 0xfcc06c8025086e 0x183415d818d0332 0x17742ef85e7107a 0x2c84043838318a6)) (q (w 0xa445788570402 0x25c09d806f021a 0x2ce4159805d019e 0x2b942c48b050756) (w 0x293400340238456 0x1c4438e871b12fe 0xddc037810d10f2 0x177433083f3160a))) (q (q (w 0x1d5a003cb0504d6 0x14441b3874b05b6 0x2c140378007107a 0x21e4383400787e6) (w 0x183428885df0e96 0x8c60180070576 0x162459c8b050756 0x2b9402e810d0052)) (q (w 0x8ac60140078456 0x22bc1c18b028047 0x177c30682bf0ab2 0x8c59080871302) (w 0x174037810d0052 0x1d52011c00715ca 0x8c11580258a22 0xafc2bf81a88277)))) (q (q (q (w 0x1d6a0ccc10d0052 0x1844288865305b2 0x82c59581990353 0x6661f983a7021a) (w 0x9ae15d851117e9 0xe9c08680290352 0xa413541a987e6 0x15fc2f1426b821a)) (q (w 0x9ac30885110eb6 0xfcc1d3806f021a 0x4ec0cc81a9078a 0x2b9402e80070046) (w 0x8040bc88ae800f 0x2b940038a370b12 0x8e115809706c6 0x1be57280070129))) (q (q (w 0x18241bc84c30cbd 0x107c15d8c3f0aa2 0xc145fa857f08f2 0x1d4c3ac875b0e0e) (w 0x29bc07880250b02 0x2b940148b690a12 0x1bc04b8363000e 0x174086822b0046)) (q (w 0x1d454340078a22 0x2b9404b800703e6 0x7dc0f48360800f 0x765ee801c8047) (w 0x8fc4ee4007800e 0x1c02012c25504a6 0x28d4012405d90da 0x208a037c007046e))))) (q (q (q (q (w 0x1c11b806f146a 0x174003805700df 0x1bc62c8903015a 0x160c4634057800e) (w 0x1d744f8805680bb 0x27411d8ad080df 0x15c003875d00de 0x41a037c007188a)) (q (w 0x1c11b806f1232 0x15fc059409580ae 0x1c9c5e5875b0eae 0x1d543a586e504a2) (w 0x1c11b89190656 0xdd2056c581133a 0x300406a40b3812e 0x233c11e821710a6))) (q (q (w 0x25405680b3013a 0x16040038363012e 0x6e204ac05700de 0xaac50640ad8b02) (w 0x1eac04e80ad0836 0x160429c80950472 0x8dc1b1806f17b6 0x42a037c057000e)) (q (w 0x8ec1a740958556 0x20742bf8095013a 0x1d740ee812b100a 0x15c003823706c6) (w 0x242204ac06f0e42 0x46c0d088a1010e 0x201402a881d0ab2 0xa40ee812b0f8e)))) (q (q (q (w 0x1cc3908057046e 0xacc04b81c70446 0x274125873f00de 0x15600380950472) (w 0x6842bf8323187d 0x174112881d074e 0x8f4128809d0e7e 0xa439080550dfe)) (q (w 0x1bc02b8007046e 0x8dc2c08a8280ab 0x17602b8055000e 0x8dc02a82ab0569) (w 0x154204ac057000e 0x12141f182c30f82 0x1bc451f857f0342 0x1b8437b86fd0df2))) (q (q (w 0x8ec11e8bcb07ba 0xa404e8665119e 0x128c29c8bdb00de 0x8dc02a85810a6e) (w 0x25402e8057000e 0x74401140298a06 0x1c11b802903ca 0x142c40f4007803a)) (q (w 0xa62c58620803b 0x14b41f585070e25 0x15e24b851e80ab 0x246c20b89c70e29) (w 0x1c1ab87ea80bb 0x13aa037c721129a 0x285204ac34d08ee 0x1be390806f126a)))))) (q (q (q (q (q (w 0x2bba056c00718d5 0xd340ce8a6d08ee 0x2ce3a5875b0eb2 0x142c3dd80951031) (w 0x674536860f0ba2 0x2fc200ec0b3003a 0x1bc056820b0052 0x82c48b80ac812b)) (q (w 0x2bb433a40d580de 0x240c00e410794da 0x133c04a8b5f01aa 0x1bc056820b1686) (w 0x12cc5d1881e803b 0x1bc105801d1686 0x3dc3a0401d97ee 0x211200ec01d012b))) (q (q (w 0x183c2e884eb069a 0x2e42bf8a6d0166 0x14d425184f5033a 0x160447f84170052) (w 0x2ce418849b08d6 0x2bfc2a8828506a1 0xba427284c30173 0x1cd4251857f069a)) (q (w 0xa445385350e6e 0x1cf439d872d082e 0x11ac24d80b30e66 0x2ce457b8831071e) (w 0x6e448680070416 0x160402e80450b02 0x76003806f003a 0x6da02ecaa30fd5)))) (q (q (q (w 0x21945e4406f9852 0x1f4a059c4b114da 0x15fc08340d58762 0x85c4d987e50fc6) (w 0x3de003899d0f5a 0xd341d88a0115e9 0x2e6414141078afe 0xbba085c93703fa)) (q (w 0xddc3f5805d00de 0xacc085894c80bb 0x42e3e7813e80df 0x25f421784dd1875) (w 0x3132095c72103fa 0x1ee43e7822f09ba 0x1c3f5810d01aa 0x194c30685df0afe))) (q (q (w 0x94440e8a6d0c22 0x7f44be86ff14ee 0x1ee433a880e8277 0x174409d813f8772) (w 0x20142bf8a6d0c1e 0x207437f82510256 0x1c3f5806f0216 0x4ae39f801d0e42)) (q (w 0x15fc09dc14b101d 0x4ac3ae80dd100a 0x1cfc04b810b103a 0x1bc00387eb0dfe) (w 0xe12085c01d0e42 0x153c0e187b90602 0xdbc03281db01aa 0x25f440e855906d6))))) (q (q (q (q (w 0x24dc298813f03fa 0x1c3f5873f0566 0x20742c288050ab2 0x4ec3ae40d58b06) (w 0x177c2e8865301aa 0x29b4306860f0c22 0x16142c18805103a 0x1c84037810b0ab2)) (q (w 0x1bfc086873f04a2 0x193c50a406f803a 0xc32037c72100de 0x2ca06ac00701ee) (w 0x42e3f480f787f2 0x1f943a8857f0295 0x1b3406a830d0fc6 0x1c5410580ad0b02))) (q (q (w 0x1bcc399825100de 0xe0206ac01d000e 0x77c61d8087083e 0x18f442884650986) (w 0x2cd414282bb0c12 0x6743d688ff05d2 0xc34608838f08d6 0x2b40788af71062)) (q (w 0x1ccc128820b012e 0x1f843f386f3021a 0x74037871501aa 0x42c58940d5800e) (w 0x94406a8589116a 0x14fc00387330de6 0x2e8206ac06f003a 0x1bc06a88a70416)))) (q (q (q (w 0x42e2018a8a81e3 0xeec0358ad50826 0x1c6a095c8a70416 0x4ac38f857f0296) (w 0x3c439180dd0e32 0x80437087050e0e 0x7404b88a70416 0x3da06ec06f01aa)) (q (w 0x70403740f184a2 0x305402240f781ba 0x37603780dd01ee 0x37444e820b16d9) (w 0x1bc105809701aa 0x1c64078871e81ab 0x35437087050e46 0x3742c0858b0b12))) (q (q (w 0x201200ec01d00de 0xafc38483bf00ba 0x3405085df0c1a 0x3e404382851262) (w 0x43450981df03b6 0x9e40ea86ff00ca 0x25c49b81fd004a 0x743908b73000e)) (q (w 0x107450a400d9046 0x3600e800d0e42 0x2f32012c4351381 0x2db4453405d897a) (w 0x25c105889d0416 0x2fdc037c00d015a 0x2b633484648143 0x35613f8c3d17b1)))))))) (q (q (q (q (q (q (w 0x37600385810619 0x2f6c29c840b1551 0x138447f858104f6 0x1d6a06ec00701ba) (w 0x160400e841d1672 0x1f6a078c00d0142 0x342c080f11672 0x2f6c1fe40f18142)) (q (w 0x3de2c0826915c6 0x9ec57b80db13a9 0x2bc206dc581042e 0x6540d286670842) (w 0x2c0423284ab094a 0x2e41a684c309ca 0x11ac3a982e90afe 0x1d643aa874b0a9a))) (q (q (w 0x133c41888a70eae 0x64c086820b0052 0x3dc35387490dca 0x37406d858113da) (w 0x4ae13481b281ef 0x21c26e82ad03b1 0x202c3d98abb0172 0x143c2c0820b09c2)) (q (w 0x2d6c048860500da 0x28fc2a6812b1872 0x82c01484cf114e 0x3744f680f101ee) (w 0x2842c0801d0566 0x42c29c4029801a 0x11205cc58117b6 0x1c38a80b904f6)))) (q (q (q (w 0xa400e80a1001a 0xcf401c84d8801b 0xa607280e8803b 0x1afa01cc1fb03b5) (w 0x1b1a022c1f703ea 0x116022870b03f2 0x186a050c197060d 0x8040cf40b984fa)) (q (w 0x1fc0ea80b90f36 0x1cfc2cc872a8173 0x66c0a840dd8032 0x3a61dd836a81cb) (w 0x1522078c319097d 0x3de148822702fe 0x1b7a085c3d315ed 0x4ae00c87ef000e))) (q (q (w 0x4ee08a82510589 0xe0209fc20b114d 0x8045cc414b884a 0x41e08d810682a3) (w 0x18d20bcc21903a1 0x974296417f8c32 0x2fe43c941938962 0x28e41a28784832b)) (q (w 0x69628587468333 0x9620d4cbf9170d 0x96c01781a90c72 0x6ce0d486390ec6) (w 0x1e3c2a0820106bd 0x28d40dbc0850f16 0x7040e68bc48383 0x2ea20dbc1a9036e))))) (q (q (q (q (w 0x1e2c0db81a910be 0x6a442f8bd4836f 0x21bc0e541c186be 0xe2c0d98147010e) (w 0xeec45782ef0e8e 0x1c2c1d880150382 0x1e3c42f8b390d8e 0x1e2417980650352)) (q (w 0x6ce3c58ba9036e 0x79445383d31139 0x6ca0dbc1a90366 0x2ea20d9c1a915c2) (w 0x6ce3c581b3036e 0x1e3c24a81a910ad 0xf6c04281b30efe 0x6de0d9877f079e))) (q (q (w 0x6cc3bf89210109 0x25c0e381a90f1e 0x21410686c6810b 0x1dfc24a81b70a4e) (w 0x2160d4878f0366 0x2140dbc8570e8d 0x1e3c0d9877f092a 0x6a428f40858352)) (q (w 0x6a460b81b68367 0x70603a8b60836f 0x2ea20ecc8a71751 0x274c0a941dd87a6) (w 0x22720a9c47f02da 0x148c3c581d903ba 0x6de28e81b682db 0x1e2c286832d0f09)))) (q (q (q (w 0x2143c781b3092a 0x2160d4816d036e 0x12d40b4832708c5 0x6a6280882482db) (w 0x20940d9c5011025 0x76613a8bca836f 0x14a20eec939059d 0x9c436b41df892a)) (q (w 0xfe42b981928447 0x89604287908327 0x32115c10f0bfd 0x162428f422f80ea) (w 0x1ec5194255892a 0x96e2c6855484b3 0x2f5212ecc0f1031 0x16040858269914e))) (q (q (w 0x1e3400c881b04d7 0x804289825d04e2 0x9743e287e684bb 0x976133820103a2) (w 0x99e25182d708c5 0xdcc148c64905c5 0xb0e13781d0856b 0xb44166829f135d)) (q (w 0xb661ed849e853f 0x50a170c3c50a45 0x160c29a42e58336 0xc1e10c885c860b) (w 0xbc20dcc5830371 0x542ff425d84ba 0xef41b742f18762 0x97c2cc85388613)))))) (q (q (q (q (q (w 0xc360d08a6284bf 0x2622191c5991351 0x6d414c4327879e 0x263a0dac2d1059a) (w 0x96a093c57f024e 0xb642e7425b8542 0x10426e429994ae 0x34e15080d285b3)) (q (w 0x8c2195c4dd0aad 0x72615585550392 0x8c64d782c703c1 0xe2a07ac02f01e9) (w 0xb1e1dd8b4f1692 0xc22009c013137d 0x1174326432d80fa 0xd3e10783bb136a))) (q (q (w 0x1e3c00c8b231041 0x144c10b834f114e 0x20821a7c2ef15d6 0x1e3c36c8019001a) (w 0x144c0f2821d0442 0x645c14351829e 0x229c28988210c9a 0xd561a88b4f1692)) (q (w 0x16040e0806f1709 0x1b641aa853f0b1a 0x53c289875b02fa 0xd445a78b49114e) (w 0x7844d7406f869e 0x24e20bec21b0592 0x81416682d1037e 0xb2c14e812e837f)))) (q (q (q (w 0x2c446941e1837e 0x275a058c21b025e 0xc2c053421b8b3a 0xb26128899e853b) (w 0x4ca168c49312c1 0x299c3aa434f84f6 0x6c21aac8070122 0x306a090c1e10242)) (q (w 0x53c11741e184e2 0x1f8c1008268845f 0x2443aa8097000e 0xd543c48019132a) (w 0xa32134c0e1100a 0x9a436982190216 0x202404887550ffe 0xd543c48019100e))) (q (q (w 0x2465f780e1100a 0x72a070c219134d 0x9bc49b41cb8be2 0xb7c0bf835284d3) (w 0x16344f3417f8642 0x7c40f586c6851b 0x7c631b825c83d7 0x1192077c06b01dd)) (q (w 0x2482190c339067a 0x1c3df43538b12 0xd5e28787ca86ab 0x18741afc8510641) (w 0xcdc00a847f05f6 0x217c36543618672 0x27d456a436186c2 0x11c416d8b0e86cf))))) (q (q (w 0xb6e19e8339066e 0x2421bac50d0f7d 0x684547438187aa 0x2ee05d82f68717) (w 0x1efa17bc3550d95 0xf24048435597ba 0xeae2cf8090874f 0x2421d6c58b0121)) (w 0xf2c04843bd8b2e 0xf061e08090877f 0x2421e4c5a50121 0x3cb8b0a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,153826074712337990060693512703525806718980),(3,5704785945),(4,196819561537543),(5,99516070789206),(6,9408379945285042110489),(9,812120101421584147896101707793),(12,8523808833),(14,311994743918519630106273644550),(15,16912474177),(16,139104396091610),(17,1148516865388519449),(18,9408979008708549451930),(20,84628054283738580041015304),(23,12550774941),(28,12953567413),(31,16980353181),(33,136353669947512),(34,864783497633407033),(35,11678236816),(37,1144053408405364862),(38,8523653185),(39,14228119617),(40,129661463554701342867070988),(42,7707932207907959587731155861553212),(43,1153058409979510953),(44,119861063262405),(46,9335169524311380041848),(48,16782984223636575101623001793100513305),(49,1878015339741216787),(53,1139547611097374921),(55,75264487676557078006407280),(58,1148554805519777849),(66,136902083477568),(68,1736829),(70,1252047977422446610),(72,1835104),(74,16912842796),(78,1523770),(79,136905372475561),(80,1080956273908129837),(83,990911779286196425),(85,2596448044912322200130085485740073),(86,1945615519143747654),(87,96718788228416319479160864),(88,869291496448467097),(89,2535581004225182918266818543329305),(90,1139547611097391305),(91,16644571200),(92,14295670941),(93,113945095817806883876028484),(95,703177749821822150881258446868),(99,1085478023262970014),(100,1139531116542943259),(104,871548476862200092713994657813),(105,140204712902849),(106,9445872493004858826836),(109,77078356174447324272369833),(110,9482765959158958063660),(111,314470925933212748697122897949),(112,1121513417821560985),(114,89464680070537568997154854),(115,109959283810407),(116,1121517267924459716),(119,76775977109562281625108533),(120,131957301928108),(122,119859385426093),(123,115464000905005951101657135),(124,1507487),(126,309519165960682791220285775897),(128,792320314938127971691268382745),(129,12080586852),(131,500938184575780790341725105143336938111001),(132,17047126142),(133,9408979025201089413273),(136,21269940085029926593766806030534443037),(137,139654889193573),(140,1157564199972110415),(142,6641399885817031630873),(144,77380144655277889709940889),(147,18777313062001057206856291759597944864),(149,1144030863786180673),(151,106114550341785),(153,117110606307481),(156,140754603065531),(157,792320314347832159134009368605),(158,594275903767840261855075115060),(159,1153058408234655913),(161,732891937394506636878170759173),(164,732891939054749633958316810245),(165,103367843486943064869093398),(168,140204444180661),(169,2089338279360887753959164321497096),(173,1139547611097137321),(174,17047715966),(181,18777536198219978401174215792364224537),(182,7221280614359363798183568682098724),(184,1062952328544780461),(186,139650057355365),(187,16644735060),(188,136901815607449),(189,9298154421375527026716),(190,1157531218985951385),(191,29017319088586640263872516),(192,13208364209916567085103),(195,1022571720197425513278413840422),(196,1153061705292939448),(200,1139527816062607517),(201,14020088508101597437981),(202,16913006656),(204,1121501872479477824),(207,16913465464),(209,36574175403855696391118880),(210,105565196886080),(211,97318390276254),(212,139654620758117),(213,77380587485235793892933813),(215,792320313167227027617514594333),(216,132504104607902),(217,17046683769),(218,77378373745328265700417696),(219,17047683198),(220,1148557009375158429),(222,138548934909980),(223,9445818439364976574617),(224,9408960979462403858485),(225,72544109330920246917562537),(226,1080969475564830879),(228,1153061704957386908),(229,10957636226550998532116),(231,103366240968852),(233,136901815607444),(236,1139547611097211053),(238,9445602261634255159440),(239,9445854494551147217049),(240,139104932602037),(241,117660496150680),(243,38688024543113237846294548),(245,864774699459485749),(248,572019281593294921),(269,1139543211641512129),(273,7822288785896928747604),(274,105561170247744),(277,1967611627137079826317532117278728),(279,77078208240173225207144473),(280,7121294493948409356441),(281,1153058408100339893),(290,14228103268),(291,14610172612439680614406),(292,9371783744745506840637),(295,76473708657589335556169848),(298,1148554810352140489),(300,626464158657663481803384758412),(301,140204444467393),(302,102),(303,1139547609687924923),(307,13135149241901763043364),(308,106115020169373),(309,9408979025201089413301),(313,140200283381917),(326,9408960980014308130976),(327,990909029432852621),(328,1067470223098552468),(329,14093889002891899265055),(330,311984466277949301900057903110),(332,9445854494000854401177),(333,1139547609217867929),(334,1139530566989422793),(335,9445602263833815359648),(337,140203907358895),(338,140200686117008),(339,12550865071),(340,2064437),(344,1153061705091604636),(346,1067474072261689492),(347,21269615559050744104914389037461471264),(348,1153058408234655925),(353,106115221594269),(355,9187446939737579135126),(356,2454451367926048846935792969555993),(360,113643749955233702912270361),(362,792319407653467450360950235161),(364,16108085407),(365,3800484191130748575817),(367,11953868503918762827780),(368,1153058408234557624),(370,732894659248524229666949767173),(373,487302628425351562695454515688255405555718),(374,3763523139640452431888),(375,1638599),(376,16118370213362903162159385742875533337),(378,53337869759104901490456542479332515881),(379,116558433738817),(386,1148557009375559900),(387,1153058408100176025),(388,990910129816936596),(389,16980353237),(390,792315780876008606474164314137),(394,277332120402588647808542720046),(395,1148554810285220009),(397,990910679572783257),(398,1786060),(399,1785933),(400,196819561537615),(401,1139547609218162841),(402,16644472932),(403,1139547609218228417),(404,76472638737424209665032344),(405,9445881515600564961454),(406,990910129817165977),(408,21269757553240968934262071898373619720),(409,140754468577468),(415,136903761756313),(416,139103053717532),(417,1153061708447072430),(418,136903493329049),(420,16912908340),(421,4103511359879034376757658085426249045511487494),(423,1139527815861215385),(424,1121528261027111024),(425,1148554810352115913),(426,116556756017217),(427,647221),(431,227056131301455),(432,633900563605162605960179032105),(434,136903493329053),(435,9445872496306279850184),(440,102263104741439),(442,14227906639),(448,136903761928288),(453,111225898279992691517825065),(457,138548666343448),(458,1148554810352017592),(465,871543943390394555002683662368),(466,954846692007223385),(467,119311307448416),(469,141304224292960),(470,141304358969440),(478,141304224751712),(479,136903762026592),(480,136903762042976),(484,141303955857504),(485,141304359002208),(502,11275280424),(507,66498742336053757327966332),(526,139100369035433),(540,1008928926708973726),(541,1144037465621479582),(543,1144036915530088606),(553,1139514620110077996),(563,138551350698048),(579,131954818097257),(582,109959283875945),(601,131949784834093),(610,9408960980014106779808),(612,792320314347832162433282539549),(614,140754468683973),(615,1121513418694000809),(621,36574175403855696256901152),(622,16108085422),(625,1153061708447334574),(632,1148550411768570033),(669,1153060608935428268),(674,14228553812),(725,25390246441303524050518020),(726,14352044320389790793794),(728,1787965337157812228),(729,215425143324316050159313223684),(730,1139531665762648237),(731,105565196853312),(732,1153058408301502617),(733,3481897),(734,3547417),(736,1582216129874555527191914881269764),(737,9924726655810712150020),(738,14351918195407746891782),(739,14462598659850004201478),(740,3481929),(742,3481959),(743,140754200232129),(744,3481969),(745,3514697),(746,3219733),(751,3449113),(754,693275741144415474181533311001),(755,3416349),(759,3449129),(762,3547433),(763,3186987),(764,3416365),(765,3547437),(766,3514711),(769,3383611),(770,10469416988),(771,14228357148),(777,3547457),(778,14499618272979467206722),(780,3252549),(781,117110606307485),(783,3449161),(785,121510733250747),(787,9335169526511678734456),(788,131949516365865),(789,14610298737421724516418),(795,4685981958111478079561),(798,3383639),(801,117658549944471),(809,3514721),(812,3416421),(813,3481957),(817,3449191),(818,837764099160416317),(821,9408924951217289167008),(823,76775644946547018922795048),(826,911162558709686628011282538541),(827,89767464981835224367890480),(831,72543445284146994075148316),(832,3449209),(833,911162558709718157057434427433),(838,140754601893951),(841,99136086609449551411879961),(843,1153060607593242781),(849,386269332112014665571836854288),(852,1144036915530088609),(855,9371774751291959394388),(856,136350717157416),(875,138552693006420),(883,1474681),(885,89464606297072073175277604),(888,119860458913820),(916,138549740085288),(920,136903694819497),(935,16107864176),(946,2292179711696774761222180664901661),(952,1139510220050407487),(954,16108085439),(958,84628386370172851560062996),(973,2064505),(986,792320314347832162433081122845),(998,136349643415576),(999,1139547059999383672),(1005,16107044917),(1044,16107118697),(1047,1144051206965936168),(1048,1148557009912398008),(1049,3416373),(1050,1153060608667033781),(1052,262470492037476332790507159556),(1056,111225861386506744732852297),(1058,13422362677),(1060,21269757464107774800830190233114116104),(1061,1736825),(1062,1153058409979248809),(1063,12147957908),(1064,3383655),(1066,8191345281054069211292),(1067,140754200363189),(1068,117110337872025),(1069,14295670937),(1071,140754200207513),(1072,17248616520),(1073,3416445),(1076,1148554810351853737),(1081,3449175),(1083,1139540462392541341),(1086,9445872512798752735352),(1089,792320314347832162432544219161),(1090,1507351),(1091,3383679),(1094,115759370103550851404333136),(1095,316951037621280720899744858153),(1100,1153060607123488925),(1101,314470926117851349313292787760),(1102,14362804376),(1103,16711590036),(1107,1153058408234655928),(1111,140754200232117),(1112,117110941851805),(1113,833265447134494760),(1115,9482437169997410730036),(1117,833258850064728128),(1118,977391630326628436),(1119,9335174025161087656089),(1121,106115221594285),(1124,1139531116745236680),(1125,1121506820281933977),(1126,139101174431925),(1128,99517413531805),(1130,9445881520547897548984),(1131,1139547609419489464),(1132,828761848849604761),(1133,1121528812662235320),(1134,140200686059670),(1135,12349350047),(1136,2596448042192239105996070062522400),(1137,117110136447129),(1138,14227898421),(1139,1736757),(1141,17114325136),(1142,1121515067961417897),(1143,139100369035417),(1144,140754468577477),(1147,140754467790941),(1148,139100369035412),(1149,12080291892),(1150,14228553780),(1151,1736884),(1155,139652204839037),(1157,1139547610493231288),(1159,14094172730220192997463),(1160,1139529467276206237),(1161,1153060607123529885),(1162,1116991674909138969),(1164,136901815607465),(1165,1153060607593193629),(1168,1153058409979486409),(1169,16643981365),(1170,14093889002891899494462),(1173,2596309379608474481973849087016980),(1174,1148557009912299708),(1175,1157562001888510052),(1178,139100369002653),(1179,12617949353),(1180,12953575568),(1181,127555496910984),(1183,10201538584),(1186,139101174407337),(1188,14093889002891899527230),(1189,9482765981148183789652),(1191,111225344855152483302383633),(1193,132503030800542),(1195,1153060607593291957),(1197,122607426191521),(1198,106115490078874),(1199,1139531116543770772),(1200,113643749955250746483474457),(1201,14429913241),(1205,16711589911),(1207,106114751766686),(1209,693273021061321334668216442900),(1211,871548477452536442067221741593),(1212,1153058408234418329),(1214,17114267823),(1218,136904768684213),(1219,17281748935912820717339926705188552712),(1220,139104932790465),(1221,131957033074761),(1222,792320313167227029267520135193),(1226,1157562001888608352),(1227,1139547611097112745),(1231,2454451367926048846944040179204121),(1232,1153060605579976885),(1233,93089686439286747905204244),(1234,959370087072440477),(1236,1153058408100274329),(1237,16711589951),(1239,106114751733918),(1246,139100771754132),(1248,1139532766214004890),(1249,990910129817329812),(1250,999917329072070854),(1256,869298094323605652),(1260,89464679944441726964629529),(1263,140754602934459),(1264,17114341560),(1265,911162558709718157058575507504),(1268,792320315454636805206386647065),(1271,109959283810345),(1273,92362533871653),(1277,1157564209166270528),(1279,1121515616576381081),(1280,111229993524735998929010736),(1284,756688308402593845),(1285,12752068761),(1288,1022603762376659779316093870181),(1289,117659892261016),(1290,16644472952),(1293,742796666782169733297973993489),(1294,732894658104826098746225098777),(1297,1139543211641413805),(1299,3023177),(1300,14093889002892973367358),(1301,10201243672),(1303,2596462900193347027015595561779241),(1304,314470925933212749247818432560),(1306,16711647413),(1308,12885598272),(1309,139104932503725),(1312,1153060607526346940),(1313,119860459110452),(1317,9445872496856035664072),(1319,911162558709727164258098479149),(1320,11543420972),(1321,16107044949),(1322,119860459208768),(1323,140754200363201),(1326,316951037621280721450104766512),(1328,16644735096),(1329,792315780876008606474164371481),(1330,12953493677),(1331,16980123829),(1333,14093889002892973367390),(1336,136901344878615),(1338,136902151151789),(1340,16912449621),(1342,16913170556),(1344,14093889002891697987643),(1346,119687825596956837415600194),(1348,14093889002892973006895),(1353,12147916861),(1354,30076785518204285972091191675425521696),(1356,138553096503420),(1358,864785694038827049),(1359,1139541005369638956),(1360,1139541012483276900),(1362,9335119974268373172288),(1363,732891937394493123879929782280),(1364,119860996178004),(1365,14228070484),(1367,1116976274834137129),(1368,792320012116377258776055971865),(1370,792320315233275868624284024861),(1371,17114341557),(1374,116559507824680),(1376,32040223973968166032490512),(1377,812120101089506725772310945817),(1379,9334813693200432463896),(1382,140754200363177),(1386,9445872497405791477960),(1387,12147957910),(1397,1121518367436087494),(1403,1148557009912266936),(1404,16783288479585856710620094892066676758),(1407,1148557009912447166),(1408,316946806270213590855927250992),(1409,140754603081950),(1411,96721112518173455911616544),(1412,1153060608666935469),(1413,1153060609002479789),(1414,1139531116745236628),(1416,732891031327407791653662302216),(1417,9482747966750614061140),(1419,1157562001888378944),(1420,871548477452536443167740338208),(1424,16711590038),(1426,12953542825),(1427,13208440776058035019846),(1429,1121514518205628585),(1430,16711589909),(1432,9445872496304399974500),(1434,16711663797),(1435,1148557007496159389),(1436,140754200436905),(1437,1148554808472903833),(1444,136904835653801),(1446,1121517267924459668),(1447,1121523864994226360),(1448,12617949337),(1450,119309360898197),(1452,117110136479901),(1455,1135039056150536257),(1466,1116991674909204537),(1467,1157562006384918640),(1468,16644472884),(1470,9482747966750479515712),(1471,12080619572),(1472,1474685),(1475,1157562001754292288),(1477,131957301805101),(1478,55615273684231053514563669),(1479,9482747944760381505580),(1481,9482747982143776850032),(1482,16912678936),(1483,16912253013),(1484,17114292408),(1485,1153058407294869673),(1487,1153060608667246805),(1490,9187433411344698343468),(1491,14228103252),(1495,10200981528),(1496,12080840728),(1497,116560313163828),(1498,116560312967220),(1499,12953542840),(1500,136352327270453),(1501,911162558709727164258098618413),(1502,116558433919000),(1504,1153060607593242805),(1505,98966247874584),(1508,114852565058374337016070204),(1509,1139547611097170093),(1510,136354073247864),(1512,1121498024120844312),(1514,136903560437912),(1515,9482743415871583944800),(1517,1148557009912176828),(1518,8523522113),(1522,140754200232089),(1525,10470006812),(1530,8855247895676850700337),(1531,16912810024),(1533,16912908412),(1534,9445854494001324269736),(1540,12617998399),(1541,139652204839013),(1542,3062960799375302653823828923457556),(1545,17046683773),(1548,12886376512),(1551,17047388286),(1552,9445881516151327760577),(1554,102816485318810),(1558,1153060607526142109),(1559,136905372795073),(1560,1121498023382646808),(1568,12080414805),(1572,1139528917520195737),(1573,96721112801902981483528224),(1574,1153061708313092311),(1575,1153058408301600921),(1576,12148088980),(1579,9335169478125314015276),(1586,792320315233275876870889742368),(1589,16913170516),(1603,14228553849),(1608,9335137999113988505652),(1615,2454429082889721525771291916050461),(1618,138551350992960)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2287717 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2421eac59b0121 0x102404843d987b2 0xf361e6809087bb 0x2421fdc5a10121) (w 0x104404843fd889e 0x4b609680908813 0x242205c40d0121 0xd640484407880e)) (q (w 0x1036217809086b3 0x242207c42d0121 0x10c404844118866 0xd6e1ad8090882b) (w 0x2421aec35d0121 0xf0c04843d787ae 0x106e22a80908787 0x2421dbc3b70121))) (q (q (w 0x100404843ff87fe 0x108621580908803 0x242092c1250121 0x47c04841238246) (w 0x4d609a8090823f 0x242098c1310121 0x115c048442388be 0x10ae22c80908853)) (q (w 0x10e2048c45b0121 0x110421d442d8882 0x10c622085a8885f 0x169a1efc44107bd) (w 0x80c14f44338882 0x8be04b822e853f 0x19d2146c2070519 0x94c16a44378afe)))) (q (q (q (w 0x4a6094825885ab 0x4a12cc1ed0bc9 0xe9c14e40138762 0x4861028120853b) (w 0x2ca102c1f30619 0x15fc08840b384a6 0xbd624182f48223 0x182186c569145d)) (q (w 0xf4c5ea406183e6 0xbc60f682f08873 0x102c21dc4010639 0x11061ee8538887b) (w 0x10ee29c83330875 0x112603e83dd06dd 0xc24586842f07b9 0xf744ab430980fa))) (q (q (w 0x1c4447186ca889b 0x1efa227c1f503ee 0xefc45744518a06 0x115e28087ca88ab) (w 0x22bc1ec83bf05ed 0x1d3422b87d5077a 0xeac291445986ae 0xd5c3a687810426)) (q (w 0xb6e16d8ac088b7 0xe041df87a90f7e 0xd4019845b071e 0xc4c188830f006e) (w 0xf64457445b84ba 0x116e22c845a88bb 0xeac1ab844d0e99 0x117e2378ac0889b))))) (q (q (q (q (w 0x116c3ea844d08a1 0x114622c8781089b 0xdc01a803308bd 0x9741898311061e) (w 0xdec32085cd0642 0x9743e184510732 0x2b021ccc3390676 0xdc01a803308da)) (q (w 0x9741898311061e 0x1f442ca885688b3 0xd5c3a6846b08b2 0xdea22cc3990faa) (w 0xdee19d83390722 0x16541ab88570e99 0xd821c8c3990faa 0x125c3d48711072e))) (q (q (w 0xdec3df8391092a 0x1f0c19086670bfa 0x165422c845104ba 0x1ea21b0c3990faa) (w 0x6431b8781117e 0x1d3410c88310fba 0x11443e1825d06ae 0xd843e883990faa)) (q (w 0x16641f589568723 0x642b38781088e 0xcec19b88310fba 0xe643ea83570e9a) (w 0xd7c32583610fa2 0x11441c886cb0736 0x80412e87c308b2 0xe643ea83570e9a)))) (q (q (q (w 0xe6419387d48677 0x199c2fe837b0f7e 0x97422884590642 0x15fc1c543278f86) (w 0x1c4424f83270f02 0xcec1b087d108a2 0x116419088510ce2 0x9c40c4432784ba)) (q (w 0x36c39784370f02 0x1ea431b87dd0b02 0xd5c3a6849b042e 0xd843e883990faa) (w 0x1efc42886710676 0xc8433385fd06f6 0x97422884590f96 0x2b0a06dc3270f86))) (q (q (w 0x2bdc3d486cb071e 0xce419b82e112f2 0x1f420c4c58101b6 0x11e43ea87a9016a) (w 0x36c12e847d08fe 0x229c1ba87ca816b 0x1d3410080db0b2a 0x1d32190c7d506ae)) (q (w 0x622193c3570402 0x6843ee84e9144e 0xcf419b80190afe 0x1f5419087d1064e) (w 0xb8424f40b5816a 0x2d43c085991216 0x36c3ea8321064e 0x1b2a05ac4570e22)))))) (q (q (q (q (q (w 0x1f742c0822f12f2 0x1d343ea8019042e 0x2d422b80db06ae 0x6244a287808313) (w 0x2d61ab874d016a 0xf042914189889a 0x37c3b443218426 0x43413d82650e5e)) (q (w 0xf741b7807d0d96 0x1efc1db89110d46 0x1d3405a80db17ba 0xc3c188825d06ae) (w 0xc4c0198037006a 0x2c0206fc1890f02 0xc9e19e8339066e 0xc9c0d089370e21))) (q (q (w 0x15ec1ab874d01be 0x97423a81890f02 0xf2c2068b0281bf 0x36c27080df0fba) (w 0x2d421e40df816a 0xf0c1db82f6864f 0x6243c080b501b6 0x1efc1d482da85ef)) (q (w 0xc3c01b80350066 0x1ea412e83130622 0x46417b842906b6 0xce05a80df0fa2) (w 0x24441b7807d026d 0xbbc1c380ed0066 0x10ac214805b06b6 0x62406d83570e9a)))) (q (q (q (w 0x37c08c87d105ee 0xed405d4033816a 0x11ec19c833712c2 0xb5c365829d0f52) (w 0x1d341b5844f0612 0x105417b825d06ae 0x10343ee85650842 0x1e0405a80db0066)) (q (w 0x10343ee83550312 0x6243c080db0066 0x22ba019c327016a 0xcc3ea8035877a) (w 0xd5c3a680b505ee 0x10ac02d84288067 0xcc28387d8806f 0x101c21440338f96))) (q (q (w 0x7e44b9405b86b2 0x2ee0fc82d0816b 0xcaa00dc01b02ad 0xb340dd81ad12b6) (w 0x83c13885870596 0x1b04003872a81b7 0x9e451a87cc81bf 0xfda076c079000e)) (q (w 0xfc48d8559158e 0x1c01780ed0dba 0x1e406f8363038e 0x1e446880de81db) (w 0x4de51a87908233 0xfc29c855907ed 0x4da01fc02f0a56 0x9e41b1803f194a))))) (q (q (q (q (w 0x37c076811900f2 0x4840df403f80f2 0x4662128a6a81db 0x91a090c0330529) (w 0xcc31541378066 0x6ee01985c48313 0x18520dfc0330b8d 0xcc2d6420f8066)) (q (w 0x9e601982ea848f 0x170214ac0330b65 0xcc41c429d8066 0xce0198a84859b) (w 0x278a168c3d90a45 0x18640c442db8afe 0x9c44e8418985be 0x204c28686ae85d7))) (q (q (w 0xc261df85ce85ef 0x84603e821103a9 0x1bca187c4011551 0x10342aa431184fa) (w 0xc9e205830e8627 0x6c402381350519 0x1d4212dc25b0822 0x1d443f28223146a)) (q (w 0xc3a146c8e70447 0xc3e4a585390666 0x309413083e701e9 0x13c3f7432b93be) (w 0x237c4b7432b8656 0x9840fd81b50596 0x6d61958785052e 0x40214bc8ef0fd9)))) (q (q (q (w 0x184c5338785047a 0xe940fc85150d12 0x107438a82970d9e 0x7e62bc84810fda) (w 0x2243f68a3b0fd5 0x35420086f303f2 0x1fa43f28aa90a72 0x1fb413d84b9097a)) (q (w 0x3560da876d0112 0x35606a8b0918d5 0xb2a0dac40d0709 0x49409a896f054a) (w 0x4d653387ec824b 0x7e606080c30599 0x1bca0e4c0cf0391 0x643f781c904e6))) (q (q (w 0x72413286d68393 0xb043468b188393 0x674188857f022a 0x1ccc3b6823b0fde) (w 0x2243f6853b01aa 0x19ec33c86130ca6 0xf6445e87ad086e 0x35439985b9071e)) (q (w 0x7243f580190fd2 0x8a2139c7e51556 0x91c0dd8285018a 0xb7c261861715fe) (w 0x2eec0b0815f0b56 0x17440b3816d08c6 0x3c30185f90cb2 0x182c30782f50022))))))) (q (q (q (q (q (q (w 0x46c53183310c12 0x8ec0ce84ad0afe 0x3160f98485028a 0x1faa123c381115d) (w 0xa7214bcaab1356 0x18408b810d020a 0x118c0af82dd052e 0x19640b3816902da)) (q (w 0x1eb44ec85ed0bf2 0x1ab43cc80c5048e 0x1db411d819d095a 0x35439981450392) (w 0x1c543f287e9090a 0x643f787eb045e 0x31ac13986cf1556 0x1e140448134820b))) (q (q (w 0x22345144105820a 0x125442b41178996 0x25ac57c4135820a 0x2be20e4c1f30236) (w 0x1bcc590810d010e 0x7cc0e4830f04fa 0x22ba0e4c7150d9e 0x141c3f681c9071e)) (q (w 0x51427081350f5a 0x21a438a81970fca 0x1e1428980190fde 0x3543998105051a) (w 0x8644ff85b881ab 0x7206ac0d5020b 0x3540bb401d82c2 0x4d6202891a81ab)))) (q (q (q (w 0x321a096c12d008d 0x3542a241c981aa 0x118c0bf84ea848f 0x14d20bfc5d10cb6) (w 0xf7456a427387ba 0xa764718c1e852f 0x209c4ab836905d5 0xa9610b85231826)) (q (w 0xb2e0fe84cf120d 0xb2c16ec4ff1049 0x1b7c25880fd0f7a 0x2ddc59c42cb853a) (w 0x1d0a16ec82105ba 0xb2e16e82cb14ca 0xa9416ec50901a9 0xb2c27f8825162e))) (q (q (w 0x92638187950492 0x922152ca670f29 0x1e541528827164a 0x2652124c79504d2) (w 0x120c0ce84ad02d6 0x20843de88a7050a 0x265c2678a1303b6 0x1fbc0e882370352)) (q (w 0xa7436f8249000e 0x209c20e874303fa 0x4220b5c8131826 0x6da025c04b1236) (w 0x1df2025c04b0b2a 0x18342ef8109965a 0x1c940cb81f30276 0xd9438141a982d6))))) (q (q (q (q (w 0x23620d4c1a9036f 0x45436f87030432 0x1f448342498236 0xf64291899503aa) (w 0x1c0a124c2490432 0x1b7c095810d16b2 0x1da124c5130492 0x17c04685d70baa)) (q (w 0x1de2b989e280bf 0xbda046c3bf052d 0xa5e36f82698432 0x1d0c28687ef0352) (w 0x1d844fd855904f6 0x276436f41a98a1e 0x1fbc33d80e10bea 0xa762868437028a))) (q (q (w 0xa4068837900bd 0x2a40a486930896 0x194c44182c50efa 0x184c2de85f50c3e) (w 0x120c33d86730cf2 0xec400a81a1069a 0x16f4084402983e6 0x2be41bc87fc80bf)) (q (w 0xb5c23083eb01d2 0x1a4c17e89770896 0x13ac02f86250cae 0x541d881f30052) (w 0x120c1b180e10dbe 0x1d0c12481a1069a 0x4aa02fc761053a 0x6a43b0805f02f2)))) (q (q (q (w 0x27ec2ac85130a1e 0x5d202fc5951042 0x17e02f872502d6 0x209c17983bd0119) (w 0x209c02f8994811b 0x2a60d6812e80bf 0x3461d3835b0845 0x1552084c2670a69)) (q (w 0x594140417991d6 0x6b61db81b48353 0x3c20dac3dd0a79 0x140440640f182ca) (w 0x2c400b81dc8493 0x20820eec20902ae 0x2092133c81d0ac6 0x99e13385790ace))) (q (q (w 0x55c00b89391415 0x2c200bc20902fa 0x8c40ee40a98152 0x5c054829f0412) (w 0x2a633f8702802f 0x2c640986371019 0x2f920bec5010f65 0xd220eec3d9075a)) (q (w 0x144c00c87610216 0x8265bc88fd0412 0x2aa047c08f15ad 0x242055c1f50af6) (w 0x822118c40f0802 0x1fac40788e30a1e 0x203c28680170f22 0x3441242818e42)))))) (q (q (q (q (q (w 0x26ba14ec01903d2 0x70a14fc20301f2 0x13844be82f3093a 0xa743ae872103fa) (w 0x6441282810db6 0x7f407c81a70f22 0x1e4414e875d0e42 0x20720e1c2810db6)) (q (w 0x7f407c81c312a6 0x1c843c8829d0eba 0x3e20e1c2810db6 0x70c4d787210406) (w 0xa7c39041c38e42 0xee4012824e8407 0x3e405c889d0196 0x2e640d382831732))) (q (q (w 0x7f405c893701f2 0xa7441287eb0eba 0x80c3c88019000e 0x1b6c39081c30f72) (w 0x6c02341a78502 0x20944be81a701f2 0xa743ae81fd0032 0x1c8414086db0f22)) (q (w 0x1f3c31383048037 0x2f32012c025093a 0x12ec27984ed189a 0x14c0ac849d02e6) (w 0x32c012828302ae 0x6c0238159113a 0x24dc4be8b9901f2 0x1fac3ae81fd0172)))) (q (q (q (w 0x64003829d104a 0xa0436d87210f22 0x299c0cf401b834e 0x1ce200dca150036) (w 0x3745c740258a1e 0x141c029c73f0e82 0x1b0439f885f0e72 0x374528873281bb)) (q (w 0x19ac278852081bb 0x5661e485ce82af 0x5ce0128a670e4d 0x69e45788a70871) (w 0x37c399873f0402 0x5cc2958053012e 0x94393405381ba 0x1da012c09500a6))) (q (q (w 0x132c12e40538052 0x1ce42808024812b 0x22740e682b4804b 0xf741e5844104e6) (w 0x37e1db836a81bb 0x11020b9c4130a69 0x1f41b641c38756 0x93e1db836e8407)) (q (w 0xcd41b6841b01c5 0x105c03f84bf065e 0x16dc44c83d510ee 0x70c44c83bd0f22) (w 0xa0630d8c1881c7 0x97214ec505101d 0x143c14e429f9082 0xa962cc8912853b))))) (q (q (q (q (w 0x1d6a15ac281053a 0x167429c42cb9162 0xb2e16582eb882e 0x12b434285d1053d) (w 0x1d743ab84870a2a 0xbac133861b0ec2 0x99e1658b3705e6 0x1b6a14fc6771439)) (q (w 0x9413383b1075e 0x38e14082b501c6 0x1ec20b828f0251 0xa94071807b85e6) (w 0x9f460c40e38502 0x2ee2071c0e304ee 0xa6c05b4129810a 0x4741de88a6816f))) (q (q (w 0x1e440e08795113a 0x79405b86c703d6 0x2de0718129038e 0x79405b81910e8d) (w 0x1ec36140b781c6 0xa940f289a5122a 0x5c361407b84ee 0x186c3b0875b023a)) (q (w 0x70c59b82eb00f6 0x141400d407b84ee 0x282436d411d829e 0x1fe2094c1c7122a) (w 0x2cdc412881d03e2 0x4a4489859d1892 0x7bc3374191823a 0x3124489859d0322)))) (q (q (q (w 0xa9459b811d0252 0x2dc13b81c300f6 0x9dc0e8407b81c6 0x2de03d878511fe) (w 0x2dc03d82070f09 0x4b203dc07b02ee 0x162402f40b7823e 0x38e5c380191726)) (q (w 0xe1208ec1850301 0x994220411f876e 0x4b61df85228253 0x1b920bbc2750049) (w 0x25140de41818c0a 0x4b20c0c6f90302 0x235c1a441858792 0x30c42924191840e))) (q (q (w 0x706289849b045e 0x23c40e1c41306d5 0x24b4229808083d7 0x103c1f18b0d018a) (w 0x15443a281eb1486 0x1c1c3a486a70272 0x1d8412a875b0382 0x1c3a8874b0eae)) (q (w 0x1d1c00c8be50d86 0x78a040c5130322 0x70c52140c5886a 0x62c2aa80c500b2) (w 0x95404084dd0082 0x1c3a8874b0ec2 0x1d1c00c8be50d86 0x1661a485130322)))))))) (q (q (q (q (q (q (q (w 0x1642c085070ebd 0x6443a380190ec2 0x19c202cc7570a26 0x210409e80819422) (w 0x3163ad805905e6 0x160445b801900bd 0x1d8202fc75f0a26 0x162409cc7470032)) (q (w 0x4e209ec5130b46 0x4e20c8c3c9075a 0x4e628983c903ba 0x1d84062c0c504b9) (w 0x1d6c09c84a90ab2 0x1645f2805f027a 0x1d1c104849e8273 0x149409e81390b1a))) (q (q (w 0x164179820d17ca 0x2fd402941398eae 0x46c219822f0e0e 0x14ac2ac85130566) (w 0x1d6c28484a90906 0x312029c05f027a 0x4f43ad85590952 0x14c3a3858d0ec2)) (q (w 0x1d5c02f81390d86 0x316289819100b2 0x144c00c85cf0e8d 0x2ed20e0c0c50323) (w 0x15fc19841c3877e 0x12dc25e875b004a 0x2f6c20982370a6a 0x7ae28980190ec2)))) (q (q (q (w 0x2fd42bf8029020d 0x8c003811b0eb6 0x482014c7070916 0x59c00982bb003a) (w 0x1834045814d08ca 0x54c42885f90ba6 0x17b42f985ef130e 0x65c58881450bd6)) (q (w 0x1d4c11b802505d2 0xeec29c84a30972 0x290c5258403173e 0x1a9c08d802303d6) (w 0xec4270875f0a7e 0x97417980150916 0x308452b401380be 0x104c10d401d973e))) (q (q (w 0x4c3a3801d1486 0x1d1a009c75f00be 0x76289809f045e 0x7438380131769) (w 0x7619f81388027 0x17e00382070e8d 0x1d2c02c83cf0ea2 0x292c64841078026)) (q (w 0x1d441df806b04e6 0x1d7c3ab810700be 0xde01b817880bf 0x1b0a035c40f07fe) (w 0x17a083c751000e 0x4865e885891702 0x1d441df8b810025 0x1d5c00e86c3000e))))) (q (q (q (q (w 0xf3c0ef810682a7 0x41c0a9874a820f 0xe52083c5890242 0x4c12d41218242) (w 0x2e0400e86c30546 0x41c3a381210e96 0x17c57b40138eae 0x4e436185890ebe)) (q (w 0x147a009cb7f0026 0x144c3a3822f093e 0x314009805905e6 0xefc029875680bf) (w 0x1d4402f83cf0e96 0x1d5a029c747000e 0xf3c3a580530052 0x8bc3a8805f077e))) (q (q (w 0x4c2898747000e 0xa610389e08027 0xcfc36140138026 0x4c36181390026) (w 0x1d2c1e78bb28027 0x2e343ad405380b2 0x81c52b8759092a 0xf143a983810e8e)) (q (w 0x1643a583cf0ea2 0x1d8400c8053116e 0x1d82029c5130026 0x3141dd80130322) (w 0x7c402940598776 0x4c3b080590ea6 0x70202cc757176a 0x4c3b087570386)))) (q (q (q (w 0x295c3a3405980b2 0x144c00987610032 0x17e02c875b027a 0x3fc222890f059d) (w 0x12dc4af8a42818b 0x28c03285070ebe 0x173c1ef84f9018a 0x16f41798377027a)) (q (w 0xb5c439869b0c8a 0x172417d834705f2 0x81c44280150762 0xba423884650986) (w 0x1c1c3ab86410b9a 0x1643ad805f092e 0x1d1c029801d0d86 0x4c3b085130032))) (q (q (w 0x17c07c81b080bf 0x1d8400c8747040e 0x1643ad85130026 0x17c442814a80bf) (w 0x643a382e9040e 0xec400987610a26 0x7600e86c300a6 0x1d6c09e88a711fd)) (q (w 0x81c00e875300b2 0x1d8428980190e8e 0xc243a8401d8026 0x643a3801d11f6) (w 0x4f428980130ec2 0x7612e80590eb6 0xf2c1c282ff0851 0x14e1ee836b081a)))))) (q (q (q (q (q (w 0x1bc202cc01d16f1 0x5ea02fca990812 0x1b1a02fc05f0816 0x141c3c940a38332) (w 0x31653a878b14ea 0x3e6130862301e9 0x8bc5ca821710b1 0x3fe5fb8513018a)) (q (w 0x1b52083c00d0d7d 0x1b72090c507068a 0x552090c121068a 0x3041668003001e) (w 0x11ac06c80d70186 0x1be444f898500ca 0x21841e7879f0d66 0x14b44bb84af094e))) (q (q (w 0x179c43185ef0ca6 0x814305860d0c22 0x15641f5823f0a0e 0xe0d081f30236) (w 0x3041a585b10065 0x19405f80d70186 0x12140a4889f04ba 0x1ae40d081f31022)) (q (w 0x17bc30585e70f4a 0x40430785d10c1a 0x46c1f58701047a 0x24ba001c5590006) (w 0x4840018b930a0e 0x3e404e80ff0172 0x144c06280190b12 0xce5a48b4e8007)))) (q (q (q (w 0x1b5200bc0171139 0xc01240c1800e 0x204c00c878a8007 0x208400c80848187) (w 0x35e2098304818b 0x9206cc93f0031 0x23e401240f581ea 0xbe017802481f3)) (q (w 0xfac1f9891b0d79 0x48621e830481ff 0x2ef209cc50f0039 0x1b545ca83050616) (w 0xefc4578bc2827b 0x1b541de8a2b0d9e 0x54e06c86c68297 0x10f429a417b8dbe))) (q (q (w 0x52c49f86da8323 0x6c658580248297 0x35e5cf80d70639 0x293a0e0c4ad0d05) (w 0xeec5de41c38336 0x1b5436486370da2 0x235c52b825d0936 0x52c06c86c70b32)) (q (w 0x1b6c105815b0db2 0x36c5e141df927e 0xa9c1a140db8542 0xc5c57f41eb8556) (w 0x82c0ad81df0dbe 0xada0f7c93f0db6 0x3fc33286bd022a 0x143c361841d126a))))) (q (q (q (q (w 0x2bdc1c7813f0d9e 0x160406d86c70afe 0x52c10586df00ea 0x1b6436a889d083e) (w 0x82c0ad858103d6 0x7bc142893f0db6 0xab427181df0dbe 0x77c36f858103de)) (q (w 0x24fc36d820b02b6 0x36e13d802480eb 0x1d424f83cf1779 0x24fc36d85230a42) (w 0x8045d840758daa 0x1d649f86db00ea 0x4f207fc43907bd 0x2c841c1855109da))) (q (q (w 0x215c457849501fe 0x36436f8baf0d86 0x1d449f86db0296 0x1b540f08bc280eb) (w 0x24fc36d80750d8e 0x16042cc817a80eb 0x1d649f86db00ea 0x1d42097c12f059d)) (q (w 0x48c21f413d81aa 0x1f40688429161a 0xd6c1eb83d507ba 0x48e03e824e81a3) (w 0x920bdc0750db9 0x2cac037416f82de 0xd4400b406f86a2 0x2034286828d00de)))) (q (q (q (w 0x207c085874e802f 0x31411786d906a2 0x1be00b878f0a26 0x142c3ad41df8a12) (w 0x1b640ef87e9068a 0x1e3c28980c5045e 0x207200bc06f002e 0x2072037c0170492)) (q (w 0x5c401240c59052 0x77e532802482e3 0x63c0a6811d030d 0x2a9a08ec8510dd6) (w 0x230c012414d8022 0x63e1368024830f 0xa0a0f5c4b90049 0x12f401241ef82ca))) (q (q (w 0x82613f802483e3 0x2a7210dca230049 0x1314012423f82ca 0x96e5ac80248493) (w 0x92130cbcb0049 0x1740124267883a 0x7660ec802480bb 0x92136c5b50049)) (q (w 0x59403d4125824a 0x961a7802480f7 0x30a0b2c12b0f09 0x144c1e482758a0e) (w 0x9ee1e483bd0f26 0x9ec00c8275104d 0x9ee28983c9077a 0x4aa13fc0db0875))))))) (q (q (q (q (q (q (w 0x144c096852307b2 0xa0e10081868503 0x1e4c45783bf05b9 0x9ec100828104fe) (w 0x494124427b8506 0x9ec1d68213031e 0x306060878a824b 0xeb406a80070725)) (q (w 0xeb422e8a3501b6 0x36c233424984f6 0x354140ca3504ff 0x494124827b075a) (w 0x49613d83ad08aa 0x9261b7851b03a9 0xc124807d17a9 0xbba124c1250b02))) (q (q (w 0x26142a78aeb0602 0xeec074820103b6 0x4942c080030492 0x28d2001c201034e) (w 0x64001815d01b6 0x36c0ca40038a26 0xe0018a35031e 0x9a2060c0c10fc9)) (q (w 0x222074c5130032 0xc53e81258006 0x160407480a282bb 0x57604b815d0b32) (w 0x63e00182810f09 0xc0038ba50105 0xfc04141a7913e 0x16340c781a70d9e)))) (q (q (q (w 0x63e0ae889f0006 0x61c0b2827f03a1 0x144c0ae818f0256 0x5ea0aec2010006) (w 0xc0ae80d5000e 0x2d542dc4125824a 0x57444f81250432 0xfc0cc8082824b)) (q (w 0x57406a8125113e 0x1c7a001c2830006 0xa4112403f80de 0x157c41085770ade) (w 0x190c0ab40838ae6 0x2352092c20711ba 0x87c0974157840e 0x30ba097c5890546))) (q (q (w 0x16240ab415d89e2 0x55c2c4812482af 0xa840ae812e824b 0xe0412a4125824a) (w 0x30428680d4825f 0x162422e8201025a 0x4b447f4157824a 0x5960ab858902bb)) (q (w 0x143406082210e35 0x5ee1b18165024a 0x1b3c35f83bf00ad 0x340bd820d0b12) (w 0x138409280850a26 0x59202bc16503ca 0xc4c0f1417b841a 0x5ec2c485550822))))) (q (q (q (q (w 0x1b2400387ac830f 0xefc28780c0831f 0x55c092817b0026 0x4a0d3c5890a3e) (w 0x9260ab820d8a1e 0x268c15d809906fd 0x17bc31e88330c1a 0x65c0aa85eb0bda)) (q (w 0x9ca04cc2390282 0xe7c04c82a903d6 0x6b400a87f305d2 0x92406086d50f66) (w 0xaac04e81a708d6 0x9741778187050a 0x5940f2805702f6 0x2142c481570026))) (q (q (w 0x15e09784e1024a 0x3041ca82010419 0x9541ed8353024a 0x1b7400387ec825f) (w 0x1fcc174809882af 0x2114287847f002a 0x130c056409983d6 0xba404c828515fe)) (q (w 0x5542fa850f0fe6 0x211423f8141002a 0x7ac0cb825d025e 0xec42708125010a) (w 0x4bc02b80d7108a 0x1d401181070026 0x138409280850a26 0xd9a011c5891672)))) (q (q (q (w 0x4bc2c483bb1496 0x8c07f88ae8133 0x162409780570132 0x8c00382468047) (w 0x494042858900ea 0xaac158402389c2 0x8c04e81b90b12 0x54415480128047)) (q (w 0x8c15440578046 0x7bc0e840998026 0x26400182010172 0x15e02b8023024a) (w 0x15c0ab85070181 0x138409280850046 0x217c2c482468047 0x15e28880230b12))) (q (q (w 0x26611b824b04c1 0x15c00981050045 0x9c45cb40138b12 0x3a4042850d01da) (w 0xc1c06a84e10026 0x15e4d4828c8047 0x21400c885f0fdd 0x4c28984e100ae)) (q (w 0x8e011801d0a22 0x209c02bc50b0039 0x1654042801901d2 0x144c27080230b46) (w 0x2e0407140238026 0x1ef4270884d02d6 0x64011812b11b6 0x4c28982b30186)))))) (q (q (q (q (q (w 0x38e0018138815b 0x1c940f980151622 0x1b7c30685ef015a 0x8c09588db0f7a) (w 0x144c15980c30032 0x26411540e98026 0x8c36f81f3028e 0x144c00c804b0e06)) (q (w 0x94458340998026 0x740018b35032e 0x46c1d887030132 0x7cc413808d0096) (w 0xacc06186df002a 0x8c09588db0f7a 0x141c00985130032 0x4c28982b30186))) (q (q (w 0x2b4392409981d2 0x4c28980190132 0x43c12b82f08133 0x3a6011889c815b) (w 0x88c076c1e114f1 0x742d180e9114e 0x138404c80850a1e 0x4160f087ba81ff)) (q (w 0x2142d184950a41 0x72087c4e10132 0x27c042412581da 0x2b204fc4e10132) (w 0x4be00e80ad8282 0x168c0ec853704e2 0x1ecc4ab812e82a3 0xc2c10d86f90daa)))) (q (q (q (w 0x168c4898023079e 0x1c6c2708099010a 0x168c2e780ff013e 0x20442708099010a) (w 0x3fc408409f81fe 0x9dc6168b30825f 0x5940a886f882cb 0x8c36a84e10b46)) (q (w 0x7ac056812482a3 0xa3408787b302a2 0x59437c80230daa 0x138404c80850b46) (w 0x27e07f809f025e 0x4bc04f815b0e35 0x3b447f409f81fe 0x26404283bf051a))) (q (q (w 0x168c291809f09c2 0x14242708099010a 0x16c3548422813f 0x16e171831906b2) (w 0x168c453809f0519 0x138404c808501d2 0x144c10382748133 0x26204fc0990026)) (q (w 0x24843de40ad840e 0x21400c812b011a 0x144c270809f015a 0x2361fd80230026) (w 0x44a02dc05b06d5 0x6402585130032 0x2b404280130a26 0x4c28980c309c2))))) (q (q (q (q (w 0x80404c404b815a 0x74077812a813f 0x144c27080850032 0x8c056809f0026) (w 0xbc40a380c281d3 0x7412680e90f7a 0x8c36f811b013e 0x640258703011a)) (q (w 0x144c27080ad010a 0x21400c882f0026 0x144c0098099015a 0x36c220401389c2) (w 0xac0b0820e8047 0x59c1448287037e 0x17ec15d8a1b02d2 0xeb4168402b8c26))) (q (q (w 0x1af408581bc8097 0x181c37c8703045e 0x144c0c086e90032 0x8bc00c8702811b) (w 0x88410e86bd0dd2 0x1be2046c513011a 0x1ba204cc2010272 0x16642c087030032)) (q (w 0x27e5f587010a26 0x1c04418808d1315 0x2b6009809917d6 0x1bcc00380290dd1) (w 0x1bb41ed83cf0d7a 0x1c0404c8af7015a 0xe0424f402997d6 0x23400985210a46)))) (q (q (q (w 0x235a056c099013e 0x26445380a9079e 0x1ba404f8beb0e02 0x1c0c05685130032) (w 0x1bd2054c0130052 0x148424f82e1171a 0x1c0c05680a90de6 0x26404f825d0052)) (q (w 0xa600986fd011a 0x1be401485010dfd 0x14ac200805e8053 0x2361e5827280bf) (w 0x6b41db805305dd 0x2661dc80a680a7 0xc8204fc85b1425 0x124403b40a98792))) (q (q (w 0x84c161802880ef 0x141c0f08826815b 0x58a074c8251026 0x6ec03383f1017e) (w 0x185c2d581890bee 0x286c16f81830942 0x118c07281c302ce 0x12b421b814902da)) (q (w 0x9440038145090a 0x182c32c85f90bce 0x183c2e8860d0bde 0x66c0f9857f0276) (w 0x1e9c35d80c3017f 0x209400988210006 0x3a43ca816b0e4a 0x3a43ca812b036e))))))))) (q (q (q (q (q (q (q (q (w 0xd2072c097104a 0x4ac0898035877e 0x3a641280e5012e 0x2c5c109812d1815) (w 0x39441280e90f2a 0x39641282971026 0x392074c25b0051 0x39640981750366)) (q (w 0x1da076c11503cd 0x7203bc19b0962 0x2f2411b850b01c2 0xce0198aea81c3) (w 0xfac1fc831b0051 0x221c08c825c81df 0x4c04180e50d1e 0x12c4001805681ff))) (q (q (w 0x15c07f80e080af 0x4c3f9880d01de 0x4c219821f12c6 0x15e5d385070a56) (w 0x144c00c8c4f0f09 0x15c42f805701ca 0x15c1e48c4e80af 0x640cc81a480af)) (q (w 0x15e02b80e50a26 0x15e02b83d30111 0x144c00c8b7d048d 0x30a070c05701ca) (w 0xc8c40840ef8a26 0x38402b850f01de 0x6410880a280af 0x1fea051c0970a26)))) (q (q (q (w 0x7207fc7bb0c6e 0x39407080570146 0x20444c480ee80af 0x972051c0570a12) (w 0x4c3d987f30162 0x28c1e383d907b6 0x28c28680568147 0x28e207831c80af)) (q (w 0x79428981d516e9 0x2c403e8abc8163 0x144c5ba82b3008a 0x16041ed85b8808b) (w 0x2f7400380e50d7e 0x2c638a82710e16 0x19442a985d11401 0x44423583a3050a))) (q (q (w 0x15fc08a83f3069a 0x160422e88b30a42 0x1c05080e50d7e 0x1c2c5ee80290e1e) (w 0x8dc138827d0162 0x4c01f800306c6 0x2861f687290e42 0x2fda058cab701c9)) (q (w 0x86408340e184e2 0x64072872103ca 0x3be1f680e10e16 0x1c5405c8b9903dd) (w 0x6407280030142 0xfb439080e10e16 0x1c8a05cc0ef0a56 0x39407780b904d6))))) (q (q (q (q (w 0x1c84070870b0032 0x286050871507da 0x186c01440b9946a 0x3be05c86b081c3) (w 0x1e4203fc07f0051 0x8fc3c741078032 0x743ae410f832e 0x44e0e487ea8223)) (q (w 0x466200840b14a9 0x14c1d380dd0351 0x2dc15581130882 0x12dc0f5831d0462) (w 0x23ac01e83d50026 0x14c06b811280a7 0x242029c3d50026 0x14c1e68131064e))) (q (q (w 0x242029c8eb07aa 0x1c0a58131087a 0x14e47583d500a6 0x138429a88551549) (w 0xaac1ea81190076 0x14c08c8091016e 0xf61ea88eb007a 0x1552029c2650195)) (q (w 0x14a01ec3d5007a 0x5e2029c4411236 0xf61ea803d06ba 0x8401e83fd0609) (w 0xda010c03d081e 0xf5418e840f0802 0xde25b80218042 0xdc010840b0609)))) (q (q (q (w 0x48425b80a301a6 0x11bc23e871a8043 0x64201ec25d006f 0x24618e84b707aa) (w 0x39400986e7020d 0x140c08940a38042 0x394009810707aa 0x140c06a40b78042)) (q (w 0x4c280810681a7 0x34402d40d781ca 0x52c05b83cd0246 0xf5404884010042) (w 0x8a40648a8080b7 0x27a43048603110e 0x1dcc2b281f70516 0x4c08380d70f16))) (q (q (w 0x2f04010823701ca 0x100429c81350052 0x34c02d83d50122 0xf5400980e5020e) (w 0x972010c0a30042 0x255c373405b81ce 0xf5404884010042 0x2de28781108147)) (q (w 0x255c00980a31429 0x8404883d50802 0x28e1ff836e8123 0xa2064c1570f25) (w 0x22c401440d1880a 0x35e533882281a7 0x208c427807d0085 0x28a021c1c718ae)))))) (q (q (q (q (q (w 0x212c53040a3879a 0x203c49680c281bb 0x1cc03d80288187 0x1034072407380da) (w 0x41e15580e480f7 0x239c09e80891625 0x44e55587eb009e 0x50c221800106f9)) (q (w 0x15fc27584e7129e 0x17bc304863d03e6 0x81430785d10c1a 0xdf421381368003) (w 0x5540a6809b0b62 0x26e31e8479023a 0xba08cc2630051 0xbe12680290496))) (q (q (w 0x27208ec3cb01c9 0x9b2017c239005e 0x4c3d041218826 0x160449141238f46) (w 0x141400c80e5024b 0xc740f884130a6a 0x1ae1df806a8257 0x9643d983cf0651)) (q (w 0x40430685df00d6 0x203c104852f0052 0xacc28780c3153e 0x4ac201802f038e) (w 0x7a400c80e5001a 0x15fc035412f80ea 0x640728a9f101e 0x4ac097850f0ab2)))) (q (q (q (w 0x1ac0928b9e80d7 0x1414095801901ca 0x1ae0038113012e 0x15f440880211019) (w 0x49615985710af6 0x4ae35b80130d69 0x1eda097c0131245 0x1f6a098c7b90026)) (q (w 0x3b42bf8505025e 0xaa4035802900da 0x7a400c80e5001a 0x143c550406d8a0a) (w 0x4bc07840ed8552 0x1414154806b01da 0x156420b85350afe 0x1b400381130552))) (q (q (w 0x9741cd809a81db 0x143c359879f0fe6 0x160434b8b4d013a 0x44c0368417053a) (w 0x1a40388065000e 0x65c0a0802f1256 0x2bc30685ef0c12 0x1ac0f4800d01da)) (q (w 0x141400c80e50552 0x4c3ed402f8236 0xbe2828923005e 0xbc15980210fb5) (w 0x13341b640698552 0x3c41ee89a300ca 0xefc010808d00d6 0xaa41e580070226))))) (q (q (q (q (w 0x64072800d005e 0x1b6159850503d2 0x16ec4ec80a70f65 0xefc287806d0c02) (w 0x7a400683dd0282 0x44c046806b01e2 0x141400c80e5000e 0xacc154802f0042)) (q (w 0x36282892300d2 0x1e12010c3cd0405 0x159400c402f8226 0x5e009801680d3) (w 0x112035cb3b00ad 0x4c041404583ea 0x1c61da817c80db 0x189a021c0030085))) (q (q (w 0x44c5be40838026 0x26e0858056811b 0x15a057c1dd00ad 0x4c43e404b8096) (w 0x2d61da80b480af 0x702076c4850385 0x434164410b890a 0x260048278825f)) (q (w 0x39209ac3b90711 0x160407241378b1a 0x5062c180e4827b 0x3920a1c2a101c9) (w 0xabc0724147886a 0x53615680e48293 0x3920a8c3ad01c9 0x155407241558aa6)))) (q (q (q (w 0x3962a880e482b7 0x10c20b1c53f085d 0x106401441658a7e 0x1e603c802882d7) (w 0xa20bac26f0051 0x33c065402984fa 0x33606780cc8197 0x7ba018c0cf0061)) (q (w 0x127c4c240cf819e 0x3943ba815a82f3 0x606083822c82f7 0x60e28988bb0135) (w 0xb1c07d88c902c5 0x1dfc31b87870066 0xbc042820b0e62 0x82c29140339472))) (q (q (w 0x147444e40fb93f6 0x3ec4fd8183027e 0x27ec5668a39005e 0xf3c4578c1881f7) (w 0x58e4fd8a39005e 0x3ec0b18bfd1831 0x115207dc01313f6 0x97415c87870c6e)) (q (w 0x3ec51c802f010a 0x58c119877e82c7 0x3b20b1ca39005e 0x1e1c476870b0102) (w 0x28e401783cf0006 0x226a040c0850996 0x1c2a087c4ad021e 0x4c040810f0066))))))) (q (q (q (q (q (q (w 0x1e2c00180fb010a 0xf3c0b183bd0ab2 0x1dfc12e8a39005e 0xeec01981788103) (w 0xbcc12e86370f0e 0x4c0b183bd0102 0x3ec51c802f010a 0x206105812c8067)) (q (w 0x654019c0331831 0x3ee08381da810b 0x1e42019c25f0065 0x43e3c580850a02) (w 0x2634558807f1525 0x58e003811300d2 0x426201810912bd 0x5e604e82410221))) (q (q (w 0x56a0c1c14302a9 0x7dc3c541438286 0x312c0ad41878daa 0x47e03d811e8313) (w 0x552072c07b01c9 0x43405a414d829a 0x13a05ac06500fe 0xf442244025804a)) (q (w 0x4cc0274191809e 0xa2c49287f2832b 0x14043b981ff12c6 0x45455a8609110e) (w 0x65413280290142 0x6403480250322 0xf601e8514804b 0x1a400c81918766)))) (q (q (q (w 0x2034186825c832b 0x1dcc14581950122 0x2ad430686810a02 0x36c01480a1021a) (w 0x64034823704ca 0x2712050c02501b2 0x223c232841f05ce 0xe843f9825d0996)) (q (w 0x203425185150342 0x1a404881b50c52 0x9406c8019009e 0x198c0c8871b0142) (w 0x9406c801900d2 0x940ca80d88323 0x68404a84e6832b 0x6d4314880d0946))) (q (q (w 0x19cc0ca80958122 0x13c03480190322 0x620c8c71b0142 0x2840278069012a) (w 0x64434285d10e36 0xa2c4d08772812b 0x13840d18165050a 0x59600c85130566)) (q (w 0x5c20cacc090ee5 0x220c0c68197153e 0x5940348773032a 0x36400c83b30236) (w 0xa2c0b141658e36 0x1a24309809502ca 0x28401280d90322 0x9600f80190a02))))) (q (q (q (q (w 0x1dcc0ce8a3104b9 0x24dc11b826501b6 0x1be026809100de 0x107c09a8093018d) (w 0x28a42a587f3101a 0x18242808887124a 0x238c06c80691562 0x9941b88019009e)) (q (w 0x9740fe81d1046e 0x9600f802500de 0x362037c771003d 0x24e00c807d016a) (w 0x7ac34487b70b7a 0x43429e85150346 0x3d406c840300e2 0x13c03480f90266))) (q (q (w 0x27bc00f826500de 0x1fca04ac019004a 0xe7404983dd049e 0x140428a87b3075e) (w 0x6bc30685df0d02 0x6403489ef012a 0x1bc012801f009e 0x2440ce803e812b)) (q (w 0xfe12887b5057a 0x364038805b0a29 0x183434089bd00fa 0x13c00c8069007e) (w 0x2d613383ec8143 0x7c00c80950142 0x6204ac06f004a 0x270418f40a1816a)))) (q (q (q (w 0x107c05e84a1062a 0x8a43cf822701ee 0x123407385490a96 0x13c28a8501013a) (w 0x64034894904a2 0x54c471870e816b 0xacc05a8071075e 0x221c301804f0032)) (q (w 0xfc30686810c12 0x1fca05ac0690142 0x1ecc0a9839d065a 0x121c28a804d00e2) (w 0x1a0405a809107ba 0xacc050803f0c1a 0xfe02780690032 0x1c41ce800b02a5))) (q (q (w 0x1a0428085150f66 0x1a415981af0c1a 0x5f2005c01913de 0x1f41b783dd075e) (w 0xacc1c7807102a6 0x1eda026c019009e 0x132411e80910156 0x24c0eb40a18ece)) (q (w 0x1a2430985bd0142 0x2c06d804d0a2a 0x6404a803f13de 0x9400f804f00d2) (w 0xa4429e400b80de 0x1fc014834106e6 0x7c012800b009e 0x7dc47181528017)))))) (q (q (q (q (q (w 0x64022804f0566 0x2e00c86e70016 0x31440784830f71 0x2cc406401f890e) (w 0x9640788110026 0xc7201fc1410361 0x11629c833301a2 0x302026c0f91021)) (q (w 0xc72027c07900fe 0x13c026406982d6 0x8f40ca406f8566 0x4741d984db0346) (w 0x484407831d1482 0x1c6a049c6d5021a 0xc03e809304ce 0x2c01f880d01b6))) (q (q (w 0xfe026806f1022 0x36c01f8b510181 0x203c27f82b31022 0x13fc407403f8006) (w 0x1be08c8180809b 0x24e159804f109d 0x256159804f18a1 0xe6c000847904b9)) (q (w 0xfd41f7886300aa 0x1acc16a80250c16 0xacc060804f0f3e 0x65c04986d503e6) (w 0x94c29580950e36 0x20342ba803f0966 0x22ba000c80f0026 0x402ac3bf02a2)))) (q (q (q (w 0x6415980930182 0xd040614001901e 0x30400088110052 0x75a000c2b30126) (w 0xacc02788110052 0x2042000c00109fe 0x61a027c4ff0616 0xf2049c2b310b6)) (q (w 0x183434080930742 0x43401f825118ca 0x1b5438d81250002 0x474029403d90b6) (w 0x27041d9813501e6 0x29c3cd88e1028e 0x1fcc1dc825d006e 0x1a0405d87b3007a))) (q (q (w 0x1c6c0cb8c650c1a 0x13c092803f04a2 0x1b5408680930016 0x24ea01bc00110b6) (w 0x47c06f83010606 0x1c41d083b30fe6 0x216c36a800b009e 0x5040ad403d806e)) (q (w 0xa1440684ff1022 0x183416282bf033a 0xe2404380a50bbe 0x14e086812504a2) (w 0xbbc0738c0d0719 0x19402983b904ba 0x4340498125007e 0xf4000885b0daa))))) (q (q (q (q (w 0x5040c440538016 0x267c344880d0c26 0x13fc408805b0a2a 0xfc12880531386) (w 0x434049804f024a 0xf4000885b0daa 0x50429a40538016 0x4ba02dc80d1542)) (q (w 0x204404c805b091a 0xfc029814709fe 0x1b54005804f0002 0xda01ec03d10b6) (w 0x144c06e803d013e 0xdc59a880e806f 0x12c08a82c1050a 0x20340ce800104a2))) (q (q (w 0x203c100803f0026 0x284c38d403d806e 0xf4027c6d503e6 0xddc027405386ee) (w 0xe8c1ed87b2809f 0x4f408985b907e6 0x16e0c988110136 0x194c027804b022a)) (q (w 0x14c305861110c6 0x203400c8001007e 0xdc40782010026 0x218c329805a809f) (w 0xf408a860b0c22 0x64000803f0096 0x203c1008013101a 0x23dc093403d806e)))) (q (q (q (w 0xf3c23587b305b6 0x204409e88af10ae 0x64128839b0326 0x203c009880d033a) (w 0x4086803f006e 0x16e0a8812c80a7 0x183c43185d100a6 0x30408682c50c16)) (q (w 0xacc027803d0daa 0x67400c800104a2 0x80401f8013101a 0x1c6a01ec037101e) (w 0x943d981f31656 0x204425983f901fa 0x304453813d02a2 0x6412882b30daa))) (q (q (w 0x258c4078013101a 0xfc100803d0fe6 0x601b880f0002 0x117440880350181) (w 0x42ac857f0aea 0xdc4078013101a 0xccc5c540018566 0x40f0878a804b)) (q (w 0xde1a6829e806b 0xf601a80891021 0x203407e84cf0f65 0x1b540c280130966) (w 0x8dc0ba803d00d6 0x43c582131232 0xf600180351022 0x139c26581370a45)))))))) (q (q (q (q (q (q (w 0x9141e7825d08f2 0x1a542e880770f66 0x43c582130326 0xf438d819b0966) (w 0x1b4009880d0006 0x1e2c05680351022 0x4b4122403d8002 0xf41e480351022)) (q (w 0x134000878b0426 0xd44668810806b 0x1e2c0fd80010f16 0xd608180018002) (w 0x239201ec0011881 0x43ab85350806 0xf40b987e4807f 0x27201fc03f063a))) (q (q (w 0x1141f2824312ba 0x1d5c0f8831d0a72 0x11611b803f0002 0x3c412b80690065) (w 0x43ab804502f2 0x203c009803f0566 0x1f92019c0010dce 0x7c418e8a41007a)) (q (w 0xa62022c177007e 0x4373880f0026 0x287403981ca809b 0xf43f283cf0f66) (w 0x4c406819b0b9e 0x27cc01982b3101e 0x13436a81ed008a 0x1b9c38d80010eae)))) (q (q (q (w 0x40ae40338002 0x136019880f043a 0x50c0c182d90859 0x173c1e787b30c6e) (w 0xf43f288a70fe6 0x97402280f1009a 0x203c009821d002e 0xce01a8033007e)) (q (w 0x401985990649 0xf442f87e48067 0x3436a880f027a 0x1e2c00580010eae) (w 0x2e00086e70066 0x2044000850b0ead 0x2e28380018016 0x1e42019c2190095))) (q (q (w 0xa429c4035810a 0x208c08e805f007b 0x201fc1110066 0x2c01f80458a1e) (w 0x44201fc0010a02 0x17c0a5803d001a 0x1404000404b823a 0x13e0a586dc809b)) (q (w 0x4b400682010221 0x55c411804f02a2 0xfc01a804b0016 0x8d201fc0010a02) (w 0x1434017404b820e 0x33402540538002 0x1f404781cf019e 0x2dc03e80430146))))) (q (q (q (q (w 0x14ac029803f0002 0x2dc000404389fe 0xf7426680208097 0x1f441180a3023a) (w 0x14c021804b0066 0x10e048881c8043 0x17e00085010041 0x141c027800d00b1)) (q (w 0x79402d8aae80b3 0x3c0bf860e80b7 0xcc41628011002a 0x12b42428197028a) (w 0x1a61cf8af8802b 0x15640a8801517ad 0x208c08e8022802b 0x19c03140238006))) (q (q (w 0x5842d581f9052a 0x5b423182e502be 0x17e432c85ef02ce 0x11c305860d0092) (w 0xa140a482bb00c2 0x514086814d02aa 0x12b42428251032e 0x1adc3d180e50ff2)) (q (w 0x62c03d81e2808f 0x11c26e817b0082 0x16c1b1800109c2 0x10c094809d08aa) (w 0x8c02784551046 0xd8c0118251002a 0x14c02d800100b2 0x17c005804f021a)))) (q (q (q (w 0x4280803f021e 0x3405786be802b 0x5438580b9003a 0x742808720803b) (w 0x33a00ac001002a 0x53c00d401d81f6 0x1b6c0a880808047 0x44402a801a807f)) (q (w 0x53c010803f001a 0x134029810f002a 0x7600e8936802b 0x13400a80b10095) (w 0x14c42d8bfa802b 0x322010c00b0dba 0x343af809701d2 0x170c016403f8f26))) (q (q (w 0x19640b4846302da 0x182c008800f0bf2 0x8dc007c2051092 0x1214256803703a6) (w 0x1c0098b5f103e 0x1d7c03f81f30236 0x460a28197001a 0x15f424483b31529)) (q (w 0xfc0cb80111046 0x25c064800100fe 0x1d7c0f980150236 0x2c0108793001a) (w 0xc02688228023 0x843c9800d0ebe 0xecc64f402d8016 0x207c00988230912)))))) (q (q (q (q (q (w 0x7cc008802d017e 0x2c3c986b90f4a 0x4601080150002 0x1c8c00680ef0e0d) (w 0x4601080110e16 0x8609e81411039 0xb600085010095 0xba01fc0db01c1)) (q (w 0x3441a0808314a6 0xa4010803d0a6e 0x1d442d8052807b 0x1972020c011005a) (w 0xc3e7402b8056 0xd2a021c00d0222 0x177c2e880a50116 0x8f4080860d0c1e))) (q (q (w 0x3e40328181013a 0x14f4251805d07c2 0x46c1cd825d0086 0x121400a857f03e6) (w 0xfc06d81a10002 0x1e8c003802f0022 0x3408880030d6e 0x5ba023c041006a)) (q (w 0x32c01d81c50062 0x1740a3818107d2 0x11c3fc80430a7a 0x36c001803f0242) (w 0xbc008800d0222 0xd42708041000e 0x46c003800e8063 0x6840f98145006e)))) (q (q (q (w 0x3e2bf84ad090a 0x3c11d806f0139 0x3e01a800d0222 0x196405f82d308c5) (w 0x4ec198860b000a 0x514256800f04a2 0x15fc24281a10062 0x7cc00a811b0002)) (q (w 0x21f2002c041006a 0x182001c0db0006 0x4c404e806914e2 0xeec1e781ab0fee) (w 0x46c00988af0402 0x5140cb81f3002a 0x3408880210006 0xac084400f8002))) (q (q (w 0x20c1f0889d039a 0x65c3e785350946 0x2740018251028a 0x4239805704ca) (w 0xfa40a480ca8007 0x14d4041814702b6 0x99412e80030f9e 0xf4007881d00ae)) (q (w 0x14091812b0042 0x46c0f98111005e 0x5401a800d000e 0x140402080970022) (w 0x2e409c40038002 0x13400180010e42 0x1600b80228007 0x6a003c2210135))))) (q (w 0x4280814f01c6 0x1e4628400d8006 0x322007c04b0006 0x752008c02f0a12) (w 0x85c007801100fe 0xc0a7804b0036 0x7c0010a02 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,100),(1,12886278270),(2,11342381168),(3,1139547609217966233),(4,7261375016351812522042289601888272),(5,125),(6,12885934124),(7,138551351033884),(9,2040049),(10,1032288),(12,8523808833),(13,16643981352),(14,623979815028390224324402192413),(15,136355549610089),(18,9445872508402316836909),(20,139100905971740),(22,180),(23,14228652116),(25,136901345615968),(26,12885884992),(28,12953567413),(34,53),(37,1474680),(38,121),(40,129661463554701342867070988),(53,136903493427353),(70,1157562007659970644),(78,1523770),(84,1121514517668733024),(86,136902151151644),(88,12953493630),(91,12080578661),(92,136901345738792),(105,117110941851676),(106,140751716917332),(107,1116998822607683704),(118,111225898279995991528939561),(127,623986464710450696023807156321),(130,9187379374747850604616),(133,111225898279991042317328425),(135,1572928),(136,12080578612),(139,316951037621280721450104913982),(150,1153058408100200544),(158,141304224751742),(159,1153058408234655913),(172,136903694753888),(199,954873082366459969),(207,16913465464),(239,12953493548),(274,105561170247744),(302,102),(329,14093889002891899265055),(374,3763523139640452431888),(484,141303955857504),(783,3449161),(841,99136086609449551411879961),(920,136903694819497),(946,2292179711696774761222180664901661),(1050,1153060608667033781),(1056,111225861386506744732852297),(1064,3383655),(1091,3383679),(1095,316951037621280720899744858153),(1101,314470926117851349313292787760),(1102,14362804376),(1125,1121506820281933977),(1151,1736884),(1170,14093889002891899494462),(1179,12617949353),(1180,12953575568),(1186,139101174407337),(1288,1022603762376659779316093870181),(1289,117659892261016),(1326,316951037621280721450104766512),(1331,16980123829),(1348,14093889002892973006895),(1397,1121518367436087494),(1427,13208440776058035019846),(1450,119309360898197),(1485,1153058407294869673),(1499,12953542840),(1576,12148088980)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2287717 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x24da003c0070035 0x3c001804b0052 0x1c017400f809a 0x460028002800f) (w 0xc0a788cb0035 0x1d943dc4017805a 0x2d5200fc4e1003e 0x4f42918c51042a)) (q (w 0x8540078015003e 0x4256802d0006 0x5c0068011033a 0x1e001814f000e) (w 0x53c00d813d1735 0x1d92008c003005a 0x5e1b1818f0906 0x6c09e813f1425))) (q (q (w 0x6740088017005e 0x40038005095a 0x3400a8003029e 0x72002c02d001e) (w 0xc002819f042e 0x1404016800f001a 0xb4058810f0002 0x20d413880248007)) (q (w 0x1e05c8720800b 0x299c4118013103d 0xc00c8225005a 0x23fa006c04d0016) (w 0xc00c803501ae 0x640568034801f 0x3e47f800f0006 0xd400780d30095)))) (q (q (q (w 0x3e00580030032 0xd44118a670095 0x428380030032 0x23fc04680d48023) (w 0x4e00880010a1a 0x1cc400340158016 0x5400883cf0096 0x2bac02886d0802f)) (q (w 0x2c9c00482e7004e 0x2974428841f01d6 0x19c433c889b111e 0x66c25684cb01da) (w 0x342b38001090a 0x5c12e81590006 0xd4035800f05e6 0x541e780030032))) (q (q (w 0x25143dd40098022 0x564a280fe801f 0x5433883bb1421 0x159c00084ad1082) (w 0x1c009800f001a 0xd4004804b0022 0x1e12e80030032 0x6401a80090209)) (q (w 0x26008804b0006 0x1c1e4812d0025 0x6401a80110426 0x1e005804b0006) (w 0xd427085990009 0x3400180110032 0xa4c54482ec800b 0x2744928049022e))))) (q (q (w 0xe45db82851272 0x187c00286dd0d26 0x42c3388673110e 0x4c0358009069a) (w 0x12b42b3804b0426 0x440018019006a 0x340008007090a 0x2a4019889c800b)) (q (w 0x1402281110426 0x440018019006a 0x1600085010016 0x2da003c0190069) (w 0x14000804d03be 0x142808006800b 0x30002 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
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
  intro h58 h81 h91 h105 h122 h123 h125
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u7 := Z300
  have u71 := Z301
  have u17 := (R u81 Z811 81)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u81 Z1276 81) 91) 121)
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u82 := (R u113 (R u81 (R u65 Z847 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z853 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 Z856 65) 81) 113)
  have u114 := (R u121 (R u113 (R u81 Z2523 81) 113) 121)
  have u115 := (R u121 (R u113 (R u81 Z2529 81) 113) 121)
  have u117 := (R u121 (R u113 (R u81 Z2532 81) 113) 121)
  have good : Claims4 f s2287717 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),(R Z4148 u115 115),(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,(R u91 Z1424 91),Z2358,Z3568⟩,⟨(R (R Z487 u66 66) u73 73),Z1547,Z2658,Z3860⟩,⟨Z759,Z1847,(R u58 (R u57 Z2948 57) 58),Z3978⟩,⟨(R u7 Z1146 7),(R Z2195 u59 59),Z3291,Z4068⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4164,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,Z1440,Z2383,Z3656⟩,⟨Z567,(R u91 Z1586 91),(R u37 Z2716 37),Z3886⟩,⟨Z790,(R u37 Z1906 37),(R (R Z3100 u122 122) u123 123),Z3996⟩,⟨Z1200,Z2233,Z3307,Z4095⟩⟩,⟨⟨(R u71 Z330 71),Z1505,Z2435,Z3721⟩,⟨Z605,Z1630,(R (R Z2804 u114 114) u117 117),Z3941⟩,⟨Z875,(R u101 (R u71 Z1997 71) 101),Z3219,Z4015⟩,⟨Z1229,Z2255,Z3372,Z4115⟩⟩,⟨⟨(R u1 Z398 1),Z1531,Z2560,Z3786⟩,⟨Z701,Z1749,Z2859,Z3960⟩,⟨Z1032,Z2060,Z3268,Z4033⟩,⟨(R (R u91 (R Z1392 u83 83) 91) u123 123),Z2276,Z3436,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4152,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u91 Z1428 91),Z2367,Z3614⟩,⟨Z497,Z1556,Z2662,Z3864⟩,⟨Z768,Z1865,(R u58 (R u57 Z2952 57) 58),Z3983⟩,⟨(R u71 Z1165 71),(R (R Z2219 u105 105) u123 123),Z3295,Z4072⟩⟩,⟨⟨Z264,(R (R Z1470 u25 25) u61 61),Z2392,Z3663⟩,⟨Z571,(R u91 Z1591 91),Z2764,Z3907⟩,⟨Z796,(R u101 Z1932 101),(R Z3104 u122 122),Z4001⟩,⟨Z1210,Z2237,Z3315,Z4103⟩⟩,⟨⟨Z334,Z1510,Z2458,Z3756⟩,⟨Z635,Z1641,Z2810,Z3948⟩,⟨Z880,Z2022,(R (R Z3233 u59 59) u61 61),Z4020⟩,⟨Z1305,Z2260,Z3385,Z4119⟩⟩,⟨⟨Z443,Z1535,(R (R Z2618 u49 49) u59 59),Z3792⟩,⟨(R u7 Z722 7),Z1773,Z2884,Z3965⟩,⟨Z1102,Z2156,Z3273,Z4054⟩,⟨Z1406,(R (R Z2325 u105 105) u125 125),Z3458,Z4136⟩⟩⟩,⟨⟨⟨⟨Z158,(R Z4156 u114 114),Z158,Z158⟩,Z1432,Z2371,Z3618⟩,⟨(R u91 Z529 91),Z1568,Z2666,Z3874⟩,⟨Z772,(R u37 Z1879 37),(R u58 (R u57 Z2956 57) 58),Z3988⟩,⟨Z1184,Z2224,Z3299,Z4076⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R (R Z1497 u85 85) u125 125),Z2415,Z3689⟩,⟨Z577,Z1603,Z2768,Z3925⟩,⟨Z802,(R u101 Z1938 101),Z3200,Z4007⟩,⟨Z1217,Z2241,Z3321,Z4107⟩⟩,⟨⟨Z360,Z1514,Z2464,Z3761⟩,⟨Z664,Z1658,Z2817,Z3952⟩,⟨Z992,Z2031,(R (R Z3258 u123 123) u125 125),Z4025⟩,⟨(R (R (R Z1336 u82 82) u89 89) u122 122),Z2264,Z3397,Z4124⟩⟩,⟨⟨Z454,Z1539,Z2650,Z3826⟩,⟨(R u71 Z740 71),(R (R (R Z1817 u67 67) u97 97) u115 115),Z2892,Z3970⟩,⟨(R (R Z1124 u82 82) u85 85),(R (R Z2167 u105 105) u122 122),Z3277,Z4058⟩,⟨Z1410,Z2333,Z3512,Z4140⟩⟩⟩,⟨⟨⟨⟨Z185,(R Z4160 u115 115),Z185,Z185⟩,Z1436,Z2375,Z3635⟩,⟨Z547,Z1581,Z2692,Z3881⟩,⟨Z776,(R u101 Z1891 101),Z3096,Z3992⟩,⟨Z1194,Z2229,Z3303,Z4085⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1501,Z2430,Z3710⟩,⟨Z597,Z1616,Z2794,Z3935⟩,⟨Z806,(R u37 (R u7 Z1971 7) 37),(R (R Z3207 u122 122) u125 125),(R Z4011 u114 114)⟩,⟨Z1225,Z2251,Z3333,Z4111⟩⟩,⟨⟨(R u71 Z368 71),Z1518,Z2484,Z3776⟩,⟨Z678,Z1724,Z2830,Z3956⟩,⟨(R (R Z1018 u82 82) u83 83),Z2051,Z3264,(R Z4029 u115 115)⟩,⟨(R u91 (R (R Z1388 u83 83) u89 89) 91),Z2268,Z3427,Z4128⟩⟩,⟨⟨Z478,Z1543,Z2654,Z3831⟩,⟨(R u71 Z748 71),Z1842,Z2909,(R Z3974 u114 114)⟩,⟨(R u7 Z1135 7),Z2188,Z3281,Z4062⟩,⟨Z1414,Z2345,Z3528,Z4144⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z41 1),Z4149,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u91 Z1425 91),Z2361,Z3589⟩,⟨(R (R Z488 u66 66) u73 73),Z1550,Z2659,Z3861⟩,⟨Z761,Z1848,(R u58 (R u57 Z2949 57) 58),Z3979⟩,⟨(R u7 Z1148 7),Z2203,Z3292,Z4069⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4165,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,Z1446,Z2385,Z3658⟩,⟨Z568,Z1588,Z2753,Z3897⟩,⟨Z791,(R u37 Z1907 37),(R (R Z3101 u122 122) u123 123),Z3997⟩,⟨Z1201,Z2234,Z3308,Z4097⟩⟩,⟨⟨(R u71 Z331 71),Z1506,Z2437,Z3722⟩,⟨Z609,Z1631,Z2806,Z3942⟩,⟨Z876,(R u101 (R u71 Z1999 71) 101),Z3221,Z4016⟩,⟨Z1232,Z2256,Z3375,Z4116⟩⟩,⟨⟨(R (R Z410 u25 25) u41 41),Z1532,(R Z2564 u49 49),Z3787⟩,⟨Z704,(R (R (R Z1761 u66 66) u97 97) u114 114),Z2863,Z3961⟩,⟨(R (R Z1049 u5 5) u17 17),Z2117,Z3270,Z4050⟩,⟨(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u123 123),(R u101 Z2304 101),Z3437,Z4133⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4153 u114 114) u115 115),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u91 Z1429 91),Z2368,Z3615⟩,⟨Z500,Z1557,Z2663,Z3866⟩,⟨Z769,Z1868,(R u58 (R u57 Z2953 57) 58),Z3984⟩,⟨(R u71 Z1175 71),(R (R Z2220 u105 105) u123 123),Z3296,(R Z4073 u114 114)⟩⟩,⟨⟨Z267,Z1476,Z2409,Z3665⟩,⟨Z572,(R u91 Z1592 91),Z2765,Z3915⟩,⟨Z798,(R u101 Z1933 101),Z3158,Z4002⟩,⟨Z1212,Z2238,Z3317,Z4104⟩⟩,⟨⟨(R u7 Z335 7),Z1511,Z2460,Z3758⟩,⟨(R (R Z646 u69 69) u73 73),Z1654,Z2811,Z3949⟩,⟨Z882,Z2025,(R (R Z3234 u59 59) u61 61),Z4022⟩,⟨(R Z1309 u25 25),Z2261,Z3386,(R Z4120 u114 114)⟩⟩,⟨⟨Z451,Z1536,Z2647,Z3820⟩,⟨(R u7 Z725 7),Z1787,Z2885,Z3966⟩,⟨Z1117,(R (R Z2164 u105 105) u122 122),Z3274,Z4055⟩,⟨Z1407,Z2329,Z3508,Z4137⟩⟩⟩,⟨⟨⟨⟨Z159,(R Z4157 u114 114),Z159,Z159⟩,Z1433,Z2372,Z3619⟩,⟨(R u91 Z538 91),Z1569,Z2667,Z3875⟩,⟨Z773,(R u37 Z1880 37),Z3052,Z3989⟩,⟨Z1187,Z2226,Z3300,Z4077⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z1498 u85 85) u89 89) u125 125),Z2418,Z3690⟩,⟨Z581,Z1606,Z2771,(R Z3927 u114 114)⟩,⟨Z803,(R u101 Z1939 101),Z3204,Z4008⟩,⟨Z1220,Z2242,Z3322,(R Z4108 u114 114)⟩⟩,⟨⟨(R u71 Z361 71),Z1515,Z2468,Z3762⟩,⟨Z671,(R u37 (R u1 Z1666 1) 37),Z2821,Z3953⟩,⟨Z994,Z2033,(R (R Z3259 u123 123) u125 125),Z4026⟩,⟨(R (R Z1337 u89 89) u122 122),Z2265,Z3403,Z4125⟩⟩,⟨⟨Z456,Z1540,Z2651,Z3828⟩,⟨(R u71 Z742 71),Z1818,Z2896,Z3971⟩,⟨(R (R Z1125 u82 82) u85 85),(R (R Z2168 u105 105) u122 122),Z3278,(R Z4059 u114 114)⟩,⟨Z1411,Z2342,Z3514,(R Z4141 u114 114)⟩⟩⟩,⟨⟨⟨⟨Z186,(R Z4161 u115 115),Z186,Z186⟩,Z1437,Z2377,Z3651⟩,⟨Z548,Z1582,Z2693,Z3883⟩,⟨Z777,(R u101 Z1895 101),Z3097,(R Z3993 u114 114)⟩,⟨Z1195,Z2230,Z3304,Z4087⟩⟩,⟨⟨(R u71 Z320 71),Z1502,Z2432,Z3715⟩,⟨Z598,Z1627,Z2795,Z3937⟩,⟨Z807,(R u37 (R u7 Z1973 7) 37),(R Z3208 u125 125),(R Z4012 u115 115)⟩,⟨Z1226,Z2252,Z3335,Z4112⟩⟩,⟨⟨(R u71 Z369 71),Z1519,Z2485,Z3780⟩,⟨Z685,Z1726,Z2841,Z3957⟩,⟨(R (R Z1020 u82 82) u83 83),Z2054,Z3265,Z4030⟩,⟨(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u123 123),Z2269,Z3432,Z4129⟩⟩,⟨⟨Z479,Z1544,Z2655,Z3832⟩,⟨(R u71 Z749 71),Z1843,Z2910,(R Z3975 u115 115)⟩,⟨(R u7 Z1137 7),(R (R Z2191 u41 41) u59 59),Z3282,Z4063⟩,⟨(R u91 Z1421 91),Z2348,Z3534,Z4145⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4150,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u91 Z1426 91),Z2365,Z3596⟩,⟨(R (R Z490 u66 66) u73 73),Z1553,Z2660,Z3862⟩,⟨Z764,Z1854,(R u58 (R u57 Z2950 57) 58),Z3980⟩,⟨(R u7 Z1149 7),(R (R Z2217 u105 105) u123 123),Z3293,Z4070⟩⟩,⟨⟨⟨Z247,Z4166,Z247,Z247⟩,Z1447,Z2388,Z3660⟩,⟨Z569,Z1589,Z2754,Z3899⟩,⟨Z794,(R u37 Z1908 37),(R (R Z3102 u122 122) u123 123),Z3998⟩,⟨Z1202,Z2235,Z3309,Z4099⟩⟩,⟨⟨(R u71 Z332 71),Z1507,Z2455,Z3724⟩,⟨Z612,Z1632,Z2807,Z3944⟩,⟨Z877,(R u101 (R u71 Z2000 71) 101),Z3231,Z4018⟩,⟨Z1233,Z2257,Z3382,Z4117⟩⟩,⟨⟨Z440,Z1533,(R (R Z2615 u49 49) u59 59),Z3789⟩,⟨(R u7 Z713 7),(R (R (R Z1763 u66 66) u97 97) u114 114),Z2880,Z3962⟩,⟨Z1076,Z2135,Z3271,Z4051⟩,⟨Z1394,(R u101 Z2311 101),Z3439,(R Z4134 u114 114)⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z4154 u114 114),Z141,Z141⟩,(R u91 Z1430 91),Z2369,Z3616⟩,⟨(R Z519 u27 27),Z1562,Z2664,Z3868⟩,⟨Z770,Z1869,(R u58 (R u57 Z2954 57) 58),Z3985⟩,⟨Z1182,(R (R Z2222 u105 105) u123 123),Z3297,(R Z4074 u115 115)⟩⟩,⟨⟨(R Z269 u5 5),(R (R (R Z1495 u85 85) u89 89) u125 125),Z2411,Z3666⟩,⟨Z574,(R u91 Z1597 91),Z2766,Z3921⟩,⟨Z799,(R u101 Z1936 101),(R Z3182 u61 61),Z4005⟩,⟨Z1213,Z2239,Z3318,Z4105⟩⟩,⟨⟨(R u7 Z339 7),Z1512,Z2461,Z3759⟩,⟨(R (R Z647 u69 69) u73 73),Z1655,Z2813,Z3950⟩,⟨Z924,Z2028,(R Z3236 u59 59),Z4023⟩,⟨Z1326,Z2262,Z3388,(R Z4121 u114 114)⟩⟩,⟨⟨Z452,Z1537,Z2648,Z3823⟩,⟨(R u71 Z736 71),Z1791,Z2886,Z3968⟩,⟨Z1122,(R Z2165 u105 105),Z3275,Z4056⟩,⟨Z1408,Z2330,Z3509,Z4138⟩⟩⟩,⟨⟨⟨⟨Z161,(R Z4158 u115 115),Z161,Z161⟩,Z1434,Z2373,Z3620⟩,⟨(R (R Z541 u67 67) u73 73),(R Z1579 u27 27),Z2690,Z3877⟩,⟨Z774,(R u37 (R Z1888 u5 5) 37),(R Z3077 u59 59),Z3990⟩,⟨Z1191,Z2227,Z3301,Z4078⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z1499 u85 85) u89 89) u125 125),Z2420,Z3691⟩,⟨Z589,Z1609,Z2772,Z3931⟩,⟨Z804,(R u101 Z1941 101),(R (R Z3205 u122 122) u125 125),Z4009⟩,⟨Z1222,Z2243,Z3324,(R Z4109 u115 115)⟩⟩,⟨⟨(R u71 Z365 71),Z1516,Z2480,Z3763⟩,⟨Z673,(R u37 (R u1 Z1672 1) 37),Z2824,(R Z3954 u114 114)⟩,⟨Z996,Z2034,(R (R Z3260 u123 123) u125 125),Z4027⟩,⟨(R (R (R Z1338 u82 82) u89 89) u122 122),Z2266,Z3413,Z4126⟩⟩,⟨⟨Z459,Z1541,Z2652,Z3829⟩,⟨(R u71 Z745 71),Z1831,Z2903,Z3972⟩,⟨(R Z1126 u85 85),(R Z2169 u122 122),Z3279,(R Z4060 u115 115)⟩,⟨Z1412,Z2343,Z3515,(R Z4142 u115 115)⟩⟩⟩,⟨⟨⟨⟨Z187,Z4162,Z187,Z187⟩,Z1438,Z2380,Z3652⟩,⟨Z554,(R u91 Z1584 91),(R (R Z2694 u114 114) u115 115),Z3884⟩,⟨Z787,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3098,(R Z3994 u115 115)⟩,⟨Z1197,Z2231,Z3305,Z4089⟩⟩,⟨⟨(R u71 Z321 71),Z1503,Z2433,Z3716⟩,⟨Z599,Z1628,Z2799,Z3939⟩,⟨Z808,(R u37 (R u7 Z1974 7) 37),(R (R Z3209 u122 122) u125 125),Z4013⟩,⟨Z1227,Z2253,Z3339,Z4113⟩⟩,⟨⟨Z386,Z1520,Z2486,Z3783⟩,⟨Z690,Z1728,(R (R Z2855 u115 115) u117 117),Z3958⟩,⟨(R Z1021 u83 83),Z2057,Z3266,Z4031⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u123 123),Z2270,Z3433,Z4130⟩⟩,⟨⟨Z482,Z1545,Z2656,Z3854⟩,⟨(R u71 Z751 71),Z1844,Z2911,Z3976⟩,⟨(R u7 Z1139 7),(R (R Z2193 u41 41) u59 59),Z3283,Z4064⟩,⟨(R u91 Z1422 91),Z2354,Z3536,Z4146⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4151,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u91 Z1427 91),Z2366,Z3610⟩,⟨Z493,Z1555,Z2661,Z3863⟩,⟨Z765,Z1860,(R u58 (R u57 Z2951 57) 58),Z3981⟩,⟨Z1151,(R Z2218 u105 105),Z3294,Z4071⟩⟩,⟨⟨⟨Z261,Z4167,Z261,Z261⟩,(R (R Z1469 u25 25) u61 61),Z2389,Z3661⟩,⟨Z570,(R u91 Z1590 91),Z2755,Z3903⟩,⟨Z795,(R u37 Z1912 37),(R Z3103 u123 123),Z3999⟩,⟨Z1209,Z2236,Z3314,Z4101⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z1508,Z2456,Z3746⟩,⟨Z628,Z1634,Z2808,Z3945⟩,⟨Z879,Z2011,(R (R Z3232 u59 59) u61 61),Z4019⟩,⟨Z1288,Z2259,Z3384,Z4118⟩⟩,⟨⟨Z441,Z1534,(R (R Z2616 u49 49) u59 59),Z3791⟩,⟨(R u7 Z716 7),Z1765,Z2881,Z3964⟩,⟨Z1098,(R Z2139 u41 41),Z3272,Z4053⟩,⟨Z1405,(R u101 Z2317 101),Z3452,(R Z4135 u115 115)⟩⟩⟩,⟨⟨⟨⟨Z155,(R Z4155 u114 114),Z155,Z155⟩,Z1431,Z2370,Z3617⟩,⟨(R u91 Z525 91),Z1563,Z2665,Z3873⟩,⟨Z771,(R u37 Z1873 37),(R u58 (R u57 Z2955 57) 58),Z3987⟩,⟨Z1183,Z2223,Z3298,Z4075⟩⟩,⟨⟨Z293,(R (R Z1496 u89 89) u125 125),Z2414,Z3670⟩,⟨Z576,(R u91 Z1598 91),Z2767,Z3923⟩,⟨Z801,(R u101 Z1937 101),Z3199,Z4006⟩,⟨Z1215,Z2240,Z3319,Z4106⟩⟩,⟨⟨(R u7 Z341 7),Z1513,Z2462,Z3760⟩,⟨Z652,Z1657,Z2815,Z3951⟩,⟨Z970,Z2029,Z3247,Z4024⟩,⟨(R (R Z1335 u82 82) u89 89),Z2263,Z3390,(R Z4123 u115 115)⟩⟩,⟨⟨Z453,Z1538,Z2649,Z3824⟩,⟨(R u71 Z739 71),(R (R (R Z1814 u67 67) u97 97) u115 115),Z2891,Z3969⟩,⟨(R (R Z1123 u82 82) u85 85),(R (R Z2166 u105 105) u122 122),Z3276,Z4057⟩,⟨Z1409,Z2332,Z3510,Z4139⟩⟩⟩,⟨⟨⟨⟨Z184,(R Z4159 u115 115),Z184,Z184⟩,Z1435,Z2374,Z3632⟩,⟨Z546,(R u91 Z1580 91),Z2691,Z3880⟩,⟨Z775,(R u101 Z1889 101),Z3095,Z3991⟩,⟨Z1193,Z2228,Z3302,Z4079⟩⟩,⟨⟨(R u7 Z316 7),Z1500,Z2427,Z3708⟩,⟨Z594,Z1610,Z2793,Z3933⟩,⟨Z805,(R u37 (R u7 Z1962 7) 37),(R (R Z3206 u122 122) u125 125),Z4010⟩,⟨Z1224,Z2250,Z3328,Z4110⟩⟩,⟨⟨(R u71 Z366 71),Z1517,Z2482,Z3764⟩,⟨Z675,Z1712,Z2829,(R Z3955 u115 115)⟩,⟨(R (R Z1017 u82 82) u83 83),Z2035,(R Z3262 u123 123),(R Z4028 u114 114)⟩,⟨(R (R (R Z1339 u82 82) u89 89) u122 122),Z2267,Z3424,Z4127⟩⟩,⟨⟨Z465,Z1542,Z2653,Z3830⟩,⟨(R u71 Z746 71),Z1839,Z2906,Z3973⟩,⟨(R (R Z1127 u82 82) u85 85),Z2170,Z3280,Z4061⟩,⟨Z1413,Z2344,Z3517,Z4143⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4163,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,Z1439,Z2382,Z3654⟩,⟨Z563,(R u91 Z1585 91),(R (R Z2696 u114 114) u115 115),Z3885⟩,⟨Z788,Z1905,(R (R Z3099 u122 122) u123 123),Z3995⟩,⟨Z1199,Z2232,Z3306,(R Z4091 u114 114)⟩⟩,⟨⟨(R u71 Z322 71),Z1504,Z2434,Z3719⟩,⟨Z602,Z1629,(R (R Z2802 u114 114) u117 117),Z3940⟩,⟨Z810,(R u101 (R u71 Z1988 71) 101),Z3211,Z4014⟩,⟨Z1228,Z2254,Z3341,Z4114⟩⟩,⟨⟨(R u1 Z389 1),Z1530,Z2487,Z3784⟩,⟨Z697,Z1734,(R (R Z2858 u115 115) u117 117),Z3959⟩,⟨Z1025,Z2058,Z3267,Z4032⟩,⟨(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u123 123),Z2271,Z3434,Z4131⟩⟩,⟨⟨Z485,Z1546,Z2657,Z3858⟩,⟨Z758,Z1845,(R u58 (R u57 Z2947 57) 58),Z3977⟩,⟨(R u7 Z1145 7),(R (R Z2194 u41 41) u59 59),Z3284,Z4067⟩,⟨(R u91 Z1423 91),Z2356,Z3564,(R Z4147 u114 114)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
