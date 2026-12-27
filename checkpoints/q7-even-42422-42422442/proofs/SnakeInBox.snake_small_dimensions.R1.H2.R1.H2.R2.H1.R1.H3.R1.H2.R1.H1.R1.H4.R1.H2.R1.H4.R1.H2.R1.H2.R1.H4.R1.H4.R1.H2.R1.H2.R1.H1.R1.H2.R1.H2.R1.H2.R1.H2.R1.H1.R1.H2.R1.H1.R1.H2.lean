import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit003356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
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

end Q7.Orbit003356
namespace Cert003356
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
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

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
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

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
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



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
private def s24578 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3424633) (lf 155659) (lf 155659)) (node (lf 1351717) (lf 918817891968155672) (lf 1351717) (lf 1351717)) (node (lf 1026937276495052932) (lf 8707493781512778776584) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443547845) (lf 135255768875116) (lf 16443547845) (lf 16443547845))) (node (node (lf 84122371432583) (lf 10939334686) (lf 84122371432583) (lf 84122371432583)) (node (lf 97318390292645) (lf 954875276826345502) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535523156041) (lf 8707754992490189996044) (lf 44535523156041) (lf 44535523156041)) (lf 2007157)) (node (node (lf 26939175837705) (lf 112163272884296) (lf 26939175837705) (lf 26939175837705)) (node (lf 8929043885775664726162) (lf 9298167914032467279916) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103367511432038389123694614) (lf 7969732112650693017622) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3219847)) (node (node (lf 118207768879251) (lf 1008885487810969616) (lf 118207768879251) (lf 118207768879251)) (node (lf 3825541145) (lf 936833943771676680) (lf 3825541145) (lf 3825541145)) (node (lf 8389369941) (lf 17181229094) (lf 8389369941) (lf 8389369941)) (lf 3522869))) (node (node (node (lf 7158066364012550996100) (lf 878285499884830736) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628003282983) (lf 95660598951966) (lf 56628003282983) (lf 56628003282983)) (node (lf 48933166964745) (lf 90169080578056) (lf 48933166964745) (lf 48933166964745)) (lf 16040960235)) (node (node (lf 3020005387) (lf 138549404860446) (lf 3020005387) (lf 3020005387)) (node (lf 8707709976289488437388) (lf 94563234840616) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 123709085556881) (lf 9002803819577788989454) (lf 123709085556881) (lf 123709085556881)) (lf 1135041811574325428)) (node (node (lf 114908697043081) (lf 117653516173379) (lf 114908697043081) (lf 114908697043081)) (node (lf 99517816152213) (lf 9298167915131978907694) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076770979996205891734) (lf 135249997512726) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3211535)) (node (node (lf 31337759301641) (lf 810727102596153360) (lf 31337759301641) (lf 31337759301641)) (node (lf 1466539) (lf 1071941932995690510) (lf 1466539) (lf 1466539)) (node (lf 6376054815) (lf 130853695766576) (lf 6376054815) (lf 6376054815)) (lf 3162439))) (node (node (node (lf 13221601413) (lf 1135014318145765392) (lf 13221601413) (lf 13221601413)) (node (lf 26940786663433) (lf 954857684640038942) (lf 26940786663433) (lf 26940786663433)) (node (lf 100344237589254090412032012) (lf 107761266884616) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 139104127590605)) (node (node (lf 918828891648401546) (lf 138551552344104) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 131403519221927) (lf 116553870278696) (lf 131403519221927) (lf 131403519221927)) (node (lf 64327135043605) (lf 6789077440436839301140) (lf 64327135043605) (lf 64327135043605)) (lf 206716105818168)) (node (node (lf 14161436819) (lf 684626310882066448) (lf 14161436819) (lf 14161436819)) (node (lf 9002857885867424645268) (lf 9298077847537477845046) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510288969) (lf 1153022670682914852) (lf 6510288969) (lf 6510288969)) (lf 3522847)) (node (node (lf 119309428007061) (lf 9298077826646756917264) (lf 119309428007061) (lf 119309428007061)) (node (lf 16980091053) (lf 882795697320525860) (lf 16980091053) (lf 16980091053)) (node (lf 1013431976714764496) (lf 9003074058645175894072) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3391829))) (node (node (node (lf 11208302727) (lf 1008913529116033048) (lf 11208302727) (lf 11208302727)) (node (lf 15772000427) (lf 963869282075574302) (lf 15772000427) (lf 15772000427)) (node (lf 121509793800333) (lf 7231862344203410636812) (lf 121509793800333) (lf 121509793800333)) (lf 131407344877742)) (node (node (lf 783705509597364358) (lf 1135014320024813612) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3288670225) (lf 8264952087519248678956) (lf 3288670225) (lf 3288670225)) (node (lf 134704470204565) (lf 101165002326036) (lf 134704470204565) (lf 134704470204565)) (lf 1153060608667254972)) (node (node (lf 117108257235077) (lf 79169669283856) (lf 117108257235077) (lf 117108257235077)) (node (lf 135802102669463) (lf 8265105227498765598796) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810643) (lf 1153051257985663012) (lf 1810643) (lf 1810643)) (lf 3440941)) (node (node (lf 253969) (lf 954846689523646488) (lf 253969) (lf 253969)) (node (lf 614467) (lf 1098975076504469552) (lf 614467) (lf 614467)) (node (lf 1892515) (lf 134153707094086) (lf 1892515) (lf 1892515)) (lf 3440993)))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 1134990677303164952) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217785703672605851654) (lf 5534689829625983565832) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 17181868148) (lf 1892455) (lf 1892455))) (node (node (lf 79174032212100) (lf 112155286855710) (lf 79174032212100) (lf 79174032212100)) (node (lf 130303739125901) (lf 116553870327838) (lf 130303739125901) (lf 130303739125901)) (node (lf 53331750412361) (lf 8707836057283482812428) (lf 53331750412361) (lf 53331750412361)) (lf 68727329300565)) (node (node (lf 44533509398541) (lf 123151745351747) (lf 44533509398541) (lf 44533509398541)) (node (lf 64324987412517) (lf 8264961095818015064110) (lf 64324987412517) (lf 64324987412517)) (node (lf 122610110881991) (lf 7969786155846221561878) (lf 122610110881991) (lf 122610110881991)) (lf 3416479)) (node (node (lf 819738705199775878) (lf 6715389541134645952528) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12416622745) (lf 738675560435449868) (lf 12416622745) (lf 12416622745)) (node (lf 1024093) (lf 101166881374256) (lf 1024093) (lf 1024093)) (lf 3473719))) (node (node (node (lf 2483101701) (lf 89619861667856) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 112155286634526) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933703852041) (lf 91268592222216) (lf 48933703852041) (lf 48933703852041)) (lf 16040943787)) (node (node (lf 42334217707533) (lf 107213926793256) (lf 42334217707533) (lf 42334217707533)) (node (lf 61026184060943) (lf 95662343831592) (lf 61026184060943) (lf 61026184060943)) (node (lf 15034097808) (lf 108861181181966) (lf 15034097808) (lf 15034097808)) (lf 7986667575)) (node (node (lf 936828446616682632) (lf 963886874261880899) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 103916265447573) (lf 1008905279020531764) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332287348821) (lf 9002758795676143108132) (lf 53332287348821) (lf 53332287348821)) (lf 3277077)) (node (node (lf 31337759285257) (lf 8264952072126085890064) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548349) (lf 891797948303196180) (lf 1548349) (lf 1548349)) (node (lf 1827031) (lf 9003074054247129382960) (lf 1827031) (lf 1827031)) (lf 3457353))) (node (node (node (lf 1105927) (lf 774708756306296856) (lf 1105927) (lf 1105927)) (node (lf 31338833158153) (lf 810743593928343582) (lf 31338833158153) (lf 31338833158153)) (node (lf 130306155323595) (lf 8781623031379431981064) (lf 130306155323595) (lf 130306155323595)) (lf 1135037413930598604)) (node (node (lf 25840603766799) (lf 94568939323436) (lf 25840603766799) (lf 25840603766799)) (node (lf 792729753094504590) (lf 1135019264605519912) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 102762974726246480931749908) (lf 1153003977911222292) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1024123)) (node (node (lf 3556941843) (lf 684626313029550096) (lf 3556941843) (lf 3556941843)) (node (lf 65424633159703) (lf 9298167919530025418806) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441764505) (lf 7969885242734605287460) (lf 119311441764505) (lf 119311441764505)) (lf 3227941)) (node (node (lf 972878684850667668) (lf 9298113855443775946768) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12685090993) (lf 1071946879522947108) (lf 12685090993) (lf 12685090993)) (node (lf 1153045214430691536) (lf 114362363281476) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3408215))) (node (node (node (lf 13355835527) (lf 10939072542) (lf 13355835527) (lf 13355835527)) (node (lf 1417261) (lf 918834384642424862) (lf 1417261) (lf 1417261)) (node (lf 8707800064226900869260) (lf 9002749775282748817420) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7315529777)) (node (node (lf 95667109314694) (lf 954862087988478004) (lf 95667109314694) (lf 95667109314694)) (node (lf 11879702673) (lf 1008900880974020652) (lf 11879702673) (lf 11879702673)) (node (lf 9002984002601856041108) (lf 114359142055956) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 17248936159)) (node (node (lf 954862087250813074) (lf 963849490866094096) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1107986675685277862) (lf 8265105231896812109908) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1827019) (lf 1153018272770555942) (lf 1827019) (lf 1827019)) (lf 3359023)) (node (node (lf 794649) (lf 1008889885857480728) (lf 794649) (lf 794649)) (node (lf 1663171) (lf 1062957274601717828) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 129756331606096) (lf 1990851) (lf 1990851)) (lf 3309923)))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 1204359) (lf 1204359)) (node (lf 125905692565637) (lf 9298077831044803428376) (lf 125905692565637) (lf 125905692565637)) (node (lf 126457193447558) (lf 81372987424776) (lf 126457193447558) (lf 126457193447558)) (lf 6912794663)) (node (node (lf 1006739467) (lf 13086867486) (lf 1006739467) (lf 1006739467)) (node (lf 130304007577741) (lf 1008922871206674462) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750395977) (lf 9003074034455920082956) (lf 53331750395977) (lf 53331750395977)) (lf 139104664461525)) (node (node (lf 5436219409) (lf 112163272900684) (lf 5436219409) (lf 5436219409)) (node (lf 64324987297813) (lf 8265060175009817395246) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804250415255) (lf 8781478923887937257494) (lf 135804250415255) (lf 135804250415255)) (lf 3547567)) (node (node (lf 963870385950048390) (lf 7895981161854204739600) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 499755) (lf 10403020812) (lf 499755) (lf 499755)) (node (lf 14832804045) (lf 7969885249331675054128) (lf 14832804045) (lf 14832804045)) (lf 3391803))) (node (node (node (lf 4630618117) (lf 107212047974416) (lf 4630618117) (lf 4630618117)) (node (lf 1035927981531652258) (lf 123151745089566) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 13758980235) (lf 8707655911099364409352) (lf 13758980235) (lf 13758980235)) (lf 8389501005)) (node (node (lf 112709673787531) (lf 100066497314856) (lf 112709673787531) (lf 112709673787531)) (node (lf 91277957880799342247591950) (lf 98960878764072) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 16309199059) (lf 118756785979406) (lf 16309199059) (lf 16309199059)) (lf 16577781943)) (node (node (lf 936845489248239752) (lf 1135023662652096579) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 103915996881045) (lf 1008905279020580916) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332287348809) (lf 7969786163542802956324) (lf 53332287348809) (lf 53332287348809)) (lf 3440925)) (node (node (lf 84122774184073) (lf 7896026197850478526480) (lf 84122774184073) (lf 84122774184073)) (node (lf 499757) (lf 891797948437413910) (lf 499757) (lf 499757)) (node (lf 123710025179345) (lf 107764488110136) (lf 123710025179345) (lf 123710025179345)) (lf 3457357))) (node (node (node (lf 4764803079) (lf 83567716098072) (lf 4764803079) (lf 4764803079)) (node (lf 10920724719606218129416) (lf 963865983540641822) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 130305886871693) (lf 17180983304) (lf 130305886871693) (lf 130305886871693)) (lf 1135037413527748780)) (node (node (lf 25840603750407) (lf 94568939372588) (lf 25840603750407) (lf 25840603750407)) (node (lf 1071952929991475342) (lf 1135023662652096552) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 134704470319301) (lf 90169885884436) (lf 134704470319301) (lf 134704470319301)) (lf 14020088513050675216444)) (node (node (lf 46732801155093) (lf 7895891089861657165840) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104703966975552176150) (lf 123151745400904) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1008925627905638552) (lf 118758262374436) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3227943)) (node (node (lf 1269899) (lf 83565568311320) (lf 1269899) (lf 1269899)) (node (lf 12617973936) (lf 828753601303609382) (lf 12617973936) (lf 12617973936)) (node (lf 1892581) (lf 130855037943876) (lf 1892581) (lf 1892581)) (lf 3359067))) (node (node (node (lf 7305658333200028598407) (lf 94562496643102) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59926672416805) (lf 1008906378532012062) (lf 59926672416805) (lf 59926672416805)) (node (lf 61028331806795) (lf 7969786150348663422988) (lf 61028331806795) (lf 61028331806795)) (lf 202317522141232)) (node (node (lf 26939175854093) (lf 1008905279020490804) (lf 26939175854093) (lf 26939175854093)) (node (lf 3691421747) (lf 8265060173910305767468) (lf 3691421747) (lf 3691421747)) (node (lf 65427317923927) (lf 130851816718356) (lf 65427317923927) (lf 65427317923927)) (lf 17181819102)) (node (node (lf 1237015) (lf 783705503087001616) (lf 1237015) (lf 1237015)) (node (lf 31339772813353) (lf 698136016694919176) (lf 31339772813353) (lf 31339772813353)) (node (lf 1663131) (lf 9076626837863919976486) (lf 1663131) (lf 1663131)) (lf 3522863)) (node (node (lf 303139) (lf 9297933715856727310360) (lf 303139) (lf 303139)) (node (lf 97926681079912863791333380) (lf 14496784472) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693637) (lf 1153051260938453072) (lf 7315693637) (lf 7315693637)) (lf 3408241)))) (node (node (node (node (lf 1335435) (lf 3539325) (lf 1335435) (lf 1335435)) (node (lf 1026919682161262724) (lf 8265105198911463276568) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 48933166964805) (lf 7969669054559328321544) (lf 48933166964805) (lf 48933166964805)) (lf 16577781959)) (node (node (lf 13624270987) (lf 117660831105054) (lf 13624270987) (lf 13624270987)) (node (lf 8707709976289488486564) (lf 1135030259721961502) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6510223433) (lf 6789149494732342476814) (lf 6510223433) (lf 6510223433)) (lf 1135041812513980628)) (node (node (lf 97316511015049) (lf 1008918479804039244) (lf 97316511015049) (lf 97316511015049)) (node (lf 93091568025198314593222676) (lf 8265096203806836424750) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135804116066455) (lf 118757322850326) (lf 135804116066455) (lf 135804116066455)) (lf 3178765)) (node (node (lf 31337759301653) (lf 7822203192758487072784) (lf 31337759301653) (lf 31337759301653)) (node (lf 11585104751533025017898) (lf 792718756098211854) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 6510338135) (lf 118759067680816) (lf 6510338135) (lf 6510338135)) (lf 3547567))) (node (node (node (lf 11074084997) (lf 1008895936393117712) (lf 11074084997) (lf 11074084997)) (node (lf 26940786663461) (lf 819749693805658142) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388872717) (lf 7969822176946659196936) (lf 44535388872717) (lf 44535388872717)) (lf 68726792233005)) (node (node (lf 112711552835717) (lf 123156241842216) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318524510375) (lf 100060390408232) (lf 97318524510375) (lf 97318524510375)) (node (lf 8929188018558074372242) (lf 17181032462) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 7986913337)) (node (node (lf 12013707411) (lf 1135030262339436640) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759972) (lf 9298167918430513791028) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510288981) (lf 1153018272636338212) (lf 6510288981) (lf 6510288981)) (lf 3408159)) (node (node (lf 119307280507017) (lf 1008885487811231760) (lf 119307280507017) (lf 119307280507017)) (node (lf 1548461) (lf 747687708499165220) (lf 1548461) (lf 1548461)) (node (lf 141302345474265) (lf 129754720993336) (lf 141302345474265) (lf 141302345474265)) (lf 3408207))) (node (node (node (lf 2617434119) (lf 954846689523949592) (lf 2617434119) (lf 2617434119)) (node (lf 7181033515) (lf 98960878764062) (lf 7181033515) (lf 7181033515)) (node (lf 130306960662733) (lf 81373255860236) (lf 130306960662733) (lf 130306960662733)) (lf 7449731119)) (node (node (lf 81605370723237347941498886) (lf 1008900885470511148) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 3288719405) (lf 8264925065921484406828) (lf 3288719405) (lf 3288719405)) (node (lf 134704738771141) (lf 96766955749396) (lf 134704738771141) (lf 134704738771141)) (lf 141304224719069)) (node (node (lf 99516071190675) (lf 774698303697960976) (lf 99516071190675) (lf 99516071190675)) (node (lf 101717107957911) (lf 1008918473160114252) (lf 101717107957911) (lf 101717107957911)) (node (lf 778323) (lf 134151425392676) (lf 778323) (lf 778323)) (lf 3457321)) (node (node (lf 2080563215) (lf 819738698689265688) (lf 2080563215) (lf 2080563215)) (node (lf 17181376688) (lf 1098969578946330662) (lf 17181376688) (lf 17181376688)) (node (lf 1876131) (lf 118760544075846) (lf 1876131) (lf 1876131)) (lf 3490139))) (node (node (node (lf 40134926082057) (lf 107214061027358) (lf 40134926082057) (lf 40134926082057)) (node (lf 90673421238059478307651620) (lf 116553870278686) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 61028197523471) (lf 101164465455116) (lf 61028197523471) (lf 61028197523471)) (lf 16443662515)) (node (node (lf 44531361898505) (lf 1008906378532118582) (lf 44531361898505) (lf 44531361898505)) (node (lf 12148170899) (lf 7896161321232462676012) (lf 12148170899) (lf 12148170899)) (node (lf 65426780905495) (lf 1153051256911921172) (lf 65426780905495) (lf 65426780905495)) (lf 2105569)) (node (node (lf 47832447049751) (lf 918813493921382416) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825655833) (lf 747682759421771784) (lf 3825655833) (lf 3825655833)) (node (lf 6510321741) (lf 118758396592166) (lf 6510321741) (lf 6510321741)) (lf 3391797)) (node (node (lf 1351843) (lf 9297942723055982067736) (lf 1351843) (lf 1351843)) (node (lf 125908377182341) (lf 16510050422) (lf 125908377182341) (lf 125908377182341)) (node (lf 6778560549) (lf 135254426697816) (lf 6778560549) (lf 6778560549)) (lf 3506545))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 29140078370853) (lf 83568118792216) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412670172895966150788) (lf 78074452492296) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547813) (lf 17181802604) (lf 16443547813) (lf 16443547813))) (node (node (lf 84122371432581) (lf 4832387102) (lf 84122371432581) (lf 84122371432581)) (node (lf 130304007577771) (lf 963882476215304222) (lf 130304007577771) (lf 130304007577771)) (node (lf 53331750412365) (lf 114358605185036) (lf 53331750412365) (lf 53331750412365)) (lf 8389566549)) (node (node (lf 44531361882121) (lf 5235081283) (lf 44531361882121) (lf 44531361882121)) (node (lf 1482805) (lf 8264952088618760306734) (lf 1482805) (lf 1482805)) (node (lf 119311441748167) (lf 90170020102166) (lf 119311441748167) (lf 119311441748167)) (lf 3227907)) (node (node (lf 100615582834823) (lf 1134986279256391696) (lf 100615582834823) (lf 100615582834823)) (node (lf 12416639157) (lf 10402988040) (lf 12416639157) (lf 12416639157)) (node (lf 761941) (lf 1153051258119880742) (lf 761941) (lf 761941)) (lf 3359031))) (node (node (node (lf 1089541) (lf 89619861585936) (lf 1089541) (lf 1089541)) (node (lf 30239321546759) (lf 98959536488478) (lf 30239321546759) (lf 30239321546759)) (node (lf 48933703852101) (lf 8707601867903835865096) (lf 48933703852101) (lf 48933703852101)) (lf 15906726091)) (node (node (lf 5167489035) (lf 138546787147806) (lf 5167489035) (lf 5167489035)) (node (lf 1433647) (lf 963864884028997672) (lf 1433647) (lf 1433647)) (node (lf 15034097868) (lf 101164599672846) (lf 15034097868) (lf 15034097868)) (lf 2023543)) (node (node (lf 114910844559501) (lf 123151745400899) (lf 114910844559501) (lf 114910844559501)) (node (lf 134702322573477) (lf 8264961099116549947444) (lf 134702322573477) (lf 134702322573477)) (node (lf 9076798002144061472918) (lf 17181098006) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3244303)) (node (node (lf 1677893641) (lf 7527082309176361648144) (lf 1677893641) (lf 1677893641)) (node (lf 1466523) (lf 1098963530759962638) (lf 1466523) (lf 1466523)) (node (lf 6375989279) (lf 134152230699056) (lf 6375989279) (lf 6375989279)) (lf 3227975))) (node (node (node (lf 11074183301) (lf 83567380250648) (lf 11074183301) (lf 11074183301)) (node (lf 31338833174537) (lf 963864884028997662) (lf 31338833174537) (lf 31338833174537)) (node (lf 100344827939109294114947084) (lf 108860778528776) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 139104127590573)) (node (node (lf 918828891447050372) (lf 783720904101576748) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 131403519221903) (lf 123151745351720) (lf 131403519221903) (lf 131403519221903)) (node (lf 102762974726248130400632900) (lf 7674521155976508391444) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1693418338862694456)) (node (node (lf 7748434236364146507923) (lf 6346364587667236257808) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 1008906378532208694) (lf 1499191) (lf 1499191)) (node (lf 6510288921) (lf 7305793448880598712356) (lf 6510288921) (lf 6510288921)) (lf 3178785)) (node (node (lf 119309428007049) (lf 1008885487811280912) (lf 119309428007049) (lf 119309428007049)) (node (lf 4228309039) (lf 11007123492) (lf 4228309039) (lf 4228309039)) (node (lf 1153045214564942040) (lf 1153051259327840312) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3424597))) (node (node (node (lf 13355786375) (lf 1134996726496591896) (lf 13355786375) (lf 13355786375)) (node (lf 11745452171) (lf 1008905279020367902) (lf 11745452171) (lf 11745452171)) (node (lf 130305886822541) (lf 7305649320498383061004) (lf 130305886822541) (lf 130305886822541)) (lf 7449976913)) (node (node (lf 79174434898054) (lf 95668451000366) (lf 79174434898054) (lf 79174434898054)) (node (lf 11215841098488869093392) (lf 9297969755648862617644) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9003002018649834406084) (lf 8707691946493453205524) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1139544861982818492)) (node (node (lf 117110136316053) (lf 918813493921300496) (lf 117110136316053) (lf 117110136316053)) (node (lf 100617327796375) (lf 9298167931624653324364) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810635) (lf 1153055656032239652) (lf 1810635) (lf 1810635)) (lf 3457325)) (node (node (lf 794655) (lf 963853888912605208) (lf 794655) (lf 794655)) (node (lf 680003) (lf 12349300792) (lf 680003) (lf 680003)) (node (lf 1990891) (lf 135253218738246) (lf 1990891) (lf 1990891)) (lf 3473761)))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (node (lf 88255274414891845003001860) (lf 7822338305145354944536) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217821735768159698950) (lf 6789068426640514777096) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449927751) (lf 17181884534) (lf 7449927751) (lf 7449927751))) (node (node (lf 83572078723204) (lf 112163272884254) (lf 83572078723204) (lf 83572078723204)) (node (lf 103915728511141) (lf 117653516173342) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436465225) (lf 129751768203276) (lf 5436465225) (lf 5436465225)) (lf 68727329169461)) (node (node (lf 3288473609) (lf 123158389325896) (lf 3288473609) (lf 3288473609)) (node (lf 31339638464533) (lf 1008901980485648430) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610110881943) (lf 96767089967126) (lf 122610110881943) (lf 122610110881943)) (lf 3449251)) (node (node (lf 963853893275631750) (lf 774698305577123856) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 101717040857240) (lf 792718755963994124) (lf 101717040857240) (lf 101717040857240)) (node (lf 15101305045) (lf 8707691961886615994416) (lf 15101305045) (lf 15101305045)) (lf 3506487))) (node (node (node (lf 4630585349) (lf 774698305241579536) (lf 4630585349) (lf 4630585349)) (node (lf 100617059360903) (lf 5234819102) (lf 100617059360903) (lf 100617059360903)) (node (lf 12101460473106039095364) (lf 8707610875103090622472) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 15772246187)) (node (node (lf 5167751181) (lf 95668450738216) (lf 5167751181) (lf 5167751181)) (node (lf 61026049777679) (lf 918829986595848232) (lf 61026049777679) (lf 61026049777679)) (node (lf 123159329734800) (lf 8707754993589701623822) (lf 123159329734800) (lf 123159329734800)) (lf 16577880279)) (node (node (lf 7674638247921714299016) (lf 1008922871206674499) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 101716973625493) (lf 1135006070465953844) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106603593) (lf 1153012775078117412) (lf 48934106603593) (lf 48934106603593)) (lf 3162391)) (node (node (lf 3825410057) (lf 9297969740255699828752) (lf 3825410057) (lf 3825410057)) (node (lf 4094074925) (lf 972862741596012564) (lf 4094074925) (lf 4094074925)) (node (lf 1843297) (lf 1153051258790969392) (lf 1843297) (lf 1843297)) (lf 3375437))) (node (node (node (lf 1006706695) (lf 878296495538143256) (lf 1006706695) (lf 1006706695)) (node (lf 31339370061833) (lf 95662343831582) (lf 31339370061833) (lf 31339370061833)) (node (lf 114912724082829) (lf 129751499767816) (lf 114912724082829) (lf 114912724082829)) (lf 1135037413930598572)) (node (node (lf 43432789811215) (lf 107213927022636) (lf 43432789811215) (lf 43432789811215)) (node (lf 1071953480082866342) (lf 123151745400872) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 119311307530437) (lf 7231862348601457147924) (lf 119311307530437) (lf 119311307530437)) (lf 2072701)) (node (node (lf 5704425491) (lf 7526956208386795044880) (lf 5704425491) (lf 5704425491)) (node (lf 93694038668630720082395158) (lf 1008918473160097864) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123709622509721) (lf 108862657576996) (lf 123709622509721) (lf 123709622509721)) (lf 3309861)) (node (node (lf 972878684850667656) (lf 8265105194513416765456) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 17248526521) (lf 140748495478820) (lf 17248526521) (lf 17248526521)) (node (lf 843877) (lf 118760409858116) (lf 843877) (lf 843877)) (lf 3424599))) (node (node (node (lf 11208417415) (lf 4496621598) (lf 11208417415) (lf 11208417415)) (node (lf 26941055131685) (lf 100060793061406) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898132620) (lf 91268860657676) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 202317522370640)) (node (node (lf 1187857) (lf 954870335466537012) (lf 1187857) (lf 1187857)) (node (lf 11879686289) (lf 1135001672419442732) (lf 11879686289) (lf 11879686289)) (node (lf 9003002017000365523092) (lf 8707800032884510294036) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 140753999085790)) (node (node (lf 7822230218758660702340) (lf 1008885487810887696) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1107986675685277846) (lf 9298167936022699835476) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1826971) (lf 101166210285606) (lf 1826971) (lf 1826971)) (lf 3408175)) (node (node (lf 794641) (lf 774702703623634968) (lf 794641) (lf 794641)) (node (lf 1728707) (lf 13288824902) (lf 1728707) (lf 1728707)) (node (lf 1990819) (lf 130855843250256) (lf 1990819) (lf 1990819)) (lf 3285391)))) (node (node (node (node (lf 1335431) (lf 3441021) (lf 1335431) (lf 1335431)) (node (lf 810742502000967812) (lf 1008889885857792024) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1035945575395639430) (lf 8707529810309797806088) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16577847527)) (node (node (lf 9597722763) (lf 116553870237726) (lf 9597722763) (lf 9597722763)) (node (lf 130304812884133) (lf 1135023662652096542) (lf 130304812884133) (lf 130304812884133)) (node (lf 5436448841) (lf 1153051256375050252) (lf 5436448841) (lf 5436448841)) (lf 139104664461493)) (node (node (lf 79724190736521) (lf 954875276826345539) (lf 79724190736521) (lf 79724190736521)) (node (lf 93089501971846011145191444) (lf 9298077843139431333934) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 135804116164807) (lf 107762206408726) (lf 135804116164807) (lf 135804116164807)) (lf 3178761)) (node (node (lf 1253401) (lf 8264916043329066860560) (lf 1253401) (lf 1253401)) (node (lf 516147) (lf 1062934733606715404) (lf 516147) (lf 516147)) (node (lf 16980353237) (lf 108863462883376) (lf 16980353237) (lf 16980353237)) (lf 3440955))) (node (node (node (lf 4630814725) (lf 107212048023568) (lf 4630814725) (lf 4630814725)) (node (lf 1035923583015338118) (lf 138546786926622) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1053954476615417994) (lf 9002803816279254106120) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 8389500973)) (node (node (lf 95117487743109) (lf 10939383848) (lf 95117487743109) (lf 95117487743109)) (node (lf 91277957943850287122169870) (lf 954862082686615592) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14295916691) (lf 129751902421006) (lf 14295916691) (lf 14295916691)) (lf 16577650871)) (node (node (lf 1543675923) (lf 1008923970718318659) (lf 1543675923) (lf 1543675923)) (node (lf 134702859460757) (lf 7896161325630509187124) (lf 134702859460757) (lf 134702859460757)) (node (lf 6510288983) (lf 96768029491236) (lf 6510288983) (lf 6510288983)) (lf 3490077)) (node (node (lf 101715094462613) (lf 8264961079325340647440) (lf 101715094462613) (lf 101715094462613)) (node (lf 8389107757) (lf 936833944711200790) (lf 8389107757) (lf 8389107757)) (node (lf 141302345490649) (lf 108863999754296) (lf 141302345490649) (lf 141302345490649)) (lf 3490125))) (node (node (node (lf 1543626759) (lf 107212584845336) (lf 1543626759) (lf 1543626759)) (node (lf 1400875) (lf 1008901980485435422) (lf 1400875) (lf 1400875)) (node (lf 121510062301381) (lf 6051171644292049518604) (lf 121510062301381) (lf 121510062301381)) (lf 1957999)) (node (node (lf 43433863667727) (lf 107213927071788) (lf 43433863667727) (lf 43433863667727)) (node (lf 1450033) (lf 1008923970718318632) (lf 1450033) (lf 1450033)) (node (lf 117112149942421) (lf 8781388850795878055956) (lf 117112149942421) (lf 117112149942421)) (lf 14020088513050138345532)) (node (node (lf 3556941829) (lf 8264825971336519286800) (lf 3556941829) (lf 3556941829)) (node (lf 93696104730989123407757334) (lf 1008922871206674504) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311374647448) (lf 8707836070477622345764) (lf 119311374647448) (lf 119311374647448)) (lf 3260711)) (node (node (lf 172045) (lf 774702701744472088) (lf 172045) (lf 172045)) (node (lf 140750106329264) (lf 11141341222) (lf 140750106329264) (lf 140750106329264)) (node (lf 1925349) (lf 134153572876356) (lf 1925349) (lf 1925349)) (lf 3391835))) (node (node (node (lf 1122313) (lf 107213926793246) (lf 1122313) (lf 1122313)) (node (lf 59926672416781) (lf 1135007169977434142) (lf 59926672416781) (lf 59926672416781)) (node (lf 61028331806791) (lf 96766418878476) (lf 61028331806791) (lf 61028331806791)) (lf 202317387923504)) (node (node (lf 44531361898509) (lf 1008913530995081268) (lf 44531361898509) (lf 44531361898509)) (node (lf 3691405331) (lf 9298077842039919706156) (lf 3691405331) (lf 3691405331)) (node (lf 65426915254343) (lf 134150351650836) (lf 65426915254343) (lf 65426915254343)) (lf 16510730462)) (node (node (lf 30238650343447) (lf 810727101253877776) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339772813337) (lf 698139315229851656) (lf 31339772813337) (lf 31339772813337)) (node (lf 999920077649821850) (lf 108862791794726) (lf 999920077649821850) (lf 999920077649821850)) (lf 3211569)) (node (node (lf 319523) (lf 783709902878392344) (lf 319523) (lf 319523)) (node (lf 97926681115943859833552900) (lf 15838961772) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693605) (lf 129756868477016) (lf 7315693605) (lf 7315693605)) (lf 3441009)))) (node (node (node (node (lf 1597579) (lf 3383707) (lf 1597579) (lf 1597579)) (node (lf 8412526040113556504708) (lf 9298122867041077215256) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 40136939708425) (lf 82472499068936) (lf 40136939708425) (lf 40136939708425)) (lf 16577781927)) (node (node (lf 13624500363) (lf 123156241842206) (lf 13624500363) (lf 13624500363)) (node (lf 8707655931444491223180) (lf 783720896249823272) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436416017) (lf 91268994875406) (lf 5436416017) (lf 5436416017)) (lf 1135041812513980596)) (node (node (lf 114908697059465) (lf 1135019267223158860) (lf 114908697059465) (lf 114908697059465)) (node (lf 101716973740197) (lf 9298113871936450363438) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798002144061571270) (lf 8781623039076013375510) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3195149)) (node (node (lf 1677910025) (lf 7895990169053459496976) (lf 1677910025) (lf 1677910025)) (node (lf 1548467) (lf 882790748645785614) (lf 1548467) (lf 1548467)) (node (lf 6510338127) (lf 8707836077074692112432) (lf 6510338127) (lf 6510338127)) (lf 3195205))) (node (node (node (lf 13221568645) (lf 1008885487811190800) (lf 13221568645) (lf 13221568645)) (node (lf 31338833174565) (lf 94562832187422) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928820162573) (lf 101164197019656) (lf 59928820162573) (lf 59928820162573)) (lf 139104127639757)) (node (node (lf 774698310208405636) (lf 123151745310760) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318524510351) (lf 1008906378532012072) (lf 97318524510351) (lf 97318524510351)) (node (lf 1744981) (lf 1153051256509267982) (lf 1744981) (lf 1744981)) (lf 7986683961)) (node (node (lf 14161191059) (lf 1135030259721961539) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759956) (lf 1008906378532159542) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5973385289) (lf 101166076067876) (lf 5973385289) (lf 5973385289)) (lf 3440927)) (node (node (lf 119309428007063) (lf 1134986279256653840) (lf 119309428007063) (lf 119309428007063)) (node (lf 2072765) (lf 747687706351681572) (lf 2072765) (lf 2072765)) (node (lf 141302345474257) (lf 134152767569976) (lf 141302345474257) (lf 141302345474257)) (lf 3457359))) (node (node (node (lf 4765048839) (lf 954870333587488792) (lf 4765048839) (lf 4765048839)) (node (lf 90068884478223274941366282) (lf 918833285130780702) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121510062301325) (lf 8707529812508821061644) (lf 121510062301325) (lf 121510062301325)) (lf 13503516619794991923246)) (node (node (lf 81605370723245044590043142) (lf 1008900880973979692) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 3288719401) (lf 9297942734051098345516) (lf 3288719401) (lf 3288719401)) (node (lf 119311307415701) (lf 8707655917696434176020) (lf 119311307415701) (lf 119311307415701)) (lf 1153060609204256988)) (node (node (lf 117108257235091) (lf 783705503086919696) (lf 117108257235091) (lf 117108257235091)) (node (lf 135802102669491) (lf 1135019264605536332) (lf 135802102669491) (lf 135802102669491)) (node (lf 778315) (lf 135250937036836) (lf 778315) (lf 778315)) (lf 3244331)) (node (node (lf 6375596055) (lf 83567715794968) (lf 6375596055) (lf 6375596055)) (node (lf 1597507) (lf 140748629696550) (lf 1597507) (lf 1597507)) (node (lf 1925351) (lf 1153040265150922822) (lf 1925351) (lf 1925351)) (lf 3539291))) (node (node (node (lf 79790579942186610048679940) (lf 98966985670686) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 90673421184014633310388236) (lf 117653516124190) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 100949364644900102929465414) (lf 8707691942095406694412) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16577880243)) (node (node (lf 3288473615) (lf 1008913531129298998) (lf 3288473615) (lf 3288473615)) (node (lf 16308936883) (lf 8265096202707324796972) (lf 16308936883) (lf 16308936883)) (node (lf 103367511432038939215151174) (lf 1153055654958497812) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 17249050849)) (node (node (lf 84022336846697872777953286) (lf 79170072018960) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 31339638497305) (lf 792718755695558664) (lf 31339638497305) (lf 31339638497305)) (node (lf 8389402717) (lf 1153040263003439142) (lf 8389402717) (lf 8389402717)) (lf 3424565)) (node (node (lf 1368227) (lf 810731500642664472) (lf 1368227) (lf 1368227)) (node (lf 1026937276964839618) (lf 2097307) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16443613413) (lf 17181638744) (lf 16443613413) (lf 16443613413)) (lf 3252619))))) (node (node (node (node (node (lf 1106053) (lf 3506553) (lf 1106053) (lf 1106053)) (node (lf 55528357437477) (lf 954846689523990552) (lf 55528357437477) (lf 55528357437477)) (node (lf 1630279) (lf 8707502788712033533960) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 17181818990) (lf 15369543845) (lf 15369543845))) (node (node (lf 684626317392527492) (lf 13086818334) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 95119232770189) (lf 1008918473160097822) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465229) (lf 8707800028486463782924) (lf 5436465229) (lf 5436465229)) (lf 8389566517)) (node (node (lf 3288473613) (lf 116553870278723) (lf 3288473613) (lf 3288473613)) (node (lf 31339638579237) (lf 9297969756748374245422) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804250415315) (lf 9002749780780306956310) (lf 135804250415315) (lf 135804250415315)) (lf 3260675)) (node (node (lf 118207768879239) (lf 6420241635954756255760) (lf 118207768879239) (lf 118207768879239)) (node (lf 101717107974297) (lf 140747891343368) (lf 101717107974297) (lf 101717107974297)) (node (lf 8389369933) (lf 1153055656166457382) (lf 8389369933) (lf 8389369933)) (lf 3408183))) (node (node (node (lf 872488965) (lf 79169333739536) (lf 872488965) (lf 872488965)) (node (lf 88859811084653856798556166) (lf 100059182333982) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535120437257) (lf 9002749773083725561864) (lf 44535120437257) (lf 44535120437257)) (lf 15906726059)) (node (node (lf 3020038157) (lf 138551552344094) (lf 3020038157) (lf 3020038157)) (node (lf 26941189316623) (lf 1008900880973791272) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027423888) (lf 8781478919489890746382) (lf 14027423888) (lf 14027423888)) (lf 7986896983)) (node (node (lf 114910844559497) (lf 123158389325902) (lf 114910844559497) (lf 114910844559497)) (node (lf 134702322573461) (lf 918833285130944564) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076798001593970114710) (lf 91270471270436) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260687)) (node (node (lf 3825410069) (lf 7822230214356251344912) (lf 3825410069) (lf 3825410069)) (node (lf 1400987) (lf 140747891392526) (lf 1400987) (lf 1400987)) (node (lf 15101321431) (lf 135251742343216) (lf 15101321431) (lf 15101321431)) (lf 3375433))) (node (node (node (lf 13221666949) (lf 107212584501272) (lf 13221666949) (lf 13221666949)) (node (lf 31339370061861) (lf 1008900880973791262) (lf 31339370061861) (lf 31339370061861)) (node (lf 100344827939107644646129676) (lf 114358336749576) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 130307497500845)) (node (node (lf 918828891648401540) (lf 878297596391964716) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 96218744414351) (lf 138546787188776) (lf 96218744414351) (lf 96218744414351)) (node (lf 102762089264516544363790356) (lf 7969669061156398088212) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 206716105588792)) (node (node (lf 1220629) (lf 6420151563962208682000) (lf 1220629) (lf 1220629)) (node (lf 31339772698647) (lf 8265096208204882935862) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973286937) (lf 7969876235535350530084) (lf 5973286937) (lf 5973286937)) (lf 3178789)) (node (node (lf 828746454143238280) (lf 1134986279256702992) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4228309023) (lf 11006861348) (lf 4228309023) (lf 4228309023)) (node (lf 1153045214564942032) (lf 1153055657374416952) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3473749))) (node (node (node (lf 10134610055) (lf 1134990677303123992) (lf 10134610055) (lf 10134610055)) (node (lf 15772016811) (lf 1135006070465789982) (lf 15772016811) (lf 15772016811)) (node (lf 8707854109071898132676) (lf 7969732107153134878732) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7449976881)) (node (node (lf 95667176464522) (lf 1008901980485607470) (lf 95667176464522) (lf 95667176464522)) (node (lf 11879702701) (lf 8264961094718503436332) (lf 11879702701) (lf 11879702701)) (node (lf 8117540287063797563540) (lf 107762072190996) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 17249001711)) (node (node (lf 810731505810817156) (lf 79170071937040) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 135801968320663) (lf 1008922871206674510) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810587) (lf 96768163708966) (lf 1810587) (lf 1810587)) (lf 3506477)) (node (node (lf 6509813777) (lf 1008889885857398808) (lf 6509813777) (lf 6509813777)) (node (lf 1614019) (lf 936856485035114564) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 17181491270) (lf 1925315) (lf 1925315)) (lf 3490145)))) (node (node (node (node (lf 1597573) (lf 3375485) (lf 1597573) (lf 1597573)) (node (lf 99517413499013) (lf 7896125281440327368728) (lf 99517413499013) (lf 99517413499013)) (node (lf 126458200121538) (lf 7674512142180183867400) (lf 126458200121538) (lf 126458200121538)) (node (lf 7449927719) (lf 1153052362329145452) (lf 7449927719) (lf 7449927719))) (node (node (lf 83572548509830) (lf 10939383838) (lf 83572548509830) (lf 83572548509830)) (node (lf 97318390243469) (lf 123151745400862) (lf 97318390243469) (lf 97318390243469)) (node (lf 6510223439) (lf 134149814779916) (lf 6510223439) (lf 6510223439)) (lf 139104664576213)) (node (node (lf 5435957257) (lf 138546787188803) (lf 5435957257) (lf 5435957257)) (node (lf 64325255864357) (lf 1135002771931070510) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804250415303) (lf 7674674279463350894614) (lf 135804250415303) (lf 135804250415303)) (lf 3482023)) (node (node (lf 963870386017198226) (lf 7527046280379342618640) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 516157) (lf 882790748511567884) (lf 516157) (lf 516157)) (node (lf 15101305037) (lf 9002839867066505691184) (lf 15101305037) (lf 15101305037)) (lf 3522871))) (node (node (node (lf 1409392645) (lf 878296495001272336) (lf 1409392645) (lf 1409392645)) (node (lf 127005875364007) (lf 116553870016542) (lf 127005875364007) (lf 127005875364007)) (node (lf 5302231115) (lf 9002758780282980319240) (lf 5302231115) (lf 5302231115)) (lf 1071986469458493610)) (node (node (lf 81000834017446539126980612) (lf 107214061027368) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 91276186993368266130636814) (lf 95662746484776) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 5839167571) (lf 114358739402766) (lf 5839167571) (lf 5839167571)) (lf 16577880247)) (node (node (lf 936845489248256140) (lf 1008922877850550356) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 134702591025317) (lf 8265060178308352278580) (lf 134702591025317) (lf 134702591025317)) (node (lf 5973401685) (lf 6789194542823244169252) (lf 5973401685) (lf 5973401685)) (lf 3277079)) (node (node (lf 5972893705) (lf 819734301850910736) (lf 5972893705) (lf 5972893705)) (node (lf 499765) (lf 10403086356) (lf 499765) (lf 499765)) (node (lf 6510288977) (lf 1153055656837546032) (lf 6510288977) (lf 6510288977)) (lf 3391821))) (node (node (node (lf 1543577607) (lf 810737553325326360) (lf 1543577607) (lf 1543577607)) (node (lf 10920724719606218145828) (lf 918829986595848222) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 130305886871749) (lf 130851011411976) (lf 130305886871749) (lf 130305886871749)) (lf 1067481769849749676)) (node (node (lf 43433863553039) (lf 918828892922937388) (lf 43433863553039) (lf 43433863553039)) (node (lf 1071953480082866318) (lf 138546787237928) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 134704738771155) (lf 7305649324896429572116) (lf 134704738771155) (lf 134704738771155)) (lf 14020088513050675347548)) (node (node (lf 3556974613) (lf 684626313432203280) (lf 3556974613) (lf 3556974613)) (node (lf 93696104730989123407855654) (lf 1135019264605519944) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709622493337) (lf 8707755005684329529380) (lf 123709622493337) (lf 123709622493337)) (lf 3162407)) (node (node (lf 972878684850651272) (lf 9298122862643030704144) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 17248526513) (lf 140748495216676) (lf 17248526513) (lf 17248526513)) (node (lf 843811) (lf 1153040265016705092) (lf 843811) (lf 843811)) (lf 3473751))) (node (node (node (lf 13355901063) (lf 13086556190) (lf 13355901063) (lf 13355901063)) (node (lf 24741897609229) (lf 954863182198259742) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854107422429315212) (lf 6789194529629104635916) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 202317522370608)) (node (node (lf 9346855575561) (lf 963869287243235380) (lf 9346855575561) (lf 9346855575561)) (node (lf 97318457409680) (lf 918828887218683948) (lf 97318457409680) (lf 97318457409680)) (node (lf 9003002018649834291348) (lf 118757188632596) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 17181884654)) (node (node (lf 954862087049461892) (lf 1134986279256309776) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1107986675685179542) (lf 9298167937122211463254) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1728715) (lf 8707691956389057855526) (lf 1728715) (lf 1728715)) (lf 3457327)) (node (node (lf 6509764625) (lf 7527046284777389129752) (lf 6509764625) (lf 6509764625)) (node (lf 1613893) (lf 1062958374113345606) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 134154378182736) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3309935)))) (node (node (node (node (lf 1597575) (lf 3473789) (lf 1597575) (lf 1597575)) (node (lf 1026919682631049378) (lf 1134990677303214104) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1035945575395639430) (lf 6789077433839769534472) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16040911047)) (node (node (lf 11476770955) (lf 116561319460894) (lf 11476770955) (lf 11476770955)) (node (lf 130303739076749) (lf 1008923970718318622) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510223437) (lf 6051198666989325418510) (lf 6510223437) (lf 6510223437)) (lf 139104664330421)) (node (node (lf 97316511015053) (lf 963882476215304259) (lf 97316511015053) (lf 97316511015053)) (node (lf 93091568025198314593337380) (lf 963865983540903982) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 118211661586583) (lf 108861718052886) (lf 118211661586583) (lf 118211661586583)) (lf 3211529)) (node (node (lf 1677910037) (lf 9297933711458680799248) (lf 1677910037) (lf 1677910037)) (node (lf 516139) (lf 738675560569667598) (lf 516139) (lf 516139)) (node (lf 16980353229) (lf 8707755012281399296048) (lf 16980353229) (lf 16980353229)) (lf 3473723))) (node (node (node (lf 9463472261) (lf 954870333050617872) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981061849222) (lf 783720896249823262) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1679437) (lf 1153018270757289992) (lf 1679437) (lf 1679437)) (lf 7315497005)) (node (node (lf 112709673787525) (lf 116559171977256) (lf 112709673787525) (lf 112709673787525)) (node (lf 91277957943850287122137102) (lf 1008905279020367912) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14430134419) (lf 130851414065166) (lf 14430134419) (lf 14430134419)) (lf 1112522164304265398)) (node (node (lf 5570224147) (lf 1008923977362178134) (lf 5570224147) (lf 5570224147)) (node (lf 134702322458773) (lf 8265096207105371308084) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973401673) (lf 8707655926492527198244) (lf 5973401673) (lf 5973401673)) (lf 3522845)) (node (node (lf 119307280507029) (lf 9297978747454954586128) (lf 119307280507029) (lf 119307280507029)) (node (lf 1024061) (lf 972862741730230294) (lf 1024061) (lf 1024061)) (node (lf 141302345490641) (lf 114361557975096) (lf 141302345490641) (lf 141302345490641)) (lf 3539277))) (node (node (node (lf 2617368583) (lf 918817891968114712) (lf 2617368583) (lf 2617368583)) (node (lf 3154485291) (lf 1135002771930857502) (lf 3154485291) (lf 3154485291)) (node (lf 130306155323589) (lf 78074720927756) (lf 130306155323589) (lf 130306155323589)) (lf 7449960495)) (node (node (lf 81604190059559036492267526) (lf 963864889196724268) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 26941189365801) (lf 1135030259721961512) (lf 26941189365801) (lf 26941189365801)) (node (lf 134705007239381) (lf 9002749779680795328532) (lf 134705007239381) (lf 134705007239381)) (lf 114852565098911132447113276)) (node (node (lf 5704687637) (lf 9297843639466133225488) (lf 5704687637) (lf 5704687637)) (node (lf 93696104730988573316399126) (lf 1008923970718318664) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123159866687640) (lf 129753378816036) (lf 123159866687640) (lf 123159866687640)) (lf 3309863)) (node (node (lf 761869) (lf 783709901133430808) (lf 761869) (lf 761869)) (node (lf 17181409464) (lf 1062940781927301158) (lf 17181409464) (lf 17181409464)) (node (lf 1990885) (lf 17181474884) (lf 1990885) (lf 1990885)) (lf 3440987))) (node (node (node (lf 40134925950981) (lf 95668450738206) (lf 40134925950981) (lf 40134925950981)) (node (lf 59926403915789) (lf 112155286896670) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535523106831) (lf 8707655913298387664908) (lf 44535523106831) (lf 44535523106831)) (lf 7852679251)) (node (node (lf 1140973577) (lf 1135006073083625524) (lf 1140973577) (lf 1140973577)) (node (lf 7717969971) (lf 1008900880974069804) (lf 7717969971) (lf 7717969971)) (node (lf 48934106488855) (lf 135249863294996) (lf 48934106488855) (lf 48934106488855)) (lf 17249050849)) (node (node (lf 47830836387863) (lf 819734300642836496) (lf 47830836387863) (lf 47830836387863)) (node (lf 3825655861) (lf 698140414741495816) (lf 3825655861) (lf 3825655861)) (node (lf 1810525) (lf 8707755006783841157158) (lf 1810525) (lf 1810525)) (lf 3244337)) (node (node (lf 352291) (lf 783709903281045528) (lf 352291) (lf 352291)) (node (lf 125908377247941) (lf 15973179502) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852564549) (lf 130856380121176) (lf 7852564549) (lf 7852564549)) (lf 3457393)))) (node (node (node (node (lf 1335443) (lf 734170311808974864) (lf 1335443) (lf 1335443)) (node (lf 30239724216359) (lf 9298167903037351002136) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933703852103) (lf 8707538817509052563464) (lf 48933703852103) (lf 48933703852103)) (lf 15503777959)) (node (node (lf 7453250302387237781643) (lf 123151745310750) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707709976289488486540) (lf 94562832187432) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6510223377) (lf 6789194530728616263694) (lf 6510223377) (lf 6510223377)) (lf 1135041812513849524)) (node (node (lf 114910844559503) (lf 1135019264605519939) (lf 114910844559503) (lf 114910844559503)) (node (lf 101716973740181) (lf 8265105211006091182126) (lf 101716973740181) (lf 101716973740181)) (node (lf 8191327264458147414166) (lf 129752439291926) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3244301)) (node (node (lf 3825410071) (lf 8264925050528321617936) (lf 3825410071) (lf 3825410071)) (node (lf 1548459) (lf 10403037198) (lf 1548459) (lf 1548459)) (node (lf 6510338079) (lf 9076770958549554233392) (lf 6510338079) (lf 6510338079)) (lf 3227973))) (node (node (node (lf 10000375941) (lf 1008913528579162128) (lf 10000375941) (lf 10000375941)) (node (lf 22542605918217) (lf 918828887084204062) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551661581) (lf 8707691939896383438856) (lf 59928551661581) (lf 59928551661581)) (lf 139104127639725)) (node (node (lf 918813498284261508) (lf 123158389325864) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 131403519221931) (lf 112155286896680) (lf 131403519221931) (lf 131403519221931)) (node (lf 64327403610181) (lf 1153055654555844622) (lf 64327403610181) (lf 64327403610181)) (lf 7852466233)) (node (node (lf 12013723795) (lf 1135030264486920288) (lf 12013723795) (lf 12013723795)) (node (lf 9002839869819446395028) (lf 1135007169977581622) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48933972287513) (lf 8707691955289546227748) (lf 48933972287513) (lf 48933972287513)) (lf 3473695)) (node (node (lf 101715094446217) (lf 7822338300747308433424) (lf 101715094446217) (lf 101715094446217)) (node (lf 12685058221) (lf 792723704772952100) (lf 12685058221) (lf 12685058221)) (node (lf 141302345441489) (lf 135252279214136) (lf 141302345441489) (lf 141302345441489)) (lf 3539279))) (node (node (node (lf 9597689991) (lf 963853888912908312) (lf 9597689991) (lf 9597689991)) (node (lf 11745468587) (lf 98961281417246) (lf 11745468587) (lf 11745468587)) (node (lf 130306155323533) (lf 6051207673089068548108) (lf 130306155323533) (lf 130306155323533)) (lf 16040943791)) (node (node (lf 96216999387275) (lf 1008913530458210348) (lf 96216999387275) (lf 96216999387275)) (node (lf 3288703017) (lf 810742495758942252) (lf 3288703017) (lf 3288703017)) (node (lf 134705007206597) (lf 7674674278363839266836) (lf 134705007206597) (lf 134705007206597)) (lf 1153060609204256956)) (node (node (lf 117110136283283) (lf 810727101253795856) (lf 117110136283283) (lf 117110136283283)) (node (lf 101717107859607) (lf 8265096220299510841420) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765696389844770111562) (lf 17181212708) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 3375405)) (node (node (lf 10551960982613777367054) (lf 918817891967811608) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 565315) (lf 140748629434406) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 129755660517446) (lf 1990887) (lf 1990887)) (lf 3318163))) (node (node (node (lf 79791760533807327459983364) (lf 98960543219742) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 90673421238059478307651596) (lf 123151745351710) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100949364644900102929465358) (lf 107761535320076) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16309182643)) (node (node (lf 5435957263) (lf 112155286896675) (lf 5435957263) (lf 5435957263)) (node (lf 12282388627) (lf 9298113870836938735660) (lf 12282388627) (lf 12282388627)) (node (lf 103366625961301253300994070) (lf 6789140491931134230550) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3162371)) (node (node (lf 84023517546404981246148614) (lf 954842291477217296) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3825639465) (lf 828747552714588168) (lf 3825639465) (lf 3825639465)) (node (lf 794717) (lf 129753513033766) (lf 794717) (lf 794717)) (lf 3473717)) (node (node (lf 1400995) (lf 8264952076524132401176) (lf 1400995) (lf 1400995)) (node (lf 954875284410613892) (lf 140753461272686) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15906676933) (lf 130857722298476) (lf 15906676933) (lf 15906676933)) (lf 3375481))))) (node (node (node (node (node (lf 1138821) (lf 3539321) (lf 1138821) (lf 1138821)) (node (lf 55528894308389) (lf 1008889885857742872) (lf 55528894308389) (lf 55528894308389)) (node (lf 47834058006599) (lf 9002650693891923230728) (lf 47834058006599) (lf 47834058006599)) (node (lf 1099008066820014244) (lf 135256305746036) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 684626317392527492) (lf 112155286593566) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 130303739125925) (lf 1135019264605519902) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535523155985) (lf 118756651761676) (lf 44535523155985) (lf 44535523155985)) (lf 7852433461)) (node (node (lf 5435957261) (lf 117653516124227) (lf 5435957261) (lf 5435957261)) (node (lf 64325255864371) (lf 819750794525327406) (lf 64325255864371) (lf 64325255864371)) (node (lf 119311441748119) (lf 91269531746326) (lf 119311441748119) (lf 119311441748119)) (lf 3293443)) (node (node (lf 118209782161559) (lf 6641602564839673528336) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416639129) (lf 698136016963354636) (lf 12416639129) (lf 12416639129)) (node (lf 761933) (lf 7674674293757002055728) (lf 761933) (lf 761933)) (lf 3424567))) (node (node (node (lf 1409359877) (lf 107212047630352) (lf 1409359877) (lf 1409359877)) (node (lf 88859811120682653817520134) (lf 4832165918) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933166948361) (lf 1153011673687425032) (lf 48933166948361) (lf 48933166948361)) (lf 16040943819)) (node (node (lf 5167521805) (lf 94568939094056) (lf 5167521805) (lf 5167521805)) (node (lf 61026184060967) (lf 1135001672419213352) (lf 61026184060967) (lf 61026184060967)) (node (lf 123159329734800) (lf 107761669537806) (lf 123159329734800) (lf 123159329734800)) (lf 7986798679)) (node (node (lf 792713258540826760) (lf 138546787237955) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 103916265447589) (lf 98961281581108) (lf 103916265447589) (lf 103916265447589)) (node (lf 1777753) (lf 8707610890496253411364) (lf 1777753) (lf 1777753)) (lf 3293455)) (node (node (lf 5972893717) (lf 7896017190651223769104) (lf 5972893717) (lf 5972893717)) (node (lf 103366039781530) (lf 698140415546802196) (lf 103366039781530) (lf 103366039781530)) (node (lf 1843423) (lf 17181311024) (lf 1843423) (lf 1843423)) (lf 3424585))) (node (node (node (lf 13221798021) (lf 89620398538776) (lf 13221798021) (lf 13221798021)) (node (lf 26940786647049) (lf 1135001672419213342) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912724082885) (lf 118756383326216) (lf 114912724082885) (lf 114912724082885)) (lf 139104127393965)) (node (node (lf 1171471) (lf 810742501865848876) (lf 1171471) (lf 1171471)) (node (lf 131403384938639) (lf 1008918473160097832) (lf 131403384938639) (lf 131403384938639)) (node (lf 102762974726248130400632852) (lf 8707538824106122330132) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 206715971371064)) (node (node (lf 1677893651) (lf 6641512492847125954576) (lf 1677893651) (lf 1677893651)) (node (lf 65424767508519) (lf 8265105215404137693238) (lf 65424767508519) (lf 65424767508519)) (node (lf 123709622509781) (lf 107763145932836) (lf 123709622509781) (lf 123709622509781)) (lf 3195173)) (node (node (lf 972861642219094152) (lf 8265096187314162008080) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4228243487) (lf 1062939682415673380) (lf 4228243487) (lf 4228243487)) (node (lf 1153045214564909264) (lf 108864805060676) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3539285))) (node (node (node (lf 11208351879) (lf 1135014318682636312) (lf 11208351879) (lf 11208351879)) (node (lf 8633859947400709554314) (lf 100060390408222) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8117504253868195217548) (lf 90169349013516) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7449747505)) (node (node (lf 95667176464518) (lf 1008913530592428078) (lf 95667176464518) (lf 95667176464518)) (node (lf 97318524526737) (lf 918828887084433452) (lf 97318524526737) (lf 97318524526737)) (node (lf 9003002018649834406036) (lf 108861583835156) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 17249001695)) (node (node (lf 954846693886673028) (lf 954842291477135376) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 828762948696850582) (lf 1135030259721961550) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1827027) (lf 9002803832771928522790) (lf 1827027) (lf 1827027)) (lf 3522861)) (node (node (lf 204817) (lf 1134990677302820888) (lf 204817) (lf 204817)) (node (lf 1630403) (lf 13154607172) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 118761215164496) (lf 1925283) (lf 1925283)) (lf 3514795)))) (node (node (node (node (lf 1138823) (lf 3391869) (lf 1138823) (lf 1138823)) (node (lf 125906229502117) (lf 8265060162915189489688) (lf 125906229502117) (lf 125906229502117)) (node (lf 117661100425350) (lf 7969660047360073564168) (lf 117661100425350) (lf 117661100425350)) (node (lf 7986798631) (lf 1153055660864077932) (lf 7986798631) (lf 7986798631))) (node (node (lf 83572548509828) (lf 5235040286) (lf 83572548509828) (lf 83572548509828)) (node (lf 130304007577765) (lf 138546787237918) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436465169) (lf 17181016076) (lf 5436465169) (lf 5436465169)) (lf 139104664576181)) (node (node (lf 44533509398537) (lf 112155421147203) (lf 44533509398537) (lf 44533509398537)) (node (lf 64325255864341) (lf 7822338317239982850094) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311441649815) (lf 101165136543766) (lf 119311441649815) (lf 119311441649815)) (lf 3514795)) (node (node (lf 963870386017198214) (lf 7822194185559232315408) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 499763) (lf 936833944040112140) (lf 499763) (lf 499763)) (node (lf 16980386013) (lf 107763951239216) (lf 16980386013) (lf 16980386013)) (lf 3359035))) (node (node (node (lf 2483134469) (lf 810737552788455440) (lf 2483134469) (lf 2483134469)) (node (lf 819750800901554310) (lf 117653515862046) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15772262603) (lf 96766150443016) (lf 15772262603) (lf 15772262603)) (lf 1941613)) (node (node (lf 95117487743115) (lf 98966985670696) (lf 95117487743115) (lf 95117487743115)) (node (lf 91277957943850287122169894) (lf 1008901980485435432) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14430150867) (lf 1153035863346249742) (lf 14430150867) (lf 14430150867)) (lf 16577781975)) (node (node (lf 936845489248256136) (lf 1135023665269669972) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 134702591025301) (lf 9298077846437966217268) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106603545) (lf 7305703376888051138596) (lf 48934106603545) (lf 48934106603545)) (lf 3391773)) (node (node (lf 5973155865) (lf 7527091316375616405520) (lf 5973155865) (lf 5973155865)) (node (lf 8389107765) (lf 1098959681194197012) (lf 8389107765) (lf 8389107765)) (node (lf 12986944728738600517712) (lf 7674728341350577111096) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3440973))) (node (node (node (lf 2617319431) (lf 89620398800920) (lf 2617319431) (lf 2617319431)) (node (lf 10920724719606218145800) (lf 954858784151683102) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 112713566560397) (lf 134149546344456) (lf 112713566560397) (lf 112713566560397)) (lf 1135037413930401964)) (node (node (lf 25840603750411) (lf 918841537910636588) (lf 25840603750411) (lf 25840603750411)) (node (lf 1071953480082833550) (lf 1008922871206674472) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 119311307530389) (lf 7969732111551181389844) (lf 119311307530389) (lf 119311307530389)) (lf 14020088513050675347516)) (node (node (lf 5704458261) (lf 7822104113566684741648) (lf 5704458261) (lf 5704458261)) (node (lf 93696104730989123407855638) (lf 117653516173384) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123159866687700) (lf 114360215797796) (lf 123159866687700) (lf 123159866687700)) (lf 3211559)) (node (node (lf 1269907) (lf 9298167898639304491024) (lf 1269907) (lf 1269907)) (node (lf 17248493745) (lf 792724804284579878) (lf 17248493745) (lf 17248493745)) (node (lf 106994141370981130044981282) (lf 129755526299716) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490135))) (node (node (node (lf 13356032135) (lf 94568939094046) (lf 13356032135) (lf 13356032135)) (node (lf 26941055082509) (lf 963870381587218462) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898083468) (lf 7305703363693911605260) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1657385143260282928)) (node (node (lf 1140973581) (lf 1008905283517022260) (lf 1140973581) (lf 1140973581)) (node (lf 1466419) (lf 7822338316140471222316) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 129752305074196) (lf 1761367) (lf 1761367)) (lf 17181884638)) (node (node (lf 954862087250813060) (lf 774698303698042896) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1515577) (lf 698134917183275016) (lf 1515577) (lf 1515577)) (node (lf 1728667) (lf 9002839861568947552294) (lf 1728667) (lf 1728667)) (lf 3506479)) (node (node (lf 1297089471254298640) (lf 8264916047727113371672) (lf 1297089471254298640) (lf 1297089471254298640)) (node (lf 97926090784102505085681668) (lf 13959913552) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876069) (lf 17181573200) (lf 1876069) (lf 1876069)) (lf 3375473)))) (node (node (node (node (lf 1204363) (lf 3506557) (lf 1204363) (lf 1204363)) (node (lf 1026915284114751620) (lf 8265096191712208519192) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120453701) (lf 7674521149379438624776) (lf 44535120453701) (lf 44535120453701)) (lf 16040911015)) (node (node (lf 13624254603) (lf 117653516083230) (lf 13624254603) (lf 13624254603)) (node (lf 6936768500368374268044) (lf 1135024762163740702) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436448785) (lf 90169483231246) (lf 5436448785) (lf 5436448785)) (lf 134705544077493)) (node (node (lf 114908697059469) (lf 1008918473160097859) (lf 114908697059469) (lf 114908697059469)) (node (lf 93091568025198314593337364) (lf 1008901980485697582) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804653068487) (lf 114359276273686) (lf 135804653068487) (lf 135804653068487)) (lf 3293449)) (node (node (lf 13745439023113) (lf 783705504831881232) (lf 13745439023113) (lf 13745439023113)) (node (lf 417835) (lf 747682759824424974) (lf 417835) (lf 417835)) (node (lf 1135030266232471756) (lf 114361021104176) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3522875))) (node (node (node (lf 10000343173) (lf 1008885487810928656) (lf 10000343173) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 810742494416699422) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928820162629) (lf 7674674271766769500168) (lf 59928820162629) (lf 59928820162629)) (lf 68726792429613)) (node (node (lf 112711552868493) (lf 117658683621416) (lf 112711552868493) (lf 112711552868493)) (node (lf 91277957943849737030778894) (lf 1135006070465789992) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16309182611) (lf 134149948997646) (lf 16309182611) (lf 16309182611)) (lf 7986913369)) (node (node (lf 10134659219) (lf 1135024762163740739) (lf 10134659219) (lf 10134659219)) (node (lf 6936804533563976614036) (lf 8265105214304626065460) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5973401625) (lf 9002803831672416895012) (lf 5973401625) (lf 5973401625)) (lf 3359007)) (node (node (lf 101715094462601) (lf 79170072281104) (lf 101715094462601) (lf 101715094462601)) (node (lf 1548469) (lf 10403102742) (lf 1548469) (lf 1548469)) (node (lf 123709890961617) (lf 118759604551736) (lf 123709890961617) (lf 123709890961617)) (lf 3359055))) (node (node (node (lf 4764852231) (lf 918841536568459288) (lf 4764852231) (lf 4764852231)) (node (lf 3154468875) (lf 819754091852234782) (lf 3154468875) (lf 3154468875)) (node (lf 114912724033677) (lf 8707502790911056789516) (lf 114912724033677) (lf 114912724033677)) (lf 7449927727)) (node (node (lf 81605370651179753903570950) (lf 1008900880973791267) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 26941189365777) (lf 7527055302971760164908) (lf 26941189365777) (lf 26941189365777)) (node (lf 121510599237781) (lf 91269397528596) (lf 121510599237781) (lf 121510599237781)) (lf 141304224719085)) (node (node (lf 83418980840614172431630340) (lf 79167521800208) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101717107957927) (lf 1135030259721961544) (lf 101717107957927) (lf 101717107957927)) (node (lf 123159866671256) (lf 130852890460196) (lf 123159866671256) (lf 123159866671256)) (lf 3375401)) (node (node (lf 1279072875734794252) (lf 810731499300306968) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 17181409456) (lf 1071947981182058534) (lf 17181409456) (lf 17181409456)) (node (lf 1876163) (lf 114362497499206) (lf 1876163) (lf 1876163)) (lf 3473755))) (node (node (node (lf 22541666230281) (lf 95662008287262) (lf 22541666230281) (lf 22541666230281)) (node (lf 90671650296583557193433100) (lf 5235081246) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 61028331806735) (lf 9002803818478277361676) (lf 61028331806735) (lf 61028331806735)) (lf 16577896691)) (node (node (lf 26939175854089) (lf 1135006070465912884) (lf 26939175854089) (lf 26939175854089)) (node (lf 12282405043) (lf 1135001672419491884) (lf 12282405043) (lf 12282405043)) (node (lf 65426915254295) (lf 17181081620) (lf 65426915254295) (lf 65426915254295)) (lf 2105597)) (node (node (lf 47832447000599) (lf 79169669365776) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825655849) (lf 738675560167014408) (lf 3825655849) (lf 3825655849)) (node (lf 6510321749) (lf 114360350015526) (lf 6510321749) (lf 6510321749)) (lf 3375413)) (node (node (lf 417827) (lf 8264925054926368129048) (lf 417827) (lf 417827)) (node (lf 117111747289221) (lf 16375832692) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852564517) (lf 134154915053656) (lf 7852564517) (lf 7852564517)) (lf 3482023)))) (node (node (node (node (lf 1597587) (lf 684626312694005776) (lf 1597587) (lf 1597587)) (node (lf 25841275035655) (lf 94560953106462) (lf 25841275035655) (lf 25841275035655)) (node (lf 44535120453641) (lf 8781325793804024987656) (lf 44535120453641) (lf 44535120453641)) (lf 1925227)) (node (node (lf 1155085) (lf 123158389325854) (lf 1155085) (lf 1155085)) (node (lf 8707709974640019669132) (lf 918828887084204072) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 101553310987325458780586000) (lf 96766553096206) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1103514964915290292)) (node (node (lf 97316510998665) (lf 1135019269370642508) (lf 97316510998665) (lf 97316510998665)) (node (lf 134702591025331) (lf 9298122879135705120814) (lf 134702591025331) (lf 134702591025331)) (node (lf 9076798002144061571222) (lf 130851950936086) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3162383)) (node (node (lf 5972893719) (lf 9297942718657935556624) (lf 5972893719) (lf 5972893719)) (node (lf 1548443) (lf 1062934733740933134) (lf 1548443) (lf 1548443)) (node (lf 6376054863) (lf 129754184122416) (lf 6376054863) (lf 6376054863)) (lf 3293509))) (node (node (node (lf 11074117765) (lf 1134996725959720976) (lf 11074117765) (lf 11074117765)) (node (lf 31339370061863) (lf 94563234840606) (lf 31339370061863) (lf 31339370061863)) (node (lf 100344827939109294114947140) (lf 8781478916191355863048) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 130307900154029)) (node (node (lf 7527046280383705464964) (lf 138549404860456) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318524477583) (lf 5235081256) (lf 97318524477583) (lf 97318524477583)) (node (lf 48933972254741) (lf 6051207677487115059220) (lf 48933972254741) (lf 48933972254741)) (lf 206716105818200)) (node (node (lf 14161207443) (lf 684626310210977808) (lf 14161207443) (lf 14161207443)) (node (lf 9002857884217955877012) (lf 8265060179407863906358) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5973385241) (lf 9002839860469435924516) (lf 5973385241) (lf 5973385241)) (lf 3490079)) (node (node (lf 119307280490633) (lf 8265060158517142978576) (lf 119307280490633) (lf 119307280490633)) (node (lf 16980091061) (lf 828752501791981604) (lf 16980091061) (lf 16980091061)) (node (lf 9445746397716005191888) (lf 17181376568) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3178833))) (node (node (node (lf 10134560903) (lf 1008889885857701912) (lf 10134560903) (lf 10134560903)) (node (lf 11611234443) (lf 954862082686615582) (lf 11611234443) (lf 11611234443)) (node (lf 130306960629957) (lf 6789140486433576091660) (lf 130306960629957) (lf 130306960629957)) (lf 16040911023)) (node (node (lf 96216999387271) (lf 1135001675037114412) (lf 96216999387271) (lf 96216999387271)) (node (lf 3288702993) (lf 7527082324569524437036) (lf 3288702993) (lf 3288702993)) (node (lf 121510330671253) (lf 7969822183543728963604) (lf 121510330671253) (lf 121510330671253)) (lf 1153060609204125884)) (node (node (lf 99516071190661) (lf 819734300642754576) (lf 99516071190661) (lf 99516071190661)) (node (lf 135802102669479) (lf 9298113888429124780108) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827037) (lf 9003074047650059616292) (lf 1827037) (lf 1827037)) (lf 3391789)) (node (node (lf 253977) (lf 83568118448152) (lf 253977) (lf 253977)) (node (lf 581699) (lf 11812429872) (lf 581699) (lf 581699)) (node (lf 1892547) (lf 130855172161606) (lf 1892547) (lf 1892547)) (lf 3408225))) (node (node (node (lf 79791760605864921497911300) (lf 100060054863902) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 90673421238059478307602444) (lf 138546787188766) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1712209) (lf 108861046964236) (lf 1712209) (lf 1712209)) (lf 1108019665060905138)) (node (node (lf 1140957193) (lf 112155286896707) (lf 1140957193) (lf 1140957193)) (node (lf 16308953267) (lf 8265105209906579554348) (lf 16308953267) (lf 16308953267)) (node (lf 103367511432038939215151126) (lf 7305649325995941199894) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3195139)) (node (node (lf 100615582834835) (lf 963849490866176016) (lf 100615582834835) (lf 100615582834835)) (node (lf 3825639449) (lf 882790748243132424) (lf 3825639449) (lf 3825639449)) (node (lf 6241820749) (lf 134151559610406) (lf 6241820749) (lf 6241820749)) (lf 3506485)) (node (node (lf 1466531) (lf 8264961083723387158552) (lf 1466531) (lf 1466531)) (node (lf 1026932878448541828) (lf 76974940848136) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906676901) (lf 134156257230956) (lf 15906676901) (lf 15906676901)) (lf 3408249))))))
set_option maxRecDepth 524288 in
private def p24578 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x39be0fd83651cdd3d260fd835f0c3608c211ac1fb0469063e30c818e8f8320443e044df827615ca269c4df09a5398e1f3806f1cc5089e0f982269e8f0efc1d34f458c263b327a1c0ed00fd3c4e0f98f129e83136c0e085528f9715743e588030fa93cfe0348e66846b186c11a4f37837a3cda79eced500f5144e28b8512899f133c2b94f3b8b22139a208c3e700c6104238fc8090e3d3ce60df8f37806e022a79ac5a70b890006000817a9d77136c75d478f90361e3c1cc4f1b83e6090478d4f3385760392798c60b08f21022350c5e30cc113b60fd86a089d313a42b084ec88030f942004f2f81b21c8c3d14f2d8ba61982395c2a305d9118e404872a86530f94231431d86520c741d3417d826605f2795c4b30ae53ca62ef85e10041118e020846307fd1186230844f0ae5144e28985729e4f16a43784f258cf20e9a791c03d02cd3c86310864c846b0d7c11a4ecd8c42198275dc3e51d751e6e766879a9e3f07cc3078349044d3c760fd82349e370a941124f19854603a278bc4db02cd3c5635a86131d39142e28585070ae53c4e15382248a47192c2f186988a4314842b385229e2301bc7384f0f8a923c36257851e9d7f180426c8ebe9c3b0f9470e47178fba1c5a785c1b91e13017c04544138c32018c2094f078d320bec3284f0583e60a9411280d50ea21c8e3fd87228fd700240028188881b0f9c206472d8fd61cb21a0c06908210cf61a0839b067939662c585a50b811a860378e58831f1434206418d831e00440c6469d83f200fc10946518d42175434e464f8ca2174c3274f038d9216140548ea30c7209f4780c8150ec71fdc3b147678f321d9a77fc25505653bf6302821a89a7134c2b9480f8566203c408876a8cef19dc300869a86b70d6c1d34efb826e062a77cc5fd1c9508260f8802f04ea082275cc3991d72203277bc6f90b8d3bd61f2858b0b1a100a779c3b907ad17260f58ef28b8f17242af85c68f2f0e643cc87968f0f200c3c34ef383ce07844f24ef1812602f2777c1d101793bb6258867e9dd7024c0714ee983fa097c0104ee7927e078c4a94ee58dca19fa3d0c0510f413b8e00985ec9dc3185c330440987be102276fc2f7074d3b7608680ff19053b6e07e8c029d3306e474c46b98d721adc6db4ed983f6185c2f64ed7809e01446b94ed581ce1c4a769c13f0a0e12e2768c08d00ba04b24d5ced113561a0c4d24ed18d0a1a1c4e44ecf80fe1d1e3a38ecd90161c523bac7fb0ee93b2e26585729d931ba42b947a187be102403f87a110121c4a763c1e312ad3b16008801701c53b0e2618ec190261f0e40187c29c2f1b2470b4ebf87ca00ec2004ebd975a074c5c84ebb808a100275cc81b0f1d200640986c30e171c2c4004709901e1c243ff86c69d6f0b6c10e8d6487e30f741f84eb583c62752670c1f1041131e667081d318f11b3e36486ce9d6731cc0e98cd89983068c0cd81ab19813ac60e98bfe8d9b1b243664eaf975a068c0ca8b83174f017c5db4b75974e2dd40ca8b72974f068c0cd8ba69d5b320c0e98ce89d5733940e98c7c9d53198434ac25d074d031634a86de8183030400380c49d4f16a435986ee9d4b1a4434685ec9d470ecc31c86d29d43169c37c86ef0c260eec2c786e10c4205ba74ec5a71d393a7e2c286311c2d3a7637c86f09d371654370416f8dbe1b8433b85fb0bd905a60b4800902dd023e0fc80390c060cb410c408d811e00140464e9980be0232380c04507f91bfe00187010dfd3a5e3138432882b01b420a4e9585ca38f220ac3e70a32186420a4da59b32362435d8da49d2707ec7494e8587ce3a12749c35d0469137626884dd0ae50bfe17f83a69d230bdc1b4440f87ce103a747c3e503f2011c0104e8d895e15ca5d0cba10ae53a2e302804707fd1e7e3ee879e9d13202c3a34e878cee1ad2207c50f081d3a1628784129d0704e41d3409d83a20272740c3e7081d39fe1f384109cfb185473dc61d059539c61f38e709cf316242be8b009cef16742d18af49ceb1c3439e4e738f6e2032738c61d082139be30d82349cdb056c0b080209cd7178c34d4e698b221392733c3e7082939961f38e638c3a105211bc1fb0c3a08da730c62f04f1397e3ce871d8ff61c723dbc81b0f6d1ca63f587289cbb19dc34c47818b1a119a388c7110f01396e405879a9cb3187411a47bb8e5e1f7a386c70d0f751d7e408875e9caf384c3ef47cf8a021e2e3e787e70f1539563cf87dd0e95394e1dc8e369ca307440714e4f8d0a0ebc3684e4d840634ca725c6210c9539263bd88031025391e12e82ca9c8b1c3c40b4e438fde19c2720c80f0c661c243f886729c7f38a431988150cde1fd638687f49c530ec47144e3d87720f42718c3ad1c6138ee1c48e109c7307f40ff83a69c6f097414e4e358782191c3714e218d923882719c05d0112001c0714e318d92162434286d08e5f2044397477990221de2717c3e907d615ca716c52d095a131a05cc0b9041a0a7a70ace150ce538ae319827c9c53162431986d29c4f0bdc712c25d077a0e9a711c2f1069d38862c486d09c3f058c0e64e1d8c0210023a6c74501cf20243a640e581ca003c07347718e221dc23b6c7f70ed9386e0b181c88ed3206c3b44e19895e139a70bc66f0da638563f88e139022203a39bc81b0e6d1cfe3f3873e9c230edc1e84733877a0a62387c70f0e65) (q (ReplayFast.packedGroup 6 0x40c23987a08c5b10bc3164f0385ee0daa76ac2ab1cbf01fc76a82249c9f18741194e3f805e09bc67047d38f861f4a715c6030431389e2af851e9aaf174473f4d49877a38da680c18102850006029871f08c6000406a4cff80be022267ecf1d046608647138216999f181410c4ccd8e3a1c0a630c03904252d3e03189b780760222408c0370111202e02e808888df00d4044446988d2158c23744d7858e38a2267c4d7099d0a261c383d0812b0a2431280948f7f015c79882a91e5d1d4617b833689c3186c119449f89c20ce20bdc2650bd9041e2ed8648812b025413340db8be202440188273015a397c1f840d78b1e1b6a001cc9700060184732817b18c1000e64b8d4f020e05ec7a580d71a06000c04680eb1a960764692847500a63d8c3d1872301b60a9469940d79e96353c4db8d251a9e000c0bd8f4b011a03ac3a8811f093e280c0298f630f461c8c3df80d70122319a3dfc17b02ea2d3a24fc05318c607640488a0301ae06540cf871f199a35243df8037199e204424f4751820e340a205c2a5044905ee64b817b00c239940018d4f1a8600ec045417b9e96353c0838003101605ec69d8d03136e102a392c5690b89102e0ec808d01d6349467e80531a863afc67f8c670652047c6998d4b054a036c6aa87230cca1e8c3a88d57081608a427c83430e4a356a67fcd431e82074c66847258c263d6c1c58f410d6a19ec19f417b811a03ac6a1803b011600446928d0300a60d1467f8e2b023e352c7818c6708ea067404880d70e4a1cb40bd81331e2e334267fcd03033a07644e84cfd8c22352a665c0610115000e64b8f4b000631860838d4f1a9611d467e8d0298bb025c05e40039a9e000c7a58d4298a713ac2a74003992e000c1948d4f1e9631740df8c61023e314a630cd4f020e33fc0ec80fd1a0131764058ebf020e353c7a581c31e35202e7a5880b1a9d2c9e7158d3a8007325c6a7810700062c9c0df8c611e96317467e84751c7d31867a58e3f082e31840e98cca964f2c9c64b4d058ad2170265fc06105812c9e6a7810700062c9c7a58f66964f393c6a84003992e000c0838d4f1e963da40df81c31d7e0cf471f8475164e32fc67ec1d914ed32fe65f8cfd061e341262ecc5d03a632fa7b4c1071a9e3d2c0018f679a9611d45a78d5109ea340a7afc4e11c393d2e0318e809a03353c245896499ff340420e8cfe8007041c6a78f4b00c601840018c969e97325c0838d4f1d02202c0df81c31d7e3c6e69d833d1a0607646a58d5919a211d41878a5c8007202c0e18d3b037e064c6a583df00ae340c6338d2519a20d1409981d9012200b40f9817b0e5a000a782c37706fa295a781c1d91a053a8e21c83f09d43017c0c549b788ea352a083c10700be26dc004818a9d3f2b0c24a8abc820f3a846a789b7007600d474f80370106041a74fc05f1d3d3a8602f8e809d3f3a046a1cd431a95393e2118d46936f017c4db808b036e34ea6a2c6151ccd350e20b8d46999f10d421c843b1a86353455fc5fd07fd26de02f8e8101163c2c0d88ccf1c9e353c4db8b4f157e38ac7378d4b1a8a3542727c05f011606c4044811f103535162798d5a999f02246a78d45199e04b41948c5398a6107469886691aa5314e6298d2e999f047c71f841d199e074c63249b7936e352a64ac6f907b1314e3348d4c936f11d464b4107820e26dc71f8475192a074c6294e3f98c6074c666410781fa041c629480b90163542715cd33047e3492160c2c11c53185c1194d459c52352420b8d449c53108c20e8d42903733440e98c66902316ac2aa47298e52000a405c41d1a95202602a8f0490071b2474f47fb8d9238fa3fbc3b31e051fa61d98e2a8fcf0f947af47e580ba3d2a3eec04f1e351f6e3648ea28fb33a8474e46d58d921b52105c1f104150fbe1ee83ee87e70f741f9422983e608a2112c1f304491f5e3648e288f331b2472746d18d921b42205c3df08151b4e36486d28f1b1e643c647418f321d0239ac7990e691e4e3f387928fab1f9c3f247b38fce1eca383c7dd0e0d1c9e3ee87268f631fdc3d847a98fee1ea23acc7f70eb11e9e40187a68ef7200c3bd479190221e42382c8110e091eb640887ac8f2b206c3ca478390361e0a12dc7fb04b51c6e405871a8dfb202437e45cf8fd2173a2aec7db0ab91f4e3ea855c8fa31f5c2ae47958fa215723c9c7d90ab91e463e9855c87331e4c1cc475b8f2a0e62382c7910731096e3ad825a80071c1400147038e06000a37ec6fd00051c1e38380028a471b5c2fd85229ecb178c3254f638c22016c23a84089ec318542064f3180ae3cc272cc5471cb10d061f383409dfb07e477e42098be60822769c3eb1da53a5e1f48e968e030f94380440f80da103a749c06b1d253a160368e848287073c0a1426783fa099a119c1fb046508c60fd823088670fa4219421b83f2086a10cc1f9043108560fc8214842f07e410b422f83f608ba1fec3e507f9100e1f28402860307fc18044b987d612e2109c1f9042538861da8e2087ff0f941ff43fb87ca0fea737c06b1cdd08de03782369d170f947454e358b2a38d27afc45707fd3d761d083689eb70edc1c54f598042177c1194f57895e146a150c325074d0a6e14d839d05413d560318f538c2a39fa209c3e70a1a104a7a8c6210c910ca62fe83289e9f0d5c1d34f4d80763c2a7a5c119010d) (ReplayFast.packedGroup 6 0x214c3ec86f90b4e28242c486330fae205440b87630f621c3c4f985c5140611fc2508a01015641124f9c3b10b1a162c5008a0501563ed482789fb13e60edc7dc4a5990023882525c6531d39281e37c8f348e77034c39d475d8f1e1d7413c49498bfe08523c3c1df140d1d6e0ef8948869708741e283990eb61e1c3b6834a944f1cfc3b74961843a0ab23bfce490629156e2c58faa80ef01dc53e896114b21dfc53f9047132e28ec31983b30af61b4c40a876310261dec1b7868513b6289a221c4430ab616ba4edc2dd040609e41cb831492c3411c1c4905480ef1dfc53f9047132e292c37c905d14b20edc1c48fb913b6289c4b0808d00ed417674e86530efe29fc4cb8a3b0c660ecc513868505ba415c3674a4b94761f5c525863305b2415c32c8a76a08f411c1e89047132e28ec1db8a5920b2289a82dc2f106ea0c5282cc2dd20930df46c45047944e0b4c3bf8a7f132e28ec31983b30fae20543b1904707aa0edc52c8203209209e44b0825505d2292a823c99714761dfc53f87d7102a1fd416986330df229f48238672a0af2054825c7f50cd94126101863314eb0ecc3eb80a520911dfe4cb8a3b07621bdc3bf45778aee299e29c85ae9103085430185ff0dc51dfe3bf83bb132e28ec74d8641110229f40f489db07aa0e24513821514b222161018d5c80ef01dc628477f94ea1dfc53e8881910222143ec477f87761bdc1ea904b14f2265c51d9055071229643438a670efe1c3c7da505583d2276a825c593132e28ec05583bb03d607a44b089db20a6292c12a86f70dc21b7c317868107ae0f541698a67209609f2829c3bb0dee3ee2828c2e91c75413e12a82d904f9299e1b78f830712299c52c8a2705e2080c18a504d8b0a1f6a825c77b0ec109ae1cb826b06294126780827ea08f123453b5045885a110a821c5a70de541063888806a07f1f0c263503d84560d9a81dc083026129ee3429012932f265c1dc8a7b14fa3efc37c85a705d60b941ea86ef144e25845258f4903ce276c7c18ffd14cd29ee4cb83b9110a22040f481eb0afa276c4b082eb07ae0f4471d86f706de0e1c52c8a7f14ce1a143cc82f110263fec3858155206a1b0453c85270a661a8c53d85a9095e1bcc28d851f1eee06dc0c28181205e049a81cc5af0faa201281bc2f106ea3fea67fc1c9006a33fa81ac36f0d8d40ce40b87d5092a16ba818c4a10b1a1702817c0b3015e0082816c2f7067540ae2fe8400a0530c5c813c7110f8d409617890238d163fea810c71500f9407e2c79016a03b3e7421f501b885a10fa80cc6f50dbd405e2d390158dea170a809c2f11ff70ebc7fd473b878a16840bc86a903ba0d3c3c3873aa023185c1184faf8b4e3eba807c0670599403637a86e0a017161436850098966050a803c23d1ac93f7611580df05913f163e3871106311cd639a87c6932f0ee47ee899705d63efc1e883d71c760dbc1c386f71676078c1e28b2915862d5c1d782f10d923f14129825d0e0a2c2c3b58785043a0b6c1a5c34b03b20ab27e2cb5716521a141d785891c623f144098b530ef61c2c18b83150d8e0514100852705320a5c19480b71f1a13a2802c5a301a60772801c297200317fc10c4fff8a9626b674e85a70dde184c74349979fba3fd41dc86f91f063fcc2d383d50dde3d240f08977135a265c7fec21d1b013fee18b877b10261b427fcc2e10ce53fde70a86cc9feb078c0f089b89fe70ee417283d69fe312bc28e4b3b83c62cea7f7c21d06993fb62d2854b0b853fae216847c9a0b34142354fe982c60cea7f3c34b03b20ad27f2c06700413e2e1d383010baa3e2a7f1c4a50b8d3f861be86871b753f7e24b88029fbb077c7ee82eb129307844a44fdd83be3f6c503c1e3140d3f6e1dc8fbe9fb301740744fd7902e1f542d74fd58b021e62197c32f0ca13f4e73a847c9fa318cc3eb8fcf9e0209e27e6c2f1043a1d6c3b682ae9f970eec7dc4fc98c3210327e3c3b905d63efa7e2c3af0d16055418b877f0ef61c3c40981d70daa027c317829c9f87384c3cc4fc1813618ac2194fbf8df20f5a7dec5810d061b427ddc6831c411a8678a86130d413ee617483d6899b13342b94fb785e21e3a7d5c5a51f553ed61d5857f01563ece0aa81d69f6315347d7c58b0b853eb66aa869d19153eae2a385c29f531dc43de4fa78d823e9638588129f47322c0908c4a9f4300e40454f9f8c3210427cec7b3102d3e6e30182149f3338c434287089f2f32c40ec8d189f2b10cc2b94f93902a1ec42214f91852e09843244f8f808a2afa7c6c5fb0d363e2e2f186489f130e0c7084f878086084a7c2c06d1d013e0e1c383d49f0317e471f4f7f929a2514069893e9efb00e410b4f478d3e1a6417b8f469d9f38fc0808ece9ef704e41804f798b4e1bba7bbc0691ea5135e03384d69eeb1e3c3ae827c9ee717743504f71807e085a7b7c605008e085a7b6c2a505c53cbe3028f2e8e8f091c2fb831100f61d1c1054f6b800a08627b4c67906013d9e01e816c800307640004f638f9213ea7afc04107f9100e302804708053d6e04b8e969e87178c2e9869e9e8300940258f429e630cb410c4f2f808e1002284c5090a0615ca778c4571de13c6e26d87009e2701147af47e780821f9a306c60d1e253b5619582189d470c3475140ed8c1a00940768ed49d4717dc10544738bf23a8a081c60b004a))) (q (ReplayFast.packedGroup 6 0x2e0a5b9c09101e202b221dc5710aca0fb420c846d15cd04261cf83a5053a10dc06d8b9104e615c42b28f1916e611ac5c0843b02122e825b9c39f074a0a745c882730ae215945b983ed087a11b451e839f03c62bc42de83d696e710dc06d8f1917222dfc02281d316e53c665c880371cbf074c5d640db97222e5c21b802317ca014406d8b9d11a60a8c1638bd30482184411288c50e9e106c7448be70412011c5e140db80a20f7c08080230122036c5f38047008a2f0c5d681f1048e08243a2874b0dfa1c5c0a3807a81b7040420d80da97cb3d4c5f54bd79eee2faa5d0c13113192e7e0e882c701d1036e21e80da97370e8c2b782351ffe19fa3b9ce890ee50d761ae87ea972f19945fa4b95809a065c0be4a9b854e090454d4b938a1a0daa5c6c1fb1eb12e265c482a9054a2f5a5c4c5710ad615942b78b97054e2e82469c1d101d110de21b8bde91a3073c0e88b9a886f2e4c1cf83a5053a073c0e8843704e209cc5cd8b88918b07440748e51054603ac72f443797260e7c1d2829d118a15c40e7856503a22e5423688d111a610dc5c68b9f17d22e6e10b81f90bae00825c6c39f074a0a745f648d3839e074446688cf004110de469843b086e2e32469cb8f087a2f92468c3a5039e074416488c311a60084468886f17362332469c8d3119e21cc5cdc0d3173610f45c34bed839e074445388a900412fa65f48239048e2de25f4cbb904822dda5e3cbe917852e561cf83a5053a07440e783e50042176446285710aca0ffc2358b95178e2fa611c8bd2972b07440e783e5004221bc7478bb9172a39442508bd583c623625cac1d1039e0f940108e8f1f5e2e5415288c2978f07440e783e5114e00825cfc11b1ca12e4e1cf83a5053a23140e781d117262f545cf802103f22f1c1378bc18472229a5cfc39f074a0a744628bd5172607441f283e717d22fb4018861100b62f045e3826f0bf208e46708b9f0e892f062eb8216973f039c20582251e322e7a462c1cf03a207ec0108bf30aca15c41f2846d118a09c44678b9107ca10f45f348c58bae0f944628273119e10f410b8bc0918b085c5c448c3839e074446288c3004103162c983bf01893ffe19682149feb189c2b94faf83fa07ec1644fad84c60b327d5c3e507d211927aec57920891f3634786930bd91c362ee85d10d3d09fe38687cc84f709fc1c8827a9e0f3724622841b1bad3a7e31184328a5f12b429784c69c933c1c19b4b4d9c920c625a5c5a90ddd1f6e2bc8fd70fb52c3616e867295531acc5544b07818e0772575cf5d059528162c785a70dea17124d6c685076618cc3678813102a1dec3b189da93431be452549978b1e40324bbc61b04611fde2bd87988eb70eec37b83d685af095416b87f68e631a2c18b407780ee1cc43ad8ff49193080c1be8d5d109e0f3c69d475b8e621d6c03b899711921be45258add135a0ec431981e10fae268440988150d0a1dec3b18a0512ed2b7637c83bb0b1e1b7c80b89bb1ffd2a763278e0e93770eec37d8f82935b07844dd498b87761b82464c1e113151cc63ad8077132e1cc44d688c915d61be42d386ef0d462a742c48a4b15ba1a143cc837d1f4d292e1db838907a9232646588c90fb12806033822e935b28043988b4b1f063ee474f8a4b135a0f141e38b0694971dac3af8a4b0b1a163c58683b1169a2cf616c82550c6a2b16055827c94973a742d386ef0b86184c2a586610bc63c524d6ca4b1f723814562858f0dc21b7c76685a70dde1abc4d64ac5961a2cf45628fa985b209547bac21d055d3ace12a80d305653a7e50087310c661f5c40a87f51d3a3efc6e2c65305a619b25a5c6f90e612cee20a8e6506d12cae68e81d919652b0681f88129553061c1b54a018e62280464a82d305d20f345544abd8a9a3eba55cc5a70b852aa61db83bb07522aa46df837d165618cc3eb8ab19496415a554cac515622aa436486330fae1a141e38255101a20543c78763209e09e40558305157a371425086510a9a171a500c3b707760ea4398836f070e0f241e58a0094cf0b7442782130d3a010c7594a0196522b145588ab90d9218cc3eb85890d0a0f14178880d10263fec3c7877b02aa09ac5608dab0a9a193c25085c68e631cc45338a0096530b746d34a67876e2ca41dd83a903c62d5c31987d70d0a204c40a877b0ec62b0c502c37d13b51cc650087310c5e18cc31a81e316962d5c3b0c6f71d351cc63988a7d03c6281416c8f3516ae1f5c82b865916a11cc63988389070e2ca459d82f103c62d2c561820307560dbc3b08a6716ad2d4e82086c694cf1f5c342877e8ec3080c16e8a67079e367c3b0884e94cf380c6ae87618c820852398c73114ce0dbc1c4838716522cec17883ab086a078c0558b5315860b74101827f1f5a1d84327877b0b263a7c18a4a6794fa28140f183b10156161c8278763102a1f6c7ba47319f522ca4343857f086a3ed40aa87310e5e1dec3ef8a669f530e248288a0505b209540f183b1015609f43b188151f763dd65ab8f358dee0f52594c1e316513a7e3408e4d8dee1b7a533ca6714ff0eac101837d0631299e5618e9f0b3a299a53ec2e907a128160f18b0a940717fc10b4a0183c62ba24fdc0d308fb0acc7d4847c93e7161436949eb84aa3dd2427c2dd1c991e1e33d8f7a8eb701dc3c3875b132e077c4274853876e0f52427c9eb109e) (q (ReplayFast.packedGroup 6 0xd8402e806301021c5407e436189222e9c1b08023155b00d4045436186c212445d34361892215ac2b78aad164a2edc1b08b7f0a363d340468077024a03b65f780ed17d52dfe2488bb717422fc4046808b00ee049401d8bef08462f9a592c1cf03122eda556c1cf03162eda3f2c03911a112463f28005006a008c2488aad15cf04940464aad8ad615941e785c48923001401a8023006e00ec0468125023215c42b2846700ee2eb40ca849103a62e3a248cb9d03b2279424889dc8fcb1f94045414b839e07440a54971873e1594327864d0bf61b7a47ec1cf03a217942f3802081fb2fbc5ce8beb08ea076407e89648fcb018c4b887e511fa2ab45f78077173a07645f58475082e277c5f385cb1d5d2ab62b585650b822fbc5ce81d917e2067c2d689e492e325c4045806112dd2a6e27c8b1492e323f42ff88d112e2085a4c2c6130cc125c614a8ed1004523f60468121024a008c030896f0bfe086419588fc92df2f1c5ef48fd811a048475e48d3883201da468c28f1405231608e8e5090f3180c798434584760d1451248498e9a3382415c3a5073e074405e80c1007e0a62204c41b08111f76090846e8f7f073c0e881fb00de0082161c2c301c91e8620f807680ff073c0e8807e8f37152c2064437886e39fa3a3c00501d11d160ef896a8e5316241da86d28e2b051c031808d038604aa333c56b0de1183623a8aac8b97073c78b447397a609045ef41578e52055a21cc6151d990fc601183f1171603fc0778b7b00ba2e621f8c10b020a03ec5b7805d170d0fbe0f18878844b01dc095cbe702562faa0a5c5d70bb200820a3c5fd00762dfa073c1e31179008e01180e70202051a073cb9117be0e941cf81f9001607ec14b8bc3178e039a0a3cb910046073c0e881d3175a00dc01083e717d600dc5f3808b037e01dc095c41917e1040e5ce82a517a504060e781d107ca00ec01040ed882e2f9a073c26f17d9036e42381df10d1028e20b8076814321840ef889e80ff07e401c802080fb21bc0ef884880472f7c05180230ae2073c2b281d117222e0c5f78beb004a1efc20f83df00a2036c073826f178607e4747846717ce23f448080a10042010c5d680ed0e2a01fc03e82410496064c0cb8bd3028e2f8a076ce5b0dfe052c1f740e797222e0c5f78beb0f7e036c028841f004a15c40e7856503a2039c5e181f91d1e119c5f38ae712020084021820d175a2c940a6815500fa1e6c1f740e781b6014420f802503a2091c081807f1d9e2fd438a85cb0e362dcc5ce88c501d20b1c5e940db80a2107c01281cf03a210e45f38e8f1786091c76785cb090a1e82011c0a317be2fbc011866717e9008e5ef80a317062fbc5c881d1039e0f9c07381fb0042008c06d8be701da2f0c0218e5e81db10940768b9a81b7036c3108b9103a2073c1f380e703f600840518bdf074a0e7c2fe8e8f052e2f0c0f8826f0c9a01145d68b830f7e2e44011843507ee3ddc0958b9d131e20ac025809116e6052c66640f1809e3cf430640ed9caa11ca073c40501462f7c1d281cf073e07445c88b8317de2f4c08082410cce2fd40738be71d1e0a5c5e1826f12de2f5c09540e7809e090408080250872109403f87150e26396c07383f10b961f741128f291739028e5ef88d117222fd45c180a301da39c45e98241009e18343a78e891cfe10dc022804317ce2e6c5e140ed81462e0c5ef8b91020223445fa83a5039e0e7c0e88e7b059a2e7415480ed1d1e0a5c5e1826f024e2612076cbdf1706028c1d288d11cf60b340788b91173a2fd45d68be701da39c45e940ed87ba0244025802503e603b430684270e9e2fc437f840f02662eda1aec12712e103c61208e4f17a5028e5c18bdf1722234406d83a5039e0e7c0e88beb01e20b2c0fd835d07ca17f4747845500420a5c02280a31eb22fc42fbc42100ed0d765f58b8317ce0c4620d8076854f092c5f1414786ba2eda078cb8311a22fd45c88bdf054e07ec0a38be7083603c44698b9c828f2f7c5c880db074a073c1cf81d107ca17f4747845500420a5c02280a31eb22fc421080f101d22e72051cbad178609bc12381f100a20f7c0808025073e0e8c5fb833f0bee0c443a38e3f15be051c3a280a30df90a9e4688bf50c162e0c0288bdf1722040401283a5039e0e7c0e88bd304820a9c11287550e2e01fc20d8be71d1e0a5c5e1826f15352e7e735864a9737091c7c048d181b6405c78c8bdf17222e0c5f3802502022e6c4688bc31f0217e43a5871717ca3b3c7a0804f173a2e7c5e94be588362f92468cb831736403446886090c2a185c76b8bd300fe1c4c4628ee491a318842ff88d10c953b9607387dd173923460fc839f0aca0e8c2b788d1042a00343e685ed1dca1b7a5cdc6210482091c1258bd317862f8c0fd86170bfe23445cd800d0bd9405e1d2839f052e01dc806c1d1039e3a3c7a98fff97063ebe5f3841b17d539ee1d281d101d239ec1a04f198bfa3c627acc4d907f53ca615188d28f7f043c0808b8e81e3024407884790f7d3c6622a8f209757188476c4ba98bb619325d0c1cf0a1e062a5cbc20d052d2e062fe8b7f88aa0ffa21dc4670c9910de0e781d11e51036e06d8bde8213180c7ff40db81b62fca026c04d032e01ea06dc437073e0e9414e8b970212036c01b8b9104e62dfc21e81d3175610ec7a98ba896ff00ec5f340db81b6) (ReplayFast.packedGroup 6 0x39ae0bb8173152939962fd864a900f1e344034e5f83fa07ec1654e5b9e021b3a72ac5a90de5393e6c58d2d04ea31b2725c33717d6085a71fc5ff0c9535a62ed864a99c330d403582c8999b00f401f833c986b0b341648bf98c2e3c725fac2ed07ad2fbe5f58f71066d2fb64068fbc97d70cdc301833a84fb0ecc13e8be99e021b525f3c339074e080412982788e370ce42ff871a97cb00dc0b34bdf8bfe392a13bc25504ed13fe35484ad0a5a05e427f4bdb85da38ea5ebc55f09c92f4e6999007185d2f4602e806105912f3e0c1903c97970e841918298978f30d46b4823d1a712f0e006801f02cd2efe1bb838113fd1a4e1de86930c861b725dec24b048235aa12dc25b0e052ee617b8366976b1a6419c4bb380be06225d8c3a1052d2e9e01a80869743186c0338232973b12e42b94b9b86420e9a5ccd01112ee1bb25c5c2cd0592185c5c4c0611e392e06177833696ef2ddc5a44b7d8d661bca5bdc16306791ac632f865d0d612de624b8b6096ef2b5410e8b2096e7017403281c696df15842b6846c96ab09841d34a9b8c66095413c49f3839e0be47124439a09a3e7421c49ad8f1a2062156c3970559265e0358232928f165c2b944398b0a18e421c48c594a6196454647e58ba23cb23dfc3a704c219820bdc3a1073a0e940bd47a3943205e44f2472193fe2d1c0ba8a708e370ce419d8043042d1c563198af08e27123c7fc46b1877a389471c82fb0bd91136358844c8cff0b2c31682cc82f738e40bd83a68c5b019c78e461d874e0c6c14b460d85f60e9a2e6c5d50ba21ad2248c061045d121e1cb82ae88eb0c6c1d344638cbe17b222fc31b053d113635685ec887302a42439044886f1974316440b8c62125c70a84098c6227ca1c9c7b30ec90d761da8fd081cf039c73d426b875609aa026c4831eb9009e013804c86a70df44d6435180aa102a12dc1f504b504060918100864b0eec79a418f87ce063a0bec5ff02f9040e1928102854f0eec4cb4295808e3bf20abc54d0b8500b6048802d02ad08de17583d681270b2c16680931fc908d63238e9a82fb00fc14a821a8273113422f8572821f0d4c1c98350820704e47b440f18a8a150c29b8b5481cf01a4462407f80ba1c52037c0e710d900ae015806f00c603c421b402b80562e0a037c02b00922fcc5ef8b8317d603c4081807f00de008c5c8806100ba017c5e98b9d176e184404881d91011040e5f5802b17062f7c0248bf3074a2fbc087806100ba2e7416481030c19043e011832901ef03b403b40f1800a00d4011407f8242124203dc0330bf23382037c0eb09220fc2028c0151dc5012e0aa814f128d00ae03b805117e60ca45ef8049074a2f9c015841b084a2fac5f783e700961efc037849117a6045c1648103087228845fa81df01e1012e2138bf108362fac01583a5000a00f403f8be5175a2fd473d8b9d059a012c07b807b01e21c4c5e984630c3a399411b8e8509de0d0c0be8bb681ef064c0cb8ba1176d01fe07580f71ca22e72037c0eb021e12445f7405180a22fcc03b8023000a2fac037841f17dd01be20d8b8117cd01465ef802300d20e9403782c907e201cc024805117120d72028c02300d20e9403782c908722fca024cbf300fe1f94239840906c2008c03787e5081217fc1b08023000a085c13482a704320cb4195847300ce01ac024801507e20e942b5856f17be2fac5d68b91176e2e74013819708ea014411a82cd17ea14945fc82a9153511d60488beb0bfe0e7c2b283a30ade11e423a8bf517de188476c867f0dca1b7c324843508aa02b47d7871b204110265ef82471785014631083a30ade11cc30b82a71d262f7c1238beb173a2edc5e183df00a203dc2ff836100462e4400a8005004a024476c8219042e0cac1968269175a19fc0998f490546036439087230e361bfc3d18b730b9a102421a8e8b17cd0a9e1538bde86c300fc1b04235874a3d248078234844b2fa45e78bbd047a2dea03fcbf3044a01fa22ec0ef16dd0406148845d018103f60808b8280ff2e2c5f1807f01f92c965928b7716f208ec5be4b8b879e2fea5c3cbcb047a2f6a2e5c0450b9525be4b78b82820304045f14b25964a09241218bb8964b2f4411e8bbe933303d407f8b8692df2f4c11e8bc28fcb01fc5c1422591a2010c01f8ebc8203090c5e940fd970609245e1407f873e0e8c03f82250fca25bc03b80fd03f601840808b8b1e720cdc4cc861d0c3603b4092808d164a06e41b58f0517272e740ec8bb693330e7c112807f01fa018403b8b8b03f6040478e899901da049425485bd07a9266603083a3133239925c5c1fb00c20404738812a96ff061c0e440fd92de08943f280fc964b074415f80e09333143c5c9496f80fe2f8a1b0c5ff052a085a112c07f073e0f4207ecbc304762f4a03fc56b0ade0d840e181b701fa01fc0fd82350202147c732822489231174777407f81fa12441f3807f06c2070c0de83a50aca15bc4b78bf1164a13945f38b8b16fe1f747288f5305a22fd45e98bad17222e7415584bf01de26625bfcb7f17e12e3e0f0889a971704945bfc07708462fba592c0fd06c206dc0e1856b0aca051c01d81010b82022403b81190a822edc5ce81d911351c560898119004512461b081c300ee04ac0a38beb17e210745f740fd86c206dc0e18063010201dc38a80fd17662ed420e8bb081fb)))) (q (q (ReplayFast.packedGroup 6 0x3ac1f290cd0fba046c86785df002a0f946e58d51190e32c41378f8106a21d246bc877504660a8c17150cfa18a003400a808b0bbe354411c82451af236dc1c38f1c991309bc64450cd9bce105c6e550c587ca0f9c862907ba0f610842138dc6a19716a42b950c988323102863c9190c6224f2862cc4707ce431420c8c42a18b0f9462050c3908218cc4164fab8b1a3eaa860c3e907d616d485fc5bb0ae542f61378350a03b162480e8728a1731fd43354faf85d23e2241ac2db0ce120ce1f48faf106642e441a50bb8d06395a85cc5390d06166c72b50b78b7216cc71750b5876a1022859c3b707ad24462468495122136762d38e2e9a13367427c8d08975317445d4508180c23cda5ebc4af17ae3fc280cd081185d1e761d986330af61b4a38ec71d0f3a0fca76aced5203234540ec8ca8a03310747cb4ed59a2e076465647bb8f7616ba2e0c58b0b811f4e2c790188a5f12b43e9852e8e9b010c76a47458b9241cc3a2895286a3184411c83510e9a01ea80cc3bb203131961388c64a16316dc28450af8c023862856c167149605b2196c6350c662702190c3211ef500fe196803e8f7f0ef471287be8a2f145c7e4402d826600b23e5c28d1edd14063e58500a157164423650a984060dec69650858ada158c2714d278b4a3fc2237d08508dd30ae6938c23187a08ec6154d27a15209241218d26a15334f411e8d6ca14f092c1248d349ac3370c6b0823b1b05429609283d89d7b004475e50a3816e0bac14d50a18c6a2a9a84fc3bb0db938662c585471c31117e1de83a108bd395e2c485af1cae388284ec3bb0df60f5a84dc3770d8d3fa617b83851fd142663fa87e2a12f1bdc7534ac19faa1a2c5604f6b846208bc2e88f6aa12b084c10a80050ba23c7227fc5a109fd039e7bb80e69ebb0f147ae443784ca10da849c3a5005618bc1cf829c9f9b0f0c7e64e5f85b6415a049ce5f0125276e1d589da967701b459d4d77847235da848c1e303d221126b7c6831add423e0f181e913a142360f489d8a1170ecc3685089801e001406144d582b21352843c06d1ccd421600780050175420e737851aa103363c20d8d92a0ff36c420d8db2a0fb41ec62350658ada158c83284eaa0f304ec0b342b7843a0ada83ac1f920f1019e0339074a07f0ddc6da415d80120be40ae8e4a977b2ef481f507b9b96106c6ec507983fa0a6283bc62f0055135625a84d49d8f07ac763507594021384781507383c616ac2e481e9127d41c638586c497970ef45e5506f877e1f34371506d83da07944e84bbd977a30a411f8c3aa0d71654232506982ce392a5cec2f905f62e72833c4e509ce1a5c1ff50659d160cf2831c3ff001617b205ac0b5004134062ff8f7c89ab0be468043359d16139419a84e2899b135426650618d921e4282fc5fd07f511d60118572864f0c9c23a505da0ba417c11d82491851417e6b5823d1875417669d8d250486308282acd51188e08f46bc503f9aca30bc1218d88a043177425c501780ca019c5dc500d8bba174434c4bb583f207fc5da45438a8614e44f04d318a722a4a5dac5eb0bb22ed2638cc7104ea34c27f7c3c31fdd1f6e2cc87da9fcf17a42ef86b49ee30044002816c9ebb16840bc81dc9e0b17a42eb869e97770f0c10e8bbb1f993b5e342821d1b0908de1dc82369cd71da43c18fe6973f0e1c1ec48c58aca3c1402447a3948a077c4f747898c6a02ac13d47218d0a3b5a1abc3a706ae0b22127c24f0e410d361a68f5d16710d363428b9e80a33dc402885ec849f39ac3d1410182020ee41ea8ff307ae0dbc16990070b9240347c18a4b2042405c17883c3043a23141278789069a1a8c35486ef0b522a560f08a94849f1d643b6824f01ea0ac2462c1011fe6078446240e39c5608642ff86dc81c3001c00280e280a3014400d80e0a07b0c041d3500f87720f52080d00f0776172481e83d7149640fc80b8fe5201a080c6aa81e1014a2a34633848f020119ee33d8300a01f17245259017201e078454c500fa01e40f2826c4a7190904060808d4e9f670eb42c18fb2890f08741bb84871fdd411e117849100d6071281fc62f0c6a3a6c0f08a84a07b078452250238e161fca810c1e114e1405e0f08a62a01f0d4c806c1e11461401e0f08a5280bb061402e81ca9ff73e6c4a4869d052a3fe67c38e84973f1a0c59a430d875609b41868305173d3f967cd89490db93f4631986850d9d1c161d786d486131d7c382830904f13ede38a8b630c6a2c0238ac6310e2908d61e082349f5f1644254846a9f3b0a5c31085ff0c913dc600c801301c13da63548b1c9ebb1a1c5b54f5987863eda33cc6790d353d063598f0e9e7b19f425a83009e633b4436e4f2d85e20c52794c01701790546345858102a23fea6c6c6791b193c661d784089e2f0bf41b54f058c5e262a18bc1550d0e0c5a6c6c5930d3d0e663bd8398962318bc31a8e9b16210ad66c682b51b152e7e3cb88190d9d0ad62fd8b9e85630ad41ca82b08e6305543984efd8ef20c52777c58902aa408a772c03702c93b8e2e8869a9db325dc80886f2999f011c6674ed78b123fea768c29d053200fe01f8e2a9d9f0e2419244638cba118a75ec00502cd12c625885729d270b3416580671dd53a3e00d800d01753a162c8846d0ada13aa5a8c48f09362d4273dc1b11ce3392c01c83368a7f3ef429f86830e11) (q (ReplayFast.packedGroup 6 0x13aa1a8c5e50bae0fa41f28c0113163a3c1a8843a9a13169c0504b718cc216a401983e707d63ee453e86e516e1336617486609183238459488c081db336468480ed00660ee403b80a107a2070c49a4cd999b217942ef8d289a1333642f285df1a1234a617386609a1303b466c8d0900660f9c1f580a107723bcc1e886e50dd206ec71785250a9e1644251486d83c621b2684c5e50bbe0e7c1d2802b0c5e0a6433085d7001a0284828821881db00cc07685bd0b6e2fec6ce40ed87ce0f9403b80ed216e37ba67ec54b1f063c52637c3b918dd33662f285df0cc20ee41728fbf19a7209c0164c7d8dee08d2637c2e51f7d315e1f383e50b2a3ffc7174ab987d20f941f584cf099a2ae2612c5e50bae0fa41f28e8f08ce11a4602c5950c95209e0f18826906707ac41988409803007c2f486f707763ee45258f8306022f262f2801b07ae0e9c1758266927b099c81e482783d6209a49ac3e707ca3c1a496c40708f524962d78fc30fbd24662d48fe691f7166c2ce889091cf0e0c1ea48dd890a10b47c948bd8b22058c275489f8b061a1c716483da0fe30ea18dc485208900b641e88dd113e239c01688fb063622f416d8cd891f7175c2ef88e7003e00540068165037a22f410c823305b62f4a479c26f03ad0e661cc8312907b23741e783c905a6227c473802d11e60eb418d85e50bbe175c41e48dd923224f437b85d70bbe179449682d3123224f41dd889f11ce00b447983ad063620f600f800d02022494330883d0cb20bac45e821911ba080c12a8bc919a63f340b28f8311f524b648c893d0dee0f6248cc02d0bae17a4365869b11e61a1401688f3117a242e1be8dba913f00b447983ad063617942eb800d0bd2242c37b869b127a1a147188589102e1c3c0eb889f03c220f417489191d2a237410d864b0c6636a41378d5e9233242c37b893d014200b4479831b06de0e1c39082f111f5242e01688f312163fcc1eb88dd077624f41a988bc92170ba4080883c86bb095416c835c805b22f4016891901420edc2ef801507124144119890b05ee0a245dc886105d639ea485c0150bbe414411988e7071224b41db85d711f60ddc10e890b126a0c9449e8e5d1add24d61f383eb0b52218428d81b90a49242e47d85df0bd224d435a86a91ae100b648c802d076e02841c4886091531bdc06248618bbe175c00a800d14fa0f4411982eb042e4172016c31b0bbe0054006890b01160224016838920a2058c0dc88e70466335c10e8bb911f50c6e454800d002a022c45e831b107a22a40f38860863722a443081a3115221841c08c3b12162e0c2ef85d707ce005400683e5029a23cc1c188fb1e3a30a410e88e705d2406411c8c210636389410b43d387060f4a5b8c1bb0a492ae62c984ea933334dc6948241184922a64548919907a078444f48ad8dee0402454c8ad127a0eec4548ecf11e60554496854912161bdc2f485df126a0f9c7c188fb0d6a249435484071bc522b60a286cb076a22b4475892d02aa23cc1c4905111ce0edc49686cb0bae17a434c8fbd067a205410083d10ec60b4c1758a9b11b923ae2f285d707d217a41f283eb0b2213ac34d8e3b05d60a440918e6508d922b636585d70bca0f9c1f289190c92431c4858ddd092637a46e781d308363e8a454c02d12151f7634187dc90630bdc1c183668fbb1a14475479f867e070419c42918bca175c1f483e508ca119c148864a8eeb15ac2e147738b1e3672077c0ef01ea30023a5cc0501fe315a22ece51133211745b8474985ca394a2fccbf31c5d12ae37c8ab887e718c431988ce87b7128441842e3847235e2104cd091b2104ae2d2851c806701dc016c02d07ca0f6c01983e7025643042554033805a00cc2a0854510c100ce016803308320f6c86283e50412046c0908ca718fa150444f81d91a2606c46db420989520f6a03dcd951a5e09d4637403380660f941f38dc68067431400a800d0066022a02dc26f00b63e02019c3e707ca04ac1ed90c50bbe175c00a800d00f636cc0198089024a364c122823f1a9633f46b9403387ce0f9409583db218a177c2eb8015001a00cc6a582e3024a046c6c98ca9043233f48288d73054a22b2019c3e7218a01ec6d980331ae60f6c10482e3a18a003400a80888413177c1f38015024a04846c98c7f046609bc74a88a880f70f6c8628015001a02240908772806700cc2fc802d07b643141f38015001a01ec3a4874b0eea1e7c29d83f30412364c04487dd01d6046c63f8ca904de3db2104c43507ce0f9409583db218a0494171407b80660f9c01683db218a179403d8ea304d2378479b8d93024a3a3c63f82091bba399436b84aa9e6f0f9c00a8f810fba31fa1edc02d07ce0f6c20c84231bad36de0e98ce48ee70f9c63f80151e6e13060e98ce689570f9425584191ba912ae1f38de487b70f9c1f28dc7083a37221a8c4a5095216346ce40a1a1220282171c4ab21823f8a02dc77305c500b61f28dcb218a003400a808907ca4344866811b0fba0d442eb85df07ce04ac67e90cf01160864181819301d60f6c6bc8c87196207cc02d861121a608fc6db81b7011e0cac68c8df719da130401650d39962024440481d31f2e06c467650d187ce3762867c00d002a431404483e707ca433c6ec435187ce37640068015218a02241f28351219f43340928d9886a3003400a90c50112) (ReplayFast.packedGroup 6 0x6ac0d18cde9197232c467819b03463312467c8cb181e065460c48cb834e06b40cf8c0891831634682488b83c222843a5c63310dd03be077874a90eb222c43a80cb11c5229615588e2913318cc47a4895918e1a1446f4863909a1a144314891915e223634288be91170324066888c90e718cc431486d91ea1a1c49748678d0623a2430c0a5114d216e22686ec865b12147f541a9865a26343188994834314e485d41998332305c68681a9198506660cc8c0d034233720ccc199032e30da375c2cd0dd60b2242bd093074d212e1ed88a6817b003c00280bc909305e41ba86a9078a388a422c6c90b021e42420c6af0d56165a149c5a70df21bba113c6ef02de1bc2014c029047a013c4248226850f0a1c14983a69067040441c482d916e235410188ec904f3dbc680846882df184c370862102dd20860348e808fbb11a414a8d4e8fb716947ab47d98b1a12842e247cd82fe060c05047af8c46025c21947a388923b22006c00d20c51dce006906e88c7003423146b1801a1ac20bdc00d02f51136006844c8127003404946eb801a2eaa2fcc00d1cd917b600687cc8bd3003481745e5801a3ba22efc00d1d49175e00687d882df00340b74597801a17b2010c00d0041155e73f85db0865153e08d880a8a4b12b4275c5811581138601d83fc88bb13841b5822e88b73e7c28e43ef87de18cc3188ade87df2cbc31a8ae287d300cc3d14351895e151c271429187420e7419b40bf9a86353a05ac20304f5028600680b1016901be6608c0b032a3052019c1e303d2274a016c7c30f5d007e12e82e7059900562d386ea801b02fc1a882eb07720f44148802d003e175c00683e9002a38ec1f7821910da0b6c5e981c30065007e05f829100de10ec00a80a080370e0c7484015817e01bc2ef801505ca0974076867e802b007c00a800d00362e3221dc2e51c8d0fce1c1832487d71bdc37840bf817e0fa614880a087cf0e0c781424b87ce34d469e824b18450f9e1f38c3d048e362a1f3d0a7048a30c21f2cc51047a36021edcb2707b6091411c8d6a87b7362411d8d64817f02fc1a8c29119a5086e3cc85331fad02fe1a8821b079e0f3405f8125052200b4430886c8437005400f800d00360d441748b8d017e04942eb8217052200b4436801f0bd241744b7838707120c0410d435186a22e7c03786f112321bb21a8c6f706a10f4e16e8bd286a3175c2f2864b052200b443683511b3e0b740f18872817f01dc05f83d3126902fe05f8c25017e0f9408983d307ce0f6a1f2c3e907ca119c22d846887cf01bc1f38deb1bae11e465643db852200b40f1889087a70a4424c802c817f0a4401689110bca175c3268de900de37ac3328d97017e24d44658635120102fe1f28dc9001a006c1ed8d4f07a6233c21e80bf19050f6e2eb800d042d0f4e006801b04ea09c46418d97017f047c05f429180de3a7210dc3c905d22f2207bc247047230a2076c3871d29021e1db83d280df01bc019808708fe281407680f7216e36742c5821b178611fc7d58a050522229444a888b108a053c3188cf8852311fc7d58a050bae00342f4801b03c2077c43388571042216c3188fc70d06030c42580ab0d32324210dc47f01ee42dc50280ed1f56169c2f486ef19fa0ee41ed8e0281ef0f9c1f280f681db17942eb862f0c921634148802b1b39021e016806f093201da037c0ed0bca175c037821b010e0fac016843b07e6192c1dd86df1e0a0eec1928fcb063e2f24462886c87e710ec10d898b07e510ee076843b08b717942eb8c050c9910ee2b28087043601bc1f983bb064a3f2c84f8bc9063e3c121f9c06f07d600b42be8087043603b401985270bca177c33088fb0aae0ba47dc85af20a20ea43ef88c11c261f7436843eb810e086c076803307e60fac2f285a708750fce2f285df1f961982043c21b00de03b401985e50bae0fcc66985a7054e1dcc56e80870c990fce2f285d70c963a3c00f800d07d20f948568827005a169c1f98e2f08da0f6c5f943f38bca175c3258e8f0b1a16dc1ed8c8503a633aa1f5c5e50bae192c2c685b707b637c210dc0ed00de1ba437c86f707d6086c07685e50bae1bdc325806f0dd21be41f58e8f106600b21f5c5e50bae192c2cb83db0bf1086e37c802d043642421a8c1e310e618cc452421b81da01bc1a886f90dd21b9401983e707d6153c29281bb0372086c49a807684371be401685e50bbe175c006845b0cc20ba4708812704360b1c82e886c86a3179437c86e90066177c717839f0a9e2dc42ab406f81da00cc2f285d707d20f941a8806f0df21bdc32583f308ba38bc1cf8bf307b61194236812307a202840e088ea88bb1644016845d03c6229222ec02d0a4e02840f1854910e6222c3ed889887e703b42f285d70c9600b43298e8f18020f6c1f981eb10590fce1f9879d217220521f9c1eb10810f6e1f988e10c6a247a037c35101da00cc2758ab9118a01bc0198ab90b26262c317802b0bca25c42ef854d19b2021e00a800d1d1e30940438c5708ba0f6a275c0ed006617942eb8015001a192c2758e8f104e00b42c5854d1b3a021c5c88bf3170603fc8614c0187d20f9485544eb89d6162c2c884a31bdd13ae1a885e50877177c7178661073e3ee21a8c0ed006617942ef85d70bd20f941f5855f0ad61ba42d38661005a34241a8882705d241441ec869b0382))) (q (q (ReplayFast.packedGroup 6 0x17ae319848d0af6385a1f2c6df0b2a193206dc8d901b6078c43740db905a2362028c3e51ab900662b28e38802715ec7eb8fd48017002c00980db03c22282005c0db0bb2179c02883b90c96002c00c80bb079a0f2400981fb03f2222c6b088611925014671c85eb0bb2179c3a585e100a2004c41483cf10ea2e92414c3d50df220ca3a5c82901b6179c2ec82e50c9638e43a58bf29053078400940858c663832009c08507920f3c41481fb0016004c0fc8e39170e02245c2408581b617642f5882f079a021471c869b107e2fda12dc63317e638e2042c3cd01b620a40fd800b002607e471c825b010a2c92417c853105220bc1be8dbe8f4712bc2a3851e80873dbc02184e88e9b13b484146fd8b2a1b8a1b1c363074d014e09980530df9116632484590f451816302874c9133160c0aa84c6900315ec34288010f3122561ff840108a7114c2238eca912300e4665488d87723ee243dc1cf0bd2424a434c5a910d121ce0aa889e90db10848644869830e3d02423c2d9108d09b62c5826c8fb7151c3ed43518b160d42073c06901cd1ebe22887ae90cf0f1c735430987560c22186c2750619121e1e1848690c70e8c5ce484b87563f42423c3b3153520e62d488410ddd208e2d4881d8776089e37b822683ff12cc27241fd9b4e08e46c0407d8dee01f2006c8e1001901f61dd80db0bce17640fe81ff074e0f5c2b2856b118a0bac4c5864d10d21f6403e40db81b6208c40e81e31071207606d882315ba077c40e483383d62e3a06dc0db01d6211c37b8832908f1bdc1dd8e3901d6231476340db83fa07fc37a83bb15ba0e9c46280da8b7f06dc0e1851e84b70e242df4223843a088c12d480f84aa196440787d68eeb15943ba45bf83fe07e42df46d5847235fa2dfc33702c62ed20a8c2f102a109b62d285470b7d0896136878e8413095475c40c38996118200ec8af11be18c4466400d801607f400981ff001a0eec1d3802b0c5e0a9c00e80c310da0f42061c1fb03f2082200ec00d0016006400981fd03fe0eec1d38023018600ac31782a711c600745ea886e803b00ac31782a703f607e400e8209844a21a403ec1e3117100760fc802b07760f442b2862f0dc617642f5869f0026008c2b8856b0bc2044c090906b1d7e01dc73f8919036e3fc476a800310f6080c434400d8bb217ac36a8847109601f444883b70796003434d801d041221cc67d814d11310826431863303be2282006c847109622441db801d00fa1b542f385e10bb217ac0e1869b111a219c2748209001922362ec85eb0d3618cc47a88bf0406247a104c891076e17642f5884b07961a6c423807d0daa178400981f9082208244db812109422232104c5d90386002c2e382090b221002104c5d90bd61a6c1c381c3036e00740fc8209111b223446a882d8c66078c45042098bc2176400585eb03f2006405d81130802139c25786b5000609c4416820900ee3b54298889a9123212c42386d50c5e176400581fd002617ac0ff8019074e15bc2b285710046238c061812108ca224400e869b1232070c79d84009123002c009886d8712022a03ec84b10da0e2403e486d9096211c2ec81fb001607f400985eb03fe21b41d3802311c61a6c08982c9118622545f08bd9054a2e8a00ec00b003a06f40b2486d879617640fd85eb03f21a6c44a8dad1b0a2f046b1484b90da07ec0fc884a90db21b444848b186fa34b2457c6330c6a246a448c6d50c6622fa446c88d04ea09cc69b488d98d209c463b48478daa211c44683b7112217640fd85eb03f21a6c39888a71b5a09c46b1489183f607e444a8891178e09c461382411a5522361eb88478daa07f40ff888d074e07e40fd8225108d22361e5884710db07e40fd83da90cf21b43428866908f22fc31988a68dab00ac71c83a9076e23ac36a83cb11da211c45388bf0bce176447448478bce17640fd81f90c9630aa36ac3b70752211c36a88c7116222ba36ac6d5111a2254458c2dd03f607e45e346d58bb217ac34d81fb03f21b5445387319332233c6b3823d18651b562ec85eb0d360f641c3836f11f622fc458858905e21b5440688130f061dec39888b510d2078c42488ef0ab622da423c0db03f607e4423884d81ee2f4a423c3b70bb217ac34d801d001605940fc884d115e22fc423814d0d0a3352426c3b70bb217ac34d801d001605940fd81f912222664431814d109923ee0fd81f911f523be0fd81f911de235445c88fb84062662475c02b1c720edc1d488eb079623ec48088df0bb217ac34d86851c1124061b785e70bc217642f5869b123206f40e18b9f120222fc458858905e21a1436a880d10261e0c3bd8731116a13a40068f3b095e22dc4248868923f07e46ac49198016004c045491183f23342480c20303f2357247dc3b7115e179c2ec864b03f607e46aa8d7d0472367a426c3b7109a077c43d48f39a7a362c1378c7a91d723ac476c8ed0bce17640fd81f90c9634f46b682391b1523b62f385d90bd622bc45f869b0d0a192c6e048eb8bce17640fd81f907b622fc45388e98e52205c387864b117e162445785d90bd607e4342869b1b52357c18588f291b324e431988d891c7002c00980190176008a470c1fd03fe0ee483a9077074d23564778685127120fe41f8685105d233e1238239185906be46781a7035a06bc60548cf919e30e40d28c0e919f) (ReplayFast.packedGroup 6 0x24ec0cc892b07761bdc1ea839310be0e241c388f1063e23e21c9c02d0bf10d562c986df0db60e6c320863b089a177c776846286330eec7264199805a10fc49d81991266248c2cf83bb0dee031444e88f1063223e47c181df10bd0c661f183df0d5205e43e78848833300b421f893b0dee2d2c01686b311f20664478831f0a0224aa0ccc02d087e24ec1df81990a321abc1aa8319005a16a421f893b07d61ef4016843f12760f7c1f086530dca188474d8923122e121423d85a311390d56016843f12760efc0cc81710d6623e4351878d07261e540b7865d0c52159447283a707860bbc1aa821d11750e4e016843f12760efc0cc85190d5e0c662eb831907261bdc36e439387ba0f7c2fe8dc6833300b435988f90d561abc21f893b07ba0f842f4892b0b061e5437281990bae0c7c47883bf0d260c640b788db0dba16541d8862f122e0404055883b088a1ed43b3904f1f96239218fc583075a0bc4343837502aa40a426441998dca00b44958583087e24ec2e9862103321a7c84f4199805a040441d865d11ca248c3148621087e24ec1ee83e1077e05bc36e8e9b0aca245c1d384850206066446d83b1015618d42208393209d0666191831f005a0a7c5e5811f024606640e2885e8f2b00b42d4843f07d624ea2f4c02d0a0310fc49d85a904fd13f632c83c71d6510fe01685e912661e9447c843f0b42227221fc5890d9200b41f183e10f2a203427e81710a021a8c21f8535121114062c4802d07ce1e6447844fd8b120f841f186c90f2a20341da850109fa1adc36847a5805a1aa444e85a102f214062c486c907c60f7c1f085008bd300b42f4892289930f741f18155099117a601685e910be17e60ef889c8bd30ed42c486c9005a0f8c1f0889d03c2168c41d8795101a3ef4710879912561a04478854902c60e2471d84e916f60bac7b7416f8dca05ba2bac59b111d14ae2d4822689f712342d744c5870e0c92261c3a1013909fe2c985e8821f0874087402d84fe131401689210b46225a13fc4c5005a07e449b8e9d0ca6130c13f83e307be0f8442287b908f62482262c52b0aea168413f858307ba0f8c1ef81f905261a8c27d843f0f921b243e081df10ca13144d0815511ed15d6296827e8a57220c13f84c30a5617e2261c47f098615d450344c38df200b4261890708fe171c29381f90526243435186c9113610fa261c47f140e16342c7847f0b8e149c26187a50b3e120448e82930d921a8c21f47a58b1a124c48744c3805a2454240892084ff130c2c5802d07c60f7c1f085a71d3a07e414986f90ca61a8c2e285c308fe149c2a687a50f8a1ea42d1827f08f624dc3dc858920c11f1642e88650b421624364843e8f531be42c585a70b8a170c29387a503f200b449386c9124216243e647a5805a225c23f85f985261a8c74e8653111e09fe1f183df07c2167c23d827f09f510fe1f183df087d130e0fc82930d46210449886c9120a00b449483e307be14d444985a1087d00b62fc8547005a224c2fc85470a96077c42c402d8bf2152c293802d0986077c41c88a2898720e4432402d8df2130c2d2858f005a11fc2e244c3898617e42a587a5103e077c41247a58b4a1be43ec88890bf2169437c87d90a96077c42a402d8afe17e429383dd07c60f8415387d30c5e1a0401644c38bf2151c261854b107d130e2fc85271072130c3e287a90bf2152c29381e707ba0f7c428849b0855130e2c185f90a96149c1ee83e3098a130c0a786810fa621922fcc89f1d3a07e437c86530ab6171c23f87a510c223fc489853b0bf11e961ef83e1124e24c4486853b11161e943db88a30b4611ea450c58f2029227e2d2858d0df2170a27ec3e307be13f244dc59f1205222e1ee83df091610aa3d1c5a50f4521ee2b8802107ee139243cc0411c3921d62068e810ba200141ff486f87fe0d422fcc3dd07be37346ed83fd07f600146ab443f8bf23d8a016c43f005a130a430c3dd07c2208a42dc2f7070a2aa2420c5890b0624c227ec5f90f9213f241fc1e710b120e62c483dd07c63eec3418ec28f9b0f8c1f085a10a6e1e443e487cc90671e545f6482f8d661482416c6f90ab5208e318901c903b05140e347cd87c60f7c0ba84fc8ee70edc76f4029869200a2171c2e31aa1192e6ea841b1bc917e61f083e30f2117b622a905e844f0eec2ca82268017002c43d42278016089a2f4c00b1039179e00588228bc3002c41c45df8016216a2ecc00b0f99175e005884082df002c0b740a1801602822cbc00b0ee5118e0058462889b002c2264571801617e218cc00b0bd9096e00585e883f7002c2ef41f98016175a06dc00b0b2d0086005802080b3016478f40479e4a1b7a006c04710f1002e005800c810b15ec2a0859b0912249203ec58b0aa500766be823d189500661018318801707ec0fc8019003a014400c85e70bc2002c174866105d6176445388b31156196403e864b010a22fa00ec0190bce178400582e90cc20bac2ec8125023201f4325801d03f637c47068cbb1b0611dc452401d80160bac2ec85e700fa192c08f8125003217841748661003a036c23585690de1036e00582eb00fa00742c680da8033179c00582eb0bb20f3c1e6807d0032192c12d882d024a047c2b88e3884b722fc12d88a6905b07ec0fc905c8ae315c4024846b003920a632c8cb48e9735f4625823d1aa9)) (q (ReplayFast.packedGroup 6 0xbb43ad42d78af20ecc31c86d305ae20543d880ab009a253213fc27f0a8707a475a427f8b5216ac453827f0eb60bac1f481e30a8622961d880ab0c6a2292453c1e903c6279c24a90b50c6220543fa908f05b619ca452c49508861d9482748a38cb22a3a44fc3c31f51227616c8255078e10b432c89fa888715e43ea87b30885226e0f189d6912f07ac4a1489383d62552447c5410b5d222e1c58324911307ac4b648838d2e13a2422c2db0dfd146e4228f530a3521fe30b899690d718c431a89f0901f18c431a8a468dbb1bdc11b433186622e6a222c5ad08890fc607583f08c3b3a5412e82e521260ee430e422383ea088a307c2d9101d0c36364830c851f21fc6a740298c1e00a2108c2411b0108361238d5c81c70ee4147828101c6262c36e83a7042208346c640e3851e0a0443580e290ff35dc6cb486b90d61b72415c98516950fc601583f10c5e20aa43ec687152520be0c3882e90ef0e840a185e490e316a45be44e5807600dc27247eb80be018c7f847059e223e7c1b6445b88b61f320c4c7eb017a0622171c2e31b3119ee1d387050cf6147a0c4cf29031121ae19183a681b7036c05c486585ca09741dc90030e91218e2af856908d9041e2e8810690c315bc382485f9b2e37a43328dea90bb073c74148599f220a6a42ac0c9019a277a428c29d0bfe0a5a3bfc2ff01b51c1679e83a68c7b1dfc38240b9877a02e22ebc5a90c7a190c35885d70de52116257851b00da3c32421c6b306d9210628f851b030a3d4a41fcf2f053520ee01d8045038d012e025894f029a269241cc5d10baa174c1808ea8904b1ac404946278c4e207e04c84328fa3261437847cf8602177478e47cd8ac2389a3e4c53912cd036e322863f01b5131e34184c68f8b179404e44e3999e38ac271464b8c9631423e0c56301391ed67888f771c8d1ea600b84b51f2913ae0c284ea8f4b061428e8063038d16b60f185ac8f2b0ddc7f745ad83d616ac3a285ad05ca1a4c3ad895d12da25943c9c6850b36123472b878d8a8201da2d6c1eb0b5616a43a2895b0b5a25b437b827f064a425c52586ef12ce0dbc4af8ec712ba1a8c29c87068b5b07ac4ad85ab0e8a1e341c48ec712ba0b6c2d6478d83d6256c2d5874507720f441698ec70b5a257442d895f06ee08743b3cd6b0c1b40444bb8e548b5b38c4342837d1026205438587f50c1a16b4363471b891a2592383c68705e2426c4038fee8e07404465246ff8af6166c32c85af213219c2306c68506fa19c436085e98ca61a8c72a44eb8302008223dc37d0e110dce2ac84ea82a30dcc0a844679fe23e7c786444588ca3fcc2d58465072602ec11a85e9094e1112232c6f7017505ae008800502d511161c9844501ca32ba224c53b0d0e1b1a1b0c6591dfd0cee321863d01b5055e32c832c81770e4c05d833b02ae02ec1698fda86770b8416f8aa282af02ec1c9843f05c22b4a05dc0bb0726078454b40bb8e061bfc23d83930ece1e4c05d8e3b067502ee2c6847b02ae0e4c05d833b83c2290c517835314c10be62ea8f64817711ec1c983b70712292c19d80bb0d02388440988170e161c3c383814503c22fbc17c8a2f05ee149c84d8a6e817716341c98ccd0176005c0e882630862183425c8361089211943e5833d028a1c1c722878c889316342da857286c318bc1b08729067a205c0a2870f0e0d0cee19d86810a46388440b870f0e0e051417c85bd08d23dbc3008e4885f3073473882f705f2119a19dc4490f1a205c3878707028a40b419e833b1ede0be423385bd08d1119e0e481cd00be0642224c58d0c5e1c6c39488170e1e11243838145067a3dbc71f862308cd1c1e1da85890e0d11262c685b508911c1e0eb81e10e0d1e4e3818c6f0dfd1c0e3b387030dfd1c1e0528a428e0711ec2c683930b4e1be44d085c301ca11142a687030e0d1e367dd87d715f11d9e37f83931d3a194c1da8fdf03c22a0a383c651197917062a685c08893112443147038d0a1a0c59946ff872610fc54a46db8fae167678087e887c716741f1469385ca38ea2fcc5010ab917ae1be86c6888b111452880cd15150a2e140828b074d17a624e8b788b9f023482e431f82860082029c31f080100b60168052844700b41114575805a1c0a2aec02d0b9d14060168706899300b437f447b88f60e4c0f089e288f7079c1c944458192032c58a4441876617aa21fc1eb07250f8e2cd8a8a87bf08746b543bf8d063fda1c9c3bf07be0e4c56e89ca87c329fc1be8b52877f0f844e683df12d20efc1dc82e507c6078c4e543e3933625fc4d08e9d05261be44d386131f0626c41188e871dad0f864e6899107be25a40f185891396268474e89a70ca61e6440a87f5077e0b4c319866c87bf25a40ef8950877f0efc7df81f91fb60edc4e68991134e0d4c4bf43dd9f4a426a1dfc9cb0727078c4b4431f801212e20abc5a70df2055a0fdc2131f36010a016c02d03c615d40fd802d03c607ac41281e9108615f41f183e10fa215743c98763102e0c7c45183b51c6238847de887d0d02224c1c490511c762dec43b82eb0402211c438431f83f600b40f181eb104a07a442186f70776292c7e583d71f0621f443b82eb10fe0eb41788871078609543cb41fb805a078c0f5882503d2210c36488a30dee0eec7e58f8310d62e6443b887f043a2f720ccc59303f61b6a016c02d087e) (ReplayFast.packedGroup 6 0x414c10f42fb8d3a3184093421f86123b3c3ad8309064a0e1c1b782d305f62b8456c8aa515ca2bd4178821d0cb2291439d886715fe1ddc2f38317043d0bee1dd8325079e3f94184838706de0bec5818aaf16120eac1018b1107220bc452983eb1e4e157c58e831910921a0477e8784872335543108f4510563da46ad42fb87760c941e78fe505a60c241c3869107222c8c5318b310d9a0f0c17d8b2d0a562cda1c8cb99040618ec32c8b430722349231dc203075609545dd8a71078e09545a186b101a63a6c31d8efe8d2328c455d8acb078a0bec44e8ad30a562b1a31dc8bb0ed5100e55a82f115750c26829830886271bac4f443098eb60c242018325079e03145cc83130dd618ec3b8821d0d2216542f3818d049e341a348c40306120c941e780c50d220c4e18989e513ee27fc4f48a170b2a043c2f38a188c77077c53845df8bbe06ac0ce8c1e8bbf30fc0cd8d1088070fcc184d05307d2222c2018595077622042ef83090eb5177e3a089fc861316541dd82d30dee0c9418c8e9b06de17ec317863b0bbe194c18488850dd50c264f289e9142627dc10180d304aa0f1c5e28eff06121daa3b8c1df14a5100e82984028e83077c53146eb83be28c2358cb091686227459f440388061a461f481df14a62a1454686350cea161c05587650f660c6a346c1550d0e3f14439467587622cf22fac2d913d50e461c88b1686ab00440029068833306641aa863b0c821a3423185de89ff080c518447d852a2524236443790e6409c18b43c18a6a1b120ccc43706aa0664348865f0bbd0e4610e8aca865b11a423583f70862008217dc0d30cb23d745138efe8563122c339416f82de1bba110c3a105f61baa10fc59315f5083e2a481c6826b0b6c32c8485085a18c42c286c90b460f1c196847d0f721ef41c8825704b21eb470987910e821dc418d901b2016077415880310bea19d409a821f044217e20abc1571ce63c62049c3c104ba0a6471b89f3041e024c32f865d0d6215942cb417985621da43f78834821f1aa41bb817909fe1e2c0874317875a0c5a39acfb30e6a21ca3d5c08100411b365708b03113a2cc2355c0d302ad12067488f0310fe1bca0acc15902be00820fbc6c709ee1b020fac1f503ee1e3a143c2870626120230ec38b07b11206240894b03c22772240c1f91d3a1be424086990ca618742c286310d061aac3668ef3102a0b4c825479590aa27d406589d48903162c34c8e9d0b4e0a4c37c86310ca6170c35185270d5601dc1dc848107aa1fcc1b790708d57193c06088ab19251a664aa81e113cd18764f081e1129d131e4a081e113a10c4e18982871f8e131c4f681f91d3a0a4c37c864f14221aac2ad863314161a0c70786510d320edc2e98fb91055131e0fc84c687df1be47014313850e3f1c1438313141a27b40fc8e9d05261be450886530d4618cc3eb8589102620543e187f50f2a281c2e3861d0b16149c0e983ef14151e5623f866a8c3b07e450886f9140e171c2c58527095a282a189c3130d96131e32786f910d6380a189c1f91d3a286c4f88a150ca621ac2c380ab06361eac3db831314110fbe341864f14b23eec1b7881707aa1c3c1db8fb30ca20fbc70744ad895a131a282c4ad10651206249866a88731bc43778f730c26261435a85051fe90ab61bb821d021e1e540ec82ac871b3b0471643138b3e10b4240892c850f283c1438953071a28744f482e106250e3614388ac86270ed4205428788060ee450782eb071a097474a836f0b0e284c36e8a1d0c620ed485a802b102620543bd87b10636027c0e987490c3a0a5c4fe820106260a1a1c6c403141e27dc50986dd143a196424288b30c620bac401866f07220e341d787ef13fa1da47c488c28807283c4f7840312a6040437b8438880727bc45782e90eb628741d98a0f0c6a10242018814915f27bc4fb8a0f0c6a161c1d880ab209e1d943d988ae918727a47ba89fe913b12142d1889c8873284c21c8a1c917f11347bc48b5916a103245dc75f1cc122b6456895291730b9c71b44038fea284c2428b0d13d10a7e201829e916f37246f38427188922d641082cf8c2a3c4416748b385b627a2457c31b142522ae05380ab12852006354880084ef0b5413b417787061d420bac17702ea257a453c4a302612096363868106311cce1318ede86af0f9c00d806b031508b6116843a8677229c3f142d7809a0b5a13fc20304f100661bf83ab003101360f181e904fe16ac02685ad127e274c455833a809b078c0f4827f0b56013419dc82513cd01360f181e9009a274c31a84950f3a20543fa8b0d13a1013613f833b03c607a413f89df07720ba44f386310e5200ac40a87b11d2a01341ab809f0e6522ae21c89de904b0eec37b8fb90e891cce74a861d07150d5e34a825d10e20d5c17f82fd01be096e12d846286771bdc19d468f8c622bda2ebc0dd01be0082189c2ef06250cee2d486f10dde1aac32f825d05ce0f042eb833b1e61175e1e082e704ba27cc2eb85650056424c31780b30e661b8c049820f0d1e118a2ebc2e704ba175c6a487330166083c41248a78fea2c3244bc4950c6a2c32184c7790ebe0b7418489da8f330b746d5425b84b62142384c7d50edd110632c82d9088118e6384879884ff09fc16bc1e903c6277213fc27f0b5a18e416b81e903d6251216bc5ad03d2225c16b88928c73))))) (q (q (q (ReplayFast.packedGroup 6 0x18cc3ce88150fea3b1c38d8b0c8b5f07ac4ac457783c615dc1819051009a14c42cc87910c3628cc03b84990b5e1f8c3fa88a3106914c629880768aef0e240f18325111114ae2468a3e86670ccc2bb40a1813a14ac06f80a12076008230dc303064a1bdc1c483f31f9641ca19dc635092a0cec2d74333a13219ca150c4ed0c363c720acc2f7179e05640e8873284c70ccc15040dd93e60ef417380b701ba424c34a40dd877a097417380b7013a10fc14e88510f2a0082058c2d70a661ef204ec26301ba10c4058809c8f2b037c110470997a2022a1f1c59907c5186e30d85208d5f197c3578e548dff28cc3ce8a1e83fb07f46ae4663a0fa41ec4368c428c1f107c6ec420d9b4e0834628421198a208446d345f580d63c722cecd991bea19946f945518d46296221fc2e704ba0ef45cb43f3809a1ec40f181e90a6613bc83989d107e6279c1c789d91f120bac40189d2871f15ec16d85330b321aa41bb86c50ffa1ffc40287690f06384c3ea84871fde16bc331838f0da50fce4e885ab0dee22a41f98b990aa217d44ec43bf8f2a3dfa184c3b711cd013602687b103c610fc0f489e30f5a290c7678a9708822a2a026c7b10612078c21a804d07120edc42a83bf05d60f421dfc60f10aa10d4026838910b6292c71d82d3077e15240b1870900ee1ee437f43bf8af216745238a41092a203c1df459d815622942ce8d3090ab10d402683890b5a0c9444490b503d620544ac86ed8ec619d2307c4351d9e0132295c12f025a0204050430983c61ec4295860f06120e2442d83251c7629a45438a290c1a0bac10e8377147a193c3198d6c86130e2442d832506121bb23dcc499106636d451c8377143d1bfe5398a33093240fa376ce3b05d60b4c37687b910661fcc37f8a3e906739043ce46ed948e2a3c5498a731466166c32c848d0dda15da307c5ad0c1e22240f58959088225923d5c0830f550c2671d8a4b0a92058c38483088a5714ac3d8481d83d2279a295d0730a56207401982eb1f1207a44ec8f89211e20ae3068eb6903b07a44f388038882277a295c52b05ad07b64e981ed12b1167612a82d90b3a1e7226ac25505aa2582184c5a909aa12bc2c881630a9239a43d283610612074409c47f38a7229023eec12d1fb204c23dec1e913c504d606981348f73123424c8a768e37127438d47b18f22078c52447918a861e443c581e30f611ede2bd879d09323f5a3d8c7b100ee1e743198499102a1fd433982d31c751ec651a87ad85d638ea3c8c5431d9e078c52a478b83c607ac4ad4785870616a4359848088bb1174418460f8dee183a3b5d03321691d762ee8ee28e130f3c09281cc8cfb19f418043db87b631845de46ed8e12227a358c3770d89183e1db8bf48beb08746bd44898b3612244474483890616ba01ec03d006e049a182c3ab078e0c1223ec3c720090e6617883c307310d862c8887a865b2ffc1208c6a863f15245bf4307810606f418f42b397d209e213bc69d08f904567ea868b02aa2d3200ec2e905d60b4c10f801d16722b8458186330fae20543fa8b310cb219b200ec277018e0ba4175821f003a2b5451885f51549007613b8115023a0074175821f05662c045b3820306c10ace13b8119018e0ba417582d3060e1bb45228af51cee0f1c32c86851c620df440688130e6e1da438581dd05661b1c1f48171072e149c40e8720860f0d4c56c427785d20bac10f8277060e2b545188aa5065a17d63078aae860f11fc16985f516022c845b38a990cb20f1c18387691c8517d623f82d30bea1bb43588785197117d656c86331c2a1f5a13bc5f505d20bac10f827715aa28c4552832d0c1f2b2c1e3860e84ef087c16982eb003a17d41d6875d16022d9c54c8203078e0c1c3b5875f04ee027c1b0c36109162d5a3aec2d305d617d417486ed15ea1ac43ae8785879e0df4651475d995e122c57446ed875a09543eb82030c663f3a2fac2e905d6087c5908ad906a62aba1b0cd4f12921f72186c17f1e2d0c1e0698360860b095431986c9060e0c1418685f4860f1b243ae83070d9b396c13c41f183e23562314c777188d0d6e00480050321092661e81a319c507c66bf823d189d007610f82eb05d2193c7db801d0f0a09246308119024a09f46308cbf092221c40f8800284fb36e46aa823b1af9092600e821f05d63edc32782e905a609f41248215042617440028233048736e46be8243189509f67db8ad5154a2ad45638aaf0b0a095434280ab04f909266aa8db90492312a00ec21f05d60ba41e781f10f0a0f247db864f003a318408f8119024a000c753835a83e31e140f88629040613fc5808af115b21ac409a8af48c532cb43668a6286b70e2c0de8cef04cf074c645401d97e60074314874b042a084c2e885d3000e1984133835b0dd918a67a48f4f0dda18a4770401d97e62e6400e8d55042a084c2ea85d3000e002449e4785954a2b1c5188aaf113a2b2a3bbc8b7084610a46204771808a0ffa27fc4ff14891d1e036818a8e83291427f8a628dd7001c3a346b1948a2b640698af48ccf11741b3456584c217820b7c5650ad605bc3334165800a059210fc6dd043d0a7e82f829e8d230c5c224d041089118ee17582888c4321c442d88690e1a3d0c33045f99ce207121f5c0dd1f590e4617e815b2011033e06880cf0bf10cb655780d315950c26050832c843f) (q (ReplayFast.packedGroup 6 0x21405882350b2a0c6401983250212232418940e38442038c0b78445002505be16b84d503ca0e4a071c1e30dee05bc1dd9073064a1d6c7c180130a66038c5cc8ec700a2070c6fd422183c61bdc2d58235044e1d120f1c1e903c507ae29985770a7225d20f1c1eb1d6a14940f582210fee20543fa85ab03c60e3c2468659106a0c4a292c49503d702143c58529010a14942d680bb03d614aa29cc7f70d0a11ea295c1e3010a3b1c29989650e362112294c085089113ee27d8e308a4b004c019849503c6200c2a144fb9eb2203226ac2d713c50b561d582d4895b07a4110449983c6423224ac1e3103912263558e7508f90f767a58e81067701a4093422183c60cea058c1e3010a07a411082e905d627744ea89d301622292110c08503d20b5c4f1859913ba1d6c4f380b104410cee19d89d685cf07240e580810ae108862be876a8427027c23f8130810b01dc0f18013092a0b9c2be83b907c21d6c74a869306de02145328a5d09121f7c70990b50e52088452d40858a82084c04286851c6229ac1ee8a2a84271504009825d0afa2a3c539848905e2084c3f08691152e1c2c54985a90d5e12bc36285490cfe1a8c420449583c6150400982eb1c761d6c24a87b11446299424c88450f2112562a0801305d60ee41e8836f0eb60f8424a84ad1f321d6c5398a3310562a5a262c60d1ac912b600982eb0eb60f842be85990932084c10d8a72892b15047cc8a5489071a045bd44319716049a110c0b70c5e22e2049c2e707e627cc04985d70c5e190c110802b1c490d86218836082b30e140ac4115875a045214fcf5f053d0c4e847831288831604256443f87861352215c5270eed0fce059843e82df0e7c0b743e1877218ea1e0c7b116050cee18183f28283050433e4043839e1ea2009c01300ee010c0f187ac8027078c009859300860cec2f38a428677010c1138a3d147e004c2be85930a66120c3f0870b06320c943409034862f101c21542278086078c02680131476150451b857d0b2228fc0428489148e1f8438584c514720dd4412404383c6010a0d0c11b1715010e0d0804300260134763820306a611241dd85930dee22046ae42158d0a416a109c5410932166481c83c08087089c18b833b03420b7446481a10026013414a8213042a31847cd8005008617442a480771cce0df4325883d079e406218bc2270342004c02683bb0b261bdc192875b1f060c642f388810dc20dbc16986810c5e23245108a25145628bc354848d0cb214cc33790230d85089e0d082e90eb60f841c383170dfe28cc5128813102a18cc34285770e161fd451780770a82089a18bc5ab009a004c17483e1062e213c0d043178d3a318418b88a687c3004c0d0804d0b560f8422082e90eb628cc3c98a2a88830ba410182dd11610f86174829512921a746308f871f363a14453433b946628842208a2a862f0a5408489490d3a3fe20d0c04d0afa0684532879d102e1f543c6833a83430e641dd86f71f963e0c51187b114ae2e647fe40138342004c0f18a408027078c0d0804d146e05543f98317148e14ac0094317809a28dc34383bb0dee0c947c1836f143e28e42f582f10ffe1de418b41a183420f840f181eb12cd0f860f581e3034201343e4895d0d0e05541f0895686e718cc543401386e6004a224c1e31111110e2218c7104e63192221cd531912366a1ccc1e303d625721a5cf8718c207320d0c1e303420d2c2a08a78869714e40d0433b89f62972113c4990d7e17a433541a183c601340d082270a4a0684026822700ee1fdc40987c30d0a1edc2ac8898844f078c51182dd073220ca0d0c1a1009a0cec0f1822700ed0cee0f18a6486670554294422795260cec51941a183c6068402685a9064a425c37b82270dde0dbc7e586a30696110c19986870d861a343ff444394d228a4540870714990d2e52d88a50f610cee0aa834a8343078c0d0804d0cc20cec0558635092a110c3fc8897145d0cee2bc859908920cec51644498b3215e424a84488d1b1cbc7da46618af229842cc833b144511263dd8fb48667229452741a1809a0ccc0d081e308922a4c292c353145911262248a9706a628ba224c68702aa149443987c70e2229fc51941a183c629945308a5f0b3206841ccc48d14b90cce0f18333098a0eac0268399150229b42ca86f70eb60c647e582d315121c347a18a2d149e1964330825517fa3f321ccc3ab077601340aa83250dee0dbc7e58fe5089229bc5178a51040609545e6839888930eac21b868d04062892199c04d03c6296c5308a5f0b320eec37b875b1d360b4c52e862f091a0cca1a5c68706fa112453f42d584aa0b541a543718756080c1b847ad809a28dc5238085147d0dc61b88f2c872337a46e4843d19050d2e1788371069505fe0bf83908f2b212440383c088630744218459b8406352a27dc59b09f5120e2cd848289bf05b40e784de8f23078c52e44318b2215cc218836087830dd435483c08e6712cc79d45af86fa1b022bbc53306ea2002294c375204914962948524886f0bc41ba8436809b15f402645318866251a026c61b009a078c2d583e9211e2074319879d102a1fd41c7848d16190e3e0f489de809b078c2bb85af071e0c0c828804d0a6216643db8076871f0c0c828804d0a6216643c883b7143e0e3c51c852b1cae06843408fe9148116be0f185af0aee) (ReplayFast.packedGroup 6 0xafe4a48f9b034a3e1c34e8635057e1a443fb8ffb014a1c6c0aa8c58857f1bf437186bd0b263f843bb41a58afa18d431985430dfa15da054c30f02020b9423b869d12920f347c382d318c206941b182bf1f360ba417c85770dfa02a42a142bf857e090a1b1c94917e631847c3857d0f92090c0e2909505720d8a17cc6cb04020b4c17c42bf857e03ba187c2e508ee3e6c4a482e9092e0c3a397c3530959125e33584730c6612b41dd86fc861f11dc17486bb0a820b947cd8c611f0e252412190950572125c6e18cf9061e383a24bcbf305a60f340d28363038a3b9a23bc2d105d2125c25682e50cd6150423b8f6f04020b4c24cc6330e5220543b187f504f61e2404f879308d211fc586449785a20b9410082d30932078432184358c6611ea054c497086a18d4054904c8e27078437f46cd83c21232358c0ab191511de1db83d50dee0b94317820105a611dc24cc1e10c8629d423d447785ca17fc174862f17be280c0028541009203840bd42f9814a09ec3af87630fe220543eb85770e2614ca168c3b71e6905ee17c864702f60b443b98f1c85231edc40782eb0f72087c3d6863305a61f5c40a87f505220d3e329866c8523203c10f87ad05d61ee43eb88150fea1d8c409870b0f8620343c18737106616242cc863300920ecc00e83b705a62c34336834f0f1a0bdc4388edf17ce127412986810d9a080414881451c5a077c39781630f610d3e319804907660edc1e2837708ee1a8c36086b10d021a0c2938be70e5e0bbc1a7817102e6386c3d844779caa127424c84771eb920ce407801d07121ec4412c1df0f6d207670a8728901f0e643dd48078dee0402323c5d11ad112c6319863115ad0dce4078373147911ce0d482a70f2618d4335445183c215ea124c47317050856409877b06e215020d5c3530a8106960d283cf19b6068c61841a5849206ac0d28c1281db12b43188792809b09741dc82e501da02dc14b8201043e11ec1da80330c5e1ca4409877b01ba013436282150dc103b67f982e5100e1d14323847b0d8a0ee422880ed0dc1114671888130ef61a141d6825d05e20dd482d8eef04021dac14b82990b223a4c31784510c8a1ba4231802b0961201e34987448c8f38d432383b904ba3b42402c7b101a61f7a401c7ab038911160f28444900311ec85a86fe8f2b01dc3ca80f797a603dc692824118411e562d6857b0b561e542bc47ff8cc601da20dc5490ca20d343fe8dd31bc2313c20d84448ffb0d346d14445888a0b6c29c47f987362ec2183c1b7060d100e6f38dd90146372a119c0810465004e009840289ff004c27f401d8026007210fc013043d0a1e0098286849f004c127434d80260d3238ac0130e291fde0098fb68fe7004c5df47e380262dda3f0c013168d1f7e00989e48fab004c46b47c9802627ba3e3c013106d1ef600989b28f77004c4ce47b980262b623dbc01314a51ec600989f68f5b004c59047a980262d8a3cec01316b11e4e00989be8f23004c5b4478d80262c223c5c01316451dfe0098b488ef3004c4e3477780262d723b5c01315211d260098a168e83004c5a2472f80262c6238dc01316d51c460098afe8e1b004c5b0470780262db20f7c01303dd1bfe0098a848dc3004c53846c58026298a361c01312d51afe0098ae08d7b004c59646bb802626a235cc01313f91abe0098b348d57004c59b469180262ce2346c013143119f600989fe8cdf004c50e466b8026264a330c01315c9197e0098b008c87004c522463b80262bd2314c01315e1186e0098afa8bd3004c4f445ad80262b4a2d5c013156916660098aae8afb004c552457b802628c22bcc013157515de0098ad48ab3004c567454380262b1a2a0c013130114e60098ac28a67004c5b3452b80262d92294c013168514960098aca89ab004c4e144ad8026273a24ec013163912660098b16892b004c509448d80262a32244c013166111ee0098a988893004c4dc444580262c2a220c9ab009633ea03ec5a70b8e01f42e2442b84ba3e7471b44198b46122218bc48b062d0f8e05280a7153d08d60098b5083c7078c11a43998026401a1c7c2d311e609c41398c5e86333e147408f4b1ee2071a16bc0691a8908b61168a5f0d062992116c68510f9089e113822c846b30cc07a8ca0845b37dc6dd86bb1c0d089e35c8df90d7a36f2110c1871085086e22b8f5e83db18a421588b7084a372a0f5c0130e8107a60f48ad10d0a2aca0f4c6830d0e2ada0f2cde11ba610646fb41e3821603ec603416f9a3e076465a410180260402071c013075e2a9457d852d08f63ef2065c6330c622bba064c5350d8d02c600980cb01922c5a042c52d088100ce05b87488027038c0098085016200cc06e81e301c6004c0588033016e01341749093077209741d382ef052e080414e862f18fa02142be83ad092a126434283750c7901360b7865f045900ce00980e305d21d6c0268013010a00cc0f1c1e9113500ce00980850066004c04284950b560d4c18940138026038c0f1869320e5078e1cc80e303c61bdc7f98013802641ca0f1c1e3032641ca0f1c0e30b56078c2d68e9501760f8c3a28449070e15ec0f5849d0435078e009889303c607940f6835320d9078e009894306a625020b7c25d05ca0ee43a490930efd038e071816f010a12b20b7c0e303c6186c1cc40e383d2078c37b85ab01c6))) (q (q (ReplayFast.packedGroup 6 0x9bc52c87350a4e0b9c2ac4115856216ac08a86850ab2096c52c42b185ba1afc71886851f4d096e29382e684a33a5417483131b120b741f4424b84a21afa0bfc06f05d20dbc7d7825b0b123a5435f824b0d8a16ac1e883a90d92087c00586b304a21aac3eb82dd0b42205440e84890c1e1fd423f866d014211c40bf85050d5d096e12582e906de0f441ce8fdd07b201bc005837d1c62204c3e186b30dca16b41f582cb10e60d942ac817f0ae2200a125cfaf04960dfc1be85e8849716ac1c086b880df087c2bb806f1f5e087c348825b0772197c101800b04960d7c1be8d3a8497096c1ce821f00160ba4165847b03be19bc3728b9e80df096c1dc821f1f5e1a4400582e91f0e318423d806f04962ef2037c36506be0714337837b00dd096e10f82e9051219bc02dc1df08f5002e149821f001611ec02d824b870e077c33740e38b1e087a005c05b070e3ebc17480e30796002c063c313018e08ae35c83530f91031e06386bc81c7016c1c38faf05d23fcc18980c716521afa063c35307d1002e12e8fdd00161a5417f8f4f05fa096c165405b85d20f6474a8a7d07760e3c350805b0df218ec1a9852480b70ba41ec86f905d2092c1ec8e9514fa0eec1c786a115d608ac1f5805b0afa21c43888e310d0a0df440980e30e160fa4363830d0ae2149c3d581cc80b70ba47d7824b1d2a29f41d483bb07360dac1ce82cd071e0f640b880c70d421b5c2d18aeb054603ac31987d70c16203440988150e6e1e9c3b187f503ba0e5413f83130a86061c2ec86f30b5a398c2af85690a7209dc29a840705620c5c6a5805b18fd1b5e1ec86f90d9f15ec1a986428d431be42bb90590cbd0e3e17483d90df229f41dd8e951f5e1a442d584890d7e0da616e86330fae20543fa82fb856201da125c2e904960f62163c38f1c9d0946319869084970ba47d78a7d07360eec1dc836906d60b1c17d824b013a1be4350831307d2094435e82dd21511af60ef86c48d43176418687ab024d092e37c824a8d3f1a7c8508ac88d3f18cc3188a9e8d3b182c515424b94fa0ee41dd824b0aee15f42a1860b0a49092e1748faf14fa0e6c1b482c707720eec327836b05f61fdc1258db909461a740018245070236940dc82868d3b061c1c082868c831904437468b8346066c664464186a2011470c44418ca205a4220461d829e1aba307c6bf0d7a1224305c5890156107a2cac2eb1c79164e73784d70de5160e1a9859884ff0b7413f41979a4631440cb8cf6847b300c64d823d192d13ce2798c468ac7182c70244f38842136420e8c4289b310a4307444d889a0da2210cc451bce10846eb449989324152260ccd703a631aa253c4f309ea348224cc1a7035a304220fc63111ba42d220bcf07083e109420b8c42883f310420f8dc6892f192c03b4015831e3d8400a437186e233da23bc0d31fa611f21f2c4c118fd0dc60e98c8e86c740ac1fe8e1d0df90c9e2b18724861f0ae403b42f98102020c090811b0f8a1eaa130c5a704ba09843e88f7885a31be475342bf8b4a152c45042bb85b60b642be42b98916124c3ce42919ce2073213ecc2f1b2610846cc4279a0ae1f5a132d0b30c39098e82f883e844b3a74350829282f7197c10f866a8197032c57e404782f60a441728047044a02fa128c66f06a61ae2112c2d3044a066211ac1e10dc108963198235103906660f0847a82f7201c023415983c21b1205fc1e10c8502a60f081ea80e70ddc330404785220ba42a0807302b200641c08ee6803301cc1748019015215040bd83bb008e02fa0acc29100e60ba4172866b0a82006405484ad02b20f340cc835307021aec0238ee6834b1f5c25641998a8205ee1bb87bc82b30ba4039854100320ba442980bf86fa1aea039c2e905ca19ac2a08019015201cc35d8203017e0f346a040bf85d20b94335854100e61aec0bd872e80e7006416882e905ca19ac25683b30152006405f833d0d0201cc1db87510f7a0b4c3678813102a1c2c3fa86c10cda042635186a90207194c08140bf85d202fc77382e5015200641db866b028a058c0ac87790f7a0ec42c1810906720bbc0cc84ad0fae203440b870f03ae1b243618683078a089469f4199876e05ee00c8f3482130ba41db82e50152006403985410092098c15c826504fa399436b83d4820739541c940bf85d2064c3a2407385d20b94335862f08e618cc25683bb0ec1011e0ac875080330ba417283cf0792040433580190c5e11cc3198e9b0959006617482e5079e040433583c901520b4c0bd81090202150435d8353095a0eac10186810092011c3de83871dce053400c877d0ec61e2413c879304a63a6c32082ff03323d1a023c1010a821aec1a984ad0756080c340804906de0d0c1b8838b0efa1d643b182510f1209e4039879304a63a6c2ca8641008e0e9c34f81030602004409e81c709b2152422484a91d0202fa0bdc2e905ca0f3c08083c902f61aec08084d50cd615041a984ad0dbe164c2ca87790f26129c34384851bd905ee174810987121d12054c2e905ca0b4c05483cf079204240808541034a012415f89490bfe280c193800505760af413283e502f50afe33585411ede080484f849909590696317849681530b9423b830f02020f340548f9b1f0e069431987150d7e3fec30d868b02aa33ca0d2c9491f36069415f865f0d7e1b8c2c98fe10c35) (ReplayFast.packedGroup 6 0x1bdc23d40698066006401f815906fa0a8c0348235070e03940588ca280d30a8c019801905c2087405886cd091e19640bc403f80660e24349803f003211441cc823501ca02c43668377043a19643818c98807f00fc019869300420ee41448183008e01a41f3403f80661a4c01083b9007e0a24023808f003601a63728068807f00cc00c8693045e0e24228803f0731023e16080698032039405888290d99014e17b845c807f08d410e83771ad500ce1758e3b0b2a0f8410f82eb06de00cc01f8083037a070c0db806900a6333c047821909d217441a687fd08221112034c577002616ac0768eef0b52119c2ac4053807e06dc1f080330922070c0de80830102087c17583b900ee01a405b90a30c8a0a5c3fc825f0bca21dc05c9009096e014c1ee8651069a0792034c4a305720a3a01fc03307c20bac1dc803f01a202dc08480b7015e087c17580e9002201a414c862f00563e2a034c0af01d201a408b80b701660bac04a80c90fca0c3c42f40ed8af2166429280130af61cec2d640d1843e0bac14b8131024e0a6c12f8a0101d201a4068885908aa1e5420d87fe81a30a6c32284a2807f00cc1b783e1043e0bac1dc803f024e1bac10c88510dd6094c12f80e900d203442bc8577002616ac2bd83b51c620f143648eb881a338ac7b58ccf01a203b480c807681db0b6c1e086850f5903466d182db065a0f043c687ad03aa074c809403f80660f847b58ccf043e0bac1dc80b3015e02dc01f8285043217542e885d30fca03442b3855f0ad616a41d38301064204f462981c681a31bcc35a886109d6034418083a704922edc2cc85770a4a150c2d5857b03b607640ab40d1839e217410785308067008410f83e105d60ee412e80d101da040c019829d016608642e8867f0dca1ba4175825d016608642e8867f0ba602bc667821f0292073c0088695186a050409e81170a623c3c16b814282930bac2eb8109894604ba081c2eb077218bc0be90010bfe00ac0988009000a1a5418087cf0282178c22c843a81db097410f82eb052e0a6405780b70c5e3e34083802b0cfe1a54374865d1ea2050429888390bfa056c27480110a923c743ca40d184ba0f8417581a0819301dc1ff841681731eac25a81608043040411b80198e8a008405c84ad0dee13542a087bd0d861d6c0238019043a034c5cc80e5193502e636180210f7a1d1405c854101920e2435d80d10f763fcc1a9866a81a30bc436482d50cd63bcc1698e3101a22032064c7bd0a82032452586ba81930f6402386c905aa403c33540b9876a1b2436180210f7a0f143a280b906de0e241e783cb0d76150417886851c621c844068813028a1e0c3c7877b0e16212412983150bd616bc1c982010a4e1a8c43085a90f4a1bcc2df8bf9109902e61da86c300421ef41e2874501720f44169804701921aec2a083c506ee087407687690f06034415683970d461aa408182ae81db0ed42c48757101a09347dd86d10402120c3bc40d1843a0ddc3c1886702123fba064c3d1008e0a8c1da86c90f7a0bc41ba86851c621c844068215028a054c0a48f5904ae09642a09047044635aa05cc6cb0d920ee41db83cd0cd61aec0d2863305e20dd4342881310321e5c3bd826b056900863a2838700420a8c74a80470cd63e241e886bb077606ac25640218e8a1b0c01087bb0cd60e1c05c8325095902e616c87d7101a1da427e84d480431b0c3dd83c70e8a0e1c3e38541064a12b436483b5004202e417782f70d7638c41be86850e4220344098eef028a054c0a487370f1e1dec3858779063e095c12c83150bd616bc1c9820709e21a9c35284f70aba0774068850081731d141c38325095a16241dc82890a822aa41c9828b01721aec0bb8339028a058c3408779071a388205cce3106fa1a14409870b01921122010c387064a150402480ed00421aec1be8be2804318bc1d281cf03a20e1c05c8021202e060c5c94177876e05da102c2050d1218dc15940dd8a4a1224101863a819b037c00f40938a96071a00fc3f313e6175c175809301ba0ef400f842b013e1a4c14380cd03be1232066c1df08f61bfc2c4841e816302c43db80cd09190706167841083432e2c041811310c905860408306822b108426c84f281bf1be4050c00b05d222341ec83d707360e7408a80a101be06840ad81610bae30d4844843083430ba41ec83d70736045405080df216606f41ce87011ee2084424b40df85d20f641eb839b022a02841ce90b3111a427400581a119c206dc06f8211092e2af414a8ce107f6174431680510ca2193c34f81e91bfd068617483d907ae0e6c08a80a1073a002c0e081a1038e152c2a688b500ee192c1fd85cd1ef1070617483d907ae0e6c08a80a10b8e152c2a681c3116a04c47af8143882e01da050c4a10fb202842e38567037607040a142119cfa39fa0fec03b0e110456174800b04c901be0cd8c1280170ba4037909d00161be43598fdb1f7e169c5cf83d9073a1f641af8287059204540fe81df14521a7450f41fd8df2084408d807c822b193c0ef8a4714660dcc3cc40c783be0a1a037c2e900de0f64037800b1fe60ba47d7835f173e0c4c1088c6103f901be005806f1f5e1b9408a835f070e10ec063417f8c660fa208ac00b0d660ba437283d1073a0b2c1b28e9507d605fc03786a31f5e09446c48115056216ac2be85ad0d0a)) (q (ReplayFast.packedGroup 6 0x6c337821f00b6006e175801b0c66000c023801d02fe0e242be862f05460ed47de880d1026205439b87c30fea01240a280850e22216c2d480730cc23b641ef404985d6190c169863b0cb211f4338817108fe071400184bb003a0bac08f8827010611a470e833c8037011c1da80030b021b4c40a87f500360bac169866d0cb218ea00dc0030b020bac1da86d3102a1fd43b180470976007410f82d3108e413c100809f01660f0c1e386e105ee0e0c0bb83b70672006c02440b3808e000c2c082eb076a1b4c12a880d0d920074169878f05de03c41898e5f003a0bac1da804700061604369880d0d9209543c782ef05a603c432c80b3092903c61db85810da620543b1904f013e211c10087f509760e2419b83390037057c1c483b707aa148c70e846908fe19ca001c2eb0006011c2ac861b043e1c6c31987d71cbe19642954003808e007410f82eb05460edc078838902c6000c17b831f1f063fa411781771ce22fac14885f917de2cec10081430432006c73789970902191c43184a280370bdc1db801b01fa11343738edf0c561332001c2a3003a03c41c4816305d60edc0ae821f208e064400184af0a9216a470f87eb0522046408f80830f560d841d087c120cd06462be85770af208641e18201170206aa001c01d02c6064482e81250232047c0f5800283230bac00e815d02c6087c7b78251038a0d6c0c888d11c9601b4121832302861fdc0918b6f11790946175815d02c6049408c811f1efa1eac4138e710d2e419426140f185460bac0788251079e0964127818d1a450966151821f095e09642c88bfb219616a4793842f130a1bba12cc7f704af193c701425185d6007415180f104a20c4c1db815d0c1a1fcc151821f05d6095c10083e91ad60d743f142578fe6417408c8bb31946343c6b581d9043a1b82128c313031a093c3f98d0e843315f41ae857681e300741db82eb07060574117825101e22ee43a38ea10aaa1ffa078c01d05d60edc1c1815d04a20d5c10f8e6f174201242aa8f9701e2086434642518f0a0072117c2f71ede127c3a841eb898208ec63c41b787723e0a0cdc58b0955058600981b70386066c0b041bd8d0238640f4419b9d3a12ac7aa85610255058600981c302c216342554161802605840cd83871e2a3a7437c80a11ee5066e149801282c3004c37c81c31fc6004a054c7cd1fd902766a88d4b11a6351a009c387038602a400c821f071209440098651069a37dc12482190f21004e12880a900320e2400e8021002606dc0e181bd013a13a40cd8f4b02c1066e0de81c309d20204041822f17f22e242e883eb07fe1ccc3d54161803a31841718c61003a05840cd81a1051e046c0a3825703d6130212bcd0318ce355469984f504e61c420f5c1eb047208645958c7304ea1c420cdcd931ae608e46a5409d84a202a400c8389003a0084630821f0102004c0e1875d1712399c171809d02c30484089828f000606846c982391ae502760098021071231840548019043e1d745c4801d03860b8c1288e870102399c04181b7037a095c30084d107fe19e40b0809d03361f8424e821d0981095e0cd8eab0e221aac469859a84a302a400c8389003a0084630821f0102004c0db81c3037a0a8412b82510eba096473f8bd684b31d7433b84110a41095e328834d1b461b546ac4251895e139c2af845a8153008408a80a8849b008471886be815304041e78389004231840548d328027004c22880188027087c2bb8589071216ac34280210afa004c2bc81b703860dbc8458eef101a15643c1857b109216b42d48ff1095e3e7c2df4077884e01da03ac07500ed092629d8076846f126c03b4235884a01da111c42900ed086629a80768343107403b419b8342066a08bce7d022d014e1c18052842b18bc2394211875609fa107c5a308ed08267af8262840f0b6427e41ed81c6165a0f2c2d9060907761d7863c82cb00440b241db829a3b9205dc1f90175075613e807683a3108c03b41af944e11f20d5c3b50d9208243eb41a58a7a01da086c10d195a03d4622410d821a3b6a09ec465131602ea00fc57b00421f7c1c081a5003e1edc16d81ab0dc20874262813c83570e0c6c441a5803238ec2e440498fbe190c23d81e700321f5c0d286c5076e20543b1863300160e0c17b87b7108e080419c831300920e046dc87730c4a39920d2c6cf08f506862538d1909f237e20cdcd151bb213dc6f140ef8c9e1a7c0774183913a14ca0bec1cd035e0a1a0bcc13b027e05520abc077081a198a0aac1c7016102663d784330132049a0a9c153035a067c60f41539a36066c624414d80120044045414983da01da0a0c49300ed040e10f810281c7038c2c78102827b06341278d0a822f398c79f82c8822b0b7c170857c809b01343d6407b80f6045463182711901045613782731a9901e603c80768213045403b4103900e0062076c48b00ed03461b780d1004203ac07482a317b503a60238e1081a3008407480d10d7d03a61be845081a309a405440c98a8a01da05fc08f050d02e6395804681670e0429f40b191960a1a057c0af0d7205543a440af829a187204ac6f91579023e2c684a1140d01a61ff90af07f9013641287b10042160c3dc403f81d602fc0108744806715dc1be8690804300cc00c8451006600640f0803f02b20eb401082e100d20e6402687130816) (ReplayFast.packedGroup 6 0x2122082c7df078a0a1c05b80cd0f62201432c847d0e721cf4709876d0e5218bc14e8253056e17a207ec003077203f47c486b881fb002c3d887df00061a14718880d10261cdc385847d07a20dbc0fb40fb814a03c2072c0bf129a07844ef40db8cd2380a038c28701b618fc32288bf1d3a3fcc03840db9fe603941438e9d00e33dcc13085a70b1a17142e1829307723c5477983d50c2614445738f490716036c03840e58b4e0a1c2c685c50b863a9c3788f790aa61ab4072845708a60fd4849846305860efc5d240e59ef21ab414385a70de2163407d8463117e03941df842f08da0ee477983d5051a02341af823d098d03ee2d386f11fe61f92038c0e50872063c4c2807111f903c612a82d90db503166588ca911a6329a059c0b301d6042c07d8105018a03c462a8c0302c233fa078c0c501662dcc0758eeb020a042c7198bfe818b03ac0598073018a0b4c76280e11c76066c0b640c5818a03ec08580eb1022300a062c0730022001406289a102d9034e8068226819f3b140b640c580e6066c059c07305a602cc0e18c94816704440858c450b7a314202dc09700b502c60208ef0813f0cc40b6404d809a0f02039c0210229016e225843280a700ec1ff85d1082101460028400803b09a4327805106a6150c02982d905be007406f897880a70d4c42588170e1e20543b185430c661624029805b014a25e400186f91b55016e1d58c7504f6324c0eb83cf061631ea029c353109620543b185430c660eac134809f0182413c06f801c80a32b2410182dd0f5209a4181805b00a601440fd86f91a71016e56487a9000601cc02d854d050e01e404680b1079e3142039cac9060619445af868712160f3c704405b83361ea2029c3030ca22d7c3438da280a30b7413483030a9a0a1c03c88c918c230ba00ecb1306a62aaa001c01d00a218cc05982eb00e6193c1f7800280a3016c039805305d20bac00180c5147a2bb406986f91d3a1f9465c81190dd6135c10b8050818b0074318800305a60ed4558840880b702cc1758073003a000c169869f1d3a194c1da805b153e16140a08e1680b70bac00e80031d3a194c05980730d3e0b4c13c401d8006023c02d81710166014c17580fd003a2bcc5ad81af040d007600e80b305d603f402d817100a618d4078401d819e03f4062805b02e202cc029800305a6043c3f787f10e6e1da43c1875f08fa0a4c74e86a30ca6121c08e8255003a08445a08309165d047605982eb15ed043e00182d3069e3a7207ec0b300a60bac1b98a47150e161c33a80ab0eca1ecc18d8a8e81e3106434740c58166014c17580c480b7000c37c805a818b28cc0628aa6819f1be4001405b8006016c04780b314660bac564864f0d3e0504595811d1bd10316566889d1591016e06280b305d6000c17485a70fb2193c14980cf00b604740788fb1050e01e460d8c4b180607641b940f18fca0a4c30985a707f603c425581570ac214747a98011000a42b40aa40f18b4e16dc07882870aa601e47538b83087103c67b982931342152c67e822507360f241b381c51ee238a202dc2eb0006169c3ec85c70b8a31442c58079050e152c02d81430e020fec0e283870b99033e05982eb00061f643278053024a047c08c85c50b1613840678a8716b6034c0768cac819f05041c840c59d3a000a059c1f9000502c61c08079187502166278ded0f423782039c08f0005016e30a82d71cce4224094405380061be417482eb00a6000c047805a80a7014c00182e905d601cc1538adb14aa023c58980ab010a2c7c0ef89f9134215345828735163502162a581df13f101ce00181f900060bac047864e80a7000c17482eb0b8e1dd409181250942016c029864f17520eec3e988a10bf6169432681570bc6189455f8f8f07f600240be80c5074e0c047c183590161014e153805280b71b2c258825680a72b6c58986350d6100be017896700a6079c4f040538ed628b40298a4100b6292c52f835303f22a4a02dc02f12ce0b843b586fb152618cc40e848f1511014e3b586f90ed628b47f981b7149e29b410e85a703f2268476c822d0ca23612017c76b0df21dac2d3802f1482014c3ec8a810c6a07e411686511539014e0178a2d0ed607e474e82930df2023c30980a10612193c1b98231149e29b410e8d82805f3f1c3b5401d87622b1200dc5bd1c05000e00d82eb01d6000c3ea817b0c52190c02d80468007006c10f80030f5211ec0c1804680070bac00d821f0fee007401780030b020ecc3698813102a1f0c3b18053008e211c1008177028a216c33a80850e19014e02382eb0036087c3fb80030b020ecc36988150ec6007401782f709760a8c4238201076e0e0c0bb831306aa397c029865310e23bea033c21f08f5012630a9086805f006c10f82eb008e00bc40086ff0c861bb440a402f85d6087c00d8049008e00bc3ea862900b715f409a863a805f011c00182eb043e006c3fb80490b020ecc369880d0ed2081c29282d3008e09542c083b30da620543b187e9108e00bc36483c7101a1e3c3b4820703ea081472f86550cae14a421f82f305ea033a024c0470cbe1ea40c1847a8037000c00e821f05d6006c024847b05d2011c1c4857700b61dfc3f1810f06ee1d9c383405b843e197c1db8f83043e0e2423d85330cb2081c3b7873f08fa05c441883e700ce1b940b74049843e)))) (q (q (ReplayFast.packedGroup 6 0xc52033c03f021e004c337801d0d7238c4409877b101a1a141da86c9050e006400182f11eb2416c019c1ab04a608043e483b9016e0a5a010c01301fa16a401f810f0cde007435c8e3110261c2c34285890032002c03384af02ba1b0429386a30a36395200ec013007e043c337801900063e242f4801d019a1f241b48494803b17a433e80fd007e0064001882b0f61004e01f8019000638ec01f80190042000c08780330016004c32f86431cf2198435f86c9076a093434283c505e20dd440690130f1e3bbc39b8783028a094c30d88490e2239dc2a480b902e22c1c6704013806600fc00c800b0042000c087801d0f161a4412587d7102a1fd42d582dd06ee2c343368d9f1b1211fc32986471292004c097867f058a0f4a00ec033007e0064005810f003a1dfc1a98578803b02d417883750b121a1431981dd04021f5c40687830e4205147778353007e008408784ff0ab2212407d85a90a9212bc06e80b90f4a182c0c08361003902d601f80190042000c08780b4806703a401f810f009a008400c8003057600cc330857d0d7e08740bd8d651b461d741184033807e043c02680210576006400182550066004c06880f114ce1a42068c03f021e16ac2bc80d10aed03a601f810f009a00841c382bb020200ce01f810f009a008415d80190006362401980e90c6603c41ed8d9f0c8e08ca080c03f0032000c2be90490d7d03ee01f8019000616b4388884f0d5503c601f8019000618cc0788213103903a601f8019000615ec087857701ca15f41e883b70b560dd40f2857900161662072c03f01c903461da86c909f502e60e48013038d01ce001803b026100fe2e480210172040437b802101a20c0c01f8073016b299c2bb4073814a01cc06887d70c6620543b180b508a103462e4815901a200840f080e901f6190a074c38901d103460818198808f034402383870952000c144839b155103467538047030e16942a585bb01a205843828b7f1fe204ac01b885b02a1034675380470b76152c0c381cb070a21a4068854b038e169409587ff0ada20ec26f40d18a96061c0e381cb070a21a406841518ada137a068cf711ea621c202ac0771ba9011e7538187070e011c02a80030102002c0c1828880ab05442a58387008e008405c8054808f05442a58549008e088478886f710b60d3404240b9800602e202ac16100420064719846f1f1201cc02a8c6101a234ca0a8c82f030e3c44359838706d9011e434804710b605443284047808e3e244348ea70ca21b642f34047808e0a8c31040ab812a18c400c80ab012a18c400c8e9d0df20a4c4d08ff3135619447a28e0e818f031c04a90b5102a1fd431880191d3a37147ed40c7812a18c400c80ab835e030432780ab0df2324a04ac963012a268c00c89a1018d025604a828703be258a04ac019036e02544de41b7803206dc4d789bb13820ebc7de88130f8621cc1688392836f0bc41ba81b71dde27020dbc019057e10dc1c94131808204c20d7c019035e0e4c0e18995057e06da0e1c1af0726070c4c78959003207141688988838b160400c81df128626841998986838700640d7882d072506be00c81af130e26840dbc94303be25620d7c019035e250c0db89951c62204c3e18873012a263a0dbc1f9003106be00c81af03f226520d7c37f0a6e06dc0d78018836f006434086850fa626520d7c551052506764e080ab132905ce0b9820e833709743da82c883070e6c33340f38df20f5202acc6d1b0e03cc64e401b800604b2000c0011eaa046c057801b1b9e32cc0018f551b3e35f40dc805f02423e846458ddd217a355200dc0011eaa02bc0dc88910036060a000cf55023603ac02a861719662cac68e819b032608cc5c482a3068600020cdc121191603ac448818302fa074c0ce8cef210236e202ac121023602bc02a819b037e000c0758d9f191632cc6ee8b2b1afa02443088809047e08e46dc8d550656076a02ac05500ae32ca02accab00aa35d20cdc00301d6373c6cf8c8b196635f468e8cef0062024415281f3026615d43918b2b01a9064600181308307060c00181911b3e3554625824703be17a20c8cd9f1aaa312c123857a830735540018d9f0242322c14d826f07d102be0578df282ff07841b9417b8d0a05ea0bec287094224fa0b7c249005d057e2898fc882bb1a1431c40d78dea035a0abc77109a6174408c800f1cfd054637a8ea680030764000874303dd04d66f48dcf01463772094cde9046a312a092cf611f921bca091c5a509da1d34095411f989637cc2fb8ddc823b312c6e780771be502be0578dce8233174c1fa843280df01bc0d18195183901be0378cc6822b3d7c27081308223058c441410f843e0062072c595003102be4698ddc80cf040c033867d01ca19ba033c6bd015e019c1a6871b0e821abc2c483792025019e0f381df0032019c0a886e08217178c7bd8b5481cb1d2434185890d7202bc81b407181fa039407e82870b1a01c423f8a0680e3042c038810f01fa3a7432981110fae20543fa8633161a2502088c48f05be1fea085c0fd0216043e05f80fc80e303f4143808f01fa1be4038894303c2274a085c1f90d3103f6081866f01fa1f2424a86330e5220543fa85e905ba0bea082c66f045617a207ec28701fa31f433740fd8e8a0ee424a868d00061f7c07e867d049e041435c8e31135a) (q (ReplayFast.packedGroup 6 0x177a050c0a101e204142b780cb03860442065c0cb0142054e07881118242021c24b40cb814203c4065803f020a15bc090840f081a3a042ee80110972133c0cb40a1819600fc0508105010e0484001811d008e1ffc0888f851ec204fe33281528223021c09087ff020205e425785151e46055201ec3890079032e0828111010e04843ff810102f2032c257851502aa072c1c48f66819704040654111810e048407881110bba06dc24b4111825604c40788087024212e40088e81092d02860808103016e02847668170820b041408180fa820b15cc0788bfa810f040400187e71ebe3a2c02083290ba6043c02d808702a2132c2b9839f074a04140a540878242040400181111ebe1f9c2e9805b010200fc09f8c471706069c0cf8c111836134c09b815d01b606340c5808702c904fe0d68bf1034633b403984d282231f9c2e9805b0ba20ca47458f5f1cfe21d40ae8193095e08841cf83a5020b0a648444081820204c404040d781fa01f609881ef00f9033609f8ea0818b103c0a140479b1e366403b8c2e8067040c0ae812b0066011c07e408981a204ac10f40619afa32cc1558dfc80bf05fc0d4405d82060f62023c20f01a2129201cc03900c203340b0812b00be017403180c51a2a37640ec816e8073058401c8db31ea605c201cc12b02c2022401b81c9006a011c01c8061019a057401980d709da146440d81111d5607ac08281d3097e321a088ccf519ae0d1c11d897503c22892082c02f03c225f206bc037006a0f92044c15d025600cc04440cd82ba04ac019810f095e1fac272808880c30574095803300c21fac4db40619e5e05740958033169e352c030815d025600cc5a781611b6501860ae812b00662d3c01d8047019a202c04484eb1952018468a81d9068a35ca069c4c90e9e08a2066c007001e022205fc8d31bf502e634f83e318e902760958202807b04ac01e8081082a079201ec0cd010201ec00180b9017e39fc30c809d007a037c37540cd830a02e405f8f70819702040398124817f020400180af1d020f740fd9088815f040c0c9409d863205b40ae81790a3d020e0ea811f0b3a19946ef85f7189902060c38103000601ec3ff8081041201cc0fa408180f61ffc74580030c9e047c34f820d00f60424074821e80f701cc01940539bca37ec4698dd4806705840fc8033040202040298e8108223e7c2ee85d101a607e400181d71c761a6a019c16100f600cc10082050006045420140338402000c01981a111a6020c10281151b91020e0b0807b82064292019c2010066020c0c3864e806702fc10080cd01ae048423f816100f602bc01980830196027485240cb82c20d2c7be85d10ba6180c0f68dc718fe378413984bd0195020e0b085948067080423f812101ae01ec041800303ea041414d81111c5600cc84284b305f104460878163066a07fc2b682f8820b058404e834b02223df204ec0af013a041434f409d848a027203dc00307da138474581f5053601ec11282451a95089654f8aa1085a04144118aa681af000c6c9401381ae004a079c0f3002505f60be8012844342fc00940938126004a091c123002502a60548012843f12ac00941bd837a004a10ec7750025023e0478012817702ec009406980d2004a10cc6410025037e06f8012814302840094015802a004a10bc2d10025084e15f801284230c9c009420f9fda004a103c225002508162e0801280fb01f400942039dee004a100d031002507ee7e3801283f3228400941f78f46004a0facfb1002507be136801283cb0a4c00941dd8fb6004a0edc7d90025075e1a8801283a33f6c00941c79c32004a0e2c7d30025070e8588012836f1e6c00941b1940a004a0d5c9a10025066650380128327156c0094187a03e004a0c1cfbf0025060677a801282f707e400941719d3a004a0aec5a5002505662d9801282a316c400941418a8e004a098c54d002504ae2a58012821f162c00941058df6004a081c6f900250406250801281fb171c00940fb8b86004a078c5bd002503a62dd801281cb16e400940dd8b6e004a06dc5b5002503462c68012819b004c81885c1019a07446eb40cd800604546e340bf82c236cc009903102c2020c00181a111a602fc2a781211b62004c27081471d160b1c651829b18f206c46938d0f03b213d452140bf8026058400185c1022a36ba05cc1c902c2071a05bcba90dba041a04cc623013102d66d380db1bdd01ce2d3801280cf410c009404d8026128472c858d0f0211ac039902a807f02fc00940338026162c27140218026103c4604019846e050404a40138032004c01f810f03be0dfc0648f9908f5006600980190d79007e30a801d9cfe000c031833a803300fc00c801d0026000c0ef801e803b004c01f810f0042077c23d848d0e5220543fa82fb0026064c00e82dd062500860098193007e043c0ef843507d10076009819307d1004e033801d00261f7c01f810f004200cc1e3804c80cf004c00e86b90fbe00fc087866f00320dbc1ba80e50cfa1f2400581e5009900ce01f810f002619bc00e86b91c6220543fa80fd050e00640018021009a019c33e88710ca600cc17780b9016e02d42f4825f106a11fc3ee40b9807e043c00e8013020902d600183b9016e215a019c03f021e004c337801d0d7238c4409877b101a1a141da86c9050e0064001878f0066) (ReplayFast.packedGroup 6 0x1942010c1b100e60cf404289ab03d204342c9905c801f053c4e4400b800e3d34005850f006e03940cc400b800e006400780190aa6002c0038f4d00323cbc0dd81b5067a0d6c1fe902b080200842e8803b036207a4042400f86b63872005c01d000e006400780411ebe21e422784010baa3b4c0168039001500ee2fa905c807300642008f4d1e5e0e8c1cf814b031a0d8c3cf806b037641740f48bf6805b00642008f2f0256142c1d1839f0b96052c1b1833f00d60e2c2e781bd17ed00760038f4d0032064402084010baa3b4c7af8003025e01940a5800b80e61182003c0c503723c2401a8007029a00740018bb300161f7200ece990189006600c8131005a023400e81410206005200ec0870285006601c80f109b604c4016808d00760a1c00c801d188900ee01e803902b2136c01683f701e204c40a0804700763b740214047975a068c0384043807a00e426d802d01e204c475680ed12f601e44a6403d8072056426d802d07ee04c40468b8318223ac401dc4cb021e15cc0618c5c807301f4098814100e2136c016808d02a200e422981cf16ea3abc0c54039805a129201bcdef1bca1e84628402d8002040c06b40278002000c097812d00c62ab2012c00300b9008e09880030002045400fc12f02863ddc0b8401d834633a2006c017001a312c6f487a11bb9005e0068001023e00b42528bf3002233bc22b8266802303740a88f1b008a136c22388950ae61754008813b025612e2008c04520f1003600683ed023a00440788e02802304a4006c01f18963c446e78d7d03e6013c008824100ea1d2c1218d9f1e5e003430287cb038e33bc645840d1f0a20847b08fc90c12347465980611c020d24099809101a500467888d7d17e6008c00e840f031e3474700834900b21d3c3a98e890e5a0044277815d0a0605045ca84611e5e33bc6458d551d7600942f785d1041639fc181816a8023008c0c78e011e2235f42078d1d00b21d5438b8bf3002237a400b882109b632cc67780f9004d008e7888d7d01a22fcc0048df3044637a422380231c0200dc7c2813d09ee347201bcbf309de05742b985151a3a0d2402c87530e5a2e5435b8cef1e2637fa00fcbf3003e373a018c0010949007e43a815d003e01a400380051cfe155c2e883fb09ba0862015c517004618647e4801f1cfe0014034402381a2111c0af401f82ae1c0200bce81002e103200ec12b026206dc74080178ba20142008c0dd02a2111c00f85730a063a0420680112041004e6748ce701463392007c10f01a23d7a004c2030003005c01e8101000600240008405003a0f747aa8039016e0504082859c8003002400b810f0202000c000803b028e02041ff810302221f9403980fb001e007c1d281fc801f040401d83ff002e0464007808a8003040c0b88003002600240808001024204fa009c0090236005c25d803d000603ac6478da7197237540488273087a00c42f8871d0159002601e8003024e008c00480130ffd008e00b803d0202000c00e83dd01ce176c40f806c8027002404b80168013004c00180090ba217f400e80368013004c01e8003002e04043b883ff000e00240028023008601b400f88750055010e2ab8e9f006f020c0788110805704040aa80170102062a00fc10f02a23b2a009c03d0006049c00b8101003e189c26b8081007e00ac74580370ee204fc1ff829b000a008c745810f00e613742b980130996028408f40378202189c00b810f07f21f942eb8073039e3caa015c01f010e1ffa00bc0030056005c01b80f1003e044201bc0171e221014015810101960fec01e8003006e367c6398d8f003a011c6b28d99087a185408d8f4b0072327c6d081c1007e0aac0d28b0e806f005c202802b0202032c1fd803d0006007c088859d01b603a400e83dd0bb6010c01b8039007e2f940298665034e33ba029c1a719e100de08e86651ba201dc62640178202032c1fd80170206014a00bc02b0202032c1fd800301e2044400b8496805b312c6e783111bb9005e08d80bf01e2054406e810101960fec015803d000603ac0008bfb191e37546f28cb904e610f4018809100ae02b438c80370ae63fd474b805b002e026c7858d2303b2221c51e802d0536027c67b4037807a03c464780eb023632e404880ad0e321c7c08080371a46076406a82db145102fe07880031b4d00ae00181030056369a01bc1b90a0e0332015c101016e007408080cb07f604fc081803d01d638146478dd5092e379408d80bf0ac632e404884790552015c06c87270fda00ac326861f0cb500ae01e81010206323c0a880dd0196000c317802b0dba19240e9862319ee15cc0df803720f104fe0808f510dba3c82088c1111c0504862fd81c51de6193a088ce050cca369a065c0730196040c3784105819200fa065c0df0fc9028624c869e81333c440cd401f807a007a00ec03d0039025e01e800302820f74043c0f1092d01b60ae810f1d19016e0a880dd000e00142198474807b00f406d815100b500f601e80dd01d2016e043812100ab314402a8dfa807b0404050805b012e176c01e80f100da103c0c78557081a06dc008800503ee00fc0908167032d01b60508153007b048404387ff00b6176c0808f5b0006048404c8097010e155c206806d023a011c0658105007a0a1a082c121027d032e09080870006011c0e5803f0cca))) (q (q (ReplayFast.packedGroup 5 0x8c002801d020603cc1ec83b905d9008e00e83870066081a002c005004a05840478022803b05ec002804501e204c452586511fe6007401d804f037e11bc0288c8d03a633ca027c005026203c401980150ca20344029856d04ee013c22b85ed001a01446ac8c8d04ea06bc07f8c4e809f1944028804e80a70544328805101a2013c2238bf70ae5013e6f08dd30622313a022c01d01a2066201dc08f003b037c0028131094a00741dc82e51d2a097414f809902c2050a00ec64f000a1294098803300e6049402f800d09c204d2002c203000a01ec02240058066013c029805700e607e40d5817103ca087c10181d11df2173408780d100020a540608181017600145fc801d01662f4c05c401d8182007401d4057870e013c02e4053820600cc3ff804f07b20e1c0c18207073a045a027c04f00060f3c02280fc809f00cc0e58f8500060424022c4a50073034410f40338066084c095804507120e1c0448039199e013c0298003079e083c0c985610ca226ac09181f10156260a029c04f013a000402283890072333c0448387042604ac02989830206064c055405380a612bc09180f680a719444d58d591b46091c627404f842601141c480390166013c0298da3185e194433b875d01ea07741a08c9e80a71a04044804f07e201141c383890072084c02b83cb00a604ac0ae81c702b6134c0d98fc10cf5015e0c98052809f01141c48213079e064c027805383c208b2027c213008a0e241e781930ca204ac07e80eb0072313c07f80f5191a02c465b40398072014c0278093008a084c09587ff070e02241c480af065e052400084ed06de025401e805703a205147c3873112e6260c53d897480af014c0278093008a084c095838701120e24057832f029200041e783c9043a02a43c383a700b6193c10a8e0e8073014c0278093008a084c09587ff070e02241c480af065e052400084ed00720f3c1e4821d01521e1c1d3805700b2016e14182810216181c2f0405981823e1c0f880ee80af0004799403982560524000804f008a014c0498213071202bc197803903c5014e022812b071202bc0a480010426014611681e11355013e095804e808b04ac0e58045009f1ffc28c81e4808b04ac0e581cd026e0114087821e808b011408190ac805f077c0174049833a02940ce80a715e5011e2a980088087000406b40418002000c05a403d8b0a15fc4e4403b8536110c0d7403981c2033a016c485091e0252008c5cb0021008668b8d130146345200ec52d0a6e0a1c05589c8801700642a9400780e6001c287841500921bca003c00b042e002c00e80071e9a00647978553037606d40d8802102ee) (ReplayFast.packedGroup 4 0x1cc08180d101f6040c001800783ca040c288800c80070004002818d00760e4c0ba8d22800300440008003003e00240028007004e104c7bb8066800f001401f80090002001c0088021032a0024002814d000200640088be50025004604780090002000c00c8114801b00440028001001a005c108800901ae154c089804d002a01fc28480e30082041c2084017801a0054031801d0002006a00ac005004a057400081ef0012001400a800d1a46076c143819500263af479c4015801a0044000801502ba07bc0ed84e0802b001401240118046003600b800d002a174401487e7000a00441b84029802a125c30a80331c09005600b800d000a348c00a8497068200a40cb840d1cfe050475e402998a232e407a81d902f900560068017000a00440cb828708ae0dc2006cc511bde08d400b80051baa00341438f1b0d15003611a8dd5006e005c691801517f600dc0ae81ef0a1a140c2308f2f1c1604e46478d5d1e2200a40064017802e37ec6f7822318a1005e6fd8017005631442fb8de480572fec0158054802f010c02a8d231c1600ec0ae85211e1a3cbc2f6821b002e3c446288d5d191e00a66c085f304ea00a2021c0c91bf500ee0028070806b031c4da40338ca605c2012c043008d008e002808c803b00d400e400b800a002a00ec08b000b)) (q (ReplayFast.packedGroup 3 0xe000800500720a1a000c1e7000200240bd8003018e2712004c0730002000c04a842d005a040c378865303ca184c0bd8005050e002c0068011076e42cc079803500123b343f2820705da1594007863112da05cc4cf400f80020a1c5f9831d0f7e117c05e8189174e01ba004c0730002000c0bd800500220edc079810321661bc41438ff3057a06a432780c117e6002418e800f0092316a007c001001d0046000817b02060014220400d8002000c04a817b001600f421681e50206001414386b306120e4c2cf89ab009619440b48baf0a5e00ba005c10f00620662004c00102f6031c001c003042e0344005821e8007) (ReplayFast.packedGroup 0 0x400180070075))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24578 : (runProg 6 (evenMask 217) (s24578,get4 s24578 0) p24578).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [60] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6699 := (m.poolC false [54, 63] [60] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h52 h56 h60 h64 h78 h79 h80 h84 h96 h100 h103 h116 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u127 (R u96 (R u93 Z1583 93) 96) 127)
  have u32 := (R u96 Z1606 96)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s24578 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3860,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z883,(R Z5012 u100 100),Z883,Z883⟩,⟨(R Z1762 u100 100),Z6726,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2556 113),(R (R Z7835 u52 52) u116 116),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z172,(R (R Z4214 u79 79) u100 100),Z172,Z172⟩,⟨Z1122,(R Z5278 u79 79),Z1122,Z1122⟩,⟨Z2031,Z7004,Z2031,Z2031⟩,Z2946⟩,⟨⟨Z365,(R Z4556 u100 100),Z365,Z365⟩,⟨Z1304,Z5501,Z1304,Z1304⟩,⟨Z2215,Z7313,Z2215,Z2215⟩,Z3320⟩,⟨⟨Z542,(R Z4794 u84 84),Z542,Z542⟩,⟨(R u60 Z1433 60),Z5998,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2335 45),(R (R (R Z7622 u52 52) u64 64) u116 116),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3976,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z943,(R (R Z5194 u79 79) u84 84),Z943,Z943⟩,⟨Z1827,(R (R Z6800 u52 52) u116 116),Z1827,Z1827⟩,(R u113 Z2708 113)⟩,⟨⟨(R u14 Z255 14),(R Z4246 u79 79),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1147,(R (R Z5319 u84 84) u103 103),Z1147,Z1147⟩,⟨Z2071,Z7115,Z2071,Z2071⟩,(R Z2998 u124 124)⟩,⟨⟨Z392,(R Z4627 u103 103),Z392,Z392⟩,⟨Z1341,Z5579,Z1341,Z1341⟩,⟨Z2239,(R (R Z7386 u52 52) u116 116),Z2239,Z2239⟩,Z3384⟩,⟨⟨Z573,(R Z4828 u100 100),Z573,Z573⟩,⟨(R u93 Z1493 93),Z6154,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2395 45),(R (R Z7674 u52 52) u116 116),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4044,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z995,(R Z5215 u79 79),Z995,Z995⟩,⟨Z1946,(R (R Z6842 u52 52) u116 116),Z1946,Z1946⟩,Z2777⟩,⟨⟨(R Z297 u78 78),(R Z4308 u84 84),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1181,(R (R Z5375 u84 84) u100 100),Z1181,Z1181⟩,⟨Z2156,Z7177,Z2156,Z2156⟩,(R (R u60 (R Z3074 u52 52) 60) u64 64)⟩,⟨⟨(R u65 Z452 65),(R Z4735 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1359,Z5678,Z1359,Z1359⟩,⟨(R u60 Z2259 60),(R Z7521 u64 64),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3467⟩,⟨⟨Z607,Z4874,Z607,Z607⟩,⟨(R u93 Z1535 93),Z6362,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2483 u80 80),Z7724,(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4104,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1077 93),(R Z5241 u79 79),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1968,Z6949,Z1968,Z1968⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨(R Z347 u79 79),Z4364,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨(R u56 Z1220 56),Z5438,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2182,(R (R Z7242 u52 52) u116 116),Z2182,Z2182⟩,(R Z3208 u125 125)⟩,⟨⟨Z500,(R (R Z4774 u79 79) u100 100),Z500,Z500⟩,⟨Z1396,Z5802,Z1396,Z1396⟩,⟨(R u109 Z2314 109),(R Z7560 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3530⟩,⟨⟨(R u16 (R u14 Z779 14) 16),(R Z4930 u79 79),(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6482,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2514 113),(R (R Z7784 u52 52) u116 116),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z906,(R Z5019 u100 100),Z906,Z906⟩,⟨Z1788,Z6748,Z1788,Z1788⟩,⟨Z2575,(R (R (R Z7841 u52 52) u64 64) u116 116),Z2575,Z2575⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R Z4219 u79 79),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1131,(R (R Z5285 u79 79) u103 103),Z1131,Z1131⟩,⟨Z2035,Z7017,Z2035,Z2035⟩,Z2963⟩,⟨⟨Z369,(R Z4571 u100 100),Z369,Z369⟩,⟨Z1316,Z5527,Z1316,Z1316⟩,⟨Z2220,Z7336,Z2220,Z2220⟩,Z3331⟩,⟨⟨(R Z559 u79 79),Z4801,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u96 Z1451 96),Z6046,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z7637 u52 52) u116 116),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3577⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3986 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z962,(R (R Z5199 u79 79) u84 84),Z962,Z962⟩,⟨Z1836,(R (R Z6812 u52 52) u116 116),Z1836,Z1836⟩,(R u113 Z2720 113)⟩,⟨⟨Z263,(R Z4256 u84 84),Z263,Z263⟩,⟨Z1158,(R (R Z5330 u84 84) u100 100),Z1158,Z1158⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R Z7139 u52 52) u116 116),(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,(R u60 Z3009 60)⟩,⟨⟨(R Z401 u80 80),Z4651,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1345,(R Z5612 u100 100),Z1345,Z1345⟩,⟨Z2243,Z7498,Z2243,Z2243⟩,Z3417⟩,⟨⟨Z579,Z4833,Z579,Z579⟩,⟨Z1500,Z6198,Z1500,Z1500⟩,⟨(R u127 (R u109 Z2420 109) 127),Z7679,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,Z3656⟩⟩,⟨⟨⟨Z88,Z4062,Z88,Z88⟩,⟨Z1003,(R Z5222 u79 79),Z1003,Z1003⟩,⟨Z1953,Z6865,Z1953,Z1953⟩,(R Z2781 u120 120)⟩,⟨⟨Z308,(R Z4330 u100 100),Z308,Z308⟩,⟨(R Z1195 u95 95),(R Z5388 u84 84),(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨Z2161,(R Z7187 u64 64),Z2161,Z2161⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u14 Z465 14),(R Z4741 u100 100),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1380,Z5700,Z1380,Z1380⟩,⟨Z2272,Z7532,Z2272,Z2272⟩,Z3491⟩,⟨⟨(R Z614 u80 80),Z4887,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u96 Z1643 96),Z6387,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2487 u80 80),(R (R Z7742 u52 52) u116 116),(R Z2487 u80 80),(R Z2487 u80 80)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4190 u79 79) u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1095,(R Z5249 u79 79),Z1095,Z1095⟩,⟨Z1973,Z6956,Z1973,Z1973⟩,(R u56 Z2856 56)⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4442,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u96 Z1235 96),(R Z5468 u100 100),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2186,(R (R Z7266 u52 52) u116 116),Z2186,Z2186⟩,(R u127 Z3245 127)⟩,⟨⟨(R Z508 u78 78),(R Z4778 u79 79),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1408 u95 95),Z5838,(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨(R u109 Z2319 109),(R Z7577 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3536⟩,⟨⟨(R u16 (R u14 Z790 14) 16),(R Z4947 u84 84),(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6550,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2518 113),(R (R Z7803 u52 52) u116 116),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z928,Z5027,Z928,Z928⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z6758 u52 52) u116 116),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R u49 Z2591 49)⟩,⟨⟨(R u1 Z195 1),(R (R Z4224 u79 79) u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1137,(R Z5293 u79 79),Z1137,Z1137⟩,⟨Z2041,Z7028,Z2041,Z2041⟩,Z2989⟩,⟨⟨(R u16 Z373 16),(R Z4592 u103 103),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1327,Z5554,Z1327,Z1327⟩,⟨Z2225,Z7349,Z2225,Z2225⟩,Z3339⟩,⟨⟨(R Z564 u79 79),Z4807,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u29 Z1470 29),(R (R Z6078 u52 52) u116 116),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2360 109),Z7653,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4012 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z984 u84 84),(R (R Z5203 u79 79) u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u109 Z1906 109),Z6824,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u56 Z2748 56)⟩,⟨⟨Z277,(R Z4266 u84 84),Z277,Z277⟩,⟨Z1171,(R (R Z5342 u84 84) u100 100),Z1171,Z1171⟩,⟨(R u109 Z2115 109),(R (R Z7152 u52 52) u116 116),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u127 Z3043 127)⟩,⟨⟨(R Z405 u80 80),Z4667,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1350,(R Z5627 u103 103),Z1350,Z1350⟩,⟨Z2247,Z7505,Z2247,Z2247⟩,Z3454⟩,⟨⟨Z593,Z4843,Z593,Z593⟩,⟨(R u29 (R u14 Z1508 14) 29),Z6258,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨Z2466,(R (R Z7691 u52 52) u116 116),Z2466,Z2466⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4083 u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1015 u52 52),(R Z5229 u79 79),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1960,(R (R (R Z6873 u52 52) u64 64) u116 116),Z1960,Z1960⟩,(R Z2786 u120 120)⟩,⟨⟨Z317,(R Z4338 u103 103),Z317,Z317⟩,⟨(R Z1200 u95 95),(R Z5401 u84 84),(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨Z2170,(R (R Z7209 u52 52) u116 116),Z2170,Z2170⟩,(R Z3181 u64 64)⟩,⟨⟨Z475,Z4745,Z475,Z475⟩,⟨Z1384,(R (R Z5763 u100 100) u103 103),Z1384,Z1384⟩,⟨(R Z2291 u124 124),(R (R Z7546 u52 52) u116 116),(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3501⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4921 u79 79) u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u96 (R (R Z1653 u80 80) u95 95) 96),Z6406,(R u96 (R (R Z1653 u80 80) u95 95) 96),(R u96 (R (R Z1653 u80 80) u95 95) 96)⟩,⟨(R u113 Z2506 113),(R (R Z7755 u52 52) u116 116),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3733⟩⟩,⟨⟨⟨Z139,(R Z4195 u79 79),Z139,Z139⟩,⟨Z1108,(R Z5253 u79 79),Z1108,Z1108⟩,⟨Z1980,Z6975,Z1980,Z1980⟩,(R (R u56 (R Z2865 u52 52) 56) u64 64)⟩,⟨⟨Z356,Z4451,Z356,Z356⟩,⟨(R u29 Z1255 29),Z5476,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2195,(R (R Z7279 u52 52) u116 116),Z2195,Z2195⟩,(R u127 (R (R Z3261 u95 95) u125 125) 127)⟩,⟨⟨Z512,(R Z4785 u84 84),Z512,Z512⟩,⟨Z1415,Z5958,Z1415,Z1415⟩,⟨(R u109 Z2326 109),Z7586,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3543⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4964,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1735,(R (R Z6630 u52 52) u116 116),Z1735,Z1735⟩,⟨(R u49 Z2528 49),(R Z7811 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3879,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z933 u84 84),Z5042,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1820,Z6772,Z1820,Z1820⟩,(R u113 Z2615 113)⟩,⟨⟨(R u65 Z233 65),(R Z4232 u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1143,(R Z5305 u79 79),Z1143,Z1143⟩,⟨(R u56 Z2047 56),Z7096,(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R Z2993 u124 124)⟩,⟨⟨Z385,Z4604,Z385,Z385⟩,⟨Z1333,Z5567,Z1333,Z1333⟩,⟨Z2235,(R (R Z7377 u52 52) u116 116),Z2235,Z2235⟩,Z3372⟩,⟨⟨Z568,Z4819,Z568,Z568⟩,⟨(R u29 (R Z1483 u13 13) 29),Z6122,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2383 45),(R (R Z7667 u52 52) u116 116),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4030,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z990,(R Z5210 u79 79),Z990,Z990⟩,⟨Z1937,Z6832,Z1937,Z1937⟩,Z2754⟩,⟨⟨Z292,(R Z4294 u84 84),Z292,Z292⟩,⟨Z1175,(R (R Z5353 u84 84) u100 100),Z1175,Z1175⟩,⟨Z2133,(R (R (R Z7162 u52 52) u64 64) u116 116),Z2133,Z2133⟩,(R u60 Z3056 60)⟩,⟨⟨(R u65 Z440 65),Z4702,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1355,Z5645,Z1355,Z1355⟩,⟨(R u60 Z2254 60),(R Z7511 u64 64),(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3462⟩,⟨⟨Z600,(R Z4863 u100 100),Z600,Z600⟩,⟨(R u96 (R u93 Z1528 93) 96),Z6350,(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨Z2473,(R (R Z7718 u52 52) u116 116),Z2473,Z2473⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4095,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1057 29),(R (R Z5237 u79 79) u100 100),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1964,(R (R Z6911 u52 52) u116 116),Z1964,Z1964⟩,(R u56 Z2797 56)⟩,⟨⟨Z323,Z4350,Z323,Z323⟩,⟨(R u56 Z1205 56),Z5426,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2176,(R (R Z7232 u52 52) u116 116),Z2176,Z2176⟩,Z3196⟩,⟨⟨Z488,(R Z4769 u79 79),Z488,Z488⟩,⟨Z1389,(R Z5791 u103 103),Z1389,Z1389⟩,⟨(R u45 Z2302 45),(R (R Z7554 u52 52) u116 116),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3512⟩,⟨⟨(R u16 Z729 16),(R Z4925 u79 79),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u96 (R (R Z1657 u80 80) u95 95) 96),Z6438,(R u96 (R (R Z1657 u80 80) u95 95) 96),(R u96 (R (R Z1657 u80 80) u95 95) 96)⟩,⟨(R u113 Z2510 113),(R (R Z7776 u52 52) u116 116),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3739⟩⟩,⟨⟨⟨Z161,(R Z4200 u79 79),Z161,Z161⟩,⟨Z1117,(R (R Z5270 u79 79) u100 100),Z1117,Z1117⟩,⟨Z1996,(R (R Z6986 u52 52) u116 116),Z1996,Z1996⟩,(R u113 Z2928 113)⟩,⟨⟨Z360,Z4495,Z360,Z360⟩,⟨(R u93 Z1286 93),Z5488,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2209,(R Z7286 u64 64),Z2209,Z2209⟩,(R u127 (R u96 Z3300 96) 127)⟩,⟨⟨Z531,(R Z4790 u84 84),Z531,Z531⟩,⟨(R u60 Z1423 60),Z5978,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2331 45),(R (R Z7612 u52 52) u116 116),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3564⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4977,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1758,(R (R Z6666 u52 52) u116 116),Z1758,Z1758⟩,⟨(R u49 Z2532 49),(R (R Z7821 u52 52) u116 116),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3861,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z894,(R (R Z5013 u100 100) u103 103),Z894,Z894⟩,⟨Z1763,(R (R Z6742 u52 52) u116 116),Z1763,Z1763⟩,⟨(R u113 Z2557 113),(R (R (R Z7836 u52 52) u64 64) u116 116),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z178,(R (R Z4215 u79 79) u100 100),Z178,Z178⟩,⟨Z1125,(R Z5279 u79 79),Z1125,Z1125⟩,⟨Z2032,(R (R Z7010 u52 52) u116 116),Z2032,Z2032⟩,(R u60 Z2958 60)⟩,⟨⟨Z366,(R (R Z4559 u100 100) u103 103),Z366,Z366⟩,⟨Z1307,Z5516,Z1307,Z1307⟩,⟨Z2217,(R (R Z7314 u52 52) u116 116),Z2217,Z2217⟩,Z3321⟩,⟨⟨Z546,(R Z4797 u84 84),Z546,Z546⟩,⟨(R u96 Z1440 96),(R (R Z6006 u52 52) u116 116),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z7626 u64 64),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3572⟩⟩,⟨⟨⟨Z35,(R Z3982 u79 79),Z35,Z35⟩,⟨Z944,(R (R Z5195 u79 79) u84 84),Z944,Z944⟩,⟨Z1829,Z6801,Z1829,Z1829⟩,(R u113 Z2713 113)⟩,⟨⟨(R u14 Z256 14),(R Z4247 u79 79),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1148,(R Z5321 u84 84),Z1148,Z1148⟩,⟨(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R Z7122 u52 52) u116 116),(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120)⟩,Z2999⟩,⟨⟨Z395,(R Z4631 u103 103),Z395,Z395⟩,⟨Z1342,Z5593,Z1342,Z1342⟩,⟨Z2240,(R (R (R Z7387 u52 52) u64 64) u116 116),Z2240,Z2240⟩,Z3385⟩,⟨⟨(R u16 Z576 16),Z4829,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1494 93),Z6158,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2397 45),(R (R Z7675 u52 52) u116 116),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4055 u79 79),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z997,(R Z5216 u79 79),Z997,Z997⟩,⟨Z1948,(R (R Z6850 u52 52) u116 116),Z1948,Z1948⟩,Z2778⟩,⟨⟨(R Z298 u78 78),Z4314,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1184,(R (R Z5377 u84 84) u100 100),Z1184,Z1184⟩,⟨Z2157,Z7180,Z2157,Z2157⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z455,Z4736,Z455,Z455⟩,⟨Z1360,(R Z5682 u103 103),Z1360,Z1360⟩,⟨(R u60 Z2261 60),Z7522,(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3469⟩,⟨⟨Z611,(R Z4878 u103 103),Z611,Z611⟩,⟨(R u29 Z1564 29),(R (R Z6378 u52 52) u116 116),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2484 u80 80),(R Z7726 u64 64),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4114,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1082 93),(R Z5242 u79 79),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1969,Z6950,Z1969,Z1969⟩,(R u56 Z2843 56)⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R Z4390 u103 103),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨(R Z1222 u32 32),Z5441,(R Z1222 u32 32),(R Z1222 u32 32)⟩,⟨Z2183,Z7243,Z2183,Z2183⟩,(R Z3209 u125 125)⟩,⟨⟨Z501,(R Z4775 u79 79),Z501,Z501⟩,⟨Z1400,Z5809,Z1400,Z1400⟩,⟨(R u109 Z2315 109),(R Z7565 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3531⟩,⟨⟨(R u16 (R u14 Z781 14) 16),(R Z4931 u79 79),(R u16 (R u14 Z781 14) 16),(R u16 (R u14 Z781 14) 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6510 u52 52) u116 116),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2515 113),(R (R Z7785 u52 52) u116 116),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z907,Z5022,Z907,Z907⟩,⟨Z1791,Z6753,Z1791,Z1791⟩,⟨(R u49 Z2587 49),(R (R (R Z7842 u52 52) u64 64) u116 116),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R Z4220 u79 79),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1132,(R (R Z5286 u79 79) u103 103),Z1132,Z1132⟩,⟨(R u56 Z2036 56),(R (R Z7022 u52 52) u116 116),(R u56 Z2036 56),(R u56 Z2036 56)⟩,Z2965⟩,⟨⟨(R u16 Z370 16),(R Z4572 u100 100),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1321,(R Z5546 u100 100),Z1321,Z1321⟩,⟨Z2222,(R (R Z7337 u52 52) u116 116),Z2222,Z2222⟩,Z3333⟩,⟨⟨(R Z560 u79 79),(R Z4803 u100 100),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R (R Z1463 u84 84) u124 124),Z6054,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2356 109),Z7638,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3991,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z979,(R (R (R Z5200 u79 79) u84 84) u103 103),Z979,Z979⟩,⟨(R Z1839 u52 52),Z6813,(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R u113 Z2726 113)⟩,⟨⟨(R u14 Z267 14),(R Z4258 u84 84),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1167,(R Z5331 u84 84),Z1167,Z1167⟩,⟨(R (R Z2082 u100 100) u120 120),Z7140,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,(R u127 Z3037 127)⟩,⟨⟨Z402,Z4655,Z402,Z402⟩,⟨Z1347,(R Z5615 u100 100),Z1347,Z1347⟩,⟨Z2244,(R Z7500 u64 64),Z2244,Z2244⟩,Z3422⟩,⟨⟨(R u16 Z582 16),Z4836,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 Z1505 29),Z6206,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2435,(R Z7681 u64 64),Z2435,Z2435⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4064,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1006,(R (R Z5225 u79 79) u100 100),Z1006,Z1006⟩,⟨Z1954,(R (R Z6869 u52 52) u116 116),Z1954,Z1954⟩,(R Z2782 u120 120)⟩,⟨⟨Z309,(R Z4332 u100 100),Z309,Z309⟩,⟨(R Z1196 u95 95),(R (R Z5392 u84 84) u103 103),(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨Z2164,Z7205,Z2164,Z2164⟩,Z3158⟩,⟨⟨(R u14 Z466 14),Z4742,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1381,(R Z5756 u100 100),Z1381,Z1381⟩,⟨Z2275,(R (R Z7533 u52 52) u116 116),Z2275,Z2275⟩,Z3495⟩,⟨⟨(R Z616 u80 80),Z4889,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u96 Z1645 96),(R Z6398 u64 64),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u49 Z2490 49),(R (R Z7748 u52 52) u116 116),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4191 u79 79) u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1096,(R (R Z5250 u79 79) u103 103),Z1096,Z1096⟩,⟨Z1974,(R (R Z6965 u52 52) u116 116),Z1974,Z1974⟩,(R (R u56 (R Z2861 u52 52) 56) u64 64)⟩,⟨⟨Z353,Z4444,Z353,Z353⟩,⟨(R u96 Z1241 96),(R Z5471 u100 100),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2187,Z7267,Z2187,Z2187⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨Z509,(R Z4779 u79 79),Z509,Z509⟩,⟨(R Z1409 u95 95),Z5845,(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨(R u109 Z2321 109),(R (R Z7582 u52 52) u116 116),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3538⟩,⟨⟨(R u16 (R u14 Z792 14) 16),(R Z4956 u100 100),(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6578 u52 52) u116 116),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2519 113),(R (R Z7804 u52 52) u116 116),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3876,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z930 u84 84),(R Z5031 u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1815 u100 100),Z6759,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u113 Z2612 113)⟩,⟨⟨(R u65 Z221 65),(R Z4227 u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1139,(R Z5296 u79 79),Z1139,Z1139⟩,⟨(R u56 Z2042 56),(R Z7030 u64 64),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z2990⟩,⟨⟨Z380,Z4595,Z380,Z380⟩,⟨Z1328,Z5557,Z1328,Z1328⟩,⟨Z2229,(R (R Z7356 u52 52) u116 116),Z2229,Z2229⟩,Z3351⟩,⟨⟨Z565,Z4808,Z565,Z565⟩,⟨(R u29 Z1473 29),Z6082,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2361 109),(R (R Z7654 u52 52) u116 116),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4020 u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z985 u84 84),(R (R Z5206 u79 79) u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1920 u103 103),Z6826,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u56 Z2749 56)⟩,⟨⟨Z285,(R (R Z4282 u84 84) u103 103),Z285,Z285⟩,⟨Z1172,(R Z5345 u84 84),Z1172,Z1172⟩,⟨(R u109 Z2116 109),(R (R Z7158 u52 52) u116 116),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u127 Z3044 127)⟩,⟨⟨(R u1 Z408 1),Z4675,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1352,Z5632,Z1352,Z1352⟩,⟨(R u60 Z2248 60),(R (R Z7506 u52 52) u116 116),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3456⟩,⟨⟨Z594,Z4844,Z594,Z594⟩,⟨(R u29 Z1509 29),Z6262,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2467,(R (R Z7699 u52 52) u116 116),Z2467,Z2467⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4084 u100 100),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1042,(R Z5230 u79 79),Z1042,Z1042⟩,⟨Z1961,Z6887,Z1961,Z1961⟩,Z2787⟩,⟨⟨Z320,(R Z4340 u103 103),Z320,Z320⟩,⟨Z1201,(R Z5403 u84 84),Z1201,Z1201⟩,⟨Z2171,Z7211,Z2171,Z2171⟩,(R Z3182 u64 64)⟩,⟨⟨(R u14 Z476 14),Z4746,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1385,(R Z5769 u100 100),Z1385,Z1385⟩,⟨(R (R Z2292 u100 100) u124 124),Z7547,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3503⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R Z4922 u79 79),(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R u96 (R Z1654 u95 95) 96),(R (R Z6426 u52 52) u116 116),(R u96 (R Z1654 u95 95) 96),(R u96 (R Z1654 u95 95) 96)⟩,⟨(R u113 Z2507 113),(R (R Z7756 u52 52) u116 116),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3735⟩⟩,⟨⟨⟨Z141,(R Z4196 u79 79),Z141,Z141⟩,⟨Z1111,(R Z5256 u79 79),Z1111,Z1111⟩,⟨Z1983,(R (R Z6976 u52 52) u116 116),Z1983,Z1983⟩,(R (R u56 (R Z2866 u52 52) 56) u64 64)⟩,⟨⟨Z357,Z4452,Z357,Z357⟩,⟨(R u29 Z1266 29),Z5479,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2197,(R (R Z7280 u52 52) u116 116),Z2197,Z2197⟩,(R u127 (R (R Z3263 u95 95) u125 125) 127)⟩,⟨⟨Z518,(R Z4786 u84 84),Z518,Z518⟩,⟨Z1416,Z5962,Z1416,Z1416⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z7599 u52 52) u116 116),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3546⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4969 u100 100),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1737,(R (R Z6654 u52 52) u116 116),Z1737,Z1737⟩,⟨(R u49 Z2529 49),(R (R Z7818 u52 52) u116 116),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3881,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z934,Z5045,Z934,Z934⟩,⟨Z1822,(R (R Z6773 u52 52) u116 116),Z1822,Z1822⟩,(R u113 Z2616 113)⟩,⟨⟨(R u65 Z239 65),(R Z4234 u79 79),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1144,(R Z5313 u84 84),Z1144,Z1144⟩,⟨(R u56 Z2049 56),(R (R Z7101 u52 52) u116 116),(R u56 Z2049 56),(R u56 Z2049 56)⟩,(R Z2994 u124 124)⟩,⟨⟨Z386,Z4614,Z386,Z386⟩,⟨Z1335,Z5570,Z1335,Z1335⟩,⟨Z2236,Z7379,Z2236,Z2236⟩,Z3373⟩,⟨⟨(R u16 Z570 16),Z4820,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1485 93),Z6130,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2384 45),Z7668,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4031,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z991,(R (R Z5212 u79 79) u100 100),Z991,Z991⟩,⟨Z1940,(R (R Z6833 u52 52) u116 116),Z1940,Z1940⟩,Z2768⟩,⟨⟨(R Z294 u78 78),(R Z4295 u84 84),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1177,(R Z5358 u84 84),Z1177,Z1177⟩,⟨Z2136,(R Z7166 u64 64),Z2136,Z2136⟩,(R u60 Z3062 60)⟩,⟨⟨(R u65 Z441 65),Z4703,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1356,(R Z5667 u100 100),Z1356,Z1356⟩,⟨(R u60 Z2256 60),(R (R Z7516 u52 52) u116 116),(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3463⟩,⟨⟨Z601,(R Z4866 u100 100),Z601,Z601⟩,⟨(R u96 (R u93 Z1530 93) 96),Z6351,(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨Z2475,(R (R Z7720 u52 52) u116 116),Z2475,Z2475⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4096,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1065,(R Z5238 u79 79),Z1065,Z1065⟩,⟨Z1965,Z6912,Z1965,Z1965⟩,(R Z2813 u63 63)⟩,⟨⟨Z325,Z4351,Z325,Z325⟩,⟨(R u56 Z1208 56),Z5429,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2177,Z7233,Z2177,Z2177⟩,(R Z3205 u125 125)⟩,⟨⟨Z489,(R Z4770 u79 79),Z489,Z489⟩,⟨Z1390,(R Z5794 u103 103),Z1390,Z1390⟩,⟨(R u45 Z2303 45),(R (R Z7555 u52 52) u116 116),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3521⟩,⟨⟨(R u16 Z731 16),(R (R Z4927 u79 79) u100 100),(R u16 Z731 16),(R u16 Z731 16)⟩,⟨Z1659,(R Z6446 u64 64),Z1659,Z1659⟩,⟨(R u113 Z2511 113),(R Z7781 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3741⟩⟩,⟨⟨⟨Z162,(R Z4202 u79 79),Z162,Z162⟩,⟨Z1118,(R (R Z5271 u79 79) u100 100),Z1118,Z1118⟩,⟨Z1998,Z6987,Z1998,Z1998⟩,(R u113 Z2934 113)⟩,⟨⟨(R u16 Z361 16),Z4496,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R u93 Z1287 93),Z5489,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2210,(R Z7291 u64 64),Z2210,Z2210⟩,(R u96 Z3306 96)⟩,⟨⟨Z533,(R (R Z4791 u84 84) u103 103),Z533,Z533⟩,⟨Z1427,Z5982,Z1427,Z1427⟩,⟨(R u45 Z2332 45),(R Z7617 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3566⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4981 u100 100),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1759 u100 100),(R (R (R Z6670 u52 52) u64 64) u116 116),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2553 113),(R (R (R Z7822 u52 52) u64 64) u116 116),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3863,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z896,(R Z5014 u100 100),Z896,Z896⟩,⟨Z1765,Z6743,Z1765,Z1765⟩,⟨(R u113 Z2558 113),(R (R (R Z7839 u52 52) u64 64) u116 116),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z4216 u79 79) u100 100),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1127,(R Z5280 u79 79),Z1127,Z1127⟩,⟨(R u56 Z2033 56),Z7011,(R u56 Z2033 56),(R u56 Z2033 56)⟩,(R u60 Z2959 60)⟩,⟨⟨(R u16 Z367 16),(R Z4563 u100 100),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1309,Z5519,Z1309,Z1309⟩,⟨Z2218,Z7317,Z2218,Z2218⟩,Z3323⟩,⟨⟨Z547,Z4799,Z547,Z547⟩,⟨Z1442,(R Z6026 u64 64),Z1442,Z1442⟩,⟨(R u45 Z2337 45),(R Z7631 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3983 u79 79),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z959,(R (R Z5196 u79 79) u84 84),Z959,Z959⟩,⟨Z1831,Z6803,Z1831,Z1831⟩,(R u113 Z2714 113)⟩,⟨⟨(R u14 Z261 14),(R Z4248 u79 79),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1154,(R Z5322 u84 84),Z1154,Z1154⟩,⟨(R (R (R Z2079 u100 100) u103 103) u120 120),Z7124,(R (R (R Z2079 u100 100) u103 103) u120 120),(R (R (R Z2079 u100 100) u103 103) u120 120)⟩,(R u60 Z3002 60)⟩,⟨⟨Z398,(R Z4632 u103 103),Z398,Z398⟩,⟨Z1343,(R Z5608 u100 100),Z1343,Z1343⟩,⟨Z2241,(R (R Z7495 u52 52) u116 116),Z2241,Z2241⟩,Z3386⟩,⟨⟨(R u16 Z577 16),Z4831,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1496 93),(R Z6166 u64 64),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2409 109),(R (R Z7676 u52 52) u116 116),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4056 u79 79),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1000,(R Z5217 u79 79),Z1000,Z1000⟩,⟨Z1949,(R (R Z6857 u52 52) u116 116),Z1949,Z1949⟩,Z2779⟩,⟨⟨(R Z299 u78 78),Z4316,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1186,(R (R Z5380 u84 84) u100 100),Z1186,Z1186⟩,⟨Z2158,Z7181,Z2158,Z2158⟩,(R (R u60 (R Z3077 u52 52) 60) u64 64)⟩,⟨⟨Z459,Z4737,Z459,Z459⟩,⟨Z1368,Z5688,Z1368,Z1368⟩,⟨(R u60 Z2262 60),Z7524,(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3488⟩,⟨⟨(R Z612 u80 80),(R Z4881 u103 103),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1565 29),(R (R Z6379 u52 52) u116 116),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2485 u80 80),(R Z7731 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4115,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1083 93),(R Z5245 u79 79),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1971,Z6952,Z1971,Z1971⟩,(R u56 Z2844 56)⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4403,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨(R u96 Z1229 96),Z5449,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2184,(R (R Z7251 u52 52) u116 116),Z2184,Z2184⟩,(R u127 Z3242 127)⟩,⟨⟨(R Z506 u78 78),(R (R Z4776 u79 79) u103 103),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1406,(R Z5818 u103 103),Z1406,Z1406⟩,⟨(R u109 Z2317 109),(R (R Z7572 u52 52) u116 116),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3533⟩,⟨⟨(R u16 Z786 16),(R Z4932 u79 79),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6538,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2516 113),(R (R (R Z7786 u52 52) u64 64) u116 116),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3873,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z926,Z5023,Z926,Z926⟩,⟨(R (R Z1812 u100 100) u103 103),Z6756,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u49 Z2588 49),(R Z7845 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),(R (R Z4222 u79 79) u103 103),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z1133,(R (R Z5287 u79 79) u103 103),Z1133,Z1133⟩,⟨(R u56 Z2038 56),(R (R Z7024 u52 52) u116 116),(R u56 Z2038 56),(R u56 Z2038 56)⟩,Z2978⟩,⟨⟨(R u16 Z371 16),(R Z4583 u100 100),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1322,(R Z5549 u100 100),Z1322,Z1322⟩,⟨Z2223,Z7345,Z2223,Z2223⟩,Z3335⟩,⟨⟨(R Z561 u79 79),Z4804,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u29 Z1468 29),Z6062,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2357 109),Z7640,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3992,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z980,(R (R Z5201 u79 79) u84 84),Z980,Z980⟩,⟨(R u45 Z1873 45),Z6815,(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R Z2731 u125 125)⟩,⟨⟨Z270,(R Z4260 u84 84),Z270,Z270⟩,⟨Z1169,(R (R Z5332 u84 84) u103 103),Z1169,Z1169⟩,⟨(R u45 Z2084 45),(R (R Z7146 u52 52) u116 116),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u127 Z3038 127)⟩,⟨⟨(R Z403 u80 80),Z4656,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1348,Z5620,Z1348,Z1348⟩,⟨(R u60 Z2245 60),Z7501,(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3427⟩,⟨⟨(R u16 Z583 16),(R Z4839 u100 100),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z6210 u52 52) u116 116),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u16 Z2453 16),(R Z7686 u64 64),(R u16 Z2453 16),(R u16 Z2453 16)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4070,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1011 u52 52),(R Z5226 u79 79),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1956,(R (R Z6870 u52 52) u116 116),Z1956,Z1956⟩,(R Z2783 u120 120)⟩,⟨⟨Z310,Z4334,Z310,Z310⟩,⟨(R Z1198 u95 95),(R (R Z5395 u84 84) u103 103),(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨Z2165,Z7206,Z2165,Z2165⟩,(R Z3179 u64 64)⟩,⟨⟨(R u14 Z471 14),(R Z4743 u103 103),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1382,(R Z5759 u100 100),Z1382,Z1382⟩,⟨Z2281,Z7534,Z2281,Z2281⟩,Z3498⟩,⟨⟨(R Z617 u80 80),Z4892,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u96 Z1647 96),(R Z6399 u64 64),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u49 Z2498 49),(R Z7753 u64 64),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4192 u79 79) u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1101,(R Z5251 u79 79),Z1101,Z1101⟩,⟨Z1975,Z6971,Z1975,Z1975⟩,(R (R u56 (R Z2862 u52 52) 56) u64 64)⟩,⟨⟨Z354,Z4446,Z354,Z354⟩,⟨(R (R Z1250 u84 84) u120 120),(R Z5473 u103 103),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨Z2188,(R (R Z7272 u52 52) u116 116),Z2188,Z2188⟩,(R u127 (R (R Z3259 u95 95) u125 125) 127)⟩,⟨⟨(R Z510 u78 78),(R Z4782 u79 79),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1411 u95 95),Z5855,(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨(R u109 Z2322 109),Z7583,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3540⟩,⟨⟨(R u16 Z795 16),Z4957,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1712,Z6582,Z1712,Z1712⟩,⟨(R u113 Z2521 113),(R (R Z7805 u52 52) u116 116),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3877,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z931 u84 84),(R Z5034 u103 103),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1817 u103 103),Z6768,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u113 Z2613 113)⟩,⟨⟨(R u65 Z226 65),(R Z4228 u79 79),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1140,(R Z5298 u79 79),Z1140,Z1140⟩,⟨(R u56 Z2044 56),Z7039,(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z2991⟩,⟨⟨Z382,Z4599,Z382,Z382⟩,⟨Z1329,(R Z5560 u103 103),Z1329,Z1329⟩,⟨Z2230,(R (R Z7364 u52 52) u116 116),Z2230,Z2230⟩,Z3352⟩,⟨⟨(R u16 Z566 16),Z4811,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u29 Z1474 29),Z6114,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2363 109),Z7655,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4024,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z986 u84 84),(R Z5208 u79 79),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1924,(R Z6828 u64 64),Z1924,Z1924⟩,(R u56 Z2750 56)⟩,⟨⟨Z286,(R Z4286 u84 84),Z286,Z286⟩,⟨Z1173,(R Z5347 u84 84),Z1173,Z1173⟩,⟨(R u109 Z2122 109),(R (R Z7159 u52 52) u116 116),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z3049 u124 124)⟩,⟨⟨(R u1 Z421 1),Z4676,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1353,Z5633,Z1353,Z1353⟩,⟨(R u60 Z2250 60),Z7507,(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3458⟩,⟨⟨Z595,Z4847,Z595,Z595⟩,⟨(R u29 (R u14 Z1510 14) 29),Z6266,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨Z2469,(R (R Z7706 u52 52) u116 116),Z2469,Z2469⟩,Z3679⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4087,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1044 29),(R Z5233 u79 79),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1962,(R (R Z6895 u52 52) u116 116),Z1962,Z1962⟩,(R u56 Z2791 56)⟩,⟨⟨Z321,Z4346,Z321,Z321⟩,⟨Z1202,(R Z5410 u84 84),Z1202,Z1202⟩,⟨Z2174,Z7212,Z2174,Z2174⟩,Z3183⟩,⟨⟨(R u14 Z478 14),Z4749,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1386,(R Z5774 u100 100),Z1386,Z1386⟩,⟨(R (R Z2293 u100 100) u124 124),(R (R Z7552 u52 52) u116 116),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,Z3505⟩,⟨⟨(R u16 (R u14 Z686 14) 16),(R Z4923 u79 79),(R u16 (R u14 Z686 14) 16),(R u16 (R u14 Z686 14) 16)⟩,⟨(R u96 (R (R Z1655 u80 80) u95 95) 96),Z6430,(R u96 (R (R Z1655 u80 80) u95 95) 96),(R u96 (R (R Z1655 u80 80) u95 95) 96)⟩,⟨(R u113 Z2508 113),(R (R (R Z7758 u52 52) u64 64) u116 116),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3737⟩⟩,⟨⟨⟨Z157,(R Z4198 u79 79),Z157,Z157⟩,⟨Z1114,(R (R Z5268 u79 79) u100 100),Z1114,Z1114⟩,⟨Z1984,Z6977,Z1984,Z1984⟩,(R u49 Z2901 49)⟩,⟨⟨(R u16 Z358 16),Z4462,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u29 Z1267 29),(R Z5483 u103 103),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2198,(R (R Z7281 u52 52) u116 116),Z2198,Z2198⟩,(R u127 Z3293 127)⟩,⟨⟨Z519,(R Z4787 u84 84),Z519,Z519⟩,⟨(R u60 Z1417 60),Z5966,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2329,Z7600,Z2329,Z2329⟩,Z3547⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4971 u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1755,(R (R Z6658 u52 52) u116 116),Z1755,Z1755⟩,⟨(R u49 Z2530 49),(R (R Z7819 u52 52) u116 116),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3974,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z941,Z5049,Z941,Z941⟩,⟨Z1823,Z6774,Z1823,Z1823⟩,(R u113 Z2617 113)⟩,⟨⟨Z244,(R Z4235 u79 79),Z244,Z244⟩,⟨Z1145,(R (R Z5317 u84 84) u100 100),Z1145,Z1145⟩,⟨(R u56 Z2050 56),Z7107,(R u56 Z2050 56),(R u56 Z2050 56)⟩,(R Z2995 u124 124)⟩,⟨⟨Z389,Z4615,Z389,Z389⟩,⟨Z1336,Z5572,Z1336,Z1336⟩,⟨Z2237,(R (R Z7383 u52 52) u116 116),Z2237,Z2237⟩,Z3375⟩,⟨⟨(R u16 Z571 16),Z4821,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 Z1486 93),(R (R Z6146 u52 52) u116 116),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2386 45),Z7671,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4032,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z992,(R Z5213 u79 79),Z992,Z992⟩,⟨Z1943,Z6834,Z1943,Z1943⟩,Z2769⟩,⟨⟨(R Z295 u78 78),(R Z4296 u84 84),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1178,(R (R Z5373 u84 84) u100 100),Z1178,Z1178⟩,⟨Z2150,(R Z7171 u64 64),Z2150,Z2150⟩,(R u60 Z3068 60)⟩,⟨⟨(R u65 Z446 65),Z4704,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1357,(R Z5670 u100 100),Z1357,Z1357⟩,⟨Z2257,Z7517,Z2257,Z2257⟩,Z3464⟩,⟨⟨Z605,Z4869,Z605,Z605⟩,⟨(R u93 Z1531 93),Z6354,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2478,(R (R Z7721 u52 52) u116 116),Z2478,Z2478⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4099,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1070 93),(R (R Z5239 u79 79) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1966,Z6918,Z1966,Z1966⟩,(R u127 Z2828 127)⟩,⟨⟨Z329,Z4352,Z329,Z329⟩,⟨(R u56 Z1214 56),(R Z5433 u100 100),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2179,Z7240,Z2179,Z2179⟩,(R Z3206 u125 125)⟩,⟨⟨Z495,(R Z4771 u79 79),Z495,Z495⟩,⟨Z1394,Z5797,Z1394,Z1394⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R (R Z7556 u52 52) u64 64) u116 116),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,Z3527⟩,⟨⟨(R Z750 u13 13),(R Z4928 u79 79),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6447 u64 64),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2512 113),(R (R Z7782 u52 52) u116 116),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3756⟩⟩,⟨⟨⟨Z163,(R Z4203 u79 79),Z163,Z163⟩,⟨Z1119,(R (R Z5272 u79 79) u100 100),Z1119,Z1119⟩,⟨Z2001,(R (R Z6995 u52 52) u116 116),Z2001,Z2001⟩,(R u113 Z2939 113)⟩,⟨⟨(R u16 Z362 16),(R Z4553 u100 100),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u93 Z1292 93),Z5492,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2211,Z7309,Z2211,Z2211⟩,Z3317⟩,⟨⟨Z536,(R Z4792 u84 84),Z536,Z536⟩,⟨(R u60 Z1428 60),Z5986,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z7618 u52 52) u116 116),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3568⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4986,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1760 u100 100),(R Z6699 u64 64),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2554 113),(R (R Z7833 u52 52) u116 116),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3864,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z898,(R Z5016 u100 100),Z898,Z898⟩,⟨Z1770,Z6745,Z1770,Z1770⟩,⟨(R Z2574 u116 116),(R (R Z7840 u52 52) u116 116),(R Z2574 u116 116),(R Z2574 u116 116)⟩⟩,⟨⟨(R Z189 u100 100),(R Z4217 u79 79),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1128,(R Z5283 u79 79),Z1128,Z1128⟩,⟨Z2034,(R (R Z7016 u52 52) u116 116),Z2034,Z2034⟩,(R u60 Z2962 60)⟩,⟨⟨(R u16 Z368 16),(R Z4567 u100 100),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1311,(R Z5522 u100 100),Z1311,Z1311⟩,⟨Z2219,(R (R Z7326 u52 52) u116 116),Z2219,Z2219⟩,Z3325⟩,⟨⟨Z548,Z4800,Z548,Z548⟩,⟨(R u96 Z1445 96),Z6030,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z7635,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3984 u79 79),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z960,(R (R (R Z5198 u79 79) u84 84) u100 100),Z960,Z960⟩,⟨Z1833,(R Z6805 u64 64),Z1833,Z1833⟩,(R u113 Z2719 113)⟩,⟨⟨(R u14 Z262 14),(R Z4254 u84 84),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1155,(R Z5325 u84 84),Z1155,Z1155⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R Z7131 u52 52) u116 116),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,(R u60 Z3007 60)⟩,⟨⟨(R Z400 u80 80),(R Z4643 u103 103),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1344,(R (R Z5609 u100 100) u103 103),Z1344,Z1344⟩,⟨Z2242,Z7496,Z2242,Z2242⟩,Z3388⟩,⟨⟨(R u16 Z578 16),Z4832,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R (R (R u93 Z1499 93) u95 95) u125 125),Z6170,(R (R (R u93 Z1499 93) u95 95) u125 125),(R (R (R u93 Z1499 93) u95 95) u125 125)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R (R Z7677 u52 52) u64 64) u116 116),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4058 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1001,(R Z5220 u79 79),Z1001,Z1001⟩,⟨Z1951,(R (R Z6863 u52 52) u116 116),Z1951,Z1951⟩,Z2780⟩,⟨⟨Z300,Z4318,Z300,Z300⟩,⟨Z1193,(R Z5385 u84 84),Z1193,Z1193⟩,⟨Z2159,Z7183,Z2159,Z2159⟩,(R (R u60 (R Z3078 u52 52) 60) u64 64)⟩,⟨⟨(R u14 Z460 14),Z4738,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1369,Z5693,Z1369,Z1369⟩,⟨Z2269,(R (R Z7525 u52 52) u116 116),Z2269,Z2269⟩,Z3489⟩,⟨⟨(R Z613 u80 80),Z4884,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1567 29),Z6382,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2486 u80 80),(R (R Z7735 u52 52) u116 116),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4116,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1091,(R (R Z5248 u79 79) u100 100),Z1091,Z1091⟩,⟨Z1972,(R (R Z6953 u52 52) u116 116),Z1972,Z1972⟩,(R u56 Z2850 56)⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4404,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨Z1230,(R Z5464 u100 100),Z1230,Z1230⟩,⟨Z2185,(R (R Z7259 u52 52) u116 116),Z2185,Z2185⟩,(R u127 Z3243 127)⟩,⟨⟨(R Z507 u78 78),(R Z4777 u79 79),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1407 u95 95),(R Z5830 u103 103),(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨(R u109 Z2318 109),Z7575,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3534⟩,⟨⟨(R u16 (R u14 Z788 14) 16),(R Z4935 u79 79),(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6546 u52 52) u116 116),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2517 113),(R (R Z7797 u52 52) u116 116),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3874,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z927,Z5024,Z927,Z927⟩,⟨(R (R Z1813 u100 100) u103 103),Z6757,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u49 Z2590 49),(R Z7847 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),(R (R Z4223 u79 79) u103 103),(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨Z1134,(R (R Z5290 u79 79) u103 103),Z1134,Z1134⟩,⟨(R u56 Z2040 56),(R (R (R Z7026 u52 52) u64 64) u116 116),(R u56 Z2040 56),(R u56 Z2040 56)⟩,Z2979⟩,⟨⟨Z372,(R Z4591 u103 103),Z372,Z372⟩,⟨Z1323,Z5552,Z1323,Z1323⟩,⟨Z2224,(R (R Z7347 u52 52) u116 116),Z2224,Z2224⟩,Z3337⟩,⟨⟨(R Z563 u79 79),Z4806,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u29 Z1469 29),Z6070,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2358 109),(R (R Z7646 u52 52) u116 116),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3998,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z983 u84 84),(R (R Z5202 u79 79) u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u109 Z1905 109),(R (R Z6823 u52 52) u116 116),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2734⟩,⟨⟨Z276,(R Z4262 u84 84),Z276,Z276⟩,⟨Z1170,(R Z5335 u84 84),Z1170,Z1170⟩,⟨(R u109 Z2110 109),(R Z7151 u64 64),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u127 Z3042 127)⟩,⟨⟨(R Z404 u80 80),Z4666,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1349,Z5623,Z1349,Z1349⟩,⟨Z2246,Z7503,Z2246,Z2246⟩,Z3452⟩,⟨⟨(R u16 Z584 16),Z4840,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u29 Z1507 29),Z6223,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2456 u64 64),Z7689,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3674⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4082 u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1014 u52 52),(R Z5228 u79 79),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1957,(R (R Z6871 u52 52) u116 116),Z1957,Z1957⟩,(R Z2784 u120 120)⟩,⟨⟨Z314,Z4336,Z314,Z314⟩,⟨(R Z1199 u95 95),(R Z5398 u84 84),(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨Z2166,Z7208,Z2166,Z2166⟩,(R Z3180 u64 64)⟩,⟨⟨(R u14 Z472 14),Z4744,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1383,(R (R Z5762 u100 100) u103 103),Z1383,Z1383⟩,⟨(R (R Z2289 u100 100) u124 124),(R (R Z7540 u52 52) u116 116),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3500⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4896,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u96 Z1650 96),Z6402,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u49 Z2505 49),(R (R Z7754 u52 52) u116 116),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4194 u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1107,(R Z5252 u79 79),Z1107,Z1107⟩,⟨Z1976,Z6973,Z1976,Z1976⟩,(R (R u56 Z2864 56) u64 64)⟩,⟨⟨(R u16 Z355 16),Z4450,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1254,Z5474,Z1254,Z1254⟩,⟨Z2189,(R (R Z7278 u52 52) u116 116),Z2189,Z2189⟩,(R u127 (R (R Z3260 u95 95) u125 125) 127)⟩,⟨⟨(R Z511 u78 78),(R Z4784 u84 84),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1413,Z5954,Z1413,Z1413⟩,⟨(R u109 Z2324 109),Z7585,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3542⟩,⟨⟨(R (R u16 Z802 16) u32 32),Z4961,(R (R u16 Z802 16) u32 32),(R (R u16 Z802 16) u32 32)⟩,⟨Z1734,(R (R Z6606 u52 52) u116 116),Z1734,Z1734⟩,⟨Z2522,(R (R (R Z7807 u52 52) u64 64) u116 116),Z2522,Z2522⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3878,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z932 u84 84),Z5037,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1819,Z6771,Z1819,Z1819⟩,(R u113 Z2614 113)⟩,⟨⟨(R u65 Z227 65),(R Z4231 u79 79),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1142,(R Z5301 u79 79),Z1142,Z1142⟩,⟨(R u56 Z2046 56),(R (R Z7089 u52 52) u116 116),(R u56 Z2046 56),(R u56 Z2046 56)⟩,Z2992⟩,⟨⟨Z383,Z4603,Z383,Z383⟩,⟨Z1330,(R Z5561 u103 103),Z1330,Z1330⟩,⟨Z2232,(R (R Z7371 u52 52) u116 116),Z2232,Z2232⟩,Z3357⟩,⟨⟨Z567,(R Z4816 u100 100),Z567,Z567⟩,⟨(R u29 Z1477 29),Z6118,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2381 u78 78),(R (R Z7661 u52 52) u116 116),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4029,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z988,(R Z5209 u79 79),Z988,Z988⟩,⟨Z1936,Z6831,Z1936,Z1936⟩,Z2752⟩,⟨⟨Z289,(R Z4290 u84 84),Z289,Z289⟩,⟨Z1174,(R Z5350 u84 84),Z1174,Z1174⟩,⟨(R u109 Z2128 109),(R (R Z7160 u52 52) u116 116),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u60 Z3055 60)⟩,⟨⟨(R u65 Z434 65),Z4687,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1354,Z5638,Z1354,Z1354⟩,⟨(R u60 Z2252 60),Z7509,(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3460⟩,⟨⟨Z599,(R (R Z4860 u100 100) u103 103),Z599,Z599⟩,⟨(R u96 (R u93 Z1527 93) 96),(R (R Z6270 u52 52) u116 116),(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨Z2472,(R (R Z7712 u52 52) u116 116),Z2472,Z2472⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4088,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u29 Z1056 29),(R Z5235 u79 79),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1963,Z6896,Z1963,Z1963⟩,(R u56 Z2794 56)⟩,⟨⟨Z322,Z4349,Z322,Z322⟩,⟨Z1204,Z5422,Z1204,Z1204⟩,⟨Z2175,(R (R Z7221 u52 52) u116 116),Z2175,Z2175⟩,Z3195⟩,⟨⟨Z483,(R (R Z4768 u79 79) u84 84),Z483,Z483⟩,⟨Z1388,(R Z5781 u100 100),Z1388,Z1388⟩,⟨(R (R Z2294 u100 100) u124 124),(R (R Z7553 u52 52) u116 116),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,Z3508⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z4924 u79 79),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u96 (R (R Z1656 u80 80) u95 95) 96),Z6434,(R u96 (R (R Z1656 u80 80) u95 95) 96),(R u96 (R (R Z1656 u80 80) u95 95) 96)⟩,⟨(R u113 Z2509 113),(R (R Z7770 u52 52) u116 116),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3738⟩⟩,⟨⟨⟨Z158,(R Z4199 u79 79),Z158,Z158⟩,⟨Z1116,(R (R (R Z5269 u79 79) u100 100) u103 103),Z1116,Z1116⟩,⟨Z1987,Z6979,Z1987,Z1987⟩,(R u113 Z2921 113)⟩,⟨⟨Z359,Z4463,Z359,Z359⟩,⟨(R u93 Z1281 93),(R Z5486 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2199,(R (R (R Z7282 u52 52) u64 64) u116 116),Z2199,Z2199⟩,(R u127 (R u96 Z3294 96) 127)⟩,⟨⟨Z522,(R (R Z4789 u84 84) u100 100),Z522,Z522⟩,⟨(R u60 Z1422 60),Z5974,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2330 45),(R (R Z7606 u52 52) u116 116),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3563⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4974,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1756,(R (R Z6662 u52 52) u116 116),Z1756,Z1756⟩,⟨(R u49 Z2531 49),(R (R Z7820 u52 52) u116 116),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3975,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z942,(R (R Z5193 u79 79) u84 84),Z942,Z942⟩,⟨Z1825,Z6775,Z1825,Z1825⟩,Z2681⟩,⟨⟨Z247,(R Z4236 u79 79),Z247,Z247⟩,⟨Z1146,(R Z5318 u84 84),Z1146,Z1146⟩,⟨Z2052,(R (R Z7112 u52 52) u116 116),Z2052,Z2052⟩,(R Z2996 u124 124)⟩,⟨⟨Z391,Z4616,Z391,Z391⟩,⟨Z1337,Z5575,Z1337,Z1337⟩,⟨Z2238,(R (R Z7384 u52 52) u116 116),Z2238,Z2238⟩,Z3382⟩,⟨⟨(R u16 Z572 16),Z4824,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u93 Z1487 93),Z6150,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2393 45),(R (R Z7673 u52 52) u116 116),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4042,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z994,(R (R Z5214 u79 79) u103 103),Z994,Z994⟩,⟨Z1945,Z6835,Z1945,Z1945⟩,Z2770⟩,⟨⟨Z296,(R Z4306 u84 84),Z296,Z296⟩,⟨Z1180,(R (R (R Z5374 u84 84) u100 100) u103 103),Z1180,Z1180⟩,⟨Z2151,Z7174,Z2151,Z2151⟩,(R (R u60 (R Z3073 u52 52) 60) u64 64)⟩,⟨⟨(R u65 Z447 65),(R Z4734 u79 79),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1358,Z5675,Z1358,Z1358⟩,⟨(R u60 Z2258 60),Z7519,(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3465⟩,⟨⟨Z606,Z4871,Z606,Z606⟩,⟨(R u93 Z1533 93),Z6358,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2482,(R (R (R Z7722 u52 52) u64 64) u116 116),Z2482,Z2482⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4103,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1076 93),(R Z5240 u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1967,Z6948,Z1967,Z1967⟩,(R u127 Z2831 127)⟩,⟨⟨Z332,Z4362,Z332,Z332⟩,⟨(R u56 Z1217 56),Z5434,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2180,Z7241,Z2180,Z2180⟩,(R Z3207 u125 125)⟩,⟨⟨Z499,(R Z4772 u79 79),Z499,Z499⟩,⟨Z1395,Z5800,Z1395,Z1395⟩,⟨(R u109 Z2313 109),Z7558,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3528⟩,⟨⟨(R u16 (R u14 Z778 14) 16),(R (R Z4929 u79 79) u103 103),(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6470 u52 52) u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2513 113),(R (R Z7783 u52 52) u116 116),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3759⟩⟩,⟨⟨⟨Z164,(R Z4207 u79 79),Z164,Z164⟩,⟨Z1121,(R (R Z5275 u79 79) u100 100),Z1121,Z1121⟩,⟨Z2030,(R (R Z7003 u52 52) u116 116),Z2030,Z2030⟩,(R Z2942 u125 125)⟩,⟨⟨(R u16 Z364 16),(R Z4555 u100 100),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u93 Z1293 93),Z5494,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2212,Z7311,Z2212,Z2212⟩,Z3319⟩,⟨⟨Z541,(R Z4793 u84 84),Z541,Z541⟩,⟨(R u60 Z1429 60),Z5990,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2334 45),(R (R Z7620 u52 52) u116 116),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3569⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4997,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1761 u100 100),(R (R Z6725 u52 52) u116 116),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2555 113),(R (R Z7834 u52 52) u116 116),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3859⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24578 ok24578)
