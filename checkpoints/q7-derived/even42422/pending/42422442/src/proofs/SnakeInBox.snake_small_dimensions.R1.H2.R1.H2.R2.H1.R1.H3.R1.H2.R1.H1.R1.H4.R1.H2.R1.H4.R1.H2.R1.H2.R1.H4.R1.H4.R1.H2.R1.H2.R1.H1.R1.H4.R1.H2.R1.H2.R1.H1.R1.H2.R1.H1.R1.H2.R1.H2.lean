import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s31926 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 57349) (lf 57349)) (node (lf 97318390292645) (lf 117659958689846) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912455614661) (lf 1130531060825522212) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040943819) (lf 1071953479344177188) (lf 16040943819) (lf 16040943819))) (node (node (lf 13423018116) (lf 14362001475) (lf 13423018116) (lf 13423018116)) (node (lf 101716973740181) (lf 918820090991149084) (lf 101716973740181) (lf 101716973740181)) (node (lf 15034097864) (lf 140754334580840) (lf 15034097864) (lf 15034097864)) (node (lf 2023543) (lf 1071957878195994680) (lf 2023543) (lf 2023543))) (node (node (lf 117108525670533) (lf 918841537910636588) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953526455) (lf 9371846803936382615596) (lf 12953526455) (lf 12953526455)) (node (lf 778267) (lf 1107966880112705556) (lf 778267) (lf 778267)) (node (lf 141304358772929) (lf 1153055658179723332) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 14899724430) (lf 94568200896536) (lf 14899724430) (lf 14899724430)) (node (lf 11806208975238779568160) (lf 1130517865075179532) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1925351) (lf 1071946878649925664) (lf 1925351) (lf 1925351)) (lf 3473719))) (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (node (lf 1433647) (lf 123158993305676) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 140754334040102) (lf 1679437) (lf 1679437)) (node (lf 1067481769849749676) (lf 8707755005684329529380) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 95118293049483) (lf 819738699561877528) (lf 95118293049483) (lf 95118293049483)) (node (lf 9002839869819446395028) (lf 7379517370382741323804) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 117112149942421) (lf 7305649320498383061004) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577781943) (lf 140750777352262) (lf 16577781943) (lf 16577781943))) (node (node (lf 10256777044238822162438) (lf 963869282075697204) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1548467) (lf 8265060175009817395246) (lf 1548467) (lf 1548467)) (node (lf 6510321741) (lf 1098975076034707476) (lf 6510321741) (lf 6510321741)) (node (lf 3383707) (lf 1153051260938453072) (lf 3383707) (lf 3383707))) (node (node (lf 29140078370853) (lf 105563585773596) (lf 29140078370853) (lf 29140078370853)) (node (lf 1153027620096901296) (lf 1130485979774369812) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7315693637) (lf 130853695766560) (lf 7315693637) (lf 7315693637)) (lf 3195205))) (node (node (node (lf 1351813) (lf 10201096216) (lf 1351813) (lf 1351813)) (node (lf 7010555477762724118670) (lf 6420241640352802766872) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 121509793800333) (lf 1130531062167699512) (lf 121509793800333) (lf 121509793800333)) (node (lf 139654017663150) (lf 9076870031144286797860) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 95667109314694) (lf 878296495806578716) (lf 95667109314694) (lf 95667109314694)) (node (lf 105015777091735) (lf 900818886352863272) (lf 105015777091735) (lf 105015777091735)) (node (lf 7986667543) (lf 8781587004781436207116) (lf 7986667543) (lf 7986667543)) (node (lf 16443580601) (lf 7305793459875714990136) (lf 16443580601) (lf 16443580601))) (node (node (lf 1253401) (lf 900827140743299136) (lf 1253401) (lf 1253401)) (node (lf 4094074909) (lf 8265096207105371308084) (lf 4094074909) (lf 4094074909)) (node (lf 6510338135) (lf 738672804677025814) (lf 6510338135) (lf 6510338135)) (lf 3391773)) (node (node (lf 88858040197222780681601030) (lf 17046683688) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 117111747322053) (lf 1130494776001740822) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449944167) (lf 936857579513495584) (lf 7449944167) (lf 7449944167)) (lf 3457359))) (node (node (node (lf 1237127) (lf 12214362166) (lf 1237127) (lf 1237127)) (node (lf 12282388627) (lf 7896071238244798824472) (lf 12282388627) (lf 12282388627)) (node (lf 12322920488879407022094) (lf 1130533262130511942) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 16577880275) (lf 1153029267886997542) (lf 16577880275) (lf 16577880275))) (node (node (lf 83418980840616371656237074) (lf 107214463729704) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 31339772813353) (lf 963886874261880872) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510272585) (lf 8707601871202370748430) (lf 6510272585) (lf 6510272585)) (node (lf 2089087) (lf 1153052358839484472) (lf 2089087) (lf 2089087))) (node (node (lf 18143888187405) (lf 954875284275494988) (lf 18143888187405) (lf 18143888187405)) (node (lf 4228309039) (lf 9371864833728054919240) (lf 4228309039) (lf 4228309039)) (node (lf 141302345490641) (lf 140749300744214) (lf 141302345490641) (lf 141302345490641)) (lf 3326247)) (node (node (lf 1400875) (lf 116559910174766) (lf 1400875) (lf 1400875)) (node (lf 1035945575462789314) (lf 107756703186971) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040911047) (lf 1108019656671526944) (lf 16040911047) (lf 16040911047)) (lf 3375457)))) (node (node (node (node (lf 155655) (lf 3482023) (lf 155655) (lf 155655)) (node (lf 97318390243469) (lf 112163071557696) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027399367) (lf 1130538757407031332) (lf 14027399367) (lf 14027399367)) (node (lf 893035) (lf 7305739405685070168100) (lf 893035) (lf 893035))) (node (node (lf 11476770955) (lf 15033983072) (lf 11476770955) (lf 11476770955)) (node (lf 134702322573461) (lf 6420241642551826022428) (lf 134702322573461) (lf 134702322573461)) (node (lf 16309199059) (lf 140754334613612) (lf 16309199059) (lf 16309199059)) (node (lf 69826975031351) (lf 891820490170613828) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7822122132367603810436) (lf 963864889196724268) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12416622745) (lf 7822230230848925761582) (lf 12416622745) (lf 12416622745)) (node (lf 1810643) (lf 7305649324896429572116) (lf 1810643) (lf 1810643)) (node (lf 3187075) (lf 9076734941847163109446) (lf 3187075) (lf 3187075))) (node (node (lf 53330676293661) (lf 105563317338136) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691389105) (lf 1130537656284774412) (lf 106115691389105) (lf 106115691389105)) (node (lf 1990891) (lf 96768163627040) (lf 1990891) (lf 1990891)) (lf 3359035))) (node (node (node (lf 1335443) (lf 3441021) (lf 1335443) (lf 1335443)) (node (lf 11142328842320922066958) (lf 139652204838996) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 59928551661581) (lf 138002669371472) (lf 59928551661581) (lf 59928551661581)) (node (lf 8523735143) (lf 1153030367264423972) (lf 8523735143) (lf 8523735143))) (node (node (lf 112710479093893) (lf 918817891968114712) (lf 112710479093893) (lf 112710479093893)) (node (lf 31339772698647) (lf 7896071240443822080028) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098999269653364932) (lf 792724803277864972) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140204310323415) (lf 1107999869354557520) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10268893319) (lf 1144013269854871604) (lf 10268893319) (lf 10268893319)) (node (lf 1564843) (lf 9371954891426951331886) (lf 1564843) (lf 1564843)) (node (lf 761941) (lf 7305739396888977145876) (lf 761941) (lf 761941)) (node (lf 3162383) (lf 9076861061328427384936) (lf 3162383) (lf 3162383))) (node (node (lf 88255274414894044026257412) (lf 117658213859356) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 680003) (lf 138000521658388) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 882806686598234144) (lf 6778560549) (lf 6778560549)) (lf 3342661))) (node (node (node (lf 13221601413) (lf 10469531676) (lf 13221601413) (lf 13221601413)) (node (lf 106114751783085) (lf 9371720692151699734552) (lf 106114751783085) (lf 106114751783085)) (node (lf 8707800064226900869260) (lf 1130538758749208632) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449976913) (lf 882802295128490022) (lf 7449976913) (lf 7449976913))) (node (node (lf 12013707411) (lf 878307490923020316) (lf 12013707411) (lf 12013707411)) (node (lf 100617327796375) (lf 918834384642424872) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116164807) (lf 6051198666989325418510) (lf 135804116164807) (lf 135804116164807)) (node (lf 140753999134904) (lf 1153029269094957112) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 3825410071) (lf 1008913531800387648) (lf 3825410071) (lf 3825410071)) (node (lf 499741) (lf 7822320307239519846454) (lf 499741) (lf 499741)) (node (lf 8523604055) (lf 1107967979624333334) (lf 8523604055) (lf 8523604055)) (lf 3211553)) (node (node (lf 100617059360903) (lf 105564659515436) (lf 100617059360903) (lf 100617059360903)) (node (lf 125908377247941) (lf 1130512368188047382) (lf 125908377247941) (lf 125908377247941)) (node (lf 7986864231) (lf 1044949469739221024) (lf 7986864231) (lf 7986864231)) (lf 3178841))) (node (node (node (lf 11208351879) (lf 13087801408) (lf 11208351879) (lf 11208351879)) (node (lf 1482805) (lf 7896107267041817853976) (lf 1482805) (lf 1482805)) (node (lf 663629) (lf 140754334302278) (lf 663629) (lf 663629)) (node (lf 2007157) (lf 9002902911963730853926) (lf 2007157) (lf 2007157))) (node (node (lf 99516071190675) (lf 116553870016547) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339772715033) (lf 6715398563727063498796) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510256153) (lf 1153011674090078222) (lf 6510256153) (lf 6510256153)) (node (lf 1720444884026638398) (lf 9002902928456405270596) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 85837127663780156267462668) (lf 1144026468625399884) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953575599) (lf 8265105225299742343240) (lf 12953575599) (lf 12953575599)) (node (lf 140752589668572) (lf 7674737329858134196246) (lf 140752589668572) (lf 140752589668572)) (lf 3391789)) (node (node (lf 15772000427) (lf 100067638165556) (lf 15772000427) (lf 15772000427)) (node (lf 1035945575395639430) (lf 138002668584992) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15503777959) (lf 7231871364596804927524) (lf 15503777959) (lf 15503777959)) (lf 3539297)))) (node (node (node (node (lf 1106053) (lf 3342709) (lf 1106053) (lf 1106053)) (node (lf 130304007577741) (lf 139650862661696) (lf 130304007577741) (lf 130304007577741)) (node (lf 15638077641) (lf 1130511269750145062) (lf 15638077641) (lf 15638077641)) (node (lf 7315497005) (lf 1153022670682914852) (lf 7315497005) (lf 7315497005))) (node (node (lf 909820592747806859) (lf 734172511369134104) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 101716973625493) (lf 7379472334386467536924) (lf 101716973625493) (lf 101716973625493)) (node (lf 8929188018558074372242) (lf 1130538762775740532) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13798732086115580952630) (lf 1107993272284790852) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 7822230220957885309060) (lf 1144008874291871788) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 499755) (lf 7527091332868290822190) (lf 499755) (lf 499755)) (node (lf 1827019) (lf 792724803814735892) (lf 1827019) (lf 1827019)) (node (lf 3285391) (lf 9076861042636729712710) (lf 3285391) (lf 3285391))) (node (node (lf 1297089473536073752) (lf 117657945423896) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 141300197728441) (lf 1130504671069667342) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990819) (lf 1107976775717404704) (lf 1990819) (lf 1990819)) (lf 3350935))) (node (node (node (lf 1409392645) (lf 3359103) (lf 1409392645) (lf 1409392645)) (node (lf 97318524510351) (lf 6420169582758764707864) (lf 97318524510351) (lf 97318524510351)) (node (lf 100344827939107644646129676) (lf 138004682637422) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 909359) (lf 9002947946860493013028) (lf 909359) (lf 909359))) (node (node (lf 918820095354028164) (lf 963853888912908312) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 65424633159703) (lf 9371900838335818137628) (lf 65424633159703) (lf 65424633159703)) (node (lf 9003002017000365523092) (lf 1044931879969292300) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249001717) (lf 1099005864239333480) (lf 17249001717) (lf 17249001717))) (node (node (lf 118207768879239) (lf 954863182198366262) (lf 118207768879239) (lf 118207768879239)) (node (lf 2056363) (lf 7379562419573154644020) (lf 2056363) (lf 2056363)) (node (lf 761885) (lf 8560172037099036901396) (lf 761885) (lf 761885)) (node (lf 3277077) (lf 1153055660864077932) (lf 3277077) (lf 3277077))) (node (node (lf 1026919682631049378) (lf 12080021544) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1728707) (lf 1130517865612050452) (lf 1728707) (lf 1728707)) (node (lf 15638241445) (lf 1107986671322202144) (lf 15638241445) (lf 15638241445)) (lf 3260743))) (node (node (node (lf 1105927) (lf 11544059948) (lf 1105927) (lf 1105927)) (node (lf 105564995961004) (lf 7379481339386699038744) (lf 105564995961004) (lf 105564995961004)) (node (lf 7449747527) (lf 1130531062973005892) (lf 7449747527) (lf 7449747527)) (node (lf 202317522370664) (lf 1062946280223637542) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 945853788350218387) (lf 954852741669879836) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 7010591510958326464662) (lf 954873077803057192) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568553951430) (lf 1107963581577822222) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2089211) (lf 9002902921859335503928) (lf 2089211) (lf 2089211))) (node (node (lf 3825475609) (lf 954873085252239432) (lf 3825475609) (lf 3825475609)) (node (lf 12685058221) (lf 7527172407557188288576) (lf 12685058221) (lf 12685058221)) (node (lf 1843423) (lf 7674584207470803320854) (lf 1843423) (lf 1843423)) (lf 3195173)) (node (node (lf 1035923583015338118) (lf 117659287601196) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8412634141899923931268) (lf 1130534358420930582) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986798631) (lf 1107999865461932064) (lf 7986798631) (lf 7986798631)) (lf 3293529))) (node (node (node (lf 13356032135) (lf 13691543628) (lf 13356032135) (lf 13356032135)) (node (lf 64325255864357) (lf 8265096191712208519192) (lf 64325255864357) (lf 64325255864357)) (node (lf 53331750395977) (lf 1130534362313244752) (lf 53331750395977) (lf 53331750395977)) (node (lf 13724904574675183108148) (lf 9076861025044543668262) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 117110136283283) (lf 123156241842216) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737953443865) (lf 7527082324569524437036) (lf 35737953443865) (lf 35737953443865)) (node (lf 1549291054145634328) (lf 1153022669206519822) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 140204310388927) (lf 9002947964452679057476) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 120958896808084) (lf 1144030864524427348) (lf 120958896808084) (lf 120958896808084)) (node (lf 1564855) (lf 8265105227498765598796) (lf 1564855) (lf 1564855)) (node (lf 942181) (lf 1153051257046138902) (lf 942181) (lf 942181)) (lf 3457327)) (node (node (lf 1417261) (lf 116560312827956) (lf 1417261) (lf 1417261)) (node (lf 57729259987013) (lf 138005219033120) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047028777) (lf 8781397866791225835556) (lf 7047028777) (lf 7047028777)) (lf 3309923)))) (node (node (node (node (lf 1597573) (lf 3309943) (lf 1597573) (lf 1597573)) (node (lf 8707655931444491223180) (lf 123158724870216) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15772262603) (lf 1130533259983028262) (lf 15772262603) (lf 15772262603)) (node (lf 130307833233612) (lf 8781532974780047196196) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 42334217805837) (lf 783715955561054232) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702322458773) (lf 9371729701549977747484) (lf 134702322458773) (lf 134702322458773)) (node (lf 5704818709) (lf 792716007184711692) (lf 5704818709) (lf 5704818709)) (node (lf 17114783975) (lf 1062958375522631750) (lf 17114783975) (lf 17114783975))) (node (node (lf 10256777027746147745798) (lf 864790095440904244) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 516123) (lf 7527136368864564609070) (lf 516123) (lf 516123)) (node (lf 2056395) (lf 882802293920530452) (lf 2056395) (lf 2056395)) (node (lf 3449251) (lf 8707908152260916215888) (lf 3449251) (lf 3449251))) (node (node (lf 1368227) (lf 94568469331996) (lf 1368227) (lf 1368227)) (node (lf 9445602264933595545776) (lf 1130531059349127182) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7852597349) (lf 108863462883360) (lf 7852597349) (lf 7852597349)) (lf 3506497))) (node (node (node (lf 4630683653) (lf 3473791) (lf 4630683653) (lf 4630683653)) (node (lf 131403519221903) (lf 774702701744554008) (lf 131403519221903) (lf 131403519221903)) (node (lf 130306155323589) (lf 17181925552) (lf 130306155323589) (lf 130306155323589)) (node (lf 140203773452463) (lf 8781695104366632828964) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1171471) (lf 1143997876692082712) (lf 1171471) (lf 1171471)) (node (lf 93696104703966975552176150) (lf 963864884028997672) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 7986667603) (lf 1153022669072302092) (lf 7986667603) (lf 7986667603)) (node (lf 17249001657) (lf 140753327489132) (lf 17249001657) (lf 17249001657))) (node (node (lf 12282159239) (lf 1144014371850010678) (lf 12282159239) (lf 12282159239)) (node (lf 4362575917) (lf 8265042163909842763828) (lf 4362575917) (lf 4362575917)) (node (lf 14832804045) (lf 9002947938064399990804) (lf 14832804045) (lf 14832804045)) (lf 3227927)) (node (node (lf 1368103) (lf 13690830888) (lf 1368103) (lf 1368103)) (node (lf 97926090784102505085681668) (lf 1130537656821645332) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443547845) (lf 1044942872669356064) (lf 16443547845) (lf 16443547845)) (lf 3457357))) (node (node (node (lf 2617434119) (lf 13087653934) (lf 2617434119) (lf 2617434119)) (node (lf 3691421747) (lf 7822230218754297856024) (lf 3691421747) (lf 3691421747)) (node (lf 12322920488879407054918) (lf 1130538759554515012) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 7986913395) (lf 8781478932684030279718) (lf 7986913395) (lf 7986913395))) (node (node (lf 46731190542357) (lf 1008895937198424092) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651826838) (lf 954875276826345512) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568553853078) (lf 7231862345302922264590) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 208914994790460) (lf 1153035866164822072) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 12416393365) (lf 1008916280780783688) (lf 12416393365) (lf 12416393365)) (node (lf 1564735) (lf 7896161332227578953792) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 7305658333195195957270) (lf 1843297) (lf 1843297)) (lf 3162407)) (node (node (lf 57727112241189) (lf 100067235512366) (lf 57727112241189) (lf 57727112241189)) (node (lf 5839069255) (lf 137999715434528) (lf 5839069255) (lf 5839069255)) (node (lf 16577798375) (lf 1108015258624950304) (lf 16577798375) (lf 16577798375)) (lf 3440987))) (node (node (node (lf 109961364422788) (lf 14227767363) (lf 109961364422788) (lf 109961364422788)) (node (lf 93091568025198314593337380) (lf 810733698323644444) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709085556937) (lf 1130533264412213352) (lf 123709085556937) (lf 123709085556937)) (node (lf 16443547829) (lf 891813893100847160) (lf 16443547829) (lf 16443547829))) (node (node (lf 99516071190661) (lf 878300894926897196) (lf 99516071190661) (lf 99516071190661)) (node (lf 106115288719541) (lf 7822284272944942678060) (lf 106115288719541) (lf 106115288719541)) (node (lf 778333) (lf 96766955618324) (lf 778333) (lf 778333)) (node (lf 9445881521099197104318) (lf 9076861041537218084932) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 14966513807) (lf 1144031966183538774) (lf 14966513807) (lf 14966513807)) (node (lf 2089151) (lf 1130493675819008012) (lf 2089151) (lf 2089151)) (node (lf 1925349) (lf 882795691481792544) (lf 1925349) (lf 1925349)) (lf 3424565)) (node (node (lf 11068532865973856059428) (lf 105565330604086) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 5436416069) (lf 1130504672546062372) (lf 5436416069) (lf 5436416069)) (node (lf 128108541542600) (lf 891809494249029668) (lf 128108541542600) (lf 128108541542600)) (lf 3211625))))) (node (node (node (node (node (lf 90117) (lf 3375473) (lf 90117) (lf 90117)) (node (lf 97318390292621) (lf 123157516910646) (lf 97318390292621) (lf 97318390292621)) (node (lf 128106595147973) (lf 1130533259848810532) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943787) (lf 1098975077108449316) (lf 16040943787) (lf 16040943787))) (node (node (lf 1138699) (lf 14362894422) (lf 1138699) (lf 1138699)) (node (lf 134702591025331) (lf 954848888546983964) (lf 134702591025331) (lf 134702591025331)) (node (lf 123159329734856) (lf 1130534364192292972) (lf 123159329734856) (lf 123159329734856)) (node (lf 69826975260727) (lf 1098979475960266808) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 117110136348821) (lf 954857689941966892) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416639129) (lf 7822338316140471222316) (lf 12416639129) (lf 12416639129)) (node (lf 680011) (lf 140747420729364) (lf 680011) (lf 680011)) (node (lf 17248821441) (lf 8560226107782356140102) (lf 17248821441) (lf 17248821441))) (node (node (lf 122058542596238) (lf 95667712540696) (lf 122058542596238) (lf 122058542596238)) (node (lf 1441187619047702560) (lf 1130531059214909452) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1990887) (lf 1098968476816801824) (lf 1990887) (lf 1990887)) (lf 3178809))) (node (node (node (lf 1204363) (lf 3375485) (lf 1204363) (lf 1204363)) (node (lf 61026049777679) (lf 139651667968076) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928820162629) (lf 138001058758712) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307430383788) (lf 8781541981979301953572) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 112710479093899) (lf 864774695835664408) (lf 112710479093899) (lf 112710479093899)) (node (lf 9002857884217955877012) (lf 9371765730346996776988) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134705007206597) (lf 7674584201973245181964) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577650871) (lf 1044949474571255888) (lf 16577650871) (lf 16577650871))) (node (node (lf 10268893331) (lf 1008905283517022260) (lf 10268893331) (lf 10268893331)) (node (lf 1548459) (lf 9371864819434403758126) (lf 1548459) (lf 1548459)) (node (lf 794717) (lf 1107982275289464852) (lf 794717) (lf 794717)) (node (lf 3195149) (lf 1153052360450097232) (lf 3195149) (lf 3195149))) (node (node (lf 88255274414894044227608610) (lf 109961632350236) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 565315) (lf 1130493676355878932) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 134152230699040) (lf 7315693605) (lf 7315693605)) (lf 3227973))) (node (node (node (lf 1613957) (lf 13087473688) (lf 1613957) (lf 1613957)) (node (lf 8781505959783715651750) (lf 7084324427007554584600) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130305886822541) (lf 1130533261190987832) (lf 130305886822541) (lf 130305886822541)) (node (lf 139654017630382) (lf 1153052357497307172) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1204243) (lf 810737553593761820) (lf 1204243) (lf 1204243)) (node (lf 101717107859607) (lf 918833285130780712) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426781003847) (lf 9002947933666353479692) (lf 65426781003847) (lf 65426781003847)) (node (lf 17248886969) (lf 7674728341350577111096) (lf 17248886969) (lf 17248886969))) (node (node (lf 31337759301653) (lf 954868679756505152) (lf 31337759301653) (lf 31337759301653)) (node (lf 499765) (lf 9371900851529957670964) (lf 499765) (lf 499765)) (node (lf 794719) (lf 828744798566613014) (lf 794719) (lf 794719)) (lf 3473693)) (node (node (lf 88859811084653856798556166) (lf 95669054717996) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 112713432342661) (lf 138000521674774) (lf 112713432342661) (lf 112713432342661)) (node (lf 7986815079) (lf 1044943972181000224) (lf 7986815079) (lf 7986815079)) (lf 3539279))) (node (node (node (lf 1368199) (lf 13087719478) (lf 1368199) (lf 1368199)) (node (lf 16308953267) (lf 8265006119719660945432) (lf 16308953267) (lf 16308953267)) (node (lf 12322920488879004368910) (lf 1130534361642156102) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 16577880243) (lf 7674737338654227218470) (lf 16577880243) (lf 16577880243))) (node (node (lf 83418980840614172431630340) (lf 109962102112296) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339772813337) (lf 1144030862041055272) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510272537) (lf 8781388847497343172622) (lf 6510272537) (lf 6510272537)) (node (lf 1720444884563640414) (lf 1153055657374416952) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 33537319477261) (lf 963882476215304259) (lf 33537319477261) (lf 33537319477261)) (node (lf 8523341879) (lf 7896161336625625464904) (lf 8523341879) (lf 8523341879)) (node (lf 141302345474257) (lf 7305739397988488773654) (lf 141302345474257) (lf 141302345474257)) (lf 3408169)) (node (node (lf 3154485291) (lf 117659421818926) (lf 3154485291) (lf 3154485291)) (node (lf 963880284776317062) (lf 138001863180320) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040911015) (lf 140753863868448) (lf 16040911015) (lf 16040911015)) (lf 3408225)))) (node (node (node (node (lf 548871) (lf 3195253) (lf 548871) (lf 548871)) (node (lf 130304007577765) (lf 116561118134336) (lf 130304007577765) (lf 130304007577765)) (node (lf 15638012103) (lf 140754334023716) (lf 15638012103) (lf 15638012103)) (node (lf 7315742797) (lf 7674674287159932289060) (lf 7315742797) (lf 7315742797))) (node (node (lf 13624254603) (lf 17046986878) (lf 13624254603) (lf 13624254603)) (node (lf 103916265447589) (lf 6641602571436743295004) (lf 103916265447589) (lf 103916265447589)) (node (lf 14295916691) (lf 1130537662861443182) (lf 14295916691) (lf 14295916691)) (node (lf 13798732086116386390102) (lf 936856486444400708) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 7822230220957885309074) (lf 963864884029186092) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12953526425) (lf 8264952088618760306734) (lf 12953526425) (lf 12953526425)) (node (lf 1810635) (lf 7674584206371291693076) (lf 1810635) (lf 1810635)) (node (lf 3195139) (lf 1153035867104346182) (lf 3195139) (lf 3195139))) (node (node (lf 53330676293657) (lf 109961363914776) (lf 53330676293657) (lf 53330676293657)) (node (lf 141300197744825) (lf 140754333827084) (lf 141300197744825) (lf 141300197744825)) (node (lf 1925315) (lf 828753594659684384) (lf 1925315) (lf 1925315)) (lf 3391803))) (node (node (node (lf 1597587) (lf 3473789) (lf 1597587) (lf 1597587)) (node (lf 11142328850567594852366) (lf 123159664394326) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 100344827939109294114947140) (lf 138004279984232) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 909415) (lf 8560226089090658467876) (lf 909415) (lf 909415))) (node (node (lf 112711552835717) (lf 954852741401444376) (lf 112711552835717) (lf 112711552835717)) (node (lf 65424767508519) (lf 9371810766343270563868) (lf 65424767508519) (lf 65424767508519)) (node (lf 990909030104334484) (lf 7305658327697637818380) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140204310323383) (lf 140751448440912) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 12282175639) (lf 1144021519816441908) (lf 12282175639) (lf 12282175639)) (node (lf 2056383) (lf 7379517383576880857140) (lf 2056383) (lf 2056383)) (node (lf 6241820701) (lf 7674674278363839266836) (lf 6241820701) (lf 6241820701)) (node (lf 3244303) (lf 9076870070726705397868) (lf 3244303) (lf 3244303))) (node (node (lf 99517413499013) (lf 123155772080156) (lf 99517413499013) (lf 99517413499013)) (node (lf 1614019) (lf 1130504671472320532) (lf 1614019) (lf 1614019)) (node (lf 15906709733) (lf 1044936275599491104) (lf 15906709733) (lf 15906709733)) (lf 3162439))) (node (node (node (lf 11074183301) (lf 13087506460) (lf 11074183301) (lf 11074183301)) (node (lf 105564995961004) (lf 6641611576436974796824) (lf 105564995961004) (lf 105564995961004)) (node (lf 8707854109071898132620) (lf 140754334187576) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449944145) (lf 891809494383247398) (lf 7449944145) (lf 7449944145))) (node (node (lf 14161191059) (lf 900827138327379996) (lf 14161191059) (lf 14161191059)) (node (lf 135801968418967) (lf 963870381587218472) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804653068487) (lf 6051207674188580175886) (lf 135804653068487) (lf 135804653068487)) (node (lf 135256306679992) (lf 7674737348549831868472) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 31338296188949) (lf 1144019866924638272) (lf 31338296188949) (lf 31338296188949)) (node (lf 12953559221) (lf 7896107283534492270646) (lf 12953559221) (lf 12953559221)) (node (lf 1040479) (lf 140747554947094) (lf 1040479) (lf 1040479)) (lf 3244321)) (node (node (lf 127005875364007) (lf 109962706092076) (lf 127005875364007) (lf 127005875364007)) (node (lf 117111747289221) (lf 1130517865746268182) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927751) (lf 1062963868517138464) (lf 7449927751) (lf 7449927751)) (lf 3211609))) (node (node (node (lf 13355835527) (lf 13422362691) (lf 13355835527) (lf 13355835527)) (node (lf 64324987412517) (lf 9371846792941266337816) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510223433) (lf 1130531063778312272) (lf 6510223433) (lf 6510223433)) (node (lf 7852679221) (lf 1153030367398641702) (lf 7852679221) (lf 7852679221))) (node (node (lf 117108257235091) (lf 116561319460904) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737953542185) (lf 8264925065921484406828) (lf 35737953542185) (lf 35737953542185)) (node (lf 5704851481) (lf 7305658328797149446158) (lf 5704851481) (lf 5704851481)) (node (lf 14093884494345342271550) (lf 1153030369411907652) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 103914386137229) (lf 963886874261880899) (lf 103914386137229) (lf 103914386137229)) (node (lf 1581247) (lf 9371909869724328706120) (lf 1581247) (lf 1581247)) (node (lf 1153045214564942032) (lf 8560181045397803286550) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3457325)) (node (node (lf 11745452171) (lf 105565196386356) (lf 11745452171) (lf 11745452171)) (node (lf 1646665) (lf 138004279394336) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266164902) (lf 7305658340891777351716) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162467)))) (node (node (node (node (lf 1138821) (lf 3211639) (lf 1138821) (lf 1138821)) (node (lf 130303739076749) (lf 112163608428616) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044949476249747652) (lf 1130512369261789222) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7315497005) (lf 7305793448880598712356) (lf 7315497005) (lf 7315497005))) (node (node (lf 1155085) (lf 89620398538776) (lf 1155085) (lf 1155085)) (node (lf 134702591025317) (lf 9371720694350722990108) (lf 134702591025317) (lf 134702591025317)) (node (lf 1744981) (lf 140754334679156) (lf 1744981) (lf 1744981)) (node (lf 17114783987) (lf 140750643134532) (lf 17114783987) (lf 17114783987))) (node (node (lf 1237015) (lf 1144021519413788718) (lf 1237015) (lf 1237015)) (node (lf 499739) (lf 7822239238048180518958) (lf 499739) (lf 499739)) (node (lf 2056415) (lf 6789149498030877360148) (lf 2056415) (lf 2056415)) (node (lf 3318163) (lf 1153051260267364422) (lf 3318163) (lf 3318163))) (node (node (lf 303139) (lf 123155503644696) (lf 303139) (lf 303139)) (node (lf 141300197728433) (lf 1130511268139532302) (lf 141300197728433) (lf 141300197728433)) (node (lf 8929278100447367282850) (lf 140748628738080) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375425))) (node (node (node (lf 2483134469) (lf 3383707) (lf 2483134469) (lf 2483134469)) (node (lf 131403519221931) (lf 6641530511643681980440) (lf 131403519221931) (lf 131403519221931)) (node (lf 100344827939109294114897932) (lf 138005085290612) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8523735143) (lf 9076734923155465437220) (lf 8523735143) (lf 8523735143))) (node (node (lf 918828891447050372) (lf 1008895936929988632) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93694038668630720082395158) (lf 900814488306286632) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1098999269653250196) (lf 1062946278478807052) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577896681) (lf 140753059053672) (lf 16577896681) (lf 16577896681))) (node (node (lf 118209782161559) (lf 954870335600754742) (lf 118209782161559) (lf 118209782161559)) (node (lf 1126004373065187498) (lf 7822284277342989189172) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 15101305045) (lf 8560181044298291658772) (lf 15101305045) (lf 15101305045)) (node (lf 3293461) (lf 1153055660998295662) (lf 3293461) (lf 3293461))) (node (node (lf 1026915284114751620) (lf 12214255656) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1613893) (lf 1130531059751780372) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 140749836845088) (lf 16443613413) (lf 16443613413)) (lf 3293511))) (node (node (node (lf 1543626759) (lf 11543273516) (lf 1543626759) (lf 1543626759)) (node (lf 12886352046) (lf 7895990173451506008088) (lf 12886352046) (lf 12886352046)) (node (lf 5436399631) (lf 1130533261996294212) (lf 5436399631) (lf 5436399631)) (node (lf 202317522370640) (lf 1098975077242667046) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 1220629) (lf 954870333855924252) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 963880277192015912) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 999917328870719638) (lf 6125057700878335901710) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2056435) (lf 1153030368606601272) (lf 2056435) (lf 2056435))) (node (node (lf 10268893333) (lf 963880277192015907) (lf 10268893333) (lf 10268893333)) (node (lf 12685058205) (lf 7822320312737077985344) (lf 12685058205) (lf 12685058205)) (node (lf 17114587351) (lf 8781388851895389683734) (lf 17114587351) (lf 17114587351)) (lf 3260709)) (node (node (lf 1035927981061849222) (lf 123156845821996) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8412670170696942895236) (lf 1130537656955863062) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6912794663) (lf 140751447654432) (lf 6912794663) (lf 6912794663)) (lf 3342681))) (node (node (node (lf 13490135175) (lf 13690830915) (lf 13490135175) (lf 13490135175)) (node (lf 64325255864341) (lf 9371900836136794882072) (lf 64325255864341) (lf 64325255864341)) (node (lf 5436448841) (lf 1130537660848177232) (lf 5436448841) (lf 5436448841)) (node (lf 16443662549) (lf 1153051258119880742) (lf 16443662549) (lf 16443662549))) (node (node (lf 86321931657349) (lf 123158389325864) (lf 86321931657349) (lf 86321931657349)) (node (lf 11511025036863824265240) (lf 7822230229749414133804) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1549285556453179416) (lf 1153029266276384782) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 9445881521099734106334) (lf 9076734940747651481668) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 120958896808076) (lf 1144030862041055299) (lf 120958896808076) (lf 120958896808076)) (node (lf 17114325175) (lf 9371909876321398472788) (lf 17114325175) (lf 17114325175)) (node (lf 942183) (lf 747687700647411744) (lf 942183) (lf 942183)) (lf 3522863)) (node (node (lf 59926403964941) (lf 117659824472116) (lf 59926403964941) (lf 59926403964941)) (node (lf 5436416071) (lf 17181925408) (lf 5436416071) (lf 5436416071)) (node (lf 13282128667113555558440) (lf 1153012775078117412) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3342691)))) (node (node (node (node (lf 1138823) (lf 3342711) (lf 1138823) (lf 1138823)) (node (lf 8707709976289488486540) (lf 139651399532616) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13758980235) (lf 1130534359494672422) (lf 13758980235) (lf 13758980235)) (node (lf 130307833233580) (lf 1153029267752779812) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 9887797112474035109892) (lf 810737553325326360) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 6936804533563976614036) (lf 7822230220953321111580) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 7852433429) (lf 882782497342226444) (lf 7852433429) (lf 7852433429)) (node (lf 17114783959) (lf 1071965574777389126) (lf 17114783959) (lf 17114783959))) (node (node (lf 10256777044238889312274) (lf 900818886352986164) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 417835) (lf 7822284274044454305838) (lf 417835) (lf 417835)) (node (lf 1126021967398977738) (lf 891809493175287828) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 3482023) (lf 8781713142954398154832) (lf 3482023) (lf 3482023))) (node (node (lf 1400995) (lf 95667980976156) (lf 1400995) (lf 1400995)) (node (lf 1153027620231151800) (lf 1130533258372415502) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258181) (lf 114361021104160) (lf 7047258181) (lf 7047258181)) (lf 3522881))) (node (node (node (lf 4630814725) (lf 3506559) (lf 4630814725) (lf 4630814725)) (node (lf 96218744414351) (lf 900803493189976088) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912724033677) (lf 1130511270958104632) (lf 114912724033677) (lf 114912724033677)) (node (lf 139654017663206) (lf 9003074047650059616292) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1215997189164187654) (lf 89620666974236) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 93696104730989123407757334) (lf 918829986595848232) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6376054855) (lf 8560181039900245147660) (lf 6376054855) (lf 6376054855)) (node (lf 16577798329) (lf 140753461706862) (lf 16577798329) (lf 16577798329))) (node (node (lf 14429642887) (lf 1144021519950659638) (lf 14429642887) (lf 14429642887)) (node (lf 4362575901) (lf 9371846808334429126708) (lf 4362575901) (lf 4362575901)) (node (lf 14832803997) (lf 9076861015148939018260) (lf 14832803997) (lf 14832803997)) (lf 3277079)) (node (node (lf 30239724216359) (lf 14227767336) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681079912863791333380) (lf 1130538756333289492) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547813) (lf 1062957271447273504) (lf 16443547813) (lf 16443547813)) (lf 3490125))) (node (node (node (lf 4764917767) (lf 12080930868) (lf 4764917767) (lf 4764917767)) (node (lf 12282405043) (lf 7379517368183718068248) (lf 12282405043) (lf 12282405043)) (node (lf 12322848423588385046542) (lf 140754334285892) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 16577896691) (lf 1153022670817132582) (lf 16577896691) (lf 16577896691))) (node (node (lf 46732801155093) (lf 1008913529384468508) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653868811560468630) (lf 963882476215304232) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510272597) (lf 7305649321597894688782) (lf 6510272597) (lf 6510272597)) (node (lf 208914994659388) (lf 1153049060304551992) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 101165338640532) (lf 1144024264971190339) (lf 101165338640532) (lf 101165338640532)) (node (lf 4362592311) (lf 8265096213702441074752) (lf 4362592311) (lf 4362592311)) (node (lf 6510338081) (lf 891809493309505558) (lf 6510338081) (lf 6510338081)) (lf 3211559)) (node (node (lf 57728185999399) (lf 105564793733166) (lf 57728185999399) (lf 57728185999399)) (node (lf 98531217821732469624815622) (lf 137999849668640) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257863) (lf 140753326932000) (lf 15638257863) (lf 15638257863)) (lf 3473755))) (node (node (node (lf 13422870660) (lf 14228676692) (lf 13422870660) (lf 13422870660)) (node (lf 93091568025198314593337364) (lf 819740897712603164) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123159329734856) (lf 1130534363923857512) (lf 123159329734856) (lf 123159329734856)) (node (lf 16443416757) (lf 936849889374634040) (lf 16443416757) (lf 16443416757))) (node (node (lf 117108257235077) (lf 819749701120606252) (lf 117108257235077) (lf 117108257235077)) (node (lf 101717107974297) (lf 9371810775139363586092) (lf 101717107974297) (lf 101717107974297)) (node (lf 761931) (lf 828743699054985236) (lf 761931) (lf 761931)) (node (lf 9408965512754617893054) (lf 1153051260133146692) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12751913102) (lf 1144037463741677664) (lf 12751913102) (lf 12751913102)) (node (lf 1581121) (lf 1130494775330652172) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 891802890870751264) (lf 1990885) (lf 1990885)) (lf 3473717)) (node (node (lf 11068532857727317475340) (lf 109963377180726) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 57729796874309) (lf 1130511269615927332) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449976939) (lf 936845490522816548) (lf 7449976939) (lf 7449976939)) (lf 3260777))))) (node (node (node (node (node (lf 155653) (lf 3408241) (lf 155653) (lf 155653)) (node (lf 130304007577771) (lf 139650191573046) (lf 130304007577771) (lf 130304007577771)) (node (lf 13490512069) (lf 1130534359360454692) (lf 13490512069) (lf 13490512069)) (node (lf 9224444023324234301610) (lf 1107982276363206692) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1006739467) (lf 15033720928) (lf 1006739467) (lf 1006739467)) (node (lf 99517816152213) (lf 963856087935942684) (lf 99517816152213) (lf 99517816152213)) (node (lf 5839167571) (lf 1130537662727225452) (lf 5839167571) (lf 5839167571)) (node (lf 65428660084791) (lf 1107986675215024184) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 117110136283269) (lf 954857684640227372) (lf 117110136283269) (lf 117110136283269)) (node (lf 106115288703129) (lf 9371864818334892130348) (lf 106115288703129) (lf 106115288703129)) (node (lf 12765570287955020955674) (lf 792723704303091732) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 141304291655872) (lf 8707800060372300988486) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 35736342732825) (lf 98966247473176) (lf 35736342732825) (lf 35736342732825)) (node (lf 1441187619047669792) (lf 1130533258238197772) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1892547) (lf 1107975676205760544) (lf 1892547) (lf 1892547)) (lf 3211577))) (node (node (node (lf 1335435) (lf 3391869) (lf 1335435) (lf 1335435)) (node (lf 11142112669538808283150) (lf 117661971955796) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 44535388872717) (lf 138001864065092) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 9002902910864219226148) (lf 1957999) (lf 1957999))) (node (node (lf 112711552835723) (lf 900803493190197272) (lf 112711552835723) (lf 112711552835723)) (node (lf 9002857885867424645268) (lf 7527136358968959959068) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 121510330671253) (lf 8781388846397831544844) (lf 121510330671253) (lf 121510330671253)) (node (lf 140204310421719) (lf 1062963873080770640) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 100615582834835) (lf 1008913530995081268) (lf 100615582834835) (lf 100615582834835)) (node (lf 2056381) (lf 9371900848231422787630) (lf 2056381) (lf 2056381)) (node (lf 6510321693) (lf 140749300727828) (lf 6510321693) (lf 6510321693)) (node (lf 3244301) (lf 1153055658985029712) (lf 3244301) (lf 3244301))) (node (node (lf 88255274378863047984037892) (lf 112160655638556) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 581699) (lf 1130494775867523092) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 135251742343200) (lf 7852564549) (lf 7852564549)) (lf 3260741))) (node (node (node (lf 10000375941) (lf 10469269532) (lf 10000375941) (lf 10000375941)) (node (lf 8781505959783715651726) (lf 7379472332187444281368) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707854109071898132676) (lf 1130534360702631992) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1144045712696983726) (lf 1153055656032239652) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1543675923) (lf 878300893853155356) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669479) (lf 954862082686615592) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426780905495) (lf 9076861010750892507148) (lf 65426780905495) (lf 65426780905495)) (node (lf 140753999134952) (lf 8560172056890246201400) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 1677910037) (lf 954870336271843392) (lf 1677910037) (lf 1677910037)) (node (lf 4094009373) (lf 7379562420672666271798) (lf 4094009373) (lf 4094009373)) (node (lf 8523620447) (lf 891795194289324054) (lf 8523620447) (lf 8523620447)) (lf 3490077)) (node (node (lf 88859811120682653817520134) (lf 98967589650476) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125908377215173) (lf 1130504671606538262) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047274567) (lf 1107994367903711264) (lf 7047274567) (lf 7047274567)) (lf 3408215))) (node (node (node (lf 1630343) (lf 12886237248) (lf 1630343) (lf 1630343)) (node (lf 16308920467) (lf 9371810764144247308312) (lf 16308920467) (lf 16308920467)) (node (lf 1712209) (lf 1130537660177088582) (lf 1712209) (lf 1712209)) (node (lf 16309182643) (lf 8560181054193896308774) (lf 16309182643) (lf 16309182643))) (node (node (lf 83418980840616371656237060) (lf 112155286634531) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 35737953558569) (lf 1144031961552699432) (lf 35737953558569) (lf 35737953558569)) (node (lf 5839069209) (lf 9002749776382260445198) (lf 5839069209) (lf 5839069209)) (node (lf 1720444884563640382) (lf 7674737355146901635140) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 85837127663781805736280084) (lf 963882483530252364) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8523341871) (lf 8265096218100487585864) (lf 8523341871) (lf 8523341871)) (node (lf 1153045214564942032) (lf 1153022669743390742) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3457321)) (node (node (lf 11745468587) (lf 123156980039726) (lf 11745468587) (lf 11745468587)) (node (lf 1035937878814244998) (lf 138001997414432) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577781959) (lf 140753998102560) (lf 16577781959) (lf 16577781959)) (lf 3490145)))) (node (node (node (node (lf 155659) (lf 3277173) (lf 155659) (lf 155659)) (node (lf 103915728511117) (lf 117660629778496) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027399365) (lf 138000521805862) (lf 14027399365) (lf 14027399365)) (node (lf 893005) (lf 8707691955289546227748) (lf 893005) (lf 893005))) (node (node (lf 11476787339) (lf 17046683715) (lf 11476787339) (lf 11476787339)) (node (lf 103916265447573) (lf 6715389547731715719196) (lf 103916265447573) (lf 103916265447573)) (node (lf 16309215443) (lf 1130538762373087342) (lf 16309215443) (lf 16309215443)) (node (lf 13798732086116386258998) (lf 1044942877501489220) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 7822230218758660702340) (lf 1008900885470511148) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 864792845495992472) (lf 9371756733043346669614) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 2056413) (lf 8707601874500905631764) (lf 2056413) (lf 2056413)) (node (lf 3219847) (lf 8781695123058330501190) (lf 3219847) (lf 3219847))) (node (node (lf 1297071879269613592) (lf 112160387203096) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 141300197744817) (lf 1130485979371716622) (lf 141300197744817) (lf 141300197744817)) (node (lf 1925283) (lf 1044926379994693664) (lf 1925283) (lf 1925283)) (lf 3473723))) (node (node (node (lf 7158066364012550996100) (lf 3506557) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11142328850567594819598) (lf 139652339056726) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 100344827885064449117683724) (lf 138004548419692) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1040495) (lf 8707800041680603316260) (lf 1040495) (lf 1040495))) (node (node (lf 112711552966797) (lf 954846689523949592) (lf 112711552966797) (lf 112711552966797)) (node (lf 65424767508503) (lf 7822320292945868685340) (lf 65424767508503) (lf 65424767508503)) (node (lf 1098999269653364884) (lf 882802293383659532) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140204310192311) (lf 1062977067220303976) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14429659287) (lf 864791194952532022) (lf 14429659287) (lf 14429659287)) (node (lf 1466539) (lf 7822239241346715402292) (lf 1466539) (lf 1466539)) (node (lf 761933) (lf 8560117993903508357140) (lf 761933) (lf 761933)) (node (lf 3178773) (lf 1153052362329145452) (lf 3178773) (lf 3178773))) (node (node (lf 125906229502117) (lf 139648446742556) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630403) (lf 1130511268542185492) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 1071957873766367264) (lf 16443580645) (lf 16443580645)) (lf 3211591))) (node (node (node (lf 13221666949) (lf 1335336) (lf 13221666949) (lf 13221666949)) (node (lf 105564995961004) (lf 6715398552731947221016) (lf 105564995961004) (lf 105564995961004)) (node (lf 8707854107422429315212) (lf 1130512371275055172) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315726417) (lf 936845490657034278) (lf 7315726417) (lf 7315726417))) (node (node (lf 12013723795) (lf 918820090991370268) (lf 12013723795) (lf 12013723795)) (node (lf 105015642742935) (lf 900825483422728232) (lf 105015642742935) (lf 105015642742935)) (node (lf 122609976533143) (lf 738668406630514702) (lf 122609976533143) (lf 122609976533143)) (node (lf 140753999036600) (lf 8560181064089500958776) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 2214797333) (lf 1144021520621748288) (lf 2214797333) (lf 2214797333)) (node (lf 12953559213) (lf 8265042165009354391606) (lf 12953559213) (lf 12953559213)) (node (lf 15101321431) (lf 792723704437309462) (lf 15101321431) (lf 15101321431)) (lf 3326241)) (node (node (lf 819750800901554310) (lf 112161729380396) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8412670172896167502018) (lf 1130531059885998102) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449927719) (lf 1071971067906097184) (lf 7449927719) (lf 7449927719)) (lf 3227993))) (node (node (node (lf 11208417415) (lf 13423370312) (lf 11208417415) (lf 11208417415)) (node (lf 64324987412501) (lf 7822338305145354944536) (lf 64324987412501) (lf 64324987412501)) (node (lf 663625) (lf 1062963868517138459) (lf 663625) (lf 663625)) (node (lf 7852564533) (lf 8560226090190170095654) (lf 7852564533) (lf 7852564533))) (node (node (lf 99516339626131) (lf 117653516083240) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737953542169) (lf 7084360466799689891884) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510157849) (lf 882802293517877262) (lf 6510157849) (lf 6510157849)) (node (lf 141304358953199) (lf 8560226106682844512324) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 103364630315148) (lf 963886881576763476) (lf 103364630315148) (lf 103364630315148)) (node (lf 17114341567) (lf 8265096220299510841420) (lf 17114341567) (lf 17114341567)) (node (lf 140752589668560) (lf 9076734915458884042774) (lf 140752589668560) (lf 140752589668560)) (lf 3359023)) (node (node (lf 15772016811) (lf 109963242962996) (lf 15772016811) (lf 15772016811)) (node (lf 44535120453701) (lf 138004547862560) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908841) (lf 7674593222366639472676) (lf 1908841) (lf 1908841)) (lf 3195235)))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (node (lf 6936768500368374268044) (lf 116561655005256) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1663051) (lf 1130517866820010022) (lf 1663051) (lf 1663051)) (node (lf 130307900154029) (lf 7674728330355460833316) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 42333143932939) (lf 774708756306296856) (lf 42333143932939) (lf 42333143932939)) (node (lf 134702591025301) (lf 6715398554930970476572) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327135158341) (lf 140754334695542) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880279) (lf 936857585956028486) (lf 16577880279) (lf 16577880279))) (node (node (lf 47832447000599) (lf 819754099167117364) (lf 47832447000599) (lf 47832447000599)) (node (lf 516147) (lf 8264961095818015064110) (lf 516147) (lf 516147)) (node (lf 1728715) (lf 7305658332095684329492) (lf 1728715) (lf 1728715)) (node (lf 3350935) (lf 9076870049835984470086) (lf 3350935) (lf 3350935))) (node (node (lf 319523) (lf 139648178307096) (lf 319523) (lf 319523)) (node (lf 141300197695665) (lf 1130512367651176462) (lf 141300197695665) (lf 141300197695665)) (node (lf 1876069) (lf 101166881374240) (lf 1876069) (lf 1876069)) (lf 3408193))) (node (node (node (lf 4630618117) (lf 3408255) (lf 4630618117) (lf 4630618117)) (node (lf 97318524477583) (lf 7379400274593406222360) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912724082885) (lf 138005219508342) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523735087) (lf 1153035864822644772) (lf 8523735087) (lf 8523735087))) (node (node (lf 918828892453707914) (lf 1008913529116033048) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 93696104730989123407855654) (lf 918828887084204072) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1761367) (lf 7231952416195958210572) (lf 1761367) (lf 1761367)) (node (lf 16577896633) (lf 1071986465498316908) (lf 16577896633) (lf 16577896633))) (node (node (lf 12282159251) (lf 963877534855512118) (lf 12282159251) (lf 12282159251)) (node (lf 1548349) (lf 7822320306140008218676) (lf 1548349) (lf 1548349)) (node (lf 15101305037) (lf 8560226080294565445652) (lf 15101305037) (lf 15101305037)) (lf 3326229)) (node (node (lf 1026919682161262724) (lf 12885426216) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 46734412161093) (lf 1130533258775068692) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676933) (lf 891820483057057824) (lf 15906676933) (lf 15906676933)) (lf 3342663))) (node (node (node (lf 2617368583) (lf 13087637548) (lf 2617368583) (lf 2617368583)) (node (lf 12886352044) (lf 9371729699350954491928) (lf 12886352044) (lf 12886352044)) (node (lf 7449747471) (lf 1130534361507938372) (lf 7449747471) (lf 7449747471)) (node (lf 202317522337872) (lf 140749300875302) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 15944596496403) (lf 963856087936163868) (lf 15944596496403) (lf 15944596496403)) (node (lf 9076653869361651925142) (lf 1008916274136809512) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568553951382) (lf 792723703900438542) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056427) (lf 8560226100085774745656) (lf 2056427) (lf 2056427))) (node (node (lf 101715094462613) (lf 963880277192015939) (lf 101715094462613) (lf 101715094462613)) (node (lf 12684992669) (lf 9371846814931498893376) (lf 12684992669) (lf 12684992669)) (node (lf 1827031) (lf 1153011674626949142) (lf 1827031) (lf 1827031)) (lf 3309861)) (node (node (lf 8486322024707295297670) (lf 139649520484396) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412670172895966150788) (lf 1130538756467507222) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108203214782563847118569510) (lf 1108013059601661984) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3359067))) (node (node (node (lf 13490135173) (lf 13691805772) (lf 13490135173) (lf 13490135173)) (node (lf 64324987297813) (lf 9371909843336049639448) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510223437) (lf 1130538760359821392) (lf 6510223437) (lf 6510223437)) (node (lf 16443662517) (lf 1153055656166457382) (lf 16443662517) (lf 16443662517))) (node (node (lf 99516339658901) (lf 139646432993320) (lf 99516339658901) (lf 99516339658901)) (node (lf 11511056563710617518104) (lf 7084369473998944649260) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1549291054145536024) (lf 9076861011850404134926) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 9445881521099734106302) (lf 1153035866970128452) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 990895282651824268) (lf 1144030866671910996) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1564847) (lf 137998775836694) (lf 1564847) (lf 1564847)) (node (lf 106994141370981130044981282) (lf 96768029392928) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375413)) (node (node (lf 59926403915789) (lf 123157382692916) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874311) (lf 1130494776941264932) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257865) (lf 828759099465728036) (lf 15638257865) (lf 15638257865)) (lf 3424615)))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 1204359) (lf 1204359)) (node (lf 8707709974640019669132) (lf 116561923440716) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15772246155) (lf 1130537658029604902) (lf 15772246155) (lf 15772246155)) (node (lf 1067481769849749676) (lf 7674737337554715590692) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 9887797121270128132100) (lf 810731500307120152) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 9002857885867424759972) (lf 8264952078723155656732) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327135043605) (lf 1107962482066194444) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114783927) (lf 1098987172541661254) (lf 17114783927) (lf 17114783927))) (node (node (lf 84023517546404981246148614) (lf 900827139937992756) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11584834534455200006170) (lf 8265006131814288850990) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1810525) (lf 936845489449074708) (lf 1810525) (lf 1810525)) (node (lf 3514795) (lf 9003074071839315427408) (lf 3514795) (lf 3514795))) (node (node (lf 1466531) (lf 98966515908636) (lf 1466531) (lf 1466531)) (node (lf 1153027620231151792) (lf 1130534357884059662) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7047258149) (lf 127555160834080) (lf 7047258149) (lf 7047258149)) (lf 3547567))) (node (node (node (lf 1155205) (lf 3539327) (lf 1155205) (lf 1155205)) (node (lf 131403384971407) (lf 918817891967893528) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510062301325) (lf 1130512370469748792) (lf 121510062301325) (lf 121510062301325)) (node (lf 1144045712696983726) (lf 9076861023945032040484) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 11745222795) (lf 107212853018652) (lf 11745222795) (lf 11745222795)) (node (lf 93696104730988573316399126) (lf 963865983540641832) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 7986667591) (lf 8560226075896518934540) (lf 7986667591) (lf 7986667591)) (node (lf 17248985321) (lf 140753864360052) (lf 17248985321) (lf 17248985321))) (node (node (lf 14429905047) (lf 900825483422728227) (lf 14429905047) (lf 14429905047)) (node (lf 532541) (lf 7822338320538517733428) (lf 532541) (lf 532541)) (node (lf 14832738461) (lf 1153051256911921172) (lf 14832738461) (lf 14832738461)) (lf 3326231)) (node (node (lf 56628003282983) (lf 14362001448) (lf 56628003282983) (lf 56628003282983)) (node (lf 97926681115941660810297348) (lf 140754333892628) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369543845) (lf 1107993268392067104) (lf 15369543845) (lf 15369543845)) (lf 3359055))) (node (node (node (lf 4765048839) (lf 12080144436) (lf 4765048839) (lf 4765048839)) (node (lf 12148170899) (lf 7527136356769936703512) (lf 12148170899) (lf 12148170899)) (node (lf 12322920481182422974478) (lf 1130517868967493702) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 16443662547) (lf 7305793449980110340134) (lf 16443662547) (lf 16443662547))) (node (node (lf 46732801187861) (lf 1144000075715338268) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515577) (lf 1008918473160097832) (lf 1515577) (lf 1515577)) (node (lf 5839167561) (lf 7674584203072756809742) (lf 5839167561) (lf 5839167561)) (node (lf 208914457788476) (lf 9076861034940148318264) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 237595) (lf 1144024269602144328) (lf 237595) (lf 237595)) (node (lf 4362592303) (lf 9371900858127027437632) (lf 4362592303) (lf 4362592303)) (node (lf 6510223393) (lf 936845489583292438) (lf 6510223393) (lf 6510223393)) (lf 3260711)) (node (node (lf 57728185999397) (lf 109962840309806) (lf 57728185999397) (lf 57728185999397)) (node (lf 127008023060679) (lf 16845766688) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257831) (lf 1108016358136594464) (lf 15638257831) (lf 15638257831)) (lf 3490139))) (node (node (node (lf 109961364422788) (lf 14362001443) (lf 109961364422788) (lf 109961364422788)) (node (lf 93091568025196665124454420) (lf 864776894657396764) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14027423944) (lf 1130537662458789992) (lf 14027423944) (lf 14027423944)) (node (lf 134705544077493) (lf 1044936280431722552) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 117110136316053) (lf 864785690951942188) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416639157) (lf 7527172396562072010796) (lf 12416639157) (lf 12416639157)) (node (lf 761883) (lf 1062930883167911956) (lf 761883) (lf 761883)) (node (lf 17249067233) (lf 9076870048736472842308) (lf 17249067233) (lf 17249067233))) (node (node (lf 14899396750) (lf 85772107743256) (lf 14899396750) (lf 14899396750)) (node (lf 11806208975238779568160) (lf 1130504670935449612) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1876163) (lf 936838887815544864) (lf 1876163) (lf 1876163)) (lf 3359031)) (node (node (lf 11068532865973856059404) (lf 112162400469046) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 7047028805) (lf 1130512369127571492) (lf 7047028805) (lf 7047028805)) (node (lf 16040960235) (lf 1044931881579905060) (lf 16040960235) (lf 16040960235)) (lf 3309929))))) (node (node (node (node (node (lf 90119) (lf 3457393) (lf 90119) (lf 90119)) (node (lf 103915728511141) (lf 109964048269376) (lf 103915728511141) (lf 103915728511141)) (node (lf 128107132035271) (lf 1130537657895387172) (lf 128107132035271) (lf 128107132035271)) (node (lf 1941613) (lf 140749300858916) (lf 1941613) (lf 1941613))) (node (node (lf 9597722763) (lf 15033172035) (lf 9597722763) (lf 9597722763)) (node (lf 134702322573477) (lf 1144000075715117084) (lf 134702322573477) (lf 134702322573477)) (node (lf 14430150867) (lf 1130538762238869612) (lf 14430150867) (lf 14430150867)) (node (lf 69826975162455) (lf 140749837828152) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 6641530511650192507012) (lf 954870334929666092) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12953526453) (lf 7084360467899201519662) (lf 12953526453) (lf 12953526453)) (node (lf 1827037) (lf 6789140490831622602772) (lf 1827037) (lf 1827037)) (node (lf 3162371) (lf 9002947965552190685254) (lf 3162371) (lf 3162371))) (node (node (lf 53328528777241) (lf 100065759117336) (lf 53328528777241) (lf 53328528777241)) (node (lf 1441187618913452064) (lf 1130534357749841932) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 1892515) (lf 140748494503968) (lf 1892515) (lf 1892515)) (lf 3277113))) (node (node (node (lf 1597579) (lf 3416479) (lf 1597579) (lf 1597579)) (node (lf 11142328850567594852390) (lf 123159530176596) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 59928820162573) (lf 138001998282822) (lf 59928820162573) (lf 59928820162573)) (node (lf 909419) (lf 9076689887159191650340) (lf 909419) (lf 909419))) (node (node (lf 95118293049477) (lf 900827138058944536) (lf 95118293049477) (lf 95118293049477)) (node (lf 1499191) (lf 7822284264148849655836) (lf 1499191) (lf 1499191)) (node (lf 134704470204565) (lf 1153011673955860492) (lf 134704470204565) (lf 134704470204565)) (node (lf 140204310421687) (lf 1071971072335528016) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 118207768879251) (lf 1144013272338382900) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564851) (lf 9371909855430677545006) (lf 1564851) (lf 1564851)) (node (lf 6241820749) (lf 7231952420594004721684) (lf 6241820749) (lf 6241820749)) (node (lf 3260685) (lf 1153056758496673872) (lf 3260685) (lf 3260685))) (node (node (lf 88255274414891845003001860) (lf 116558702215196) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 614467) (lf 96766955577364) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 17181311008) (lf 7852564517) (lf 7852564517)) (lf 3293509))) (node (node (node (lf 11074117765) (lf 10940022812) (lf 11074117765) (lf 11074117765)) (node (lf 8781505959233624260750) (lf 7822194189957278826520) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8117504253868195217548) (lf 1130537659237564472) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449976937) (lf 828759099599945766) (lf 7449976937) (lf 7449976937))) (node (node (lf 10134659219) (lf 878301993364799516) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669463) (lf 900819985864507432) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511432038389123694614) (lf 1153051256375050252) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1153056760913526968) (lf 9002893914660080746552) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 2214797335) (lf 963875879145463872) (lf 2214797335) (lf 2214797335)) (node (lf 499757) (lf 7527172402059630149686) (lf 499757) (lf 499757)) (node (lf 778327) (lf 936831191234117654) (lf 778327) (lf 778327)) (lf 3522845)) (node (node (lf 88859811120685952352403462) (lf 100067101294636) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111478853765) (lf 1130511268676403222) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274535) (lf 140750776483872) (lf 7047274535) (lf 7047274535)) (lf 3424599))) (node (node (node (lf 10134610055) (lf 12885450816) (lf 10134610055) (lf 10134610055)) (node (lf 8929043885775664726162) (lf 7822320290746845429784) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510223437) (lf 1130538759688732742) (lf 6510223437) (lf 6510223437)) (node (lf 9224480056519836713138) (lf 8781541983078813581350) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 86321931657363) (lf 112163272884264) (lf 86321931657363) (lf 86321931657363)) (node (lf 35737953558553) (lf 6641611587432091074604) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510256201) (lf 9076536752677232869390) (lf 6510256201) (lf 6510256201)) (node (lf 1720444884563509310) (lf 8560181070686570725444) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 85837127663781805736280076) (lf 1144026463994478659) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12953575607) (lf 9371900862525073948744) (lf 12953575607) (lf 12953575607)) (node (lf 123709958095056) (lf 8560172038198548529174) (lf 123709958095056) (lf 123709958095056)) (lf 3375405)) (node (node (lf 11611234443) (lf 139649654702126) (lf 11611234443) (lf 11611234443)) (node (lf 8486466154191170060422) (lf 114354578259995) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781927) (lf 792724804888477732) (lf 16577781927) (lf 16577781927)) (lf 3514795)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309941) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130304812916909) (lf 123158187999296) (lf 130304812916909) (lf 130304812916909)) (node (lf 15638012101) (lf 1130504672680280102) (lf 15638012101) (lf 15638012101)) (node (lf 892973) (lf 8781478931584518651940) (lf 892973) (lf 892973))) (node (node (lf 13624270987) (lf 17047249022) (lf 13624270987) (lf 13624270987)) (node (lf 134702859493557) (lf 7084324429206577840156) (lf 134702859493557) (lf 134702859493557)) (node (lf 14430134419) (lf 140754334629998) (lf 14430134419) (lf 14430134419)) (node (lf 13798700558169410289718) (lf 1071964475265761348) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 7822230220957683957892) (lf 1008913530458210348) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 516157) (lf 7084369475098456277038) (lf 516157) (lf 516157)) (node (lf 1827027) (lf 8781388850795878055956) (lf 1827027) (lf 1827027)) (node (lf 3260675) (lf 9003056051943247773766) (lf 3260675) (lf 3260675))) (node (node (lf 1297089471455658008) (lf 116558433779736) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 106115557171377) (lf 1130493675953225742) (lf 106115557171377) (lf 106115557171377)) (node (lf 1990851) (lf 1098969576328445984) (lf 1990851) (lf 1990851)) (lf 3522875))) (node (node (node (lf 1089541) (lf 3539325) (lf 1089541) (lf 1089541)) (node (lf 97318524510375) (lf 139653010145376) (lf 97318524510375) (lf 97318524510375)) (node (lf 100344827939109294114947084) (lf 130853695766555) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8523735087) (lf 8781587017975575740452) (lf 8523735087) (lf 8523735087))) (node (node (lf 774704907278172292) (lf 963859940656201752) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 65424633258023) (lf 7822338307344378200092) (lf 65424633258023) (lf 65424633258023)) (node (lf 1098995421161226388) (lf 891809492638416908) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9372058511608756486326) (lf 1071984266475061352) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 100615582834823) (lf 900819985864613942) (lf 100615582834823) (lf 100615582834823)) (node (lf 2056371) (lf 8264961099116549947444) (lf 2056371) (lf 2056371)) (node (lf 6241755165) (lf 1153022669609173012) (lf 6241755165) (lf 6241755165)) (node (lf 3195157) (lf 9076897092324469669996) (lf 3195157) (lf 3195157))) (node (node (lf 810742502000967812) (lf 11543085096) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1663171) (lf 1130512368053829652) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 1098979471933243424) (lf 15638241477) (lf 15638241477)) (lf 3227975))) (node (node (node (lf 13221798021) (lf 1597480) (lf 13221798021) (lf 13221798021)) (node (lf 11879694508) (lf 7084333434206809341976) (lf 11879694508) (lf 11879694508)) (node (lf 8707854109071898083468) (lf 1130517868833275972) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1657385143260479568) (lf 1044931881714122790) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 14161207443) (lf 918841536836894748) (lf 14161207443) (lf 14161207443)) (node (lf 135801968320663) (lf 918844280247222312) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116066455) (lf 96766552965134) (lf 135804116066455) (lf 135804116066455)) (node (lf 140753864818872) (lf 8707755016679445807160) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 3825410069) (lf 918844288233209928) (lf 3825410069) (lf 3825410069)) (node (lf 12953559197) (lf 9371846809433940754486) (lf 12953559197) (lf 12953559197)) (node (lf 17114603743) (lf 7305649325995941199894) (lf 17114603743) (lf 17114603743)) (lf 3178789)) (node (node (lf 1035927981531652258) (lf 116559775957036) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7822338331541218279556) (lf 1130533258909286422) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7986798663) (lf 1098992666072973344) (lf 7986798663) (lf 7986798663)) (lf 3277145))) (node (node (node (lf 13355901063) (lf 13690830883) (lf 13355901063) (lf 13355901063)) (node (lf 31339638464533) (lf 8265060162915189489688) (lf 31339638464533) (lf 31339638464533)) (node (lf 794705) (lf 1130533262801600592) (lf 794705) (lf 794705)) (node (lf 7852433461) (lf 8707908129171172032550) (lf 7852433461) (lf 7852433461))) (node (node (lf 117108525670547) (lf 117660831105064) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339638497305) (lf 7379508371979579588652) (lf 31339638497305) (lf 31339638497305)) (node (lf 1549291054145634376) (lf 7305739393590442262542) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 140204310388959) (lf 8707800059272789360708) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 120956816359564) (lf 1008922877850550356) (lf 120956816359564) (lf 120956816359564)) (node (lf 12819292335) (lf 9371900864724097204300) (lf 12819292335) (lf 12819292335)) (node (lf 140752589652176) (lf 9076861016248450646038) (lf 140752589652176) (lf 140752589652176)) (lf 3408175)) (node (node (lf 8633859947400709554314) (lf 112162266251316) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 4899528773) (lf 138004682096672) (lf 4899528773) (lf 4899528773)) (node (lf 7047274537) (lf 8707610890496253411364) (lf 7047274537) (lf 7047274537)) (lf 3260771)))) (node (node (node (node (lf 1335429) (lf 3277175) (lf 1335429) (lf 1335429)) (node (lf 8707709976289488486564) (lf 117661166649416) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 630859) (lf 1130531060959739942) (lf 630859) (lf 630859)) (node (lf 130307497500845) (lf 8560172045895129923620) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 42334217674763) (lf 774702703288090648) (lf 42334217674763) (lf 42334217674763)) (node (lf 103915996881045) (lf 7084333436405832597532) (lf 103915996881045) (lf 103915996881045)) (node (lf 7852433477) (lf 6051171644292049518604) (lf 7852433477) (lf 7852433477)) (node (lf 16577880247) (lf 1044943977013116998) (lf 16577880247) (lf 16577880247))) (node (node (lf 10256632912558071889926) (lf 878301994975412276) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 516139) (lf 9371765740242601426990) (lf 516139) (lf 516139)) (node (lf 2056403) (lf 828759098391986196) (lf 2056403) (lf 2056403)) (node (lf 3416479) (lf 1153055658313941062) (lf 3416479) (lf 3416479))) (node (node (lf 1351843) (lf 10469310492) (lf 1351843) (lf 1351843)) (node (lf 869299194305118384) (lf 1130517865209397262) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7315726437) (lf 107763951239200) (lf 7315726437) (lf 7315726437)) (lf 3473729))) (node (node (node (lf 2483200005) (lf 3441023) (lf 2483200005) (lf 2483200005)) (node (lf 131403519221927) (lf 9371648634557661675544) (lf 131403519221927) (lf 131403519221927)) (node (lf 112713566560397) (lf 17181311003) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203773485231) (lf 8707908128071660404772) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 918828892453707908) (lf 1144003925751349272) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 93696104730989123407855638) (lf 954857684640038952) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5839151175) (lf 7305739392490930634764) (lf 5839151175) (lf 5839151175)) (node (lf 17249001705) (lf 1108015262517346412) (lf 17249001705) (lf 17249001705))) (node (node (lf 14429642899) (lf 1008913531129298998) (lf 14429642899) (lf 14429642899)) (node (lf 4362575925) (lf 7896107282434980642868) (lf 4362575925) (lf 4362575925)) (node (lf 15101304989) (lf 8781587009179482718228) (lf 15101304989) (lf 15101304989)) (lf 3162391)) (node (node (lf 8412526040113556504708) (lf 13422362664) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115943860034904130) (lf 1130534358286712852) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15906676901) (lf 936856480001851424) (lf 15906676901) (lf 15906676901)) (lf 3391821))) (node (node (node (lf 4764852231) (lf 11678277678) (lf 4764852231) (lf 4764852231)) (node (lf 1466419) (lf 7379508360984463310872) (lf 1466419) (lf 1466419)) (node (lf 7449665551) (lf 1130537660042870852) (lf 7449665551) (lf 7449665551)) (node (lf 1990771) (lf 7305739406784581795878) (lf 1990771) (lf 1990771))) (node (node (lf 29139004497941) (lf 963877533110681628) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076626847213796245654) (lf 1144024264971190312) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108003719927611542) (lf 6789140487533087719438) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 208914994790492) (lf 8707800052675719594040) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 12416393367) (lf 963880284506996808) (lf 12416393367) (lf 12416393367)) (node (lf 864795044384964764) (lf 9371864829330008408128) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 2089183) (lf 792724803948953622) (lf 2089183) (lf 2089183)) (lf 3326245)) (node (node (lf 31338833174565) (lf 98967723868206) (lf 31338833174565) (lf 31338833174565)) (node (lf 1630279) (lf 140754333909014) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 140753058463776) (lf 16040927463) (lf 16040927463)) (lf 3391835))) (node (node (node (lf 10201645188) (lf 14228414548) (lf 10201645188) (lf 10201645188)) (node (lf 93089501971846011145191444) (lf 783712100156768284) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6510223433) (lf 140754334384208) (lf 6510223433) (lf 6510223433)) (node (lf 16443547861) (lf 882806693846089784) (lf 16443547861) (lf 16443547861))) (node (node (lf 117108525703317) (lf 139651063988264) (lf 117108525703317) (lf 117108525703317)) (node (lf 11511056563710483300376) (lf 7822239236948668891180) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1549291054011318296) (lf 675621310113693716) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 9445881521099733975230) (lf 8707908145663846449220) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12819030159) (lf 1144031961552699459) (lf 12819030159) (lf 12819030159)) (node (lf 17114325167) (lf 1130484879725854732) (lf 17114325167) (lf 17114325167)) (node (lf 1892581) (lf 828752495148040224) (lf 1892581) (lf 1892581)) (lf 3391797)) (node (node (lf 11068316684945203691532) (lf 139650057355316) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 7047028807) (lf 138000521789476) (lf 7047028807) (lf 7047028807)) (node (lf 15638241481) (lf 882802294994272292) (lf 15638241481) (lf 15638241481)) (lf 3178857)))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (node (lf 8707709976289488437388) (lf 117661435084876) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1053954476615417994) (lf 1130538757541249062) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 130307833036972) (lf 8560181053094384680996) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 81000834017453136196747268) (lf 819744752580083736) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 9002857885867424759956) (lf 7084369465202851627036) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704470319301) (lf 792723703766220812) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577781975) (lf 1107994371796418630) (lf 16577781975) (lf 16577781975))) (node (node (lf 10256777044238889312262) (lf 954862087988478004) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1564861) (lf 9371810776238875213870) (lf 1564861) (lf 1564861)) (node (lf 6510321749) (lf 1044931880506163220) (lf 6510321749) (lf 6510321749)) (node (lf 3547567) (lf 9076861048134287851600) (lf 3547567) (lf 3547567))) (node (node (lf 1351717) (lf 100066027552796) (lf 1351717) (lf 1351717)) (node (lf 1153027620231119024) (lf 140754333843470) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7852630117) (lf 129754184122400) (lf 7852630117) (lf 7852630117)) (lf 3178821))) (node (node (node (lf 1220741) (lf 10939990040) (lf 1220741) (lf 1220741)) (node (lf 131403384938639) (lf 954846689523728408) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306960629957) (lf 1130517868027969592) (lf 130306960629957) (lf 130306960629957)) (node (lf 131407344877742) (lf 1153051257985663012) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 11745222791) (lf 774708756574732316) (lf 11745222791) (lf 11745222791)) (node (lf 101717107957911) (lf 819754091852234792) (lf 101717107957911) (lf 101717107957911)) (node (lf 5839052823) (lf 8707800028486463782924) (lf 5839052823) (lf 5839052823)) (node (lf 17248985273) (lf 140753998577782) (lf 17248985273) (lf 17248985273))) (node (node (lf 7896026202252887867526) (lf 900825483422752832) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4094074925) (lf 7896161325630509187124) (lf 4094074925) (lf 4094074925)) (node (lf 1826911) (lf 1153052356423565332) (lf 1826911) (lf 1826911)) (lf 3375389)) (node (node (lf 56628540153895) (lf 15033172008) (lf 56628540153895) (lf 56628540153895)) (node (lf 97926681115943859833552900) (lf 1130493676490096662) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892455) (lf 140750642249760) (lf 1892455) (lf 1892455)) (lf 3408207))) (node (node (node (lf 1171591) (lf 12215148598) (lf 1171591) (lf 1171591)) (node (lf 16308936883) (lf 7822284261949826400280) (lf 16308936883) (lf 16308936883)) (node (lf 12322920488879407054862) (lf 1130531063107223622) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 16443662515) (lf 8560172046994641551398) (lf 16443662515) (lf 16443662515))) (node (node (lf 83418980732527781374738436) (lf 1144021518205829148) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35737953558581) (lf 1144026463994478632) (lf 35737953558581) (lf 35737953558581)) (node (lf 5839167513) (lf 8560027918612425900046) (lf 5839167513) (lf 5839167513)) (node (lf 1711431637323710524) (lf 1153051259327840312) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1286173) (lf 954875276826345539) (lf 1286173) (lf 1286173)) (node (lf 8523358271) (lf 8265105220901695832128) (lf 8523358271) (lf 8523358271)) (node (lf 12986944728738600452128) (lf 1107982275423682582) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3309863)) (node (node (lf 1333122668064743460) (lf 112161863598126) (lf 1333122668064743460) (lf 1333122668064743460)) (node (lf 118210990497927) (lf 138001057775648) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577847527) (lf 140753461166112) (lf 16577847527) (lf 16577847527)) (lf 3318163))) (node (node (node (lf 13423018118) (lf 14362632278) (lf 13423018118) (lf 13423018118)) (node (lf 101716973740197) (lf 900805692213231644) (lf 101716973740197) (lf 101716973740197)) (node (lf 15034097868) (lf 1130538761970434152) (lf 15034097868) (lf 15034097868)) (node (lf 1103514964915290292) (lf 1062950678941237304) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 99516339626117) (lf 900827139401121836) (lf 99516339626117) (lf 99516339626117)) (node (lf 106115288719513) (lf 8265042159511796252716) (lf 106115288719513) (lf 106115288719513)) (node (lf 778315) (lf 1098959680723746836) (lf 778315) (lf 778315)) (node (lf 17249067201) (lf 1153052359644790852) (lf 17249067201) (lf 17249067201))) (node (node (lf 14899724438) (lf 10200875032) (lf 14899724438) (lf 14899724438)) (node (lf 1441187619047702584) (lf 1130512367516958732) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876131) (lf 1044925280483049504) (lf 1876131) (lf 1876131)) (lf 3424567)) (node (node (lf 11068532865973856010252) (lf 116560447045686) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 7047094345) (lf 1130517866685792292) (lf 7047094345) (lf 7047094345)) (node (lf 15906726059) (lf 1062946280089419812) (lf 15906726059) (lf 15906726059)) (lf 3342697))))))
set_option maxRecDepth 524288 in
private def p31926 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43162de81b6a18707d457944a18942146a860c087015d42fe3169048a17b0c7c85dc551030142e629b908ea16f183c7a850b586de0b42851c5b50886188a7adcf5b04551da68518768a16716d47d541a5832600cc0fa81a4a163031c08650af810e0302856c087016542ae3168ebaa153060406380870059429e2898332a14b3a9475386471d45428e41388349eef3ddc28d509181de42420eac5e703a94286381856ca13f18c4824509d8c5e412284dc0c103ce021c10e456f875615ba84cc36b072d15be299853507a915b62b785070ad91e3e41e831d0f3a1e3a84bc55509a1425615b9093906e1dfe40e877ea12314ec0b8508f8aa2159a846c0870161422e3d6880b9042202a844c281020d421e0cd81e70059421615581c4a1070da41cb5081803e164a83fc3a500ba0f6a83ec753101b2004406507b84b60cca83cc1990bc6164a83bc6430fed41d6623826f177141ce02183d28cc3164c36986610a3541c60c98fbb035141be1ae837e8db30cf436c46d78a461b5a1ddc3a3077541b640f87aaa0d735d46ce81d91b1141a61558ac6a0cf064c0d2506580c201e2831c161132d41861a186d88cbb1b4c32e505f8746166c1fd83baa0bb053424c8a708cbb197428d505b84de167401b81a6a0b3166c1fe85f2a0af0bcc3ac881f0f0541560638108a0a705fc1bc83750c8102de2ab83790df102d605a8013016d3d761b88f5ca0a314e41e08446a09f0db436886930dfe1bda814c35d205141361a386130db9412e2af8383208f1f943f387988867153c823442d885a13ec21950498a5a18347a850478da21c04822c36d0df1410e0ae849b02c9410623781118c5a3c8a085c10b002a04421d0c00d000a109404d439f832e01042dd8293036902061d0831f073d01fe040801100fd1c36030807e8e17003c386870a883f180420f503d80de40f281fc55f0dd23ffe7a687e09f1f09247c7400b801600047ff503d875a133c2f283e8a0770ddc37d50398b6217e281bc59d034940d60cc81d0a06306648185033833217a40e850318586074a399c3730de91c4e38987328947127c251851aa05f06642ee81d0a05b1a3c2b885f2a05719ec3655029867a0e0a3c2c7510f091f3e40f87f68e231c443e784f2a02b0024000901505e5409e063813ea04b0ce47a046fb8da21bea3c3c8010f0d408e0cc81cca043082c30e501f83323f1280ec4f52037156423f50198756065c027802ca02f121c28d501581c61cbc3c2443f8b6a10fc1ea500fa01e17ca7d9c00900023eca397c8210e5d404e389880ea0232e7428d500f8ea21fe2806c5bd009e0f42805c7df0f4d3ece0718fb309e540263e5875190421d42803c407200b176c7fa475781920cca38ac7150ead400e3e980df0e6b1c5439a5001812200b27ffc4f31f6a0ef27fec7fb1ff720043e74ff98a360c940ba4ff7875a0f8a7fac3ad07c93fae1d68fea9fe70a1c2dd865f0cfd3d662a2862d08c21ba43e0cf590f813fc62fe863a9fdf1ef44114fed8da207542f185e70df53fae2f483e49fd3179c0e94fe78332075274dc6471d353f9623c85669fc714dc3a24fe186aa0e1a7efc10101de00b27eec0eb01f600b21c3c53b070d3f6e29c84aa9fb30eb41f44fd79f82157a7eac3ad0bd20fa27e9c1990bd207527e8c34d07353f3e24384b09f9b1e8c392c8150e491ef641987bc9f971e94398c8010e613f2629a84469f673ecc3974fc790421e827e2c5e903a51c6e38d87c09f87209c3b44fc19e9e1f8a38cc7190f8d3efe29e8fbd869e05ca7ddc7a70fbe1d527dcc34d1f0d3ede2798fb58f423ece41087ca9e7b14f479e4f438aea3d0c3cf46f58da21bd27d8c00b0002166c1dd85f31f5f1e8441087f89f5b3e847d5c5fd0c35200e40186529f531de440e88289f4f177c31d4fa583ca090a7d1c5830b1218ea7d0c5770af218ea7cfc71d10593e7604986071f0d3e6e3168f9110631954401c8311066200a7ccc62d1f293e5e08283cb09653e567b6860f1056194c403c71b100d3db61a28f6c9f273d344114f918a9618b43714f8f869a0e5a7a2c3051e893e3605481729f17066c0ce83329f13152c1af862d1f073e0c1c04f8783ca086a7c2c0b903013e0e79f86e89e8318b47a04f818eb2207c3cf4f6186b63d827bfc71707013df63ca8741904e1d027bdc71706fd3de605f81809eef033c0bf4777904e1dda7bac3af0762146a7b9c0ab035608727b8c0d30cd212b27b7c60f03f93db6298860f0db93d1e12d882583ca0d44199472182ba14c40b247179e9e1e5227cc3470c1e194c40188050e421c5c3de88250dba13e47a34f6b86a63da607a81709ecf094c10d4f65931606144d14f6382e605bc1a9810c9ec3096415b4f5f8a621b6a7aec12b02fd1fae2dc83d28c87207c3ac46418c821604321479b907a0dfc38fc71f0f351dce38f87728e131c243f585749eb73d5c3744f59901220e27abc8390ee320243b8476d90661db27aac0c700593d4e24384ac9ea3194c36e88051e9f209c4124f4d906620c27a5c09304353d2641888390e421c6c41187c10dba3d1e27d845e9e8b0d2c1cb4f43903e1faa7a0c35f0a961ba41c18f3f906220cc3c94f3d815a1d161aa81728e3b1c743a24f3b88de3ce62a1855e870f03dc0b84385870e0c3c1c24f3782ba149419d818902c93cd6173835b0709) (ReplayFast.packedGroup 6 0x207c3fb905922d243f470a8e311c5a0eac85184a7087e3d8c82a46ef832a0e943ac87ab038a0f6c1538657896a04fa322cded00c612cc0a142cd82c2026a0a1ce1d0286342c1668e3308871ae471a42cd9c560fdc25e910f0f56207c3e484f3093645b2164c5532075050e70e81431bda38ac70581db1a160b2471882a104e626c2164ce2b07ee076c88690c91c65050e70e8e2b1c160fdc68585c5074a066403181431aa2031425f90eb07b638cc3d885e72315050e03181991c3a050c71583f71a1617145ff8fe91bf638cc25e910f0f661eac3ef881f10321f2427984930936126471a8e311c2a16e41d5804307aa191415382cd05920494347802d0cae110c129824f0726421c199444388360eac0cc81cb046e08bc11a85930122110c30246459bf6018c0cc91131c39050e7058d0b1c5617148c18ded03b619146a884bf0285191671583f71c16460c6f681db221a38cc322881f0fee45a4865464580c2065471585c5074a1d643d581c503860f6c1538221096a04fc011864501823372322c0b908ae38bc3778644a313177c2fe8592a30738ac1fb8d0b0b8a0e940cc8063230638cc2f391891aa212fc1ed87b12317200439d9155054e074a8c4cd0b230638cc8c3c0631fd1461601c90591f5e43b28c1ce2b07ee12f488787ab103e1f2427984991c2a010c8c0c06300ed40fe2a2903ea2ff076c8429077a0ee17ca8bec07722f7004c0604fe983320b3c7f450eb874a43aa385c70b0f5945e608f91790e7945368a6811ca2f31e44316881b0d1945de153811e858b066416285e7039d188e29e8622a23b066488e50ed8746166c8765175897a2b4a8b9cf7d06f91f661d287d8a02b2ffc249901504e6128c71851718cba146c0678490a147084485144a5846a42ba250c4a509410ef61d183bca2df06540e25131832a171c89842058bfe0812889d113039907560368199059e0752889c235046e444a816c5c7032a07143b087910ffe206c816516d9c621afc71a47d9897e0f6a3e3c5050f8e20743ec516b8116146a8b4c599219944762f3911ca2cf17f430c5155818a051408e44cb82b24552264c4cb099145961d6806f099e0f9a8b1c0590285442e29c84aca1f3176c8b04e2ba1f238ac2ed910b07d645861d6806507c9457e2eb85f8a1f338748af805f19ba38ac87c8e1d22160fac71583ef1c2a16bc2fc515f9c3a442c1f583ef1c2a4576021807aa1f3175c87c515b8b4a12743384729903e1ca288ac54f0ad51e2641987890639442e88580652229452e0628145093200e407151159c56442c88a8e1d074a0144705806100c635446f682a90ba605248a551598b1218fa875c4c5055a43aa8abc36b02f5455601f8078a21738ac8859153875a176c20583e4a2a306647e2512f8d460b5a88fc15300f9442e7159115221512ce01f8076895f12bc28484b28ae3126401c84f30f961f4441087df0f4220641de85710d1d442e8858e1ca21b0174897510b9c16442c6f6910d0ba6017425e82ab223e443a885c1990bba07448858dfaa23f1ecc3ef88190d1e196488f514f818a126408e84f3229b1cf43c887d2a29712fc1ed87b110021cec08f51498d46135a8a3cd0b228b05346be46f1828e35f206fc035018a12640b080de8ddf1bc43778180a2870eac1e95141a2020f6a3d7c72b0f5d44fe29d816ea27b15e431f513b8a2a14442685139869e05b289bc36705a20c841cb51358072126406283bd023a44ce3cf8737903e1cda898c2a90389449e1d58049224d0a061468281066544be8879101210b0654842511985560aa488c8e32a25b1e8424c88210f9613da7a1c5fb1e8544ae11a902ea25308840605101a2021eca893c44307a1110622084370a351326264851a840b08c4102808d03dd100e20185f8a24b12d41f451238332074a809d0130f4d448635183e8a23f38c435e8e34a10b1744842511d858a074a88dc5fd0c7d409e0aa9026a233133c6a851178dda190288ac6c31c691a460f683328d1b1a442b9868ca217442c11a91139c5e115c66e5111832a174c0e250318bba40c2886d10d1c65443e1d285cf097a0f6a886c6b71c69442e11b902ea2130de42ab817ea20f0ac435c8e32a0af415c87251058b8e0aa4872907721f9440e1068203066544063ef875ea1ff144422250fd8b2e17ca322c5df0d5e162432250fba0da1fda87cc4571c5d43de0ca85c70ae941ce1d185a5092e0ef226cc3ad080a41ca26bc4d70a1e136287ac0711fd543ce24384d4a1e3196c2dc8592a1db12641de50eba1d643b408e47eb87561faa877c2b121c904661d283db023243b686f87b0a1d7173c26283da85b3179403283e685af0b5c19382d8a1d300f485650e780a6046282dc19320b543960ca90e28e57205439550e38b8e01640e243e1875a0f820a1c195018a050c15481c5023a43863ae90df90021cea152c06b07c90a8615283210541437629990db8a9a159a7e2c0711f894366096855509a9204e07b853b09591fb623c90d28d1715d434587ed1042204a86bc33d068e2bb26a1c03d00ee006c05947338d3a1cca67dc197008e06ba67bcd4319f6052467b4d43829e05146a150d5818e041a869c5330acd188e01180a31ec5187e31185790c3d43460fe90cf90561dae404876aa19b17142f950cb9c6a1ac471850c98d6238d2863c1e30455)) (q (ReplayFast.packedGroup 6 0x6647f647ff868e3dba3fac06900f51fce01e80768fe3017c03b47ef87ee45a23f3c3ab21e11f9606490888fbf064c81b47dd8a723e5a0b2c15d02c91f6e29e8f8c8347064c0d141a9832606a20d3c193034d059e0ae816682d305740b443b787460eda1dcc3a307710efe1d183be8faf0b7c7b041c7832a071a0e0c19503810f6e1d283da838706540e147d586ea3de23cec3fd21951d1e3ce87468f1b1f9c3c647bb8fce1f923c8c7e70f751d363c8874c8fa31f7c3e847b38fbe1eca3dcc8090f711d9640487648bab20742ea4779903a1de23c5c8270f151c3e413870e8f6f209c3db47a190661e823bec8330ef91eae40088168e9720543a5472390421c8a383c81f0e0d17563fa85d48aeb1fcc2ba47a78fde15d2282c7db0a091e863ea85048f1b1f74282478b8fae141218ec78d06391c3e3c5831c801f1c3c00747078e0e003a3c1c5890c351d8602e9110854b0eb4152475f832e43120d2c5a30349107e1d7841e8eb3077482d473d86d23e3a39dc6d12089199e369866683df066c0f746f38da21bca37bc6d10ded1be636886f8839f06640e741b7832e06da0dac197036906c60cb81b08367065c0d943cf87560f3a1eac3ab07a9181636a860487cf0eb41f34267833a099a248c3b1092106be0cb81ae8de30d247af43d187560f421e6c3ab07991a362f291648d0b01b4818462780d244aa05bc6d1016d15c60388fd2899b0eac80643d387560fdc88881c50ec216543c883d30fa6124c27b420580ae017466941d3865a0ca416941d1805a16140e84143899a08140e98061028638ac2f680770086104a266c1430e1a074a1f2c48709a1050e1028e1d028601746f681d300ae3374030873b039b066409581cc843f048c016420583a608140a08061228a1cf2102c20503a601847f58205043e189c70543e380c2010c03b421f83a608140308e2b1bda171c0ed85710d0a37b410283ad03a601841f191191c56076c10f81d302a6342c10283ad00c20f8c09383e50aee161c266804309b20f44016841b20291a166f68205075a074c03083e3223238ac0ed83e50aee12d481e8e33210a40b43b0875907fa1e4440f8e150fa6206c3c184d90d1a0bd424986e106f613c471a86578ab21c12313c1d302ae0184715807d0996010c01e8d0b1c2a328c24c8d7d07fa0584533913f146915c603c8043007e3854685844387fa461210fce1507fa087a1f4c1570e19081610281d3057f018401f820f82a601da102c2051bda17a471584051c2a0fac1d681d300c2342c24c90cb0f4220843e590ea840b101470a83eb040a00fc0e9821f0f5508160e9903d1c6638ac2e381950c4e101470a83a307d60eb40308bff1a16432c8c285710f4e076c25a87df1c1637ec1f4875f0b0e178471786471c5a195c0e3805519ba110c10282c1057e083c19946578442195a0e2c5c7032a41dc0e2465787d638ac2028e150b8e342c8c28dfb03b6382c221830104a5189e153862722a237b2313c3eb080a385410f86271a1620640e9462783a640f471983eb080a3854715859b07460eb4030849921961e9c3d087df10421fc43e584f3096a1a141f490f70bc2189c7174443843e38ac0e980610932432c3d088210f9601dc27980150cad087e71585c703a6054c0ab8d0b1c16076c8c241d383a6354410f80530886337216cc063033208d40e8421f85b243b40e9421984320c8c10f42d99aa20b640298cdd03a6110e0cc806300b638742f4873b03a10b666a886f11aa2074c7188e33098206640a18fc5054e018c22182d907d6101470a914f0e7b12cc685473b846a37ea221c1d30332050c7e282a700c617a47188e331aa2130471581591a16439470a84051fe9074e6a886f10ffe35446f680591c56171c0ca84431c66130408f873b0e7a20043c8875d1036071c0e9868c8fff35446f682b11c66110e22187fea1c741cc7da84f6a1c301640ca915521c2438a16cc14305b2019471584cb00fa342c0218e1521cb0e8c2cd83fd22691ffe6a88ded00b2050c7158e0b0ffe076c15483eb21ca1d74400873b0292047c16cc3ad05b11ffe6a88143075a38ac705814921da37b40ca85c703b60aa487187610f221f4c3ff90590be638542ca840509b2124c27982d9896a130416c8e32a1db37ec0cc81430bd201940e882371c5e3f141538d511c1605248768e33098245e2876c199028617a403290ed1f89083e71586471c5a38d4107839304a943b61d69120a1d7449427950cb807243b2851c0650f9f17847fa41438286451c8658d51007e018485146ef8b8a1bbc3e790cca1971bc40a150c98b6a449a7a3c36f1e8d428e0a18fe9828201da7b1c269021938c6031911c887f1e443b041d384421b8431a86411c5d050e0a18e2b1c3a17141d283f7087e05640a98e0b1aa212fc1ed87b30fbe1d7c0e98ded0c8b076c89841d380c606647158e1d0b8a0e941fb8143087e054c6a884bf07b61ec4400873b0c8a179c8bb81d28c8b38ac70e83f7028610fc0a98d51097e17141d283db0f62200439d81591c1638cc156811e887f19147158e1d07ee17141d2843f1c62354425f83db0f62200439d811f220e38d2718c143103300fc3d5c06100ed10fe3228e2b1c3a0fdc2e283a51c16076c21f8d51097e4504898443f9c16387471583f70c8a076c0a1803f0b8a01840638dfb0dde) (ReplayFast.packedGroup 6 0xc66a42058cf612a2061d0eb018506462eb911a8187000c0a18df900ca11547ec85e11c01000e1f680c30816000c6698cdb040a174c0c842c189320514279419187da102c66d83eb028633340c88ccb097e026c11983da8323050c1f68ccd0aba103c66c840b19b60fac03081910fe6325c01a842507ea05440a68cd71992409c1608e15058e060467385070a2212f42238b7087eb01841fa84930932332401f8e15018e042445988b514de188c01643f589ee3ed41dc41918282054c6648039093213dc3e587c91f8e41b4839910f19ca1acc673400387da030c205800321d637aa0c7c2330135000e8758002822f12641dc409b8aba051c27a400d8442093a001c3ed0186102c2078e1307d6050c04d8d7b1f1e000c3a487f2800735ec02a8141194205640a98e091a9e0aa40c7800307ea1e7c3d187290e6e1d2c08b8191001a0dec3e680ba8007000c00281170e721cac3a580bb032208841bd82529943342401c849909ee1f2c7e383bd077216842108e210422187a04dc3ed0186102c2078e1307d6050c6508425010a35ec7c7809b19be00fc03b874980c21d2266fcca1010a109404d803500aa05640a98e091a9e0aa40c783f50f3e1e8c39487250176027411081f1049d0fd683986b31c49063e16b90151401026e65080351a123f1424c809b1f9a0ee206ac3730665030e06a83ed0826063c6698cdf19b638ac10283ed07d6050c666855d0186332c0a384bf218908ce7fd87b0818701840a18ccd0aba010c1d583ed07d6342c1fa8cd702ae1fcc64b80c3029a332406390270582060428885570466432a061c0c319ce206688784bd2111030e1639027027e1ad466480c319ca00c40b0849b20050fd60a18ccd0aba0fb41f581db221a339c2ef81db07da0fac0a18ce1137e15b437e8fa30d5d063e06a81431f2e0fb406a841302860fd40c78f608f9b0884129418f90320fb41f5814308a635ec7c7818f0e93353c0a387239fa6264a0c7c4531c46010c1d580610fe6063c063902706e2060428885571bda08ce2fe86410c7608cc2c39000831f114c65080851f1e35ec7e28d09029a00c40c787490e961c8c3e6809b09ee1084213849307aa16d42dc8d0d093638ea40cc14302ae114c6a788191c4e405415883031401206635c8e2887eb03540a18f6101aa0fb4209814307ea157440c4ca5897e422240cc1430086114c7118e0903b626fc2b686fd1f4215bc84740d58286019406a8df119a50356032814301aa337c325900d19c50e8602c864481ab38641f6840500ca0fac0a190f710321fcc06a8e3900aa11547ec85e50bc2354c6c08e41194a051c15884c11eb244cc08f40d580ca1fcc1d680d5007e409c06382c103023f6428785070a22161c0168091064605cc86a9055052a12a206ac0650fe60e8c02a819508aa38e47ec85e11a1e329401c879d010a1e7c3d187070e4a0e8406a846f225544c62ae814d225520661f6806507d6050c0ab815900aa11547ec85e50bc2343c6a98e410562130440c5003a00613da87bc3ed080a019487b8142a25b0da41cd512ba25a1e72806c5e11fb138661f6840500ca0fac0a1805508aa38e47ec85e50bc2390470c900d1c1d449e29984aaa24b1ac47034ce1854e071468585970bbe33842fe869d0c7544861bc911d8aae060288ccfb5076d444e29a84449be311547ec85e11be144463fb90cc9c7311547ec85e11c71441e2cd81c4a20b3f1c3fc9058a1ef11547ec85e11c3143c607880d0a1db16642f94f59806a3d621f6c3ed00fd43ae2298142a1cb16941de50cb8c9a33827f6c0430b5e0f427cbc4531bd538ae2e385d31c3d2da61a7817087db3e347cb8cdb07da332c25f8fed1c56050c666855d16d215b47178d0a9fdb3e34715814107da050c7cb8ccb1fda337a862c3db21131ec47fd84f49f2f3e3471583ed1f2e050a6a0cd411af5421612e80d0a0ef018c03d505f84c2034282dc6c10959337666e8df4a08b14f40b750438a7240de2558515088d3e5e7e98f96a06314442b3502d80c62ffa80ac4bf0982389a806c59b102d3fb666d805b097e17141ed87b11ff613d42ae8ccc9fd70f441e785b909593f4e2a8817c9f8b32846bd81611a11350625f8d409f2f28642298f8f8aba35ea711c45508a6388a253c4a70fd53e360328ff6904301944104f798bba17e27b7c55703053d862298e1e9ebf106c0484e3597fa146a007d0df001d35f621283ba906716ac2fc43ed906601841f688211c5a00fc01e8d7d028520ce03083ed104238b4021883302850fb61fd81431c5a010c01e83ed007e35f66be8e3487db01841f643fb80c23fda1f6cff707da387c1fd8e129eb3109482f465b8d9e196c3664e35999a0fd62298d7a87db0fd41f68e169c670dbc1694e2f8bae17e437e8fa09c5b018403d4e2b88da050a70ec8351e9e3db270ac0c7027e0dc485d4e0b8e0602026fdc6fd0ad937b63268e209afb37b42298cc91afa325a6f6cca11a1235f62ae81611432268c6a8c53702dd342e229845119c515ae29a856a99bb37f4651c1db1bcd2ffe11b8a678bc640d2419c3f907e6384a413c731001d0f9e2f483e69043176c1f343d380ba0f4a40fc14522692076292904290373dd48b84819828a453a0e6c0670399046602d8118902f171c8bf40df829a037a40ac1db220920262378f589003))) (q (q (ReplayFast.packedGroup 6 0x26e8919035036a3d1c0d9402f8b7a06d2007c329043500360068e71205a3cac0178cf5001e10f204bc043081a01ea029c5bd0365003e0068e71205a3cac031800f198a00f403d840b08123ca43258f1e801f00347389151054e018c04b8d3b005e33d40428031013610241f3807b00fe12d40218041028204cc77c8e3d1ade0e8c0c98053018a003c08e409b805e33d478f809b001b00bc67a800d1e52045c208840b0771046610481b2822f045c030864500f60fa40208edd1c7a075c4db4117801a3ca46b78117012e34ec0a280c50c8a174c25f8118801b191404b8d3b005e171c00681db03b23b7471e839f00823cbc24d872d1e221f646b788b5828a209e1f684bf0e231c443d8470b818a0214018870a8fb301840ab80768e5b019403d8405081222d2385c3a50e160fb2006c5c70c8a00bc67a80971a76003471e804108863be42de81b30412081c6628d3b1bb205b4831400d8b8e015401b859d0e5a1f7c0f885f30fee190c00681c28e5b171c80743b987723c42391c041035d1c4e3ac859d201d19161f586451e520fdc1fe8f111df201948ae464587d600bc67a8055032a025c69d86451df20fbc24c8f1100ca176c03d85f9008200f42d68e3d198a3cbc2578275010a1c4c6b783e9054227c2389c03907460314413914a8c8b0fac0178cf50b5e32948af80651e5610f622b8f10812f00fc04b8d6f041f018410743b988a63c7a0c7c751034d025e6ec8113005e025c78f818f1e5210447e98480831f063c78884bf0226135c04b8f1f028e0fdc2e283ed02321eb43d880051f8e3fec50b840d1df2166c1dd84212039063e04b8f1f007e01946654097812e063c79441cd80ca102c03d418f805e33d422981179e22037e0329152813739c481684551e55025e1ff855d005e33d42328147022600fc39181591dba114c7888097096a0194017807b080a22d47ea8e70812f01941ff802f19ea051c029809b0f92190c39b8645023e39c4153901e805f017c0178ef90086329403d80771e520fac206840519ae3c7c78880971a76054c6ec8d6f097e063c1f6409780be00bc77c8ca51e5210f4662804300f61014788840d1e3e025c6b784d7097e3764069855d02c228ac6a889a8812f017c04b802f1df23294794804300ee055c76e81db1ce208d40e6402f80be00bc1f587131dba1cb473887d900ee05640ab8dd91a7635bc1dc87ad022e1e9439880df198a10f4794840b1e22174c1f641178e263b7402f87d900ee056469d8499007200bc1f5879d077a3ca42d481171c790ee63898edd00be1f6403b81571ade056469d8dd9005e0fac7e3872f0772037c66247d98e5a39c4017809700be004c0208e3d03b23ca420584111e223c7c22880c104723caa396c7131dba00bc1f5805f0c4e0b6411a8f290bd2408c2cd8f11054e0b0c6b7917d00b60e8c0ac8d3b097e207a389c09700be321c3ec8e3d0082045c79481db1ce20b6411a8577204606cc0da825b040e0804383c3710665045e02f804100ee00bc1f583b3081610442d88f111e3e06cc0da820904d233142248425022e34ec0a98d6f09ae12fc50f4117806a050424c81170e0e1e92017c09700be01ec0178041007e00f471e8d3b198a16a4389872d1dba1f660ee81d71e52189c738472d87d235bc6ec849901be3f2c1de471380be0ff479483f907de3c7c8038f10812f017c5338d3b19423ca43138e71194a3be401c84990fb2004c020803d1c7a33142d48b7100fe050404b8edd04de069c3a987078e62334c07240978b52126401c83a3032a0fa46b78dd9018a016406f872d0e261cc438387550f4a419c04b83be96e3017c1f5840b077a2dc478847d980be01ec1f587d8994b010c207807a994310f46628cd714ce34ec02f84431df2010c03d840d1e3e37640b0855d132e35444df4a6780be00fc03d80771bb20fac0a081530fb235bc77c840d080a103c78f8f111e5215742e28ca507d91f6602f87f119423ca43138e7100f6102c2088f1114ce021c3ec879f077234ec0a98d6f09ae12fc66482dd05ae0aa456543b9807212641dc83bd084216a487482091c79335e2df85c705b239c2650c43d1942299e5338f1e99433284788805f1997102403d4ca18fe21714665906d07da32846b74cd382c237625b8c7d90f3d10f621e8b711e3d333607a8353094b14f40b8443d810e00f402f8ccd00ee129471e820919f602cc05780f506a610f40b844a580be07642524ccd80be00f403d808700be0fac204840d1e223be466587d9094b12947384ccb8b364442664c1591db932860a984431a75325e11c80c096e3017c75b864b1e5608e48574a6788ca0ecc5b848b59e3e3be445a8a67007a2dc66628449084a26e2533cf1f1df222d467a80550b36171c5338edd220e110c2f982a91a761fe46b781531f8e3d643f98cc494df00ec1de81a709263d8a533cf1f00ee37640ab855d1fa626fa45ac1d903b638f476e80411bb244c469d844f82b201da224c4490a16113a08bc039022d1f662e9805d0c8644a40e147cd847e299a1fac37105a90fb602d87d880070fb41fa8cdb0006050c685902d19a91d2e3258e008e93096c14d473983da164a1f6d0eb07d91cae2c086188e53180c04481ee87db000c03183ed0286000c0318bff1c460fd600180631fa90fb67ea8df881870dac1ce40038186) (ReplayFast.packedGroup 6 0x59a8cec04d094246728eec53d02e53dbe1bc8f6e857701048ee42b985760c5415c526786261412071c49b04ea038a064c0c90cbd4996204925094df3f1c3a88a6ea4c700ec2d483bca20f076c883526180c2031c0a9813ea2030fb48808cd2a4bf178431d525d84ea069a92dc2a903893eee2d48fba8f0b16a401d87849f7700ec7dd47859c2609d43c25067807616a48335081804242027ddc3bb1f76419a92cd259130a03644ce525981ba036c4be4fd79fae1b72109c0470425495e02591dca2b7013c8ee5013a026456a92ac13302b5084e2db82130365335e2d58cd6a4a7177c31f51dd84164772201c5db0805494601e807aa49f0b0c8114d0d9a1a06d414884aca49b14c41a486dca06701c4819524b8d36134291dc5b50086103491d52498bba20ca923c03f02b526be4cb89b9013226ba823d0471e75491617e829ea487175c31d48839106136c43d5241892e23aa91fc04d21a948f62e185f2a47710e41e84abf85562afa91cd07107751c4625e8711221d48de04c8166a46b0ec41d684d2a46716d42d984a8a4631554351813d09a9180636a86010a3548be29d808f010e146c1928172a45b14948004645820a1912915c189031625f2914c137027600b2913c3ab075e1112912c5212369488e1b88555027a05fa910c371025605ea90fc555025a05f290ec555025a05fa90dc3650c6a3d6a90cc371027205ea90bc0a902e907fe28a851109a907ee0ff831103f548562408448a42714b47aa91bca42303d4150520f867246fa906c5bb036d482e1bb92098d36154c37b520781ee44fa8efc35323bd481624287a0a337466c36e520381ee12aa900c61123ff11a48d951fd86ee1be28fdc5371ed547e679f86e6a3ef0db438091e48eeb1df43ba41cf8bce073a8fac66f04f547ce24780d0a3e346e42b691ef8a6a11f28f6c03f00f547ae18587030735470e18591c2a3d31c0c2b451e78a6e1c048f051e586960c141cd51e380d2408a8f0c54f0ad13d263168f48a3bf03d40b648038c1a11d440151dd8b6e06ca3b9c22b0ee6117a8a2c0d32289149e1a285270cde1d1c41791bca3b714b436e51d986960e6a8ebd0930dd544563809114a39b024c8e651d5860e0e6a8e9c5b70361474634e86f6a39f06840fc831b04f14736069816ca3973db48e4c823238f3d348e2c36322b9470e1a7839aa3830c5c8ae51bf83c607f28dec6130a5a1b7a8ddc60f236546e62a786fd0ad14136296904ca36f1ae426b51b5882e10ba8d9c35f0c5a152c40151b18dba42d685a8822a35f153c37d51ad86fe1e4c85acf4d22b907260e490b4a35719a437851a986be1b9a8d3c2eb20dd45762a5915c9c170c2c70551a5868619bc36d51a385d60dfa8d0c6a309a9467e12d829ea33b16d48a1519b8f1a20b28cccf7b0db5465e12c917ea32b0dfc8c9c7170db946463168802a31f1b748c6c7910855462e15b9185a1261b9a8c1c417085545fe3378fa8a2f303f425651778a6e3f8c0b880450142039c0164fa986863ea436d51718b720f428b6c8230f7a117a8b4cf4d0dd1459624580d0a2bb18b4374515986160e5a8aac2150b6e06d28a7c3490a62181c36e514b81ea0a7a7cbc34d04923e5a8a3c48709a54516334829e856b06ec15a5141882e117a89ac0d3054144ce07e829ea26301a401651298c5e200a794c57b1e5144461858080a1ef1c0c875c47d0ad93d267a486e88f031dc43c050e58cde3ea436e50cb8dfe0e72401c8030dd143161b38301072d42262a88f5ca0c7433c0fc431d84b206ec18e901f8ee2089a80ec36706020e6a3e0c7c108b14056381839ca01f152c803c4171fa9400e31a86e8a003035c0b24fa99f5209ea7eac6e90f82117a7e6c48709513f2e19482169f8b024c0b44fb7820605c27dac78d10753e5e1b4839c9f1f1a243734f878e063d827b1c54d0ad1149e19f8527013203740b44f618a6615a27accf930dcd1f0e7d0915e8ee71dcc3e147918f2220b27aac82b0f7210ba797c3b308553cae10a81e90c313ca62c486189e3f012c0d74f118b6206c277cc1b1035e15dc00890349dbb14dc0b94eb7893213dc7fd80390f4a1cb2738c14f093200e47db83bc9c8316c471ec0410365208620588209c7300ec6708fbb20e538ae0338f549c4f174c0e14e258192099a711c0cb020d388619f82590edf0d840f1870f0ede08aa70cc54f0ded385603587ce9c2712748724df188be1c6c28247cd80d21f326ecc5c70be536062e390589afb160c8ac4d7b808e06ca201c5af0805342e2de8d0a99eb012c67a4a6f8b5229ba6b7c5550301197e32f82668533012c2dd82990369354e2de804f07a934ee30181ee9a1f031c148810c9a1b0a4c0da4d0b809e450a684d06d07d9129e02684a699eb16c4673c291036933861388ce099cb01bc8024ce38b520eea203c5db080d33862d381a699bf16a46be46058832181266dc25b05a904761f5811c99b30b5c1548ac6880f101c1524cd78bb617e2669c059055245ba665c5bb0369299e01d83f114ce069a664c50709a933161a88f869943049c0684c8780c2055c03e41178082018c08b4b718b6206ca533c7510ff243323d4c03b0b521cb413787858f521c540d3400d801a3ada396c4990779191633d84ae887b09bc3ac878505ed0ee625f83f307b504762d490671f760ef208bc5dd0b62)) (q (ReplayFast.packedGroup 6 0x1a2437541cb84b619e433a81ca8d231b5434853c9890e4f1e29c83c109514f162c0861aa78704e409a802ca7834ef40368240a77f14e47a952cf8da64b3a9dec2450482178c89150178a72405a9ddc37926114ee600880c09a77023469d52178a7a0d4c90b53b786720e0a0dcc1b905a14b7695283530a7a33343ed862325ba4a5a9a7c371269d040e33d853b020535ee9da8d7b053547461b991d0a76b0a6c2dd829ea7670dc416953b186a603fc150804702d94ebe1a381fd275b433c36f470784b61c1a081c1031ea54eae14e85b725d107be0f78332a75300fc084531f86ca1db498f53a786be0e0a9d2c6ff25514e8e1b08788a7430db437f91e4a73f1c5c1c1539d84a21c146d3539b8e2e1bc29ccc36b03014e5e29c84449c9f0774727537b8e8e4dea9b5d36b05a94e5628b850d09554e4e2ab8f749fab152c7ea539184b60dbc199538f8a560cec06c81649b1707646c5538d88fe366a097c12f03913f2e7e58398a6a30d440d59350a71716142c5863aa6bf0d440d5935ea7130dac1cd53878bc618f29c2c511014202429c1c3490e41199e24686950cea199a9c0c6b302a60a7a9bfc62d1bbd4df612d82d0a58b0184962536581264d929bdc82f0dbd4de60bf806703014dde1a880ff014e05b29bac0770fe600fc0b6537390463d347c74da18a1e05fa667cd89199e088c6d05371a15e05ea9b7c03d00f14db66258c8103ba302a9b5c5e700d240d29b4c05f215d4d9e1428332a2fb017c8be4d7383ba35ca9b2c71d24d14d8e12d869d05a54d86030813ea6bf00f410a535d802a04fa981c55726054d6e0319122a6b30fac2f95357807e0a82971c37725c54d5624b8ec8a6a70dd44125351814e08529a7c6a3027a0b529a6c3830f263d34801533f84b64c847a386d3267d4d2e19d8f40a5bf034c96f5349844a0c6c159534784720b22400c55706f220029a2c33d0db54d0e35686faa6831524949533f84b63d1c1b786d503954cf6096815aa67719ec07e82a0a673177c35752e38c7218dc971533786ee18e412193358bce4aea999c09304394cc6194821ca65f142426950038a96400a996c3790aae4c2a072d2af10790386072800501c14cae284851508994ca607e825d26314c9e0ce92e69ed30d441ba91df1ed2028405385070a1a1f5498a802ca64b3e7c9345323867a3d02979c6d525e54c861a881ad0cf20a7298fc2af044d087e094821ea63b017c03d52e1815a4b827b3c6071ecd4aae1bc92aaa63706b433c82a0a633048c8b24e2d9c5a056a98bc48710254c5612e8824a61f14c41a4930f02c94bbe05f92eea62706ac07c82a0a42f03fc90b53118376362a987cf9f0de14c363b58742a617477c984c181010e4b2a983c1ad04394c162ab8f5ca6070ccc0c09301811a4b2a97fc0ed01fe00b297ec79507094bee049920ea5f3106c9654801900201a488e513d8aee44f297bc09324d14bd60369034a5e707a419952f1865a0c8c39c52ef817a00b2976c0e900593dde0bf8f77027d199e12f8666a5d717dc9725013a026384a974c29d053e012c0d942c98d360b22973c25d00594b9633c86ca8d8f19e436352e386a220947c5825f0b254a8e29c83c1254612a2970c53d02e94b7e33482a2a56703f494e46ab8d564aca7dbc53d06a63edc3ed81710faa188c96ec0ed00594b6e12192d5048907be20c841b03dd4b660f582468e733e2c39c8332a5af011c5b852d186ba4b4296ac06922454b4e0b98171008a42b2968c35b16294b3e12f8332a5334a6415152cd86663e2c0f48592a57f0d4495f52cb82fe060403380c0a593151c22f52c7804604fa962c05f1edd4b0e0319022a58349bc92980b6a57f085c95ec27f06654aee2ab83790df54ae67a792b7867a476a95ac6390b254ace3538592a50314ec940460583d21812958c35b1efd4abe38f8380a55b1bc40698669095d4aae05c911ca5531a7493752a78ed6483a08cc04702314a961a98fb6a547145422251db8c1a476a950c0fd095d4a7e081929d878212ba94dc2f10709072e2c9869703960b4a94cc32d04391a5e34b86a10b250fd612d83f4a52f0d4c0b8529586ca44a2071c03701c53de62088f78a203174c8804a678b52299a895c3fd2255441e1fe91068c47004c31152458cf64912949c365200549e629d9278a4bb169c92e5291890e480a912c467244948b60c3922ca2970d4c8a55001868240026c0c1db1b010ee602d83b899bf00cc66f472d80721cb2651c1dd19454a3e1a292369f1f0d8c7c75269869249a2932c06524c9338e01d8ce29c4f017471351a58a524692709c0391c2546f61a391bc9f6f14ec7db528d86d642ea830cf7b20c14a2e1a7838681930a240644053809e014a7f6c40f1fd90f9e03883e68ebf013c3af518986da1cec8c486f6a5130dac90e52878a424a1623a855ea46f14bc91b52838aa215a28c8c54508de4642940c17102e6021c7ef527f820205d2922c25b020649128a2c3490a621d047a78165228a1bc293ec52901b20d240b24f8f8a923e3a93dc54f06e61bda93cc1030cf612b28bbc35522ed49de1b8825b02560bec280c69d05a90abe7a686e90dca14041578788a4eb0de40c0527385ca0e127ffcfff0dcd49c61af9128a4df155c1bc86f6a4db141c28791798cf645e2935c12b06e20b42898c243048a021c89852698a62) (q (ReplayFast.packedGroup 6 0xd4c92253d18a664a0a92ec03724b948b61a0922c8ddf0174377431d86c20c72898d3d122610abe1b182aea3370cf48cd51cf867e473a385c0570e15207e1d1881e9faf148c7eb54cb86c62c3aa5fc33b297d53261af835d06b62c5aa63d4c709da13a456854c7947e139c51d54c5894e0a6aa61c1332291530635786ca92af53044ab84db12a14cee184933aa9831384273896c83a306640e854bfa2e6059a650c0e919410f562dc83d4a97b3e7c8264f4ba28a49a41968f4aa97741344e454b98fc6157aa5bc01b002202baa4dc5e90b2546168c2898b09c6285a50ad49b142952d64dd84e912fd52ce8c384d0a96352bc56884db15a552be27384e115c14a6694c83cea95b145428584ac9fff3ffc2af54ab864e0c7c14e54a98a8a0d7c82554a786be40fa8c2c4ed2309420e1a59082a94b02341994cbd9a6a058465e54a3802a097407893cea1e3122c87854a1830e212a50aca151315527e97f8170a93b1a3436553a7867a4e9a310c5b70c41526e27684e7131d52664c4949789d2282a8c2c4e1132132862478ca094c316b42d8829c857b0d8c8c282bc94bf298452f84e316b1298627484db14c14e7e1af939ea533013c94c549586a64c9c14f829d032e4bfaa49c53d08894ebe30981e3275d43c612e90f099430974650549180a612c26c5cd8b1aed268e50381891345523e4da948d8312265aa45d2bb06f25226346817ea59b0d4496652ed808a4bb2353c5b50799098e1b986a704c5521e2148afca90b019495ec04100f50a2e14592bc81ab1b4412d80d4a907054c0bf522ba45626840c38988a5330d44024804d2531520609684d2a6fb019c034937ca8ff075c6ba5443a88612aa973cf8b25ce0ccaa3ec71707094e7e19e939f268951ee17882e7136528562748a14a58f006c96352138c260d1c9095479803a004408753f98ce64fe23b4d1bf0ed24a4a91bc0990c2248daa34d469030551de0d08d048f03184404c81fa81871e040615475a52651ce7c991daa8e33e4c36e470f84b21c3aa37ccfb1e3e05b2a36c5ab1f554a4629d9290a8d714ec0b941b78b6e06da7f3c06d1fcd1d7e3af81b70b6e1112a34c2cb0665519e29d84aaa207029c079816ca1270de49549209027d0b2e16590928f0349bc1a7938906f2155c0bf82c726f2448405b86d121260ccc11e910302da482481342b9837608a43c082b8a773004c9dc546582ae05fa696d3fb26c1344e02080769a0f344c69681d91a0d494e9779252a8c75074128511d86f24b5488e5093819a198e3318266856b5074888411b86c61a2408d90930569518619c91aca8bf0cf48d6545d8b6619faa26c53d01e651323cdc79b1f1d401e1b1854b0c5a401aa2dc33d05be4694a2cc71720dd515e1a693889eaf3d5c11454558cf644ca970c35525c13e8e7d18266a4ff14ec1aa80a724fd514e1859388a8a30d8c08d531185c24c423bdc77b03c21dac0fc544fa4d608d4910427b866e09eaa26c0a902dd512e095815aa8931e4ca23cf4d27e5511619e86dca887012485646618bca198297cc51125f11c3e0f1833f0e1d030e1a780c28dbf0d0c36f54419e9e476a135cfc30e1e09ac0fc4f2388fe1834791943f9e4250f67d09166a877442c28a9432a873023ca1954079aee1c86a038720a86714e42269433089508962db861883730c6c12b81b9044950de011801d018150d634d90f28df71a7437d54338782120215bc2e3056d10de29c851b086e12c2356c6ad21e51996332848f04cd098e13182d29f070d7c7c151d786c6475c15e54318902374aa17c023002a02c29e5c66f0a52036c7d4411f85c609da08dc5492795002608f80090235505e39086f101a6505aa16c34323b550aea018f9f234950a62aa90f2a84f0bb48b99000a84b502c957515986d64562a11c03d0161508608a9094a83f098416a426d90461cfc1a0872104da1bc20f9c1f30f113e8e7d18246a83b02dc11c9120a6870dcc9a1530d8bb6164a5d3cba70e1d48de8df930d246d506e1b9869d28331bfc37b54178cd23d4aa05c3492815505611c82509a770ccc11ec23d1a7544de0959136a12b0d8c34490951f1d4dae910812b26d649aaa09c2150b6e08b2a08c5b1036908be11781d2845b01040da4229845a0c5c114540f8d4604cc897903309ad50369eb851520a1502e3a08f4f0e4209cc37851f581ba47d2a04c6770ce64ad2a03c2750de1501633b86cea8070d0429580dd02c945fe29880dd22fd3e761a485310e823d3c7ce51d39bea474c73f4f9da4d23e7436e54018246099a9ffc5d90d5d00be027802ea7fb017c06053fb802a007403b53f98cee164a9bdc53106924dec93453f78812134a6d5c025002e02c26c5cd8b1b554fd61d883ab09514fce1af915ca7db0ce40fc52b58c6e4ad29aed3ed26ba02ca0fec33903f94fc60088108a7df0a7c025829ca7db006c00880b2a7d7009c00c80aea7d300f483b53e5a2420dd49f2839ca7c70dd49f153e78a72113428a84b0a7cb08e405b53e3a6ea02fc030817aa7c3141c8748180a7bf4f3c020829a9af703d46bd91de885b10b43c8904ca36314a48d852d98b0a177c96c802ca7bb07ac0518f5e86fb0d6c1be51358cd244d29edc5b10b5a0a829ecc48727af0f047ed53d5827207229e9c5b30c354f460cd819904854f3e14d93b503654f362db861aa797) (ReplayFast.packedGroup 6 0x3c5a314c0cb0b5e16ac2d886bb0bb21adc77d8abd07de018c8918f130d4620822bcc0cb0d6e1aec2d78ec907de17dc2ec9070841b09d469542038bee43e20e7c03b035106fe70d84971c89064e1bc817e81970e642d785ab0b6217dc2ca86bb0d66176435b85ed146a15e4065819315822a841728b2a8327032c35b85d90d661aec2fb85b10b5616bc1cc85ed146a15e419e85950d02073c17581bf1d923b8c76f8e1106be0e8c335860d0c12064c8d18ce30f261e7c7a687090c521b920e7cac705be3b2476f8e110c1a183c7dd41bf81961adc2ec86b30d7617dc2d885ab0b5e0e642f68a350af216541758e871d923b8c76f8e11074619ac30686090326338c3cf8709039e396c0df8203096a2d220e7d2d522a2073c6788ed3046e115c77042038ba6208476940cb8d6e176435986bb0bee16c42d585af073217b451a85790afe15f42ca86810d3a0dc449e895315ae0bac7438ee31dbe312c70891e50c1a183c13a8b6716c22c046978f1d0a721134254804504060834129850f01964bbca3449538bda1a0435b86b30d7616542fb85b10b5616bc2ec8399146a15e4351869d127a0cf41af8a3b15a6254c4aa82eb23463b247718edf1c221e4c335860d0c123d3467186e50f3e18a43844a3b8d6e176435986bb0bee16c42d585af073217b451a857906be1a042ca869d127a0cf42a491a9106a20f47a7871f234a476c8d18ad1159e538c29c8ad50952138c2878f5d147524f659d8ac115420bc452b9089167211bc7cd45798af616545988a5b0d3a15e42ca893d16aa3e843168e4304e23cca49ecb55127e24f47648ee31dbe3844335860d0c12338c3cf87090c5218ec7704a5b927e2b34598893d168a0b847648ee31dbe38448f2866b0c1a18245a98b5119c614e43cf84a90e12121c0df86af223a396a51aca0704d216543408a9115422ab453f82f114b61a8c34e825b14d229ac990829d06be152452283530dce183c51a88351e9e493253fc68114762b1c351869d04b62b4c56b829d248e0d4c0c28a7e955b0b941738a3a95433b2476f8e110c1a183c01d923895230a8406994ab0af215fc2be857b01d2484407c933b15220a9c90e86af2242494c05b4a91968e2bfc556860f21fe2a44550825b264143fe2918f3703122d963a08b4d8fc63cea5a4cb490d461a745b54b4996961a6c5a74aad8a460cf436e8a13105a2ab438e8f3695ff2d345b2825b14264c843078afe968f1a0493a86a30d362d245a78a130c1a2d1c87f84651f3549d62bc857f0afa4d542a786f924a649d29aac57b29d5491e1af854923f347e49d352158a6a46e28f3c5350ad147969aa8ee2a2330fbc83850eb8a721132871c5af0b6220847145071a2c23b4a7ffc53309513cc621481f515e13c7628a850b095139d69c48081069a093a55dcf1d092e3bba509cabb1e611ceea3c91ec87330e642d585b10bee1aec35b8a130e7539ae01d81d71cd639d43aa84971f9b402c1df4e6b8352075c1388e74950b38a473581d71da5284e35b86bb0bee1acc2d585af142601fca2b8a849e4b44642794a858c1e2a1479289ca9f9715147ff4f258c1e274c27084e7139e53844e84ef58a7212a256dc03b092e09c46b84a138b5e16c42fb85950d761acc35b8adb0c1e183487584831442284c739c1431dea3c9456e803b092e35c683883be942711dc5094add82863c941388ed895b71adc35d85b10bee16ac1cc873b80fe2af435d85f70e752af676f8e3f03ae39ca55cc1511b9528fe1f386a322a128e624b90e28e77461c923907687330dec2d785ab0b6217dc2bc857b0d761acc2ec86b7147e1cec1cc8a8514712ace00e93f0950b14d4705824f0ad20da428891c3089a52dc9284a3995ba183c3a18a38873328fc29a834d07320e6c1b394e487330d341b684330732092431f4743828201fa39dc5ed0d6e176435986bb0af615e42fb85b10b5616bc51f89bf0e7613a424984e714764a24a58473b86f62b7430789bf15660d347e585230492485404980ad157214e425784a901a6143c28a8487272e119439d84e1136d1cee5428abd069205a43a188070caa1894317873b15c92ae656894af2512531a559cab3156e138429c8fcd157128fe51f8adb0c1a0dec56ecf311dbe38fc77d8271007638e41f78ce11e261d4c34687871ae2052417b4adb959e2b7427684e1147a4a2456d4abb892e3bea51fca3f29c6479c8f294e915862b643378f310c1e2ad41a68f9723d62aec1b68adf0c7a18bc79954e9a9c64794a748ac50c1a3b7c71f82711e61479e5678ad12512479ca75d0890d5d479e1b691f723ce0e6c5608a7f069a149c5594a3f947e2b3c3068efb1dbe38fc71c8f30947f538c4dc94e9147e18346ed81511dbd53a61da860d1df54796a5591e4a9cf14cc7e654e38a66538aa72cf630d5d43fe29a90ff0ac9538e254850f0ad1538629c8fcc9c5338a41f78e1aa0c30cdc3079060a9bf14cc7a9542184b25082a6ec545067a0d7c2af87e10fc61fa47a68f4f0e3e46a436d83810d0219a416e86caa267096c17d9132a9b70dd42ab912102fe048c97754d9867a183c8c993b6a9af0d7c8d654d585be0dfaa69d223133d53462fa84128f1f078c3c79292a99f0d040b254cd8e3e0e1289bc2ff226d4d8e17e9362a40714ec901529f8cf64a7a98cc0eb2631400e1b29002a48b))))) (q (q (q (ReplayFast.packedGroup 6 0x6cc28c850d029e0b0489585590f4a30d41058209089a11fa3d2c1db21fe1a3e3588c208ae731445d98c4109323984160c14f097a3ecc38841218e863bec192850d065e145c254812118a231f424b82ad18820b045e684f3053e2ecc13989f089e701840a98d128583310424b85a507ae0c94289832b0a2e044c25f907f0292134c2e985cb0ae6305c63d82eb205a0e5c5ac42ad8b4a3bec8338bb30e5a1e947fd868f179a12fc16041218a2e143425480411df61714580812118ae13cc1f68bd30fb2048415644f39df61eb47e3872d1772419c156cc4703b63074619820b205a32143238c8a8243048415684f30f561ae477d85c507da1eb47e385170a1a12a48338e268f573bec2e2851707ae144c08984d30da60cac368832f05a21abc2ef87ab03b631146798c228f57303c608849720fd13ce15681210a2e14342548041064a0cbc27987ab171a01845578c0f181a01dc5ed8153053e05c45d281af04e6082454d816116f52abe03080410a320c94286832f03b630ec611820b188601dc5ef8153053e2eac0b881af041211345be842902c22aba5c6cbc103b62f123d5c6d50da21a3c87186471f4e2f42347c0410fb113ce24b849b178e30445d681db02a6343c61d42ad82422c0428b850d09523bec15684f3092e126c62c8bc7175a3f340ab8d0e89e7048415680410e861b2c3d584f30fb22f1a279c4bd1df613cc3e587c91f8e41b48398001221d13ce77d868f09e51eae3ec8bd489e7010477d8fe909e51a3e368806117aa12f45e184ef0d8a15641ca8704855b2c042e28efb097e0fb43d687b11f8e3fec3d582ad092e0edc277842120350ab662c8c110cb20ac434741218b8a3bec0318121171a0fb43d887ab21be125c24d8c59175a196434782a7055a4d6c61d857719cd437e0208efb1fd2209a5c6cb010242018c0208efb171a1f645ea8bc7092e3fa4005c4bd00161c425c6c1210e861b2a090c5c51df6179c8c3812107da2f0c81682d9171904862f3935b054e38c477d87ad0f623f1c86f90ff00b6440476f9073000a0482880c5c50c8e440424b8c55205a3092880c82720fe051c5ef50ffa30e438c5e18647205a2f42090c4bf0241438e5e1820b179d41fe0a48826a0fb0a9c25a9260a0e32b443378ac0a0cf010414881591fa34fec0864fcd982230ec40bc05d102d3ebe36a86d11f3708dc9c34e279926316c7138bbc99cf012c6734f81892e18344b048198c1a21d23a1c041082201fc03d805102823bec065847d09021d0c2ac881918693cce2fa85929e2f1b5430c47438a32143410587430899111628c850d088e084c22247318e621c9a789d22b1326283c0c289aa9e031d3c2664b9d88a22e7277dc32b1df6017c2898eff80c2060a5c6cbd108ae2e3277dc3eb25793bae8bc8d0a9dc70ffc1f98c5e8e9f1464286915b0e9e112a76fcc531db3082c6124ed3832e16c46f94ec98daa1b4c1d6949a9ce71b4431d4e6b8a465372730cc7f0d623202722c64b186138a636986d10bce0b3c3574d0f8096343a305c60b076d389e1f88e129c373ebc6ec4df38daa1b4c1d6930c9ae3011c10490ac9acb08e43204d55991a34be323800c9a571b449c54cf38c8e082c6214cf199c6191c6224ce988520eea105c6d50415338e36a8ce18da2497a105c20b279932e61fb8c3c994f0fdc1fe8c4c96cf10241524b618a260cac0bf4b53829e13ca5a8cc3d00ba303a5a4cc1500ba31725a3c6d50da6065c1d585bd0b252cc62e285c718252cae621923b187d2c062cd859918ad2bfe03192bc95b716e4a6f4ad5a58e4b2a566c4750c1a3f5a563c59b07e24332556c4970b4a19c2347c4bd0b9e1a3a550c2851c492a46317903e950b0d1c3078fd68c531b4497140cb819618a253fc79514d71d047a7881d0de129a61b6941894b715441b5817e94af16a46b841a9806e169c0d4480b83ae44022b9c827097e15cc279867110161f2a51dc351104a4bcc31f4a3580c200fc88f495387d606fc314493d89362b123e3c1d71ca9080e10181bf0bb2103c2fc407980be01e23a7c20900a51d0e10492d68dcb1f1c26346298bb217e2203c36923b1080e10186b70d661aec8f28ec91dc606fc2ec8e87080e3b642bcc4110bf1101e20384b510423b4c25f8d6510423b4c229845119e23b8411c817704a63f4412744078af2101c27745798b4a1f2c7e383b720e6108c212803b1dbe32e41098e10880f15746d943998ba641fa101c6bb0d6e3b242ec83eb223106fe35d86b70b5e032c20381bf1da60fbc76441bf880e080c31481bf01960e642d785b10bee165435985d90d6e38a412982550e8608840f886e507de00ec83385791e2d1b967758f0104e2068c3a787530c861e1c71382f31cc20a9c9ad4203819616bc2d586b704061b92314c0cb0b5e16ac35b84070c521b9677d83ef1e2518a620381bf019616bc2d885950d761acc35b8e291d260fbc01d8ed31e2e33842bcc4970eaa18347e644078bb217dc8b043bfa0fa069a0dfc5790b5e16c42ec86b7037e386c0eb8e931cc2189c816935b19e63bfc351882108ae3baa0dfc6290c1e18342bc80cb0b5e16c42fb85950d761acc2ec86b707f20fbc73986e50d464d6c5428e6b1be61a340329265080e1f3c0df8ca719d2355402c8e43006a0aa411185cd077e3e040e346e587de165441090e315b6) (ReplayFast.packedGroup 6 0xee67d08c70855b011c0d98cfb064a0cbc9da8c2915c22b8a112c121088a089415682f7077231ac27986b3077631bc36a86d111ce3c7c1488c3f03b6305461486471f3631c2473c42918e6143428b8bb109621274472c60f16051ace25b8c288ae7191c63843bb85ee04841dd86b317010eee17b812118de07c415683b918d6166c1eb8efb006a10a455787a30e4a0eec2b98b9689e71b543688c29096e31bc3238c711f3630540ed84f28e1316ec71e44f3873e30fa1dcc121088a16c478b85b105ee0ab409083d71df61b54369819718de0ee42c985d90bba31d45a484f317024b5c359c209185113ce2d08aaf0f3e41b488743b985ee048463783b918e20ab42d884450da213cc08c8b81085218b44b444f385ee23ba1dcc6d50bae39ca17bc6d50da20bdc92182f709e630ac3688d65077113ce09084450e860f5c32683bb09e51a0e36a833106561b4431d86410bc609021dcc45317310bde2288121055a111417b8c7b186216c43a18c830846168477d8119170e00d4557879f0f4641b439285b102322e1c28c85130a1a145c72081f1077240442b9c08501390ee602094111df60c94197862700be306c68985d300ba443c1dc8c8d17a21aec9c042f788a2048422287430c9a320a156c121088a1b5417b8c510b620ab417b8c510242313c36a86d10c92490c62a44b78daa16dc81043bb8082017c209807a85ef048462782250a260cac228845318aa2e4c3e68c1103b630ec02094650fe10ab630c8c52844b048415684450daa0bdc1128c5285ef04841568c4f05ee193462842f78b6204841568c4f0daa1b4c0cb864918aa175c6958592855b04842228efb0daa1b4c0cb82f7077616c415684230ae62b3a156c3bb0b620bdc15680d30242111477d8197096e4e54369867f0d661b041348c75187e126416044b781a61b54369850d0a2e12c463984b70c1a15ca1ddc2f7055a034c09084450a1a145c1dd85bb09621a0c3268c73093a2b22341cc6b18fa108c24e8ad887770bdc2d082ad0072048422283a51df61b5436986d1032e2b0c635842311ce239456f83bb0c12164c3cf86490b7e190c63d870920f2177c60b8c7f0d061d82561c2f70c9a0bdc2d081211df623bc08c8b8116a22aba477c12118510bde09084450daa0bdc25dc22518dd0bde15680d302420f5c77d86d50da6065c9ca84bb0b76126456888eb05ed12ee15680d3272a04841eb8efb097617b4209849915a112ee15680d3272a048422283d71df612ec580849d15a2104c3a188ee8977034c192850d012610940ba8ad91502127406e80d918fa2b0c51e830909752d467e387f9158d2c06642821317112b9602f818295c708246a1457391ce3cca25bc49715a10ab62b982ad009604842228c29096e2e0410481af1a862b8607a80b4896f15cc09084450e8631bc21484b69593183456c4aaf806a33a23a1c6d5044915ce1568121088a12dc21184250e8615ca477c5b10daa1b4c0cb8c852482164c2eb88e988a2320a3a1c5b10e86084c08c8c2c8e8716c436a8619170915ce2b9860b8a260cac51a817e8ae704841eb841289e7114c5cd44bb988e239c36a86d306560cbc0cb85b10b2617742ec82d3183a32441558ac8896f048422288e71df62b3c1eb86d50da6065c20985b11e650ab60908445176212dc9ca82ad15b2125c1cf8bb8896f108c2128bb504262dda156c12107ae3bec192832f032e4e5415685bb0b624ed45dc841320e10ab61eb86d50da6144c28b82ad09a22eec25e88ef15a60bdea688592855b2ec436a86d108a23e9c5db41219df61b4c09082ad0b8a12dc2dd8299272a19fc14982f70b36110c5d584bb17761ac45de44bb87ae1b5436985130da2145c34084bd102e13444778ae5174a41e43168bb685ef12dc2dd86d305324e5433f8293064a3bec0908bad1876053c13482ad0b8a14345f181711db2314c87e87fb0f0e3fec17b948d18b613d435884bd18b112de15685c502423bec58084b718ae17cc3fb906d07da2f1c25d849b09e62eb225dcc570a2e14342548325065e01042798bad0fb22abc61d44b78a2e143425482ad0b8a048477d84b70082419c25d87ef0fee110c83683ed0fb22e8225dc5c50ae512de15681210b8a3bec25b849709322ee4279905917a634243fb44b7855a2c0428b850d095217140908efb064a0cbc4748041096e13cc14f81b5158a16dc25d857388862ee225dc5c5074a1fbc33587f90fee110c3848fc70c162ed225bc6d115c617141eb85130a2e134c57084bd097e12ec25b8bd316ea43b43fc8fc7076e14b420b878b106a3e42156c1210e860f5c289850d0a2e31442b984a918fa125c1568b5109e6134c5e684bf15c12d466208c7d064a0cbc5d98aaf853e09cc56245738e863bec36985bb05324e5433f8269052615ca3d5c5bb05320a4c9ca867e8f4b18b464141218e863bec020812105320e7c66582690ae61eac3d28bab03b62e945d4820b205a25b65da8647176d1eae77d87430082048414c839f199609a42b98c3b1dbe076c6088c25205a191c62a47a59df61d0c0208121053216ec1cf8ccb04d215cc9ca879d09321e7c83687a50f561ac462547ab87ae1b5436985130da2145c2688c49097a443c4b68b7316a241e43168c448f4b3bec3a1804102420a642dd839f199609a42b985c50f3a1e7c83683ed0932)) (q (ReplayFast.packedGroup 6 0x3d3c93484292499198621185311e7113ce211853109e6157c29f866089e7052c1d587e30e8613cc4b04661875a0ec42af85410a8a259492589688297108c2b985310756052c27987e31e7222220a5c14b0e22108c2b9866112dd052e38884230ae6052c29883b10f561bc4416871d0f764e0c06993d71e7225ba3d5c7110cd221ec29c93f48e23108c2b985311112150c2af87e30e823d3c9c1849b0de119864b083490a622b348ed860d09fe46322b9c6610ae60eac2b0856317c63dd2330c3ab1b6d18861a5839c8b7f0d7c1c0442388ca11bc21186210a6a2222211c15f0b1615f400c80270c3202c443a8423075616fc2138dba8b7f0eac64d44f38e823d3c956938282971c444ac85310cc225440a587e30a86157c23284f308ce253a211c425084616fa3a7cf9f24991d0e3a08f4f2706127437846618e22256423786608e231c4429a894f0d4225442c5857d0756186430685971b751c462c585852372257431d862d17de1c262a88f748d430eac1d885330d4212ac359c66901a64c3a350c3ab07623ffa341c6d10a9e3dd2330c4930a46052c27489570fc6229c2af853f025a48d2310c3af0756489c22386070bc3024c2dfd3252499165e24b8499261d15ce1d58dbe89e70ebc1d583b10a7212a49cb84470cd2181c049937a82973d3c3a083ab0de24e0c33480d3093612bc4a840e182c2052c07043bf8b4e00ec1df8aac8997018c26544d982ae4d8225dc3470c1e148c36e43b98b422aba160c2c11a8a13046e242c1897e12f46a442ad88a63342149c2931b920fdc6e0429387fe0fcc6e1420f9b3a07746ca404f80760ef2023c047009e12ec10784930771083e25d804f052630fc0238b470b7e00bc1348efb0a260cac1978517041e31ac76985d90bba317463a84d105a641fc1608bcb24c22ec2107c4bb009e0a4c61f8047168e3bec10782991762053c1568c710bc2178c2ef8c5d16921c4463a42ad809e12ec614804f0976011c8ad864718dd083e25d804f008e2d1c01782691df631cc2cc820f05590a4e02784bb008e00bc2de850d0a2e0a4c67384ad0771083e2f085e30bbe31745a4820f18e912ee023802f0a1a145c2068eeb00fd12de2068d0a8777179c36543b99aa61d3c61442ad98e2191c637915b1851082e3238c88809f013c023820b168e177c2f283b9055a456c72242ad91d23182105c20b055a013c2f683bb008d11161a48f7f2499082e10582ad809e119402385bd07561b543698d530e9e0ab483c8e44855b11940238d530e9e013c72280470b7a2d1c2ef84651aa61d3c02785ed055a12dc5d4829919ce1b2a156c0470b7a13645a385df08ca354c3a7804f005e09a477d82ad088912de02385bd09b211946a9874f009e3bec24d8c33055b0e7c6138c23181a0ab461a4445986616646138c0d186a0174107c659221e422c338404f808e013c20783b918f2456c615404f89e61194023802f009e342c780820f184e111407e807d00be1a0c25b4445864a0cbc33d829e841f011c68584cd0b7a145c1cf820e8773011c029860706620c94222821b077212ec34143b9808e014c3038331064a111410d83b9096e12ee023802f009e0eac1978517032e12ea1dcc4f30772318a279c047080a52121dcc4450c0e011c0298331064a086c02383b9080a00bc02783ab065e145c0cb8455172a12ee02f808700ee406410f92ed01a112de2298b9c888b11940238f01081e011c01784650e9e354c5a383250a260cac197820b28aa40ac350869f1a2634b457243bba05600ba156c1db2219083e673910a8417011c2de804f0a1a145c68641218c8e318a023c12104163b4c613820b02423b4c0238465088a1b5436884b718c21924156420b808e04841058c5f09761934630420b8416083c1dd84bb0daa338464144bb808e119422287428777192c023420f8416011c232844518f212dc615420b875a011c23284450daa1b4c2868517032e082c1078c5118f6108c2f085930b7631f4254849708ca144c2868beb0ace15745b6420f8c9a011a105c649008f0484023820b041e01c462f420f88220ee2105c1210976082c6268ce318a9082e25d804700e2082c2cb81211df61434368851718c631a461380411f5e304c598820f187a0eec1ca87d909522f943828bc920ce15640a38eb7175d083e279881508862f241078bae89e7076c6138faf182512ee023864704150eee36987aa87730104289832b05ef4c7477f807a841704840388c610416309a156d24318c50896882907280e31024a4240478daa111425d812118ba3b4c635857300e230fc0908c5d1da631ac0238c4f0b363bec36a86d10bc20bdc31e8c29041208dc5c08c151c362aba038c12118ba3b4c6358225182a01c43238c7117fe30a2112c12118ba08946398c4f055a3b4c63586d10c8e0ee2156ced318d6171c0ca859b07460eb477d86d50a321b4c289850d032e1984673859318ea2ec42f086591c263d0c6384225824231747698c6b075a1b5436981970b76164c2f08572808f11140238b81055a31bc112870918e50bde0ed8c29205a3052156c6d50c41089662784290cd2143428b84a9092e2392023cc4f1df6011c67d81b304d216ec639822505222ec4809865918ea1ae463b4225888a0ab2090c121088a0bdc35983bb044a2e0402381b318521b446b88b9708ae) (ReplayFast.packedGroup 6 0x1da279c09b0aae3d7436884f30dfe21a40c4884f10c6212c1ad82e5067a23cc1bf887528821e52279c09b09e6243c434818911be212a487c30b0102507473a4293852602da483c541159923e61b686ff2385064e8498192892b12543d048f786f24822479c53d1ee923ae23484171ea9236e1b8812b19b5235e33d92a0917b1b449c9474f81ee22f21d8c3ad07621d3a465cfa9105e0c5495748c984ce34ea463c4692369231623f8dca876b0ed46db48c1a88e1cfa45ec3ab0762519a341c34b0d0521ee1bc921c8a03096c1b9850090ab0de49654813867a46623d2c3431ef646923a7c55529011c267be81648d07096c17c829e8b2f096c17c82d186ce0b422c7c36b23a9052e18391d88137026c058858f1292148c2cb83ab0762052c4649203128a469441687bb1e7625222c7c59704d202c42c2857d004200642c783ab07620c2c0da868311e6052c46d920312de19fc3378daf1b06075c0d08da31b1e243c12490348d07165c185868306da1bfc8e1839b069a15f400c8269036a052c6c388bd03422302341c5730afa165c134830b075a163c1d583b1240619fc34188f712ea19bc26d8daf12f20b84a61893a8d07165c185857d003209a40da83b10756480c1a185450e1219bc34188eb1aee068456689071e7a2582384c5970a460d0c36d887b10591a0e2be801904d206d41a1814111ca0eb41d582710cda19bc6bc88eb05c22b344998f25025635022cbc8e50b2e1e94472809b0b2e250448e928b01ea33344a888e5129e162c2be83ab0c3218343a78dba8b2f232c2a1846f02961a0c42583ab075a104c2c5857d0762480c2cb8dd30c321af43844683829602c4425847f0b2f333479e8a8511f1026e04d80b107560ec42cb892502961a0c46b88c48b2f215419e814b102622f4175837d0702231c1af859692273d3c8d24855867a026c40988550d06237e1d583b111af480c44148d385d60e1242ac0b1124a23cc175837d070224dc1af930512f5204e04d80b107560ec43ca8f4f10aa204c4929203234a25ba409c8550f2a3d3c34183b10a464d143348813110521563cc87bb0d06052c05888db11ae148c2a0881481371a0c0a580b10756215446d88d70a46026c3ca8f4f268a19a426d92a111a5026e42a814b117a0cf404d82e506f9215634183b124f2220c465409b861221549d3837b0296026c2cbd30511bd026e12d85850afa008400c835301ea4f3c14d804701363d1c4708597122523861b9936290ab1a0c0a580b107560ec449b88c7126a480c26d89328d070cf40a583ad09e6530c341893b06be0e0c1d694c307620eac463920312661e5442a8f4f234a245a341c4f3067a052c1d583b111961a0c46f920311ee25d4172837d0f2a3d3c8d2892b0f570c243d548cb81622222341c68311960b7c17288e091971514291833d06fa1e6443dc7bb102b11bc2af46838a8a148c279833d06f6052c05883090d064d14334881506fa1e4c7a691a90d021c14364481582960b9418487ab11791a0e1d694c309e6208c417871f0d06215417288f71e9a0ec42a28815235121561d694c30612231c3d5c0f526791a0e1be838106be24ea2b1c54523510a4e35b92ba81630a4c6fd8293242a0a4c36887ab0162232c89040b18526162c2be861910321a0c29980190ac6009c05886d10f5621ec43a884b2242008401380c112ca215404c8cb292cb15f42c783ab198a19fc50948cb8042009ca0e80c08ac714dc341442f84923ee2149c58b0afa0a4c30c88cb0b0a18ec2178563111e18b440c8f2c885f15442c5857d0526186446588e5075e0ec4217851a8527232c2c282930afa11e42fc48cba11e14d4850886910ea223c40c91fe8f4b052c465442f92d2162c2c2863b111e20643d2429391ca21b44b2858b0afa0eb41d5841308f21864232886910ea20642968417067a0a4c8ed882310563d343dc842f27e6223c368854f0d061eac29b884b030a05841bc88431a7a05fc90e908924c12b0e234860d236525964b2857d0b1e1c0c2a8836b0ad20e6c299834b14af19fc36749018c1a183c480496988f221b24b2c02100320c2c03b495d8a9a134a4acc36b1add255e1829082929b14dc2b448ef8d6202da474c3752439239e283817091cb006401083eb00f5233e2a9851a914f00ec52b44f38aa613ca40ac68121b11d3e24c8cfc8e130eac6db8dcb1f02373a2b9c14b10950a4e0a5858b0afa0a4c2b985350a6e1864467860d08d2372a2b9d08f052715cc149814b119614dc341895d0b16161438487ab0c764dfa384c5730526052c46585370d0625742c585850e9d15ce0a5858b0b0a11e42b988cf0a6e1a0c38489690e9f18ec3168bee8ae711e42c5857d0c3218342b947438aa2146a2b9cddb17da1eaa149c57305260eb45f283f10e9e2faa149c7430f560eb43a782928f570ebc1d885610ac6146a3a1c573075a0fbc6e345738ae60eb41d5874282971eac1d583ad1b6a052c3a783f71b711eae0a583ef02960eb43a783fd1b851d3e1f585850afa17e23a1c3f31b691c463a793828d4352f49474597a0522532211c531231a49320a5c14b0b2e21ec35084228cc30dd40bf442388462222279c3ad0762492a211c4230a623ce433084f302960eac3f187411e9e1d0c9c192690de2493406980930cd2181c9f3887a8cc3052c33087e30e82))) (q (q (ReplayFast.packedGroup 6 0x18b45934155808e302c1d881cf18d20554640820b0b7e2ef42e58c5b0b520fbc396879f20da109c61083e70731109e1d881cf18d20554640820b0b7e2ef42e58c5b07de126428b850d09561a142138e3117ae13145b145cb82aa32042d7820b0b7e0ec428685170086416c8a1420b82aa32040e78c690762144c28b820b0d760f9c26885cb07de216462d45cb97ae3254195832f0e9e308416d82b11595082e0aa8c81039e31a41d8820b07cf1aec25e8c948417055464081cf18d20ec4569820b191e172c1f387b5087e109c610805d03861b4431a8ad6884f144c28b868509a50f9e1cc83db1842016c3428bd68417002c0aa8c81039e31a41d8804718161b5436985d711c61b042c98c930b2a16bc62d8785177a082c3d6839909963082105c03b1f8e1d44027866f034d05560e78c690a261b4428b83f70416323c0aa8c9509a212f43168b6a82ab0ec40238c0b02aa07641f341558416323c0e78c6907620fdc2e280471816167435a85f319261fe43fb875120da49741f68457177a2f5c5cf8155018e019c37783e79c623082105c1cf18d20ec41058c211c62002c36986d5039e31a41058c2120f2178c0cc83f70bda144c28b8c9509a212f436293f90b722d8c62d8499177a16fc569420b87ee011c605859d03b201741058c95247a43ec887420b80ba011c60581d907ee17142ce8dd9038a1fdc153906d0de9073e0238c0b0416073c64081d91031073e10585bf177a210c64a83b1008e302c192850d065e145c2ed86c119260a8c13a83e718b612c424e891f1be616ac64486590b4e2ab440887150c1e073a1f3c00b177a011c6058c9304ea0cbc19282a30daa1b4c28685170b5e164c256849b123d082e4218c950a260cac19785170416316c2138bd709aa13041f38c2105b60ac45a583fd10423202213c20b108632542138ce51901109e0238c0b18b616a401d83b10da6170c1fe8225088641646498bbd0ff20a5406381551f8e29bc027804509265174213420b9086082c2f485db10c632546408c2117ae130415890e1102a1b12105c843192a011c60585130a2e212c640859d041648f43fb864310c62f5c26a90ef07ce3082431c3b110b3010c643420b909632041ff8c7700ca082a425c6d50da616bc8408ff49087144c1959488903343d46104815894e2ef21d8c3b118711d3e00581990daa1b4c1fb83ef1902316c2ee85af0b251bd62ef86d30da21abc25a83db07ee254c640420b8f9e48ec1058c8e8763144c19593790762312c0238c0b064a1434197925100f62e2c01f8bbd053605d41378a7902c22fca1d8c3b11896011c60583310a320c94286832f0b7e4db40eb8bbd0536308413793e900c649245c58097191208742268f3118b50ec662580470dea0ec49b68c810d9a31dc3a78c21205a192c647474f808e302c2ce85c70be61fe43fb87510c861d641d08bbd17ae031c030868d02a61bbc63443b180161bd4625804718161b5436983250a1a0cbc28b83b11842075c471874f192a17642c985ad14c216bc64984a920e11d3e195832f0d020b4c83443b1a7d249241d846f598ee1bd41fc8c5a8deb31dc37a804307e6073463446f587fe32022dfc0471816161462581d71842162e01f90768b0b056403f442798b632240238c0b06621464192850d1716087422681f5290d0ec66448c77008e302c1988519064a14342258b8b043a109c0fa8afc8163297c05842638016098c95a40b196b62d7c26f8a6281370cdc8d1400b8016026c431400b81622224005858510c60ec4441400b801602c44448869109516163a788628afb20b43dd8f3a8ae73d3480144f3866e13ca262c4c5192913ce1768380842f153c37941d18a86148c40a4027867616fa00cc4511ba1002e00c836b0b1615f401386190016074428392ca83a300642c5857d0c32002c42c881912ca02c443a88bd111e18bc23f8f1a8017002c1a681d08033002c058888910ea3cf44258217108613cc00c9289111e239437a8859252620d47a788830a7246ac9fa421780163cf42b941d18492085c39e402b8a8a4a4a010c3651521006600588750b0a00641b4824903ca250496d40198056008400c802703a123961b482491f49213e2a18a8490875284421430f861e4572005c0210016213a436ccdd128a075c727400b801602c42c5857d10da1d3c9f5861b126611fa436c0b111124a24441478f86ca1e3a37ac5450a8225e22c7c60f25290ebe1a5858e875b0db437a43ab8c5a3ad2005c00b0b1615f41d783ab11e6186ca49400b81622224005893b001616142be85f9075918761a79098875b162c2be861d11ca002c1d683ab1e0a3bbc78c83f110d9239600588e511fe18444a7400b87560eb4209858b0afa18744b283eb075a0eac7208143120225a47828eef0d861af435b85a91dae2aec0068ab9001525a62c5857d0c3a24047904965816211bc4444961808e2fec24b8c06924b0cc4492495186964e224a4c35f22d1251672381d91cf9085e1b5857d0032245c0f28217257e06d24a0c2ff0e7924ee233846b129d24de1b1903e926b0d348ac4933875e0eac875492b86ba0e0a434c18910d124960238216923b0d1491b4917808e0cc41928249042d21d62c5858510ea18ea479c58b0afa0eac9f5861b0891237e1a7839690eb02c444484f389e6218e010884f8032) (ReplayFast.packedGroup 6 0xcbc60485e70fce0a745604121808e12d425e84bf181238a45df4001884e013c02a8047064a0cbc00084a705362b040058427000e015436986d50332013c00085b90b26129c28b85130bce13440909175029105562b98822829330f41378bae82431a14624400180160efc2138007009e06642f686d50da600042da83bb0b25000621383bf0b3a001c02a85ed0242310c6308c850b8a433413887f90fee1d4483686cb034e0fb40008bcf07b612d471441218016109c1df859d000e013c02a81990a260cac09084c50dde1714866804d0ff21fdc3a8906d034a0fb40a48b7d178a01b4854414984e22f4c036911e8243011c1978325084e0a741df859d000e015430781a315de1d4449287f91f5e4334090404f80aa001c1df842702aa0524105859d009e30ec62681dd0b8a43343fc87f70ea241b43ac83ed175a28d45e3404f8a260cac02781c31845013e0ee8e390b3a013c63282cd0ff248f43588c66859b1ea41798bae809f07743d48e390b3a299c86682690ff23f1c027849305e64fa416642f38a260cac157817e859b1b4c5dc8b770cfe2abc2d98bb4855f031c0a9803f14dd082e023851306562fdc0e1c17f030208d43868f5d2585052687a800680ab001c1df8055077e001c1fb83ff21ea317491d8c6102423ebc6134055a1ea329a019c2df06f9001e1df842702aa1b4401980070b3a16ac5b08a350d62015460f8c0f174a170c3ac814f08861d4c3a8843d18223fec3fc837b008616e42f9870522860fdc2ac84931826070c278405596c228d419280070b56171c0a48bab00aa00dc021820b0b7241948a18141070e0abc1ff8cb919e22caa157c4930b3a1b5428c8513065637640c087f90ff61d447fd87df09ee07c42ac93d3038b4304a194149865e2d8451a8047064a0a6c35880070b5616740a481c517760abc0219065059a0ffc1fb8bb1175e48ec671896c859b0cac40b8baf243a3e32157c5c70da6143428b8bad09560ff48838fb10cfe16cc3068bb4838b0aac3588bba8293171c2ce8759029e09bc22187530ea21e1c3fc82f31bb20aac1ff83f70d62319c63a8c592476338c6aa40559756110c61d4007808e2fd42e38bf903b61464289850d0da2145c0a48bbf146a2e8c0a7844317f6010c10585b90842450c24986b117b2302415581c50eba1c9c3b0916f1c6a00040038055171e38546028647180643241668b78838b076c3c38ffb05ea0dec382855907a613c471a81c3896a0fea0a4c5c703b6011c1548059220e2fec2538ba322c61ac42608c0880670efc21380470a32144c286851707ce00cc5fc8bf503b605243778a35177e0aa402c910724b62fec1ff83f7028638d4671923b180a191c6014149808e2fe45fa81db03862efc0a482a920ad070e0238c07065e0c9414e85ed0a32144c2868517146a12b45d1849b166a0fdc365868d1c6900ce21383bf0bda2d8451a86ef03861b2c3468033183a126c5d241c38a1a145c1978a35095a1bbc0238325053a17b459a949d0b9500ce1df85c7084e2d842d583e7008e0cbc192829d0da2172c6ec8b3b0ff21fdc3a88643034e068c01983470c1e00040e181c5237e078c31782af0ecd172e023832f064a0a74198850d0a2e329c1ff83f70086317463290652476054c63084ad04162ebc21d849b16fe087486145ab83ba076460743bf884e05542e586bd077e182c37744c598ca09c461e43bf8b96055435e850d0a2e0efc2d780432286182c25643bf865e172c0aa83bf0d6e0cac21386bd0e2a0b4c0238325053a1b54289850d0da2145c25484c5166a2b145a18b2d06c61cb430385ab19ae186c268873b167e2ccc34482e518911cee3818b4108ee1514894824916111cb628b850d0952011c1978325053a146439d872c898b0cbc19582d3008e0c9414e89610e9e125c6238c1d098a32423a7c32f06560b4c61d8c11098a316239dc60d0c1e2cf4579844d00fe4944056873b00c2056a396c5170a1a12a4023832f064a0a746218c53190a300c60c849703ae2b1238ac047065e0c9414e83310a32144c195850d0a2e17749f4935b249217e410e82d50b5e28d4254844d0dde3fe437a8c53170a1c5424b8c848e2b2bcc54d809916791bd6307860d15e113160eb8abe877f055421385cb16c2018435e850d0a2e0efc2d780432286447c25643bf86560c941cb86b70d7a1bd436887050ab2011c6118bf7186630d45ee8c2502a2196401d83bf1472075c1f784c518191bd635e804718462fdc1388c328ddf011c3778bf9180e09cc5d146efa0ea09c413a8baa8d8b17749ad4685808e30241378bba8b9701fc21385cb18d6011c6008c41064a144c195850d065e2fac5b0815305362ecc0b8856704de157459c8a9d1dc605843468b8318fe4fa460b82d305562cba2e5c047064a0cbc3428ce300ca31ec36285cb053603e403d46c5808e30046208513065609bca418bb28b972fac192850d0da2145c5b08153176605c42e58c51095612643168b428d0b317c5f5804718023104192850d065e145c5b0815305362ecc0b8826f0b96314425583ef09322cd22e5cbb3008e30041988325008648ec1058c7908762e0c10e816103ea2a2a2dfc4170845131687a8c2680d301a411a924e884f144c19583e902fd0f9e023859d0b32301a1d8c0630fea08d48bd420b8a1a145c7f541cf8c62)) (q (ReplayFast.packedGroup 6 0x161c0ce86290dfa163430d837b10a2183ca318eb885af222c1af837b01b60b5c16e897911060d4418f8847032e24240c2897b117e183c4578975249a15243408f58913314c4a6c889911f525e616b908910be0b944264909921219a415080d327061d043ca93a6921314c49cf48fb833a065c14e86b305350b5e16b9089108e0dec06d82d70612222c1af88fb0a6206740cb8351053a19a440948fb86be0cec1bf87930f2a3d347a7924d11f63e3c7b6890891330d4448842d786f6036c42385870b220b5c35782fd10fe222c1bd80db108e065c1af833b0a62284a43fc185107d0b5e1bd80db108e0cec00f802905ae04fc43f818512f622dc44f88af06ea3e3c4bc8898947f0d7c51f4971833a065c06980d9054619ec4b8487f86f6036c16b884710fe222c1af833b07021e4c7a68f8f10bd28fe19d819d032e14c448f92df0e11284e48f91350e1125ee2a8817e85af066417e897505ad253e8238384928b0b7c3d2493b83320674181926a917f22540c288be91f7183c47d492784b24f2a491c5232689247e9cd8380921b0cec8b9938e8447088c70048f181a6537a46cc5450dd11f1e36883791f150e760cc81971c0e1f1c743439186d60e421cbd1c909750e461c88325073a0e5c1c886c3116621321cbc391064a0e5a45dc40b09a122ce0cc819718562fdc0ec8c0c91370c1c1cb439187222142449c6e90c92157a1c8c60f1f160d2c1a7891f124e0e4444d8893117e2344888890d030e2252449c0170052065c4689111020e224c47888b311b2068406b8d049127224c0c389231175224e44989238342230e0cb8e0691370e441a7834b118623448888923030e226a493c199033a065c040885b109a249c43682e110be0b4e35b82d2924f16342bf861b1cfd247e2c6857f0c36367a480c19b033a0d3419948d1929e224600b801f00ed19fe2a88f86832716342bf819b032e36ac30c821c81b7219406d894f128a20fa06dc901129e15fc00b80290b22041c4bd867f1122036c461891f271e1d040c98795274e249a06dc93b01b6035c468493b99fe19bc0c9893a92f7253c29991b910b620fc4238753111525d60cc801f005206749d9813e920324044ba894510c907f6415882f0ed61c7c0fe831706fd251642d853723720bb44a249799e7e41ba4a2c88b06be25124bac9751201064e37e819292eb21940c288469203253c41f48ab88ca46ea448c94f112222aa379c58d0b0e1bca0c9c01f005215440c946f38dee2404379496f86be51248d1496d8e823d3ca05940692d306640ce8e3292cb1bf48f8494f909a253c2c6857f0332005c00f819710ca1c0c18590a100f611e443886190c1a2af24b0c57320dd253e844885f06b6216c16f8551128a1bf43d28f6110ed251619e91ad1115250629991b885a306640ce82d0927723443a9897092671bf447b4925833206741b8813d0d460b6a480c3770c7d159629985649123226ca15889091ff11e42b248f385c20bac49648e5826644ba471c83b22b922f626884d30d02044c8c5488f8f2641ba444c5532869220e00b8029033a065c14e829b0cf60422252c479217102ce00b8025015e1294059486990d2365243ac523209521a60cc819728fe362215bc259056d218e234914090b30f9c89048558c1e18344e641c984b60722425c3752175210e2ab885490330dd43a748178dfa1c9a0aac155209920560aa91a48fbf0d3c29b8edd0fbe05c23fcc18126f20b323fac48f026e1352354c023003a1a12352c6a90d4a01523efca5b0e2a4a3236fc26b0dbd1ed619e919307051e1e184815a8e130cec38480268f0b1d047a794168ecf12b491f84a88ae715cc3c9475386be1d460c283370a62509a3a7c5512176002c0bf473b8e823d3c9c18f710db51c9e29b91e08c77175c0cb858d0e4e448431d473988d24122396c07500e600b2393c05f047206441278253069a426a38ac087008a002a386c181063e05ca377c69d24f51aae0358ff68cbb1974251867e87cb15341f2400b801638aa34bc00b29b51a36005949e8d0b002ca4a462980164b32305c00b264d172e00592e68b87002c97f45b580164fe22d5c00b2785087e005821e8397002c0e5459380164ad2262c00b281110f600592dc884f002c7db43e780164bba1e9c00b0c510efe00587388777002c97843b180163da217ac00b267d0bce00586aa859b002c940420b801644c20eac00b22ed070e0058696834f002c8c441a5801648a20d1c00b1fb905260058fde8243002c84340c7801641e202ac00b0b2500b6005802c809f3d94503400780860f3a000c00b0002013c0038199077e17b421386d50da6031c36585e7147e164c09085b5029201546228647188505263688fa0818f002c0cc86d50da616e47649079018e04860238c3d03ba2ff2063c055188a308c1d884571721015602381dd180a2fdc1d88457171d000600390f5000101360238bd88003002c0278055000e06641df8427008e1b5428c86d30a26143428b80011c6a171409081490346179c2c987e70b2a1bbc866804d0fee41b41f683db177e015c0ea80c725de2e3a0d1c5170a32011c289850d1c6a04842688ad28293001c00085170a32011c289850d1c6a048421383bf009e01542f68325065e052434084d1166e53143654149800e00040238427009e01540cc86d5064a) (q (ReplayFast.packedGroup 6 0x2146c88db103ae07d46808195146a33646a441f5810a364400c8d85032a01c46de84551b62075c3d4401981be00646808cf503ea0afc26b4019855a08b42eb8ddd01be37140ca80711b7a12640428d910ba622d46a480191b6201840208de10b4a39c425a820b00f5006606f8dc50082321c2088018845b037c6e28041032a02146c880711b7a40e42088dd1045a33d41cf8d011bc2384c3cf906d0732114c1608cd102ae1fc2116d03901be37140ca80851b2201c46de8db1041612d426b83990f623fec11682bf1a0108b624c8b52841736c42088dd1032a01c46de81f51a0200e40a782ad1bc211bc51c41f59b6202146c880df1b8a174c720822d06a206540388dbd17e20a646f0849720fe352493081d30e0d06560388dbd07d60fbc87c8dc4822f09d4453409d80ce1d6a042c0711b7a065468080390bba045c9ad8d850416327416c8cd1010a10a46e884251b4a40b46ee849d013a07d40069249081617a224ec7250f46192466f800d07d64922214c0711b7a1044419800d085207d420880711b7a01fc2bc83030b5a36c46f0826f093a229a105c0711b7a045c6c285a900c640bc2ee935b06de0a9c0ca8d01007a161431387cd0476082c0e6907700ee37141f581251a92016c2c5458599a2018c2c291531b89162e160881e8b0b369422b902d1bb911563618de4855b1af46f241958b1610442058dd1055a3712038c07108aa3752038c585081a37446d280711b2240b40ca40718b0a01c43d987fd0e2636142ce83eb03b23762038c58507d617cc6e285c5147e01c2389c585081a3744326800d22b636922f9c403080a16146ea42ad85b20ab22c2c58505ba17b403884a70d9516166d8858500e106563258ddc80e301c46c2870b1b8a11546ea85c5032a16746d28d010e2636c441387b30ffa17cc0ec8d91205a377432586471ba248ec006482788aa37542e2804307da1f646a4471383ba1c4a385c043080a019403d4209a1ea36420cac4551baa0fdc1ff8dc51ba248ec48a8209001901c622a8dd5032a0fdc1ff8dc500e237420cac1951b8a01c4202870a832b369415d800d08aa37540ca87ad8c9a3742385cda50576010c2de81b50232342c2668539089619eca56419588aa37542e285bd1b4a046464e80431a02103498e8aff00f633446c88061032a1c2c6a4475b818205dca524455855e33442018dc50b5e103c22a45e988ae371222ad15f08ae37721dccdc508a6374216cc6271b490abe02f8ca48523174c02e82af0eb61eb48b7907d073108263238ddc80d30fac6de82d91b8a05146c8902d1bba01a46d881dd1b0a0aec6974069a05a37742e28209007e34043ce879f20da0fb422b8d4900d23342104d1810fb205040ac8d49104e126468041458b8a07640ed8d851b62010415d839f0fb200346f08d49092e0fb441387ad028a3f1c68083b905223274104872285b310246e882d91b2207646c282bb0c9a003216cd02d0bd2377416c845519a1110e2e28ac708861fdc680906d147f0afc1f68d48942706fca02442d8c2610b2220c553090e1104948497b8d92254c3674979802a004409f4975868e51f436e48eb8a5a183447586dc92e32d94a0146ad8aa61ab249cc66910464d120e5c2fd0395249617194208d5b04cc35648e5860623923fac5550fe91aa600a86a88ddf06149c7450185fa14020d4c27503510cc61948330822f011c08b45b18dfa1bba116c5b10459181630a8604922b10248514911808e300a484c0471809240e0238bf89203011c5fb48fb808e302a135c33f04d50c569bc8f7683730c540dc48f38bce4b62213cccd084d23c62a58f488e430d0439048c3a58e4d720e5c36f03951a9e35392988d1b0d4c34648bf869247d217ac2fd05e922de2ab948a8517011c14543bb86125152198c331077522be1b686ff24111dce984920686230c443b9489fa676014c46b489590ca220e42380290312221243fc36f10bd1bce8fd88d08cdb0ddc19945758c8e1ed226ac199118639540ec8eb2876b24041c842d788e60ed213dc2df04b209ea147c525067652a2146c8f312320b9448a41938606503a084c62f200606ec7ab40db8cda19ac2ba4029908e0b5c014819306f6036c441831f02120614146837b01b6065c37e890909aa0d6c4928938851b0dec06d8197241224244454109832620fa014c193107e21fc340819305ae211c0c2837b01b60bf416e80170052227c084828d0cd20a3c35f930f147e1bcc4b8487f8326211c43f889503260b5c45788468de7153437948af86f6036c17e82dd0676005c014889f02120a34334828f0d7e247c64a83591f150a361bd80db033a065c151831f115e0dec06d82fd0519227e1bd80db0a620cec299867b1ea61e1406987950e1224cc1be8938913319a4478489583260b5c423837b01b60bf434d86b5117e0a3629882dd0336065c44a828d127222641ad89110f6a52fc1a8860726650a3616e835f147e009c4868351051a1e54a6f8f4f1eda240a44ac531113e22dc1ad8a3f06a2225245fc19310fe211a44cd47d1ed913560cb89091131064e1bd80db06120b5c2a68587032e4874096921f063e0dd4a5581930d62135c26a850916ce423a0c9c2d70a9a0dec2c6857f0ad214d40c988550c32094475c48af8dfa482244ad4d911290b5e16b83790b220dec06d86d10afe) (ReplayFast.packedGroup 6 0x13944b545e9915a137445845e188fa42e2152d0d909a61a7c152441fa2120c54963841e8b1b0e8c1d3858c8aff0e941d384690a9615fc8ae45cb8dfa02da2e1c3a9074e15247da8f8e887b0ea41d3854b0879108e30683a3074e11cc21145b5a3b6511c41145ab867a11a484f44cb830a2432227c4cb08f2119422783a3074e21cc2c6c33d0a5a16322d3c53706aa3f8c00b81708b271d0497b459184b64d3a2c6c60d231d161e85a91a4876b0f041da866925463c7430385e120a1132e85c884902ba37ec4468551089e13142a584ca889f161c1d183a70b1a119423c844f10e5163685088668b1711a47ea458790ce0b4c4244585a7e615fe31687c08af30ea41d28689098d132e1d483a70995135629a88fe899721cc296860d2335131629a8fe4893b1894164449b8a6214b446644558c1a4932227c60d0845110e38f93a6887b1e34471442988ca15b2213c555228d0fb61a5907a87d33d3c49143e7833a060a1dfc3a707521e2a1dcc3491fad0ed629c930f0de2034c4169365206d0ec619e92b126890eb62a8821f02fd0e7e19c837e820f007c083810d014251aa1cec1e5048d02163cc87bb0f263d341af85450a46224c04243998bb206fc2bc4017802e1c521c8c0170e590e3600b86a48717005c40c4389802e1d3a17ac01710b10bce00b87f885a7005c3ef4263802e098a005c01700150b4600b8696859b005c34642b1802e170a146c0170b69087e00b85aa83ab005c10f41cd802e23ca0e5c0170395070e00b8592834f005c26241a5802e10f20d1c017084d067600b83e68333005c1d84197802e0bd20a4c01705e5038e00b82cc818b005c0e140b3802e069a03ec0170349015600b81a2809b005c0a4402d802e0752014c0170fcd009600b8054803f00b400bc89100fa00940cc884d032e038c4368017003e013435e80291bea391c74181cd194a01ec0628e7707d6017424b92630f3e41b488786b71d0900a6014831f05620dec0128199109a065c071886d00fa0674146404d80520ac4071884d004a0d440598868805301f4158802906f60132146c2d305190ac601282b1126a2192158c02507222192071c30901c502ce059888281c7038c03e884d004a0e2436188b281c701f436182d1123201f435f8159004a06640cb80e302ae0e2c13a86b90606379c6a68e05056224b21c5c84d004a06640cb8e031ca60764758438980fa00941c583b485a3055c46882d085b3141c0bf42d186f601f4884870481c721340128199032e341468881d91a3d01f6012884d002e007c1ce844f00f9031642680250332065c6fc8e4b03ae39e203ec84d004a005c00f81971a4a381c26a839d006e1b0435d8ebd1d7e09d424d85a70cb219c4408880f0e6a402c168807d190e05046b080c501c50b461f5840f20e63a4a160c69b25750ab61b28f5a853714dc86d4291a956520c150422d8c1e0822105c46f2095082623785231ea100a646891fb0051080e172837e8337184c868904c832b0d1c826861320c505161a880d4809b1f1c3824025804a01344328389071e005c7c585130fb205fa026c02505ba01341ad835d06be217c42b888b224244242ab8239058e40ea026c33d06f60dfc3ca87991e9e1eec0268847112a00a42988f3b1109013619e91db10e23cf4428860f09765114442852910ee4a944684025909a0094432833d032e0954026835506a2211c44a885b05d625b497e404d804a094c432819503360dd47c586d1009a240c382889505e205120cdc5870afe16440ce819711f638441df82e510fd0656012825304aa21942c3857f0b2206740ca82031896066a101c02504a6219412a8195002e007c1ba8f8b0da22f7c38288950de601da0a2c14511a1066e1ba83be832b06640ce819705d60b940eb885b10be0a744b4868f1e8d00960ca8393071a009442d884d0336092442b82030dfe222a101c58d0b0e0664370863d0c5e3e2c0fac909188a075c60d419b8b1a15fc30d88510c1e06844888f8a804b0e341c9858d0afe066400b819b003e00940fa861b10a2183c2e58911188630640eb884c83eb0e341c982490dfe222c42b884d033a065c14d858d0b0e1b84317863d03ea06ec42f82bf05a107d60cc80170336007c0128c1b0b9506564a8884d10b606640cb81951cb638440ec81a11db6214431d820304923b841d688570c5e222a0cac017003e0b8403b893b10bd02ce1a980f50166477a0a2d1fb107d021629187b480e34544a5940198356182a006c0191baa01c46de83fd001901a6473817e801b369400c8dd5032a00343d68069010a00646ea8071028a36f20cac2bb1b0a06546ee902d1b2200646ea85c700e236f401d806903ea08946f041f58bfa01c46de80690b663eac30c81f108423eea0cac0191baa01c46de8069010a192c6e881458812110c6e240699b4a0214038801900d23752042c085028a371400c8dd500e2110c6de4085810a364400c8dd5032a36140ee8db1099634040a28dc50b8a01c46de879d0f3e41b41f683e91a9106560428aff1b2105161048085810a361400c8dd5136e36940388dbd290a05146e24085803237540ec89b6803307d4680801902b201fc0fa8d01007e00640ac87f119a2104420583b8803307d468080191b0a06540428d9100e236f46d881d70416102c6e2880b05223522105c0191b0a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x157c23283b523091a2e29189a906ca400c31a8835207e1d047a7846508d61bc450b881d0d151b9679e8a1e858b0db437b89bd04420e6c1628d930376474450046c18a46536234bc60f068e11bc7eb46959e8e2802042c085274d1a3e50b868b876a2892335c2490bd30c1c84145e58dfa46e405b856d0a6a18942328a1f0b870cf48244505a2120cf42ab8f5d14020d6c168850506f24de42e182dd204e0c244f989bd0f4a468c4098a250f2a19a42578f4f0796476c50f45c38aae3d74500835b05a214142e188130aae3d742e88a008b87155c7ae8a010b86174617289bc8b87442419e85571eba28041ad82d10a0a044c370837f018619a41ad887d0f261e543be8f4f0dba167c304860f13a24c4c4f982590fae19ac15985d10d151416298852d1352513450f44298efa1db41ad81bb26910efe2f2868e871b0e3434b43a98172487a1d2c5431599030e06184290a4a05742a183a5077d0e9e33d93c8874b030c21481870312219c4209289110215041d386ff221249bc08983a4874f030c0ae83a7075210a4292818910ce061c420928911021504282871b111a170c4309221017211bc2f443a58d020e92347cfd9207a01ac7b746278d3e1a54012458d825a22221d2c0c30a6205741d483a5074e1b92211c36b0aaa1a3c4ac40c38846030c443457fa89a028c18c81d50afd05ae2a48f82802f05ac080832b002e038c03584268937155403e8182888306740c040c3818621221dfc3bf074711bca5c4319814602a400f4313a21244840949207289a0bd485740c386260e8c0618319088213a42718973115e25aa220c8b9115a22bc26d88b08633030c18c88b9114622b426d88b10aa60de4911937911420d6c2c688a9034a251444e43198a4613a4271894312d6062c911893106b61634a6c895f1e7a2412061d2a50632110445c86ff0185110627684e30936110218cc319108213b4271818b127e022c4a343198a460ea41d386c11172228c2ab83790c4e0bcc45883550a82225ca6c860f0632466a360d2a50a4613b427184410aae0de417983550c4e251c490890b05da1aee30789748c4f155c045869b090e123e31384d08883256c045897688630cf429188cb12450e8e18983a310f2136c440887b11190e8e1d18313086205041c39207111a21cc19284411102138435d44318aba156c37943a38626123c36087250cd21c4c29183a3074e3f84945920701261cb441587b90862184c38a472d924646f447e47258d821c4c9458387262e0cd42c68907128d1c4e4b988f90b1a250a247c31309261c4c247887b2512252a389c3130b1a1b0636087130e4a259c4b98ccd12524694417871f11a623d2392c6c10e26148c1d483a70e4a257c79e890510f625ac2a084bb10461e8418c94d88e4b1b0438984db10f6258c6668921234a20bc38f88d311d91c4e247887b12ce252c4b9853d1f7e139c5b480a312b6039c1c8448f891e23e44bb84db12e51b069458867070e0c7c90e854301ee148c360887307822204270886a8d830e8c1d483a717c212bc3d0893886270c4c38988730a46151423386c08e2b3f8442947139102138427186bb8d76210443583c1070e51349039203063e028c287848b26f2007a379c5230d8318341d183a9074e10ac3dc882b24ce1b7235dc88109b621e2247c94709b6250a189c313091e19761c3831f2439123e189854510f204b490e921f063e0d641ba87ab0cba01ac060808702e6142424790d887630b7c1d8465d8a8a135c247c6810dce20d47a791a510b90c4e42084ed062613a443c431386260d8c911808b125d0c4e24784870a76151429183a9074e19743c987951e9a1e847a786e706261b6c3408669095a0404243855528520cac917807c8cbb4a94045891b0d7624fa045c555254a121c29d86c11ea605c4255816f0cee0c7c19283c70cba05fc045807c8d83155424380ef02020cac917807d003e0f7c213432b8aaa121c29d817d03021c3403e832b22d51aee0c584f28d4b0cf44b0469780fa50a2347c01702fd1a3691784628c7b4c247df443d8dfe10f22c6c4750b1918eea2c904c891f155422740ed891e04dc07690848bd30e941d3854308b516161c3944d240e0c84051931903aa007c18f857f80be05ea2bcc375033a05ea295c1d52211126e2ab844e88c7013489f444f869e0dac17942d986d60b645b4443d875e030a214c8870847126c21e84290b0a108c4bb872711a910f62148585087a118c2498423089e126c4aa89770a9e0db42f4856923ee47ac29a8921069a258c293890a893710a42c2844f093647c44ad449b89ba118a214c4630852126c0ae852b09ba15241df87c5087a118c2278a5b022615e426f892f2112229224dc84905a610f2214c43d0846126c2148463074a0e9c0ae852b0a960efc3df857e8b0b1c0c21e4429887a1c0c214457f8c5a116224dc2d311a9118e21e85511f0e21e221ec58510cd108e31d854d084614dc2b3844f08f9108e2c2843d084624cc4a544238c7610f4457896711ba113c211895a887b153431d849b087a057418c857f119910f6316854b074a0e9c1df843d0f7e0d647c284628c7715342c288670a6a47a2313d1211c2a22da30ccf4f0e824e0c44c86f08bfb015400f83cb095517ce000851a8b0b113c435846d12ca22342a583a5074e16122f4c5e909d6) (ReplayFast.packedGroup 6 0x26f41a6836b07360b741d68a2d2212448405b926f022602e43128681058e0ae450043ad86d60c4c1a682c50736066412489e30c5e0d941cb8a1f1e7a26a40c3830b13210e5e2a28802862706644e88313141a0944307819b14560e5c1d686fd14590eb64e88313141a183c0cd8a2b0aa246ec8ff846d143e131450b43978c1e066c51585510332507451691bb23fe11942b58a1e8337066c23791b314590e2e12d936a862727441898a2b0aa20b4c3818f8713520ebc51289f30a4e479c50f431393a20d1c0cc82c5071626a40ae81871322183c25d8823062628b498286ff27422804a0e89f304b2278c0f193a2871727441a3860f062610f451643138c5a082213ad1e3204601b48ab41f786ea212c0bf81230339068e7b68717073d06660d1819903ee28348448a010ba206640fb8a0d0bca28b419e81f729ae28320d1c1f7141a06641628991030a26a42a8853703461b441bc910922424de42d389d104ea280418a8979258e0d6c173851507120b346a889f320c21e948568669086e289213ac1990b62068a0e7c5371dba05c40228274834707dc5068a2d03320b144c88185135214dc2a881a313e60bb418989d11e7a0d547f18a1f02e2011405082750716280412c93cb144a434c23281cf0b850c4e0fb8a0d05da0b561af9460834707dc5068199058a26440c289a90a6e0cf41a992971dba03fc13a8a0105ce068c79e80a1143e0e2c4f1945923b5068e1a98edd012615444e882d50346278c2a5860f0ed10b561a98edd0a6e4a5c07f827525a6230c7e9427586e20eb404390ba83ef066416981991c1607dc13a89a9132227cc06b89d10332296c2a887031f0e02040858301137a25e40d7947684eb0dac0cc834b202907de0cc836b069a40520ccca2b033207dc506819b858a062c4c885571eba280428289e32212048c0c489a90a460cf413a89d103c6066c4f9945b05be2894837920706261e540498a1f1f86184c90742758aae3d745008505221244841bc83551fc2289413a89f304f319bc12c82df1f52034c984816c84eb4ddc8ef808703a907de0cc836d03ee26a41a790ca83ef0b140cc8a2b030e264437f9110833328ac51681f713c609d4506819913a2151416281891352062c4c8839713e60dd41af827914020b7c16a8a250cde418216ac387240e0c8404993190afe287c309904d0f22489213cc37502560c0c13c8a2501ee512a13cc33d234a19bc41188291e9a1de48d4868105aa26f412b81a105d609e21cbd2a523be33345128093143e119c20b842d092e484a0ccc2c5031626440c489a906be3f840cc8a250b0e27ca13ac1f713c628b4515868f13a209d41a790c5072e2802350c36323211a3e51682751e7a287c290836911be3cf450f834f060e43144f98a010c1a0d0ca3891c484eb26a413a89d1058a0da40c389911e8a27cc1a0830f8a46183c316846f1ea109d61628187126a26420fbca2b145a15141628365061e28340c4818b13522644291833d0d1e27440f1819b13e61a84500945b04b20b7c512906f1026481c07b879501263f0c5d3827503ed1a8691086958172486a0cdd1df199a024c0cd8a1e8d1f0b140c58991031226a47f08a250d1e20544f9468f9e7a287c1b293771ed6477c28380a103aa05f424ac0b9085718d4233900e861f28b41b28a2b0a8a0c3c4d4802b106a3d3c25d89d11e7a287c306847522510c3e2a282c502ba061c4c8836b1e8a27cc1a0830f126a2742187c62f03c61e3c15682590172488450042c5861e0b1450685e508550c3e187854b14590b16215928d05a602e44d4868f145a10cc31282c513a21a8450f8535092a4452162c42b0d1e28b4380830f0a7e0d34162468f8a960c3a215c30f0a8628aa187c30f145610ac4d482d3141a17941878a2b085626a41698a0d264628b2215c30f145610ac506934b09f31794516442b861e28ac2a8842b069a13e438082c59f2e0b144f144f989f2278c3818f9689f328b431682210c821c0c6ef442b861e28ac94680b913a21a8450f8535085628b421991150c4a125623284f888570c3c51586a1143e3db4416871d10463d342a8862d238a28047ae899124fa3e54512846d0fda285a1e9c0cd07a50ee61af833926990c3e1dc830f141a0cf434b8acd0dca2742187c30f145a155c29183b90ab2113c51286971e7611bc4e887e10fc63cf43db8f4f143e11fc20b860d17ce10ac24a86d6861f1a5c4e8852307723cf450f92850fc23d341878acc8d170d7482543d380da04fa1dcc3b90a461a5c4e883d30da21c9479d89f30fd21c7c4de86ff141a40a4939869513c50f4e34b89d113520d241dc8559145a1c14566834d143e1a2c4f1824922b21bcc2f489f287731bdc29189a90e2628b405b868f13c6079479d846f0fc60ee43a0860724d2024c39289f306a24c1c1e947259352148c79d87e31e9e1bc4334874124d2024c9c180d308de0ee43038349159a287c2ac942b28762892347c725141a1cb43478467143d1a3e3928a0d0e5a11944d48349205211dc53f868e8e5b0d744d4834910e91c9637b852313520d3439289e304923e745a647258dee0d343898a2d0aae0b12389c9a906921c4c5668a1e8e27148c34589e30e26283438ac46f0c5a529a389cf970ded1a2e4d483490d151bde34b89d08de726a4a158a250a46264491687410fc6)) (q (ReplayFast.packedGroup 6 0x17dc3fa855506aa03240ba85090a16134407f813d054502463fa855506aa060c26b81ff102a0ca41ef848302ea0244158481d89ae205403584830e89206614486c89027204c94848158a123322409d171262d20462848744901b26542748a2885b7096c16d46178c2e185401244f3901a007a225c9c1136226d44bf835f09e5111e2408447233a112a401c04726cd10761af841c827b03b42fb850b01fe06ac284813d0aaa0d540f2821d00e250f4123441d86ca532a151c66707ba0a8c33c802503d21072151c1ab06aa0a8c196841d84a64d4207fc13b00fa048404840c98cce03b409d85f7027a0d5407f82b10242024428c841d05020ccc06488030c4e06fc38286ce900744ec36585f5200917de05088028beb17d42fb802487cf0dd41f346018c021812146c487051a189c407c3c91de920360908f5e9007029c03e47a58a1602423c3c0a1024d00ce19b8032824f04c4093448381421e9216bc48305ad1b86194937902411a862aa8375030205fc09b819c8a43094c6cd4495804a10ae3208604824f049c00f431188ce288a142c12701ce056a084d377021109e60908332821303d465091df0142007c098878680971554911810906aa3cf413c837503ca06040bf80bd00fa029c9bb816d0e8a012c286821d06663ca47124279821209e4142895901723cf491188af144628144f3836108ea18342a184170c620c441044285885615541b5817f26f2256479e844f06aa488c24a93091f7a44e4286809d050a426c303852106ca4642290c6a113b1125627489e1143a27c41a19473005510ae4ac80b91e7a4a244c1898d06570d9421542799006042479e835524461554370818b130626344c38521065602e424a89950da20de4884937904f2261404e93090a86119c20b816d050a426c303944510461ef422f8625058109e61bc82f304f2263a195d223130e0d542aa818102fa0cac19481370276263c405801f014e4ddc0b689850cde034c12c82df1f5112561ae8f3d092a26323e2c3550a761d1400bc01702e11b861aa855513121b84508837905e6525a370c989101a02e44ed922313f20d8479e86e10f89203691189f90aaa06040be832b0652282c405807d26ee20244f5480b81420244285874490130b8c493432ba4fe0caa401c1090cba3cf43e08681243e488c3d580b9243a0d6443d87ff8f8a1f9e3f38a0513ce28a43fcd45b13ed1f9e2a286e7107220f43b8871f0fce275c4f489b1037618d411447e7866e0dfc17587df85be26ca3e2c9db142210ac50447c18e26487c09684d70fea43640358509003e021c3a241098aaa15640848375243a060478980b90e7a0b74457866b244615543e0899f12fa26b44ce854306c6202412c83d7279622f424389a68f83488c2aa8187130e26544c2854306c6202412c83d722fe22f4243898e82131f149159223243e02e443d948f0f82266c4cf810913591f063e2922b243e02e443d948f244606244fc89db0f8228423e3c6351eae400a3e2d2232512256405c88af0f8a061c4ca898712fe1f044c147c59336265c4cf89ad0f8306ec3dac545252618bc7ab47b3803a004408647ad807e3f423d4ca7509d22dca3d3c62d1fa90f4e1e982408f4b029c00f404d817a01323d1c631218d1e4629080208f1f18c4431478d86ea07941aa871300d215e40ce81d5270a0602034c12301ce01a20b3c34102cd1e0e2bd87828be714d42b084790be51e2e36483990d9d032e364897b01961b3a3bec24903ca0d3421782150b6e339c01784ae8ed3181c995475b8c5e078c98f88228e9f0c7c984473581f6056a396c62d04591c962bc850f01ce417a389c35522051c0686787fe8def3e4c8d246f38492255a372c34d0dc709248ac46d98a46157c7e0904c8daf1d047a542078c0e50ca100c201040e0cca31fc63f25751aa607980a722711a3e29494448ce3152c7c145cf8ce220342e7463386ee1b440f292e1015a0d542f2821d0af64b3c02581b48bcb0d5405692e106662a8410e45d1a83a369a06dc2531d4d030e06180da8b9f030c3d345c383ce087a2c3c355039d15fe1a981ce89fb14c4800426b9e9e511436c84fd04d50ade1b082b68ad718cc37185cf08b1141690b835304b60bf48cf93d50d520ac427cc19d27b910de3f187e9281653321d6d3151e8e04fa116c3470459038e05f80e2872b024ca19438ba5e651a4a1b826686271bfc1d742b986862b32159c6ff1f2d066e12d944e83330664506819b145613e40cd8a2b0332283419e835f056626448448a01057217441bf42b98332512450642b3833228341af819b14560cf418982c5030a26a41aa8f3d039e287c50091db05ce3dea0cdc199141a0c4c162818913523cf450f860d033506660cc8703062606641a6836b056647ac4c842b386d60e6c16e8551075e3d8480e89f3144a249c500419994560ae40cc86ff145906660cc8a2b05720e54189824913c626f4162802b0c5e0d9441a883710720e5c7a7877f0ee2287c79e89a9030e493437889910c0e19a41c589f3234a28941d68a0103760b8412c8229056602e4216c11322ad0eb6910812b1eba056c288943301f64c7403990ae8717066412489e3005620e4403877106ca18bc2a289bd06d60e2c50081bb08de08a4113865501720c6c2f691570d96044c34091d685730c4c0cc824913c6) (ReplayFast.packedGroup 6 0xd749db4571a7e62a62290c33b06f9145e32c85ce89e70ce483744e7867a18ea266c34928e5012e013804a895b288c31789de8957119c504449583020ca43d2870c891f199c33c80248097156423f825108de012a22dc34321ad012e30f88551d49009e013845b1f2e009c22d86e5004e116c335804b004e116c39e86a10d7e00f43be404b804e116c3359223004e116c1b481e5069a074c39e8555004e116c1b4824900961b0c3ea817f00e21134a5a448d9e9e123222dc0272512116a246d14f0dad11ee291847188de008222dc02722fa256213cc66304f109c631880ee841b09c4106444d9a2641aa225c6d1119d10ae284850709a50f760ed8e4c87ab154c9a143cd808600fc25543a580c201948a3402380460054a1b849a85af362c16b81db1ae50b5e6bf81d71b190a8e02183d4850f141c288844c847315dc39542199e5608620ffc65b14ad074e28b8665066502760f3880a811740cc2ee92f5229101f62b886b70bba3f9c26b4027813a009c03e808b009626840e9846b04fd074e4d08349074a2822013c09d03a6482c03e80270096148c508846f0c5a24dc04889f883230d240c841d380fa022c02589a113b6282c1a481d31422064401541d391ee02760e9809d004e1564151870483a701f404589a10a4602740f2802706a2012c2ac866703a61c14164863903863cec30b81ad0fc6164c10e41d3813a15640e981ff0e0908568e389f883ff009c333807d05921a6c0e192eb061252620e9c07d1412282c013804b0ab2281c1e682d6832329ac41a409d8ab2009c38285530da207fc04e407d80fa0a1a07fc3511ee501f6013866703a606440f28351009615541ba86a1243a060403e827f035602ac10e821501fe185430b8239046a17d41ee85ea850f11c40e9c657004e064416481e522421a8411c935e818f031c0e9427f8ab211bca18419188f6009c2ac819104fe112c215845a84ff064423d80270ab21c1402585230c82377c3028667244601f4a648a150bea15d46eb4191804e1a6c2a986d1013b0d44890837922124aec04e930904a60cb41a88215043609fc14381910d95120e1ad835d13b111ee025855908fe11bc29040ff80961a0434d880d01fe158a238c04b0ab211fc2378dd288b70c240ff86270cf206fc367444ba1b2123409684d706121c1436486cd0cf2176c24a43cd879a16e435344438cfa203a03ec5550cf6121c9e4910b0a723bd43ee80010942180403e42a386ea155424386d122424c540ce82a3078e1912013c08b0096110c291802713d626844b88a0b1e761f8c3a094cf01a64f6450489eb0a860d0456643b18a86105c233845a804f0ec423d844b090e148c025923108e21f8c3f487410e3e48b40198026876311ec2a184430896121c0458523009648c44cf83b1006619a43cc93c90f764a144d2447b8116267419d85430886112c025846b159a27ba225c44b0096022c23d84830fc61fa43a0871f280600cc91189fe8907012c0e8447b8096269c291857d2349112e045899d0096150c29184710fc21f8c3de87411e6e04ec2378715089627da238c04b1e7511ae9e486b327b1112e89080b9025a1a6c95d84d70c4a0f5c23044438116012c2ac85230886281c4f589a108d6150c2af87e30e82500c50594cf01a63d3c1a087210db61e143348539095e11ec2668142888711bc045804b0896110c29185430abe1f8c3f487410e3e3cdc91680330e82500c23884872462009e4c3858d2816009c5024471827604244ff444b809627b42aa84e709da27c44c2858d025a43cc4fb89531cd5110e291899d0a86157c3f4871f0066534a03ec41b00fa0a36a14869f05190f7ea0587e2854b04b42aa82a485130a2451442db80aa12b2151c69b091d0a264d6942b13ed07fe34d870482eb13cc052801e827749644d3898f01ae27c2093c6d103ca19b2090c1210fbe26c2090c2eb05ca27a2086c60d288903be2a188628117022c1aa810d0a7649fc44480ef01ee049c050817481df222434d8553090e1344037853b020649fc1aa812101de041a090c35502e10436086887b01150436045869b0aa64aec08681210bee04ec3e782a2824307fc26b410d81160d5488485f702da022c34d855322120b6c09d83550d361fd41bc86d1081600fc090810d05020ccc14486ca85b717dc151c81109a107fe95d8e151edd060e3e682da8193099c2c1912281173cf404580c91422286c0c1927f102613b44ca41839452060c4064109a98643d447240c98f8a155404580c91eba2852064c10901920d7c0458a150f1a487c3e080b90d021f9a064c5450212022c79e85230096281c4f58a09068611c42af87e31e9e032436d8669262e13b44c441098116040c0848a1481230bf42c8408b86aa022c1c38090830715547ae878d021228143fc89e68123022c79e8555243a3d743c6921f0f561f041ac80b90d021ffa045c08b0122203209ec46713190246911809129320d7c0258559027a1c1419e81830f2a3d3c4918669061a1b220c1c381089651ec1758984827b52641af8545009604f2048d4991e7a012c2ac81ff030602420ffc0ed0aaa52641aa804b0ab2060c9bb86e1103a06742fb81770e8a05b42868705013a0a0440c418386be151409ec68123f103fe221883c8193282c8d289ea81230244064832910164ddc03e40c98122))) (q (q (ReplayFast.packedGroup 6 0x1a2c0aa89ee8d17151431a82ad0172487c0cc84db0b0a27c21f4c3830f220c241f4868b23be3dac29185072612477c0498ccd064e0de48a589d5144619a49d7468b8312120e138899887d31e441c184830d163dac28391df06124c24193914b200619a41f488348d1706244cc81551349120e2a2818906f633344cc81e30906066480188351e9e248c33484db134e4acc246c4e11345120e34a921e87071e441c184830bd615044eb8523067a2b3434589ef09c2136c2328f3d13da27c41da899c89071e441c189c513ae12ec38b857487070c243f380c5014e120c3fc899b067a0e0c24687948ff30cf42f585410a461fe2246c35106f6094c24647f988de1a2a3f3c7e70ff2148c93b89c309065362062c35106120dc412d88db26424bcc062481f861219ec1dd91330d9e1b2412f93fe903b0ed450d40a781ea477c94b80a70142141c0ea93fd02f91ffe5148f8f13fd1e463ff818b089e260c0c5837b24564a944c7879113022066013881189b606623c8c35d0976208c7a6876d005626543c89120901f3d0452a47ff8ffe1fe44c1480d86be46423ffc7f913ae1ffc405c9c31007138c2f547ff8a46536424180910b211fe6291904720511fd633d93be8fcf15641bd939c8ae715cc279444f831626120f9c531089e11140f994be8bfb14e42fe47e1a75a07e23efd11b0aee3eaa1b9c3730d3a0c0c092941e8dbf0d0c7a786de84d709ac3ca40d1864203423e7c35706651f163e281dd03ae39ba3e2ce3703b637ba3d2c50f06291e8e4bc90d48f370984075916488e311c441a91c48f33407c41c479181721e8a3c7c2e70e890a96152921e8d9b105c366478586e24daa3bec33d28e91d161af879a8e770b94a6b47218f1e3fbca16442988520b94447470f882e11a479746fb86e61bea36cc46923051b5e07480f9003d0436399869d0606069c36440dd932604344c6928d0172037491182d30dae25f44c384690c1a0d2435346d7915e265206ec98d0cfe1c0c0cc86d90a920b4c1b583af0a5a183436b872128ea0d347cb8a31203a0e6c4c78a4b149a0b7406e91968db318344ca855106d64de452d82d30e06424ca1786d91f2e187c387472b8a8e37c2390c61f016a1c3e3328cc68e0f034c7e246d786860d24519466d8c264134953882a821b26344c489930b56043436b83750cd9043623491210dfa24cc8dc80b9016e066428e8625021a105c2a3916c8daf1b5c4ca46d98aa244241bc85b112662b5236bc35f08d218b485d80b9201d162e20b862d0b151b362a392048d7f0cf447546b38fae261a336c60d0cd9107e2d8841e8d4f0d8c478469f918e1ee4415924c8d2f0d2439d467da4462932072c0e5235119b652791ff14a919964be80991301196e1aa82f2883f1bf405b89330a6e107a32cc355024d107e2ab83790da2107a322cad5221118ee237938c8bc71a7495d88e10bc6096c1b986d11475189e26f8a1c8c2f400c58c4615852e0fd60f5801e87cf0d441b882fd04b6467c9f7829d25e64c8414b80c507e90ade10f83e6835b155c1bc93012241060e1aa8182822b045415b41ab81721e3a0c1c3790aae0bca0a4c6d106a21c1c0f3837304b64bcc0d681ab0292087c95d81831edd170e0f59390853f0cb4191829e87eb170c1fa4605866e06849f6831b04ed1646271819886fb138c0cc804b80960df44c6444f8f264eda1bec04b089e062c19e846f244627f4173837d0f321eec2918f388afb11bc8dd444f8116012c504408b80962634025808b0aaa113c2748a1c811715f4025808a8afb22bc013804b0afa17d4582457d809611bc2a28a850b2103be0d081f88117061c4d2404b811604f42aa808b0afa012c1ba818101de156423f80270c22187c9a38ea48afb022c2aa804b06ea060405c9223082e261c4ca862d06c63f52077c0271301022e045804b004e22bc16486250afa062c89094bb017203ba2bec08b00960b2431291210172150c30292868117119c2aa804b06ea022c0c080b92446061c013855908fe15f430f88551e421c142cbc34f27c515f64cf90071359022e237808a8a7f471457a423b87da08ec2cb44ad88fe3c82045c0270c3e156442a88c48097012c457808a84e318c411640ef81de208a045c08b095a09c44ef44ad8116288a138c08b0096256405c85450b22078c25682ac811709c44f382710116012c23a922312b202e429f9007149914fe4ac80b92446155423a81870a7e113c2a2862d10c61c6c41c91c509d22c4a29fd007152909c602582710afa155430a42718116012c29f8959017215f451b845510461ef41384601869251d22bec95901720caa29fc1872446267c4d683610c5e0e5a27dc187133511c61b2870e8117022c27d804b08e214fa27dc04b0ab211bc23f88af0c0111c604584710a4611bc31689370af911c62a2804b06ca18d437488390e3611c427d8959017211bc22f457da4462c4229fc8af1645022e233808b004e012c457857c8117012c3c88027115e27540458a850a7e1856227880c8c0b1f84077c7bd01dd180632086311b9917de4d6809913a9022e4d6891d13a901f6045807c88530b942144297852e200a2fac5430d2d0fb61b383ec8bd7009c0cc41fd867207f22e7c33b123d08961fe82248b270d741af89e68b23009c4e6452185ce14822bec9c313be279c2a286d88aeb) (ReplayFast.packedGroup 6 0x48920a4c5ff038602da00cc01906fa012c36081988033052400c82690ba2008200cc269004200640cb8091039608ec12f41cb84b60dd41a9850503531a440e540198032052413f86e107d62fcc134802106ea07c40f28825262a009c14582810506361c6818de303521d548058e131b7e0f0c6968578803313ec0a48db317e609a401083750dc220940138701017a02fc11a87690032364c6a58d870552075c4d9470186ea34b40bd46e1829213ec1d7825489f705246d342f986ea4f040bd425f8ab202c412f80850f51097e2ac80b10e2e136c271835f05f1091626692e9065a097c99c8244889b2984974414984d200842ac814904b60bf49ea81a504761c142ab912111c208fc37d423b85fa096c1ba834b0d22072c34193ef053a4154023823b02f5052613480210e021b442ab8313224244243ea87690dc21b0c27d8255089a0522370c26900421c042ff82690042155c3ea80778dc201da3b4c375004e0eb22ffc6790cea1ac42ff470184d200842ac87010f22095418387688f23092438247698e0209a4010825506961da435e93e327f639049d482a08ed309a401083750e024fec3b4817b0af208d4020803f05ae33dc4bf476984aa34b403089591a2608d416b94b4848f3eb41234149829225fa380c5590e020c1c382470184d200842ac90830e091b8668993568d83136c4c7414989d205221fac3f52779112e4d98f8f13810f4e19683d2871b121c29c844b08320e322ffc1c3257513ee11f933525a9126e20d849a829317d455b406f80de052226cc1eb1ebd03b61ba80ed242e06749ee849a899b15ec2bb86ae8717524415043838bfe186a17cc6c1148d06b61c189ac8243078c38084ba80c711d44ef402180c6008409089d7035a276c944819927421e4406282f913ce27644ef84cd1f1d0be63a4899a835b276c944819905ee06b20b2ca990e5a2a22031c02113ae0e2c01084d900c60df44c140639306202c29189e709760d1c411882d1e9a1c7417c84fb13360594271806301a61fd40cc42f98696022c17c81991f1e276226cc31307150e5e2fa89c28717008409089da85f30be40d2406389d22782010c0210242018c1c589eb069a16440108063071627dc1b2862f2322181c1cb89ef004e066409089eb0ab2136c26c89f08d530d342c8c6ff28a509e6389835500d23d749bc93bb0dc209e40b68333257635f471244d986d64be423bd433015602941dfc1d5041d0eee354809d03aa455a1c5c02104e227120f4c34d0aae506c82786ff14d2155c1bc86d1258207a41c5406380c60084090898513d60c9e457859083eb42c43d9937080c7008403185eb09c62612031c021024227ac031830103e9083e9b4915680c7048401089eb049e187410d8063136201f477c820f1ae901f6391886c80c7008409089eb049e187410d864100c6261403e917d199d01f603e859080c70084788824f1362381c74381d71caa018c817421b930a061c4ce41f5a2fa4fec8ab895909b105261df900d257500860fa802127420c9c090802103ea18c4237835108ee0e1c4d080fd029227e440083bb11ae0cb41a48253136a06ec10490491c9a181c504843b043505261a882fb029111de43d8199085b136c5054327804207d49d081210f490af6934924d01261da2116c22d133108a623b8a84844f02e424d41f5804245f489040db84520c6c05c842d23ad008609081f5064e036c01083492512066423786312092288c17b811989b628a2010c791018a0dac94481991e8a0c2429285590c8218bc26d822701fa4cec17b931b023211bc23f8cc10042058469b4227805620e43b8862f06ca15044dd89ff03761a243da822701720c6c8ab81130579036e0fa812114221e9401381990c5e190423784db09c2282c50388d7081a036a3d2c27113910c9e1938749135a1d241b5928903321eec3d2926d030202e419589a48f774a240cc82f70f4b136c4d342f786d603f433d926d253a1f7417b479186d6093c7a247499ed633348ef80a70c03141c8749398864f268407a92970a0e0d4c18480a726160c9c6bd41f583ea048430089890c021d244d0837d005620d47a78f3d097627223a4ca110c0318044ca836512fa18bc0158397106a26347a78f3d09762602300c34b06fa180410285908c0318042c88027070518061be89ad1e7a09c44ea408b840a022a17cc36b05f214669be921887070e0c4cc442389762662102c53d16d2108c0b941ef8a3207ba0fac1210a8607d41be898d0c0226520fac5250c821d2431a9003106a20ec7a787bb0f2226241a486db06d612ec3348981004e06648c2897f09b60c1c1f3898f04ea14e41e081f5040a3c743d247918a4a061c79d4749932a061c2fa880313a91c5e27184db14e50e361e583c907191a561a8881e8d1717d4520414982921d2209ac13521e118fe0f38f5e89cf19ec1f4c48b01e2442a1c1c635045904861c181890f2204844eb899b0f564a940cc81ad89b62782090c38303121e4409081ad133a3cf42d589ee835b06241bd8351014e0cf41f489ad06f2155c0d693090c623d9c10443e983120cf4062899f004e06641bd948f02ab0b943a24121870606243c883e9138a26740aa89f7260a16244f7812109cd16268848123224221ec2ab86d10a7a16144218491811e146c24885830b121a4c31f415583c6)) (q (ReplayFast.packedGroup 6 0x12fc78440c9866603247d140118022120c0b242ada8660e0c7af401181f20a9c25a855900220c2c07d82ad01d715e4075815a855b0dd4094812324c206740c0850f055903ee07d83cb00ea120401e9042802303e415380af053e0d5c00881b30af20074075848b055b4f5c03d41b386ea048c0ea819d0cbe06ca008c0af01f20d5c33b83750026005400883cb0bfa197c348861b007a4caa14fc0f9054e12d4145829f0af203ac245910a853f0dd40919261033a442c2878180851703ec1e584ae85070b7c8ca424785be253a08dc2e1023505ce19b824681f30a2c07c8173049a0a0c9828523087a28744ff8a0b06860d6c16f89cf0c264652145c283015e27c2141c28302e50936034858882e709340b989cf04e22782126c17301f201a44748199139e287482688231e9a03cc3ff4173853e05cc14584db033203e490f921d063e4b4c284922325121074010854521b21a0437b86e681e73d74126850701e600f40b7417381f214f40348811243e4874a1b831f02e6039e02f831881a319041288705215501a6a268069024613e40ea406986ea15e40bf80e700d2143c068429f855a136c0cc88e9244600844f3945b140909367ae812b0e4908f619b8b25048e2c4a0e9c6ff056903e607c829f058a093489080af25120de434d82c106ae436411e930503a50b1607c82c4849b093407c829f8bea273a126c0f90a3e093414f8971058a02bc94489ea858b136c16242ad90224a24508429f849a147c07c82c9015e0a7c15687410f2a234c4e042c98a8a0b24a0182cd8e820e8a164c0af204a2712156c0af13ed0a7ea0189f6849b0a7c12689a0853f0a2c07c89ad13320ee44cd428b91d22042123c2df0e8903e605780f902ba062412393050516273c4f88a0b13fe0d1412c930513fe448405c86ff222202dca0e86250ede2782145c283048f03e40c4855d0ab60a2c4e78a0b251206645148f6d048e208c910862d1e9a1ef405c8461097a3e42145c18902ba02bc26d819924464a2447489f9045a27244f5847113b503e64d380f9050721ec40840f981f2269a140c62d048103e607c824da512204207cc4db033223a491180f8833735f446440f98a8603e45478aab152e078c31684db055a0ea455440f980420cdca64824d01f2066c41e871f06fe0bac16f8a7a8337400c2b840f98c822a4c5438aa3153218c40f18c2f063902be0cd80f9015e02c4025819906fa09fe91592a50d8102c691592a504d200842ac80ed033202c40c586c0848b47145a2412f8a7e2bea07cc30904d2008444f812f026a0b4407c8041054104be134802106ea48740978244845b26b40c48a1083370c4c0cd834b045a022c0cc92a509c61b02116c19b015e0974057822d08de26047cc897c845b061c316822c84bf0d8c31688d884bb26540c389ac833709a4182836b004248747a2819b0626227c122c199048a091e0cc84bb10463d3426d87fe848b136c4e7424388de09061a390b68477271c8e289d4815f09a4057802083db0d8c2c541cb8c1a2c120a4c3090cce1a6c16486390c6e070c24793db0d9503a634b87e2815f02bc1ba800d01d20c249828135224202f405f86d705420a7c72086cb0d9e1a64376935b04aa090a09ac675029103a600680e9025f096c09582fb025e488405e86d702b503a600680e906ea48740cc8309113e04d433c81cb1c7a36cc6c384db137607740eb8dd70d8a364a074c0e901f2054c2bc41cb815e195a0d9c18103d6429a09ac2a1008206cc5b884cd0d9504167a6844a81e34ca49368440815f0dd400683051e8a066c00693a1001a02bc7b58ccd0c02477a057c559015e11bc23f861f10aa372a057c00d2512148c05780f1001a0bdc944819909b617d457b40af801a148c94481990a8211bc2af87e31e9e0a2c7a78741001a02bc1a583050ab249348a2938324d21bc4303825d01a6024c33482a100a611242408391017a3d7a078c1990d120d8c2378fca815f0dd47a2830506960cb40f5823102f604a436b93de80ef45449ad85e709ad006629e8623059900362ac826900420dd400c867b015e03c4025837d027a041405f847f00ee17ac5f48dd3075a1ae46a384c1001904160578269004203c402581970e0103c61348021015e065c00c867b06ea03c4082813509ce067209ac67b06ea156489081810f22143c9e3827e820b09a401080af00320dd433d819701e2079417c83e9033903c629c83cb020a3f3c25889791b4102be057804b06fa04f40cc854103964a9400c40af80324a940788255003209a4010834b060e528c140819d224209a401080190ab20c1c14082830cf60d2ca51819d04be0dd49cc85790a224b1c09f80af00da50cc9d5832d048d03c600c867b04d200841ba8559047603c417e83e90fba15e40ce8283258e060417c80af0a1e14440f684430c3650ca078c0190cf609a401083750ab20a04078825b026a4f542bc819d05ea007c38281eb0482461c36440f180320a0429c867b04d20084122832305f2067424580f10715091613480210032156414082830cf60dd4a518579033a0bd41e982450e0a4ba422686c6851712ec54942838cf60dd42aa83a707d200040ce849b202d0a0633d87dc84bf0d2c1ba825b27aa1a0c14e93ef0c2908ee13485e90041052633c814883970df4291855f0fc61edc4c686650c1a) (q (ReplayFast.packedGroup 6 0x1f8c3f48f4f0e3e1b6c36e892b0cd2181ca1982c508360f041c1865904c218ca1c1c4e114a10df62f584e30a46150409e855f0fd21c7c15c838505d628f21abc2790bd6150426d8f3d01f20ae453643359fc20042193c011130213a44e7413783d20c9c2a9802700960de4884912126f2488c09b8319066a121c346433580222624505880913f10c9e0f4819904f20c96271898884f30de42ab82690da200443c6827886470ae4504431d9e7a0042025c04b004e004215bc5530da2405c1c68f1d1fb6034c3348430856711bc42789c483d307a415980112242442437f88af255225e43f8426184c20ada182c5f513310bee2fa898083d30c9c17d802104d207a217dc01113060044138c27113010be6008868a85ef4c4c16842cb801a2612162cf1d286505be67d8f1f02dd0af60ea817c856b140c22c42ad886e3cea14fc4370abd0a06520828114a90a4e2ab86fa851b0d043f194250fd10a0e30b8b5684db0cdc8d342658c1a0a0a08dc259023502c6058800c847714a48cb4019a54a0062045c34f011508060238200840b154432d41f3830a148209ec13d01b907be1a7820483d7008458541b382820032052c0a50c7d066e134802081f305041be40c98a9615aa011c337004502ce232855f0fc61d047a782bd0d2d0126175860480470d6ca6a40118022008c059855908fe11bc30f86ff10aa3c82011c01106f2155c07c80490ee6012400883790aae1b4407c80af0192448409686ad090e134c011942900d6198c060808d0f9d03262378199015e0d5c059804900220de4368855908fe187c1288eab224250dc06486ed03363aa409584c11ab9032614990a48093004407c80c901ee0b44903804903d5032607c80110b1a02cc237855908fe032405f80f9017a01540088379033206cc03a839103aa095498c879b04ca0cb499b92db034e070c1e284ae83d712bc0d3c1eb034e4aea0d9c0b30c3e215427089a31b9503268908010816700440d980f90ab21b442ab837926f2442409180c90912145418586ff14d2074c50980b3261250ca0d9c0f90022155c1bc81b3240e01a498441eb834e23ba0e6d32b1fb506de2fa89c8836706dc00881b3015e0d5c88483790da20b2c98141b7836602bc1ab801106f2155c36880f90ab2442409481230596032434883330a2a07ac02a81d5079612bc9e9803d286506ce00880f9015e15640d992bb06ae0de436887df1afa06dc0e28f6f286e4c1413341c5825650020dbc33303de1ca4a1941b380224aec07c81a7020b0a2c16840c98a72146c20d85fc802300440b1810501f200440cc865d015e116c2aa812d21e61a0406481b309560d7c2b188351e9a119c4e689ef134a05740c4940b04da07ca0d9c10501f200440cc8555025a43cc340848709a60f5c0648545243e02e490e88e906b21b9c41c871b08c218d41d889de82c74a240cc410581f200440cc85390aaa04b424384d321e60a3436a84190991032607c801103321974944822d0191032e16f9094816b157c27084651039004605a80f9251615643828011019603e442a861f251615640828475095904164068a08819703e442a928b0ab21c1430f8311095902d6008846f0ab211fc30f80b510aa32fc07d8dcb0196058c7cc90bf139903ee2fb8a2281970044291861f08de156423f8541135a269442a8423082e31b441187a11e9a12e47c8401181f2161400840c98bea2752008c0112442032c7ae85110a1e0bfc09580f90a72156407d80eb02090046064801108de28143168f95138d03460c489f88197032400880cb036e1494502871513f1032e00880c9031227e4095822d01f2156418180fb01d60342064c0cb019200440d981b7825603e42ac830301f603ac9ce41b395462a348128a9e81930324065c30b01f2004429c855901f6032c0958f5d244203ac2878511020b430402f94332466186c2c0824f206a44da065caa30e5a2a32064c01101f208b42ac89a1133e11bc7ae92212366144407d86070389004600882a701f202bc2ac829f061603ec06480cb0cd2483412782751cea1af443686f1020a208a065c0c900420a7c1b592f90ab203e418580fb054e02bc065915702fe50dc860850f0a26017c2fe94331dea02343c181b72476099c237833315ba0e4c17b40cb8192008414f836b25f2156407c830b01f600440ea81cd22b20c9406581532539032e1a085250a7202bc2ac848108de1d7c0a180cb036605e40438447041a34e46e7816119850736064824e83670604287910b1dea034c1e4816901260ab2065c2a70e7e1d1c7a6882f1eda08ea064c55901f20a7c18580fb06d60a9c25a80af01d604a409181d5033a07ac26c81810126143c28980c90ce606cc06583f506d6156407c830b01f603ac091819d0302143c1c982b502a64f5a065c1cd0d5d0326185836b01f2004429282a7015e442c77a80d3078203248ac833502d21cfc3a38f4d105e12ec11d40c981960e4c064429f80221564382829f04a20b1214fc0f906ea0a7c0bf817b0a1e02fc05e80550bfa4f5c00a807a853f02bc07c829f06ae156415380fb03650a7e0088559053e094438282c485ef12d42ac92f902fe05ec28790c11dea50cc1e0843908de1aac164cd5d097e3a52162c6411b4e3aec0c4822d0c6a276a15ac4b50ab2120423783fb1e1612f479341659ada) (ReplayFast.packedGroup 6 0x1834a1f90408117021405a808b0332138c010834301160dac0cd852300aa030c79e8fbf0a7a03a431e809308de143c09082810a46400c41a8f4f0db619a425483c12309048602a8a5502422922061c19b036e260c04581990a8202fe4c694750686261205ac9db03d20d942a280210686148c02a85590e0a02d479e8251186e2724949860f03c61b7c41a40b58a8a021407c8a5d28ea293a059caf90b1e2c6a042c011010a1b94059402f85fe00443c2832d1eba141c2879221286e4ee40958021068609a41a68523106a3d3c36d86dd0cd2181c0ad810f041e12a4017821c816702cc01083430022009c0cc81410a46003402a8845135a266c4cb818d0e9a02d441a883710723d3c40386db0dba18bc30480c30d0e06f42f785d50f6a114c32a40b580aa400c4d640b3810a004401381991fc23cf409b83bb0172136c02a8a2913c20cac50e40ad86ea05ec0bf80bd017e143c28382da810b26840088fe104850036042800d03a2150405680b306be148c19e820a816702b404280af001a02d437980550ab21c140598085015e003405a8027018a0744379835100aa27e47c78191103e282a059c085015e003405a86f302ce2682056c085001a02bc05a86f300aa15643828085015e003401381d100aa136c34a8a28810b02b404282cb10060aca056c1b308de02cc0568085051e27aa059c08502ce2672056c08500aa27da042c19d010a02b4059942b0a8a091c2f58199285614940fa898f130211ac114898a848f149425a84e3230a0a7c4c7419d810a059c4be84e30bd60c12059c085015a03e42a282b9131902b60428247033a059c02a8289132a138c276819908d6286a042c28d015a0ab40e884e1002202d4372808504c202cc50342ad802202d4372828d015a14940e885410e2a0c8a059c5390a4a07442a080b2815b02b4146852503a213842a0816700aa0a2450d829f8a7202ce1e080b3076902b60e8854101590a3600880b5033a1b9429181670e2a2682075c30301d5091e07c81b6836700441a686e3016906760b3819c81d704ac39a80ea833b01544d6416782ce06740d980f91e7a0aca103c0bd27b9059e0ce820702ce0674271824682cf059c0ce4247811606620cec19d05f6091c05a855904923cf431d4247833a262402a80851329067605a81378f1a004205ac1370a8a067401080b50a4a07d6166922c816b07d405a899a83eb067407c8f3d016a0e5a0cec0b5033a074452981f5011628c4292805514aa18b423789370cf907d601080b5033a0744527833700aa203a0e8c5eb0021067605a898303ea067409b80550c8202d4010899b0c5a074418583df1b5907d605a80550ab219040fa862d08de373423f8f3d05f107d60ce80b500aa295494584db1649067609b8085016a276a09bc0b500aa279a05ac47b0169022e944808a816b02d427180550bea17ac4ea40e986d614f41a78fbf16d21f6c0fa40b580aa265405a8021048e148c0ce826900aa0a244d68539061604dc7ae850f01d2074209bc9c1140a09d498840b5848e00840ce813706ba00442f585410a4609a402a8289135a0a3405a4137833a015401081371555091e010804b0332150413480ac83d30154508419d833a0cd40dbc055132906760108055033a0c7453984db234a29d4417808b0e3e29942ba8f3d149106760108055009606642a084db05722dba056c05514460ae44fb405580aa1b4405681b7015e155c1bc8021221244843ea93151e8e0674013813f061204d609a9312836f01540f48247053e004422781b6853f015401083790aae3cf401383550f1a03e40cc82f309b62962123c99d031227aa056c0ad048e02bc0068309026a0bda123c0550566015429181b70bd61504237855f0fd21c7c1238279a53626c2123c055130a06dc291846f067a17ac2a08055260a27a41ad904a836f01540f489ea815b008402ac0ad03d201540a081b72456081e1768523129d06de05681e900aa0504915816789c617ac0db4055815a07a40b3922b02ce21ec0f48199260a155c1bc9379224202b41a180550312267c1ad82df09b6269c12385230ab24b2c984899b011e16ac8ca8207134901560f4887b0332155c1bc9379224209e426d8a0b08de0a7c05e82d1034e015414584af14120ecc30685be853f07a443d819909b6282c1a18541224202e42ab83790ab24b2c98489db011e18c43908a092866181c1044279815a07a44d04247817a0b440d38055095e0f1c246416782ce148c156824682cf059c056897c848f059c0f4898882cf059c1238525002217ac2a0846f053d091e9828523015a091c4cf416783d204dc0b34105834e041209bc3430a46098400885eb0a82156413c853908de04da13cc0110bd6150419142618022090e21685ea82cf07a400885eb09b602b41a185230a8215642378aa705723f5c2af8aa50c0e1f8c0528f4f0db619a4145852a814b02940439438826f3cec7eb87e30c0e1d0434b81670a2a0e52056c1370aae0de413c80ad0316148c130898f05e60d544c084bb105e1c7c0118987052618941214261a34a20bc38f84db0332488c0118986815b02b413c8557026e1b4417d80f905da09841938199090e405c20d82b6864f02b413c84e305f5098629186bb064d02b61ab927f0bd6150413c8557026e0cdc2ac852309c60df4056846f0abe))))) (q (q (q (ReplayFast.packedGroup 6 0x66403486a31e7a00bc29b90db005a006c00e839108f901a600887c10331015600689f5140608ec513402f801a27d44f2802f141d00ae006805513e9004601580110f1a33348ef837527c23daa015c01100d200ac2f0802b002201d404ec55103ed00ae010802b2516027400886e500550276006834f144e26fc4e981a1067e19bc29491a50c1e1f84414882b06361de43b5827d239a07ea015c02b0116003450182df0686004404e8069144102761ad852d0c1a4652045c00d141d00ae079801180560b4c01591fb0022022c5838817161a009c85c88ab15cd022e01582d3005647ec008808b0a92009c85c8465013a02842c284a50a9249c43078af309ba2bba050c3650dea44a204ec36515da183c894408b8056205c8fd801113ed00ae0068011005607ac6668f6b1642141c28e8f5d0e92029c9968b15163a2bac594868925a20cf4309854928e21b9a015c00d002200ac3a489f4805700ac66691df014e024c0254085a6e61b6a025c00d141e288433689d28057003400889f4804300344fa40118022422416980210056205c02580f7047a2c6a015c02100220b4c844866f0056205c85c91a508ca208c4148f4d0ef2012c069808504f62c5c8dd8ae8810b2c3c7c78b1e8043004484484b5004200ac042808b2172119402580f7145205cc8dd8af68117021425a8011004242248d2945b10463d349a08a04810b00ac25a801100420b4c85c8465010a012c07b8b5d0a9202ca042c011005612d401082d3211215448d288231e9a04bc26e8085098a09145aa40858c82094430f82830c260eac5084063863e4b4a025c5370aa235443a781708057009c008c00d13ca0034015804b145e4d04008883514423d3c2c28055a34a289a025c24d260a00be006835d06862884501852d04c900ae015800d141e28bc9a0928b106a244c513402b801a23e45074027a17200b47f180a1004e00741c840279e7a11f2010d10902460de489086d10a6e154498492cb240e1242008c00d0a924d040b9883914061c6c0d59220801b0044006802f03160dec91580210332012c91185550162261c4c282df004e260c35082070faa02a4822846301a608ec4c74027801a00bc0c5801106f600840cc804b01622614911898705be009c4c080550ae62652010c02f001a062c0088021130201542be899480430044006802f031600ac4c2802106ea01544ca837b24560d540f284db131e49fc07182f302f602742898113043e0ccc4c38257019500ae008800d005e062c1bd827e804300bc00680110316260c1388011001a00bc0c589830042066c02a89950a8a0dec91583551e7a263409e863520060cac20b84db106e20e405c898f0efe1c6c29d927f212211640b88107097e12f490c86b280230034017818900aa004401381990056018c29189ad06ea02144ce80c5133e3e3c41a8f4f268a19a4184931309b603c44d3408580c60034017818900aa26b4291802b0022009c0cc8085134e03ac4cf8f8f04b20b7c41a90951e9e044c9a286690159021640c801080c700443c6802b80420034017818906f60214031899b005620f438f826d291d018e017805506f615643828062810b00340178011004e06640c48055135a3f8408c4063802201542ac8f3d08de190423f8110805f00bc006808502be48ac031819912b202e40c380271302015412e808b130e0d8c1a4846f0c1e23c2031c085005e003402a815f04ba061c04589871f1e20d47a786f10cd24934303806309b6263c25a922b06d63db422a8981230a26341a681e50e7a245c217929d066602ac3f2408b810a057c0068187005e018c91583010e7a260402a825d06920c3a031c08502be00bc006805504ba061c0ae80211306018c0cc802724462604238898680c70034042802f030e057c26d898f1306066c915836b00aa09742a28559017e00ac27092f90a7220d44c58f4f07823db492686f11302181c3349433253a12a40558e22805f004401786e5001a00bc0428011004e06640af80550ab208b4031808b01a2097c26d883514163d3c92686f10c0e19a4052828b03aa02b2045c02f0022009c0cc80eb0859018e006808500aa057c116862d08de15643828f23141100be0428011004e06641a4855909b6022c1b580af00c64be401789e10c5a02d4104402f81160dac03192f9015e004404280270332008426d85590c5e00ac41a8f4f249a1bc43038669005e030c1459433014a0efa061c9ff023626ea017c08b010a057c0174063815e02141a480c313be018c85f40c3815e022c0088085004e066401085410692057c317802b28ea26e408d802f13f902be045801106d60214013819909b60d2429280550ab2279c51480af25f211bc3188f51016b181c23b40af810a01544f3834914460c4484f408b801a021400880270332136c2a083490a4a057c02a8559045a276c505802b28ea138441a8a0913461d047a783c1249a1bc43038669058a1c1c94e4085810a022c05a80c3001a03a410d866b015d03a6006805504ba25f41a1846f09c60664013922312b226644cf80b90c1e1a9a061c97d1336015440181ac816b022c042922b0019022e042808b0b2e02d407c8f3d010a07a44e48325097606644119223042902d6042805514ca18b42378523016a3cf41208a42816b0214237855900aa1c145328a5d08fe) (ReplayFast.packedGroup 6 0x2dc0778021028a022ca2288231e9a05ec05593f3019505ee04580e70a624484065835f29b24884789414585fa08840a240ef816e03a4077817b224218b406540ef81d202dc0bd860f01ce14c4077808b2242511406588230a962522077c60f068a4e94065854b1eda208c4158f4d0ed603bc374417b8c1e039c1a280ab01963db4411882b1e9a1dac8ae80ef862e03bc07140b781ce03a41a2815d023605ec01082590326070c8e580cb115e442489080b7017218943b78119002a074c06889790f46035c0d7947701c5070e37f91cb0195064e0bd811b01d2039c04580a506b6068a0bdc11b01ce03a40bd808b034e0d14298860f232a0b94071417b868a0dac189817b0326032a0d3c35906b60d841b1808b002a032c37f8620832714c40e1801482e30d943cc86ea828b0054841410d8116033422240b58a6e35440b8936f00be42f2055d3a5244606642ab80b90116039c2a38531260a3c4c06886fb2552189411f8193021a008408882ed01561aec07440ab83ca05140738021260a04dc068942b2212035c07880b50e22069c05583cb0c0e0b120f7cf61021507ae3a58dfc83d31adc43641df9d5a192475741d58c1e183455a41d180221eac0cc41cb8b8217142e38e668387183c3ad86dc837b4a9478941b7a02e0c520d9c531030a53620d8c35d03c609ac279418b8a5a062a0d6ccaf02c2346a0d5c2e706fd067617394d6833717c40ef419391c21c120c8c2d7029a0544683418d863e4cc20c5c60d0d3d06262859030830f205486d40e586be03920bdc34b113505b6284908e827f183c1a3835b05ce4652086c10d10c504f61769460803347ec2a78379083e4de400c411f8e060eba086d2b90f7d014e35b88ba802b046400a811f02da09240748347021a04fc071805302f61bfc010813d019606840688187104620ac7a6876b238207e20c3c02b1eda4a2c073413f81c6046c17082e900420344189933b019603c41b191b0821b038c08f824900a600541b4810d23b2032c0748021034238fc316813f1fe2390a0bdc3690696096c0d4829c821b05b4071811f00a600541b4824901d205ec08691d9004104360d082ef05c2034408d810d0e6603c411b866f0f8a098c2d68e3a82f7101c010824905c2046c0c3873282db092407480e300a600540bd8021034205b41c98e10830f1e0c0e1946d0b661b3a0b6c11f00a6005412480e901c605ec01081a11c1a04fc0b686ff01963fc43168e0e82f7092400a8053023e0d2c0bd832f0daa310c9e9829c82f70d2c029801502f61bfc06581870236096c1f6829d0d6208ba0c3c24901d2002c8e580e682f70d2c0b6c0532259047e124816c80a7092407480e3060e0084180830b0236002c068833f0342039c08f877910523db200ac24900a60e3c0b68369060e03a41a38047033e06bc0d8946f004200542bd80e706020c2c133811b01a20ccc3bd811e82db183c074405380a609243914053833e09241b480e90c1e0d1c02980e7254a03c429486dd10561dac0fd81f90126078414b913880a70924074816d00a6011c0cf860f068e4934411882b1e9a1dac0fd81f90f02024c0f0811107da1124143811b08ca3e5431291c501961bfc8fe416d86d20d2c1cd9257042605b412485b70c0e011c3c1813f06620fb4073811b249a208c7a691c50dfe032a0b3c20f2865058e29a9282827f15dc9e2413d80420bbc07141158c1e072a033c2e304b24392005c00b12b202e40f7922305a6044403388af0195019e0f6811a80170b4c0cc801101a2002c09e819905a6019c08d81190d1218d4a2884df106e03c43bf92a5022a0082033c2d306d6002c0cc8011027a058c96392cb0aae032a005c17b02ce04f40cc80112242442403380bd046225e4005813e82cf04f41698199002203440b392a5030d05ee30e830702f5061e26f80f082f704f40cc801105a610f40b3c0d10236008449280ca827b04f40b1d15706d605fc2838fbd05b201140cc80110fe104f60cc8011069e04e49ba40cd8c1a0442005c36b069e04f49cc817f019a002c199850d16d104f61b5834f0a0e144c3ab8b68826f3cf4789411f84b2035c08f4131881e010c8a140dd829e04ba006c00d01b904be006912a8243003482e411b801a280a08cc00d13c904460068a20820f003427840f9801a13d207bc00d09dd03ce00684f681e3003451340eb801a29c2074c00d13a5039e00689aa81c700344df40d1801a264a065c00d145d030e0068a18817f0d241a1899c816b02f410f40b3810e508a058c54d098902be2a890bb245e0e22012c6d30daa0092056c6fd082215b2054c1bb1ca1029e1bb8e18814b00345078a0305be27d2007c31f001d028e29b9296813320b438e882b0ed60ce404c878102d209bc0fe406b80d64032050c409298501960068011033202845108065144e14a401789d313ea183ca228823105e3d3438f93f3004628bc50188e506e604241ea83910f9a4f740c940a1801a00bc4e980110332003429692010b5611a41208a2f093a2792034c0110332487c90e88e9286e0c7c0738edc80cb03dc98b8487070e481c9ec8321014601a40ab91f30bfa1ad403284d680c700440cc921f00c64872034c53b01ee121c90383cd10260a140ad8131063100be00e801102c500763c6801c805b1c4c1aa817102da1e1c40a401d8022)) (q (ReplayFast.packedGroup 6 0x3ee0ab80150aa205fc1ba8fd304a64ee400a81571fa615440bf826922124c742629053211a015407d861f10aa0eaa08ac61f1952327c6598cb103b2075207dc61f022a03ec659405586520c7c02a41119c96038c724410d9d8e038c76840f987d603e2082c3eb076d040e1f583bc81ef0fac07b40f387d603ca080c3eb07b5013e2f8804e81eb0ff402740f188da013a077c4dd009d03b61fb804e81d30fcc02740e787e2013a071c3ef009d036e1ff804e805b00b473e40af820202ba06bc5af02610096012862881ab0fe402740d188c213fc22e40cd92660052065c4eb009d031e25f84bd1abd02f623c8014811b356c2608e9e811714d43a14089813a39d2036c62d1451012e852804b03bd01962b790da80974294325864d1d690126316863113cd011e239804e805b39ec3258e8080570f640274021899a4b9200ac02b002a00841a9802d01aa1404470806d008e0ac42ab808d01121252023c021002a00ac17e802d0d3a0d4c06a825b233e4ed433a80bd257500b60658021002a00ac92280f101ae022c12d83530a5200b4334934510463d34801811906de06a2016c0cb005a03a4010802b05fa096c00a835327620a740cf80470232078c024819501264774088404981ae00ac0108015009606941b88518808f008401582fd002a0d4c12d829d008e170c3428139039100b6010801500563cf408881970232152c06b877d011500ae0158065033100ae010802b002a22bc34d808b0092034407a81490232031c08880cd256e20ac3b5802d23be4bec07440c7804201240688ccd0029012600a8021020603c4294802b115e022c19e86670236069c36882e706f20b04312813f01d2012408c85ab20de465408887930c0e485c2f2876d03c2079c113822a809300ac16088af01160cf4010801501da0122032c11b0042069c00a801101a2035c0458065067a0b9c07881bd07021e547a792b702224a7c037c4e5009d019600a801109be0342015c0150016032c045944901160cf408d802b00ca034479a81370b6a0442032c33d02360d8c010801501ea4b8408891db105e1c7c10180e28057046c074802b01a2005401087ab018d00ae04582e706c65182010c0d70116008400a806501a20bb419b802b01960d7c1bf802b0196035ca24808a805701bc01581450f2900ae06b808b0042005403280d105da0cdc015906f023100ae06b806f01e2005401583550116008403280d105da049c12b93ca80df00ac06b808b0042005403280d105da0cdc03780cb27e618b441a86711e9e04dca16811080df00540c1802a8093189439c8110805703a406b808b0056032c1af8021002a019409e80d08057038c06b825501d200840d0808b002a019406882ed0c1e00ac18691d280570084074860f01ae09540d0855701b60ddc045801500ca034417683370526189439c81110a7a00ac3b1880503361944329804f0bda1194911816f02fe37fc03790b3082500ae010860f0342035c045801500ca03441768fc30eee3d3c9f691cf009200ac18b866901a60e7c94e8797009e1d940cd40db81d2046406b808b0042005403280d105da183c0d840d780160052063c015018700440cc404f809e030c50340c5890a1caa061c0c3214203148f79282818b1c0c061404f8186013c4b28a1a81574ee498e404f867a3d0406180c51266488c4fd804f11d2487c05c8a1b13ba1f1c0dd89b6809f030c06289331436030c062837b009e42e42328933244602ac4fd80c705ce517a063c00d1e7a46ec52240c5818e0dec02780c3018a286c1af819913160cf43c789fb039e15fc1aa89ed027a272a063c0c3018a286c0cc908913f60cf40aa89b6818b259406140bd8c06031a00ed1fb003902de1e88adb079d02ae1ad835f169d02961bb91ae80531fac2dc8029094610641e84055a2aa003a00ac0b70156046c02a80a5069a4a242c891590332038c06580150d123e3c0dd854b0c5e20e40b8877101b5029602a80ab023602dc07380a501160cec06580e30e76022a052c11b01160d6c19d80bd02320b4429880c505ba04d405240c583ca46541bf8607019a1e5407f8105028902f6045811b224202e48848113067610a407140558156046c05b80e701a201540458f1306760d6c17380c50da2155c1bc9121258a02f448680f1021a4be429c81b6817b1b4404581e5017a04343a884450042181c9a980ff0c1503160458f890195015606880ab023602dc02a80210cd60c1c08c8313019618bc13a80e305d206ec3208e5880ab02dc1a6836b015601542ab88af0dfe4f94322405581ce02ac08d80d101ae0b8c12c826906d6032c1b18531124a01547d481990cd215544ac848702fe02e43b3858b0a720442055c0e701de022c19d80b7015604ac065808b018a00844b780e2828b3d3c015412ba60a02ae077808b016e039c0688f130256032c89085e30156008408c835d0ea104ae3a9802107ce19a433d930f01b203c2077c0b701ce0d3486293a501960d24298854b06e2005412494752526044441a87411e9e1b6c92686690c0e0f9c010802b01de034409592f902cd03be06b816925f20e5205bc0b701d2039c0778119028a4e94065854b1c3a4a4a0a2c1e30c1e039c2988371068a0574045817b288a0d7405c882329b246543c4876d1e260b7409581b881df03a430780e70a62) (ReplayFast.packedGroup 6 0x66401289ef0032288c00a85510146003400b875309be27f44d28a1d0b0e273445590d2814700645118045033200944f78015211205cc4fe4045804a27bc91189fd05be005c006801911d20542012c015004a00348fd89a50032288c19d908913fa01140cc815513710116012800d002a006484489fd11d2054417289b8804b006400a8025134a15fc9528353014627f450e8edd008a0b9c26f81990d420542012c1850032288c01282f11371006600a8019029d0096298875306be0cec4378015088a1c2426585cf0b3e034c50e866929be06642a4816b01ca17ec2e48516802f006451180150ea620244d28925143a14dc0cc8487004a0c7c00b8edc804b14dc10290bb015e510c6a84019802a006400686fd0049006600a835b0032061417381f309961e5450e861902ce066200cc015134a442400c91210b4e27bc0b289cc82cf005426f8941143902b62d88014804b05a4504801502ce27341bc921d0186269484489fd2212044c70c93d10d0228746fd816f13de11f41bc83091c321a4c2a886f90bbe0094196835121764f448848123243a030c03a80ad211a0bd488d86cf1fe608720b7c2df04b21f5c3ba88be82d3059c35489cc82cf00541bc921d018626940ae8349211227f485d80b902ce282421991f70c4a27bc12c81d30ede277a0b3c1f1002a0de485d837b0c1e187c2e586fd282a3ae20b2c165002a031c4d281b30346003416f908913f9059600a835b029f16c44fe40c7902e0052012d321004902369f9862d106101a6063808c803b005400e8069029d00760058165002a007429b806282cb053c00a415194461a944ef414f829e018415f87f31aa1053e2a88fd302fe017c18f9374805f074401740a78bae17e43e18e2f037e029a0a6ce9301c63a820a4ce7701c639e20a3c0e31e29029e10b80a7227904962a6915100e22572090c6b709a104163918e41004238f207dc5070a12468207bccbd1b9103ae3818014815303ec07a80a8806b166c01a81028183059426084bd1ad100f601e931c816304dc01e8e2c811f00ac068408b887e1f4a028d14d01f1000e0018147000605041f1808a800705ec04584051bf2103c6fe85c5000601440a180f90f9241b4229810119aa114402e8e010f9a379a045c08b011e327a043c0870d420302047c03d1aea000c028817b002a066405890db21ba14dc0598fd3243e003482a8120811735d46fb800300a2050c0bd8425002a06642b6816d0162436c86e8537143a42844d284971412380c0c286b121b20032035cffb01f1000e02884b50006050c0bd806b011604146fa408b80a212d4001814302f6022c035cdf9081601aa045c4bf1a9a12f470282dd00a212d40018901057e461c682808f1a5a00446ba8015031205b42b6808b193e05840f489968117022c059408f897e353415f8d05029e014425a800300be05ec07b8dfd081e37dc24c808f0fe600340bc940d098a03aa047c49900a212d4001814302f6004409283911aea021c0478c9f02c2109400a89a70292269207bc4bf1a9a12f470291871946059c32187f702e101460bd8411081210346fe8df91bee01446fa80dd1a0a03dc25f82bf1a9903de0bd84111bfa01446fa840d1bee10246fc85c501ee36046f380dd1a0a00fc8c082bf0282353407c805b02dd03de0bd80511bea1fec7fd815101f101460288d0502f610246fc8169029a05ec2048df9026e014407b8d04829b12d425f819480a305ec09b805108f20534006416982f604dc0288479001a05a4682814d829a35d20b4c17b081237e40b4813701ef10446fe85c5081a37dc01f91811bce017408087b11ff603dc2498497032506569308d4c828f35340a38d7480a304dc028847e824305346824105826e12d425f816902410146210817b082237f42048df90b8a04143cf906d00a205a4080805b00ba35341618de682d312f425f81691c0901460bd84091bf2014425a84bf024334b46a6405182f610446fe84091bf217142068df70332040402884b31a0a4f640908d74820b05ec2088dfd081a37dc2cd81050f3a124c24b8d050327380c14a87ac82f705ec6fc80ed1bfa381c0c986c31be9064e0bd8df901da37f40718df70b5e381c35b8e0501d2050c0218f791bce174c02e82ab0326071c98e915f044633520c9c17b1bf203b46fe80e31bee381c35b8e05097a035c249875d1ff6041c0a8c1511ae9060e2a6901682f745840bd8143122a38042ed8dfd01ea37dc91d86471bfd05ee06a80db1bee100c6fe406b80d607aa0b3c2a7059e059a0b8c7ef224a380a0b7c233020105a61638d4c82cf1d846f340858cde02120abc53700223d8c0cc414988f241420a2c551002904f626b8409030d04e61949413001d04de1858026826b04d46e180e31b7102de02180b6826b03b407a8db4826315342b6856908124cba095c54d012e10140b684d2824f049c07480e31de1049e77480d51e0d046e70f80e31c2d046664c84bf195d03ee74680e31d2d02a60768e8880ab0d0ca6b4027802a055c2a88fd302fe0c7c02a8537004e01a49694055802a15440ab80fb02fe0dd41298157002a15440bf837500aa0c244eb40558232055c00a8fd30aa24c74262908d002a15440ab8fd3263a1314844817f06ea4b0c18480550dea27a44d8861f015104660ab80150aa205fc1ba93b91fa5))) (q (q (ReplayFast.packedGroup 6 0x38c7624009825a00141eb8009236e056c01f931d243d00b61eb80e703bd00260048154802700ec76640098336039423e40058012016400280130bda00d2009c059000a05b4152400980b200140c48065005a073c009804b1dce3bb4023802d1dee014470b85a302ce053c0b68037099e002201bc1371d8a059c25a8141102a054c09980711a62397c07c826f006e075c0c787ca80a352140968009896a050407c87c90e6e359c09b8ec502da059c0a784b5028203ec0928e5f05520022025c0df02ce0164002815502da0482009c16700b200140aa816d0026014c01ac137267a05540168153027a00d488b816904a6012a01ac0750139004e02c80050312019401681cf02da071c039813702820424009807b23da0494a118041006a037c02381431daa39b469a80f700a100d60aa816d02ce12d426880d90d6e00d409a405980be487a01dc0f51d81001609b803b000901460eb8499150500ee01f933c806b3b9c08d8d33197609bc24c80e10e5e1f2c0834005825a019403d8411081204dc25a814102b600ec14c805900ee01447608ecd1ac63b4424b81070f961f247e38737020600d40028cb721ce021c677407780ee01ea02cc0591dce169478740598b3616647744051896a01447328e691ab2397424b80f90f961f247e38737020600d40028cab21ce021c6754051810a3b9c6b58f0f00b20aa424b80f900a21f2c0028fc7020502162e381db017d00ee03d81310812135c2088137096a0504042803b1d9a35ac04580771cc9022e0eb80590552022c66981c10b9a088488b8f0c807704c420484d700ca04dc0a08077012e3b0472b803b03b2171c11286b11da1025e0b384b520a607742ce81cb017d02162048411026e12d40a08e1f1c12353c06a8deb00ef028403b407382ce05940bc8487074a0f340e9808500f501960b3806502f20e9404b4065808601cc2de84b700c901ce0b38043030e1c2c06b80731c3e10340168ded028501ce38583b3026e01cc03380af081a00b4765864d1d9d02be0b38043030d01ce0b38043030e02bc06b81670e1604dc039840d036204ac0b682a302a604cc03882a11e1e34cc06d8e64815f035c0b3870b008604dc25a81410b3a07740cf8e2d24aa056c20680f902da1f4403887fd015e03a20cfc1670e16010c0a981d502da10340c3c013263a0af2074ce651a2a37ac3ac900901f1036e13781d7127902fe05f80f881ab0e84045c08b01f1006e00d80db030d006e00d80e901aa3b9a00dc19f1dd9004e009801b00f5078669380e31a51077e0768ec0833f038c781418781da03d4772415988d2002a087c48703a500b60bc81df02aa071c0a981870d6200b40a9815902ce00fc350817d052250dc087402d833e077c0f0816702a603ec0ac80e5047206fc15d85b726b6459c0be80b903c600b4005846907ba3a8a0f1c00b136607b44e041e182aa1adc0b690d883bf04dc99e40d983be03a406c41df9d86038c76540a7814e03a406a8e88814f3a540718e8a802b029c00a4125824a0052098c131002902de05b8014825704ac00a415782ae005209ec13d002907564ae801483a7449c00a4183830600520b1c163002907467e48014839f444c00a41c989aa00520e3c29b0029070e0f78014816b02d400a41bf9bf600520c3c187002906f62b28014837719fc00a406580ca00520dcc5cb002905b60b680148313062400a409d813a00520dbc5f3002906ce4a680148363131400a41afa50600520d4c7270029069e1f28014834b212c00a41a3a9ce00520d0d28d0029067e86d801483373d8c00a41979ec200520cad1b90029064e705801483173f4c00a417b9aa200520bcd0dd002905ce3f6801482e315bc00a416fa11e00520b5d0d3002905a6850801482cf153400a41658a6600520afc6fd002905562b6801482a315a400a414f8ace005208fc5610029047629b801481cb14d400a40d981aa3b02064c33b0ce102960528014817f3ff49ac40bb8032265a057c5c726b1011e023800a814700ec08e409580563a5a044c14903ae0442042c15327ed019e76680d71d81015e1a491db1056201c3dc88230f7a3d34306852f02ba105c234862d0a96062c7c880c92006218c8c187a10c9e116404a80e70986015c05d87af0201006600a867f0032009403389e9068227fc00a87030016021400684df0a4e06644e380cd1f2e28142b689d908ca4272042c019004a019c4f489ff002a1c0c005830b0a4e515c4e3406780ce0206844801480cf00940af810b02760054381901d069a011642a861f1a79009608f80148033009400c801500164a3433f80b903da28a2012c0150e060114006830b004a01d40444045802a047c00c815f01b2005494680b9001614bc05f860d00ce07b44fb4025a1ee005200cc019019a066400a802509be0032012c703121d00661898015086618941b6815d002e27c494680b9003200348f581d3069a278471089ce80330054381854f054e10cc946836d26f2296c066814112f24b1c64b87d90101005e4a08014801700542a880171412002c006801913fa488c0cc8f870c4d006600c89ef0016003400b8a09002a15447c388091439006600a8017023e2822005c015002e2824005811f13dd002e00a908913fa005c504816914464a240cc800b134a14c41a485511f0e021450e4017808a) (ReplayFast.packedGroup 6 0x160a280eb000e00140e480c1002206cc00681bb0332006426f89a68023051406080eb0366001c1838011021600140e48013002a3e5c0224015828a030407581b3000e0c1c008813a8027051406080eb0366001c1838011027605140608007019a190407581b3060e004408580491a7d00460a28007000a03ac0de801121e6109c35a8401034500460a2848701d606f40b28007060e00140d980c1057e1d9c08786b50169001e0a280eb032e051407581b30182004c00380c122fa0682003c01501d61b3c00d85bb028a03ac00a803b0392001c00881b3003615dc9ad81910175006e0758369002a052c0ff4015807610440b44013956612ca003c14501d603040034011828a0d9c07581b3018202fc0dd80250736070c1a6861f0276019469e400f8c1e1a3a004c00d000625fa003c0870019001609b807e8007000c03880bd00fd000e07280070006010409b80271c59000e001800501021b12002c0050006002400880bd001e00dc419400f817a005400980c104a60e64052825503ca07c401a80c30332009c09b85ed01ca108400d931d007a06bc07f81cd0d7a00a4077802103c2003c6d48161196900a607780810182012c50540218102009c09b80c101c603bc028401b817a00540608255004e0164058818c8027030412a843b24760abc0c68058802301740608255010a08440c481d08007022c0048027026e01cc009801b08ca000c008802103ba076c6f580e71bd1008608d81d71cca038c72f40118182019c129400f95362a9c02a8ab08013022c7c6800900fd001e05e816e800b014c001c027000e000c0108005026e00fc2048011001e011a008ce971a360374744400f804e001c00180210142001403a8141001e3a3468f849900221f2c079401180723f1c39781030b2a16a42d08dfd1d5a06d4109826901c232c2007c4bd0022009c0038003004202840078005026e00fc05e80750052346474891871c92076c04e80c1028a00b49848cad02c22a0453e85ab14ed00b61bc81770c8200b46764029804212f4013800f000a050406e8d23230e34446c087fb1ff603cc24b8d210d623492010c1370006009c00381410041001e002840d080a3a5403a801f000e066200fc137004e4cf2003c4b5097a3aa4040816f037e13340b840058006001401a8199000e3e3404a8003006a3e340548435087648ec021819901ca04dc01380ef01da309c73c8d1b1d3232bc0078061013e3a8408f81b7019e007c04180290062127c40d4031826e000c36540298052177c74d4029984e10840148e9d04e6183c0184007826e000c0138007007d001609b8003004e001423e8ea3007e03b402183d11d2a15dc1f040058006009c00280b707ae02a2001c027026e000c023d33d0331000e02f800300b6011a001c4b51042000c03483990591000e02f8027026e01cc02f84b51042000c74484bd1d221adc0a640038102017c07184b510421b1408886c5096a20846cc813700be052405380610022009c1cc807b01623a7c02081ad0556000c0448a7a80bf12d4410841100a63a5425e81550d6e3aa202ec40f000d016e20780f080a705642328070808f119402380a7006a208201fce8b1d4639ec06e8d1c804f054c00740219cee39f40978d16801f003c0a281b103161984055400f831605140bf831f001e047401792d2801f003c09b815b007e4c740c5400f8182442409b815b031602cc0a2866102fe020412992c320a6008425a8077001d00860138141033204f400286b707ae008402981010c56072c757405380d61ec2010c05d00b6355a007d2c30182094c09b80530042017c18f800f04323ca411c82992981017e08280ae80a74b0c0608253007e04dc029805f022a01f44d740778332009c41086b701ad017e14c86cb099a06d2013c027028a1982013c1af0316017c0a2817f063e020496191090182094c01380d50332055c07280b302aa056c8f684090822035c26686cf0532086443689af00ed035e060825300d10356002819b07ae10aa060c1690326030403a80d5069a027412740d581d6514a060c47d017f03ac0b140b58802425a057c86d135e0452050ccf91b3a03746cb4097812e059493688d7081a053a04fcd9901da367204bc8d701fa0c240394031806205840708731013d022e0a281b080f302d401f8a3500f2062a043c0e502a102160c481ce80ef092c08c4073808638b2003c071000e05940b7407181ca05ba033c23503490196306800a80b309541ce8252805b115c7474013805a004a029c31f027100de01b847d01ca06bc36186bd006e047c01d825503e2094c23e85830bda3d741ba809d11d205fc14593130332035c0e28201005623a40cc809d051610840a980ef13760146505804b021a019c70481171a51012e17582e5165900de01d80370bba17642c1815502da425c0cc86bd0d86094c12a814502de0dd404e816b01ca05fc98980d7008e071406c81270402054c0a1820d1362075c25e8e62807703ac0258168806f01fc01d803700a2010c09b8e2d094e1e2a028c07f007600dc08f86c300023fb421a804301ae1284716403b806e11f42ec807f0bae00ec95d803502c61af4075819904a603bc04e828b00d9012e0b1847c8077051c77e403781e2176478480e31de6035c65281a703320184060403582ce06c4004402d805a)) (q (ReplayFast.packedGroup 5 0x2c95b88231e9a000c0068081000e025c0ca801f03321ffc0778075013a16ac9f989e6800f0004001800d00164adc0048081001e06540088013133e001c4f440138002002c95b882f0e3e208c7a68003001a008c4fb8f8f003e0662008c00100164adc417871f138a008c4e3400f828a05440af814503e2053c000847d0002002c95b882f0e3e20ac3dc88290ef2208c7a6852d067a1834001800d0012020435f86d927e626b44fb8a0506b60b7c01982590136058445f80a304ed002608e802f00c5000e000800b256e208c7a680110012003c4d380c70005003e000800b256e20bc38f8011030a4a6c4dd40098002002c95b882b0f7214b4306800f0012061438880d30002002c33d870f095d002600792a50002002c95b88231e9a005c004400f801e000400592b710463d34009899d27e60052009c00100164adc417871f030a09e2007c00100164adc416871d001e004c00a8017135900560a281650002002c06386bf0b56024c4f3870d02f61f540264013830a13f2008c001001600443778747105e4ada008c0010016007419e92b7104620bc7a6871f0022267c1ad81aa802302b4004400f80022b0c0054009a7e626b2001d3f314510006010800100062702000c0090032006c0128027028a0054000800f01720694008817d27e620d47a7862d01ca053c232808d009e004c4c3899f024604a43788f950cd2271c145817480274fcc41c871b106e1c64009897e804f051400a800106be06149f9800f107a02e419e871f03020dc40d5899e804b161403c401ba646005200cc14502e60022007c0f106be00a400c8199082a060a004c009002a00ac013922300363cf49f98025106a0b9c7a789ff001e271a012c1450012009c911801b1e7a06c400a802b05aa032c4e7401b802a00ac00d8185133e0cf40ce401b802a0504015802505ce006a012c1450362005401580cb00490026013801f001100ae013802b003e2652015ca290a520054013802b002a3cf491189d5027e2812015ca29135a061437782890e8202443ca81f31409009e0cc8015011600ac2c98049004e1524374883710721c6438d8145033200540788029017201bc077898f02fa004400989fe8057022c0158027804e0662015c14503320054072814f034a119405c802980564fcc31688390e360342013c0ef1451006e460801a804b269c03680c8804303940ca401b933e261c93e89fe802b001400a401981e21e9a009c62d0a96044c09680130331005600189b480271a24078802b056a131a008c081015a164c4c189950c5e05148ae883903620dc4911871b01e206040cc80b9011d001e308852f0131) (q (ReplayFast.packedGroup 2 0x14bc0ae8159082e4aac06240038002000c006808100164adc4118f4d0f7a001c0b2801f033200243ff81b9037e448431284650172105c96440098332000400592b710460564004912101721ef4000800b082e151c22f862503710026000800b256e208c7a6852d0006003400493f30d9a05744d640078002) (ReplayFast.packedGroup 1 0x140018001003a2682000c0070002015c005400780060014508815f0352005c0018005134203340dc86250332000c50580010016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31926 : (runProg 6 (evenMask 217) (s31926,get4 s31926 0) p31926).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 53] [12] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h24 h39 h44 h56 h62 h64 h68 h72 h79 h80 h84 h103 h108 h120 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s31926 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3823,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1122,(R (R Z4843 u8 8) u72 72),Z1122,Z1122⟩,⟨Z1845,Z6380,Z1845,Z1845⟩,⟨(R u113 Z2719 113),(R Z7508 u24 24),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R (R u68 Z193 68) u72 72) u84 84),(R (R Z4027 u8 8) u72 72),(R (R (R u68 Z193 68) u72 72) u84 84),(R (R (R u68 Z193 68) u72 72) u84 84)⟩,⟨Z1336,(R Z5079 u84 84),Z1336,Z1336⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z6672 u64 64),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z2999,(R Z7639 u24 24),Z2999,Z2999⟩⟩,⟨⟨Z503,Z4336,Z503,Z503⟩,⟨(R u124 Z1446 124),Z5472,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2305 45),(R Z7200 u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3300,(R Z7767 u64 64),Z3300,Z3300⟩⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R Z4736 u8 8) u72 72),(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨(R Z1629 u64 64),Z6072,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2511 113),(R Z7407 u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3868,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1148,(R (R Z4871 u8 8) u72 72),Z1148,Z1148⟩,⟨Z1924,(R Z6448 u64 64),Z1924,Z1924⟩,⟨(R Z2785 u126 126),Z7534,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z281,Z4075,Z281,Z281⟩,⟨Z1357,Z5128,Z1357,Z1357⟩,⟨Z2171,Z6950,Z2171,Z2171⟩,⟨(R u124 Z3034 124),(R (R Z7659 u24 24) u64 64),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R Z538 u15 15),Z4447,(R Z538 u15 15),(R Z538 u15 15)⟩,⟨(R u93 Z1485 93),Z5554,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2331 45),(R Z7235 u24 24),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3341,(R Z7811 u64 64),Z3341,Z3341⟩⟩,⟨⟨Z894,(R (R Z4757 u8 8) u72 72),Z894,Z894⟩,⟨(R Z1658 u80 80),Z6172,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2528 49),(R (R Z7430 u24 24) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z3975 u8 8) u72 72),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1195,Z4952,Z1195,Z1195⟩,⟨Z1968,Z6512,Z1968,Z1968⟩,⟨(R (R Z2837 u103 103) u120 120),Z7562,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4132,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1392,(R Z5342 u84 84),Z1392,Z1392⟩,⟨(R u44 Z2199 44),Z7012,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u124 Z3093 124),Z7688,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z565,Z4516,Z565,Z565⟩,⟨(R u29 Z1506 29),Z5633,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2383 45),(R Z7293 u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3452⟩,⟨⟨Z957,(R (R (R Z4798 u8 8) u72 72) u84 84),Z957,Z957⟩,⟨Z1749,Z6244,Z1749,Z1749⟩,⟨(R u49 Z2576 49),(R Z7453 u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3684⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4003 u8 8) u72 72),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u93 Z1292 93),Z5006,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z2002 39),Z6584,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u113 Z2933 113),(R Z7596 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z482,(R Z4264 u84 84),Z482,Z482⟩,⟨Z1415,(R Z5397 u84 84),Z1415,Z1415⟩,⟨(R u44 Z2247 44),Z7090,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3211,(R Z7729 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z682,Z4596,Z682,Z682⟩,⟨(R u29 Z1564 29),Z5760,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2469,(R (R Z7342 u24 24) u64 64),Z2469,Z2469⟩,Z3506⟩,⟨⟨Z1042,(R (R Z4819 u8 8) u72 72),Z1042,Z1042⟩,⟨(R Z1812 u103 103),(R Z6309 u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2613 113),(R Z7486 u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3830,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1133,(R (R Z4850 u8 8) u72 72),Z1133,Z1133⟩,⟨(R u68 Z1851 68),Z6396,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u62 (R u56 Z2736 56) 62),Z7513,(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4032 u8 8) u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1343,Z5088,Z1343,Z1343⟩,⟨(R u109 Z2115 109),(R Z6688 u64 64),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3018,(R Z7643 u24 24),Z3018,Z3018⟩⟩,⟨⟨Z507,Z4346,Z507,Z507⟩,⟨(R u124 Z1455 124),Z5514,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2314 109),Z7206,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3318,Z7774,Z3318,Z3318⟩⟩,⟨⟨Z793,(R (R Z4740 u8 8) u72 72),Z793,Z793⟩,⟨Z1637,Z6092,Z1637,Z1637⟩,⟨(R u113 Z2515 113),(R (R Z7411 u24 24) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3876,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1171 u24 24),(R (R Z4888 u8 8) u72 72),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1943,(R Z6464 u24 24),Z1943,Z1943⟩,⟨(R u56 Z2792 56),(R Z7538 u64 64),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z291,Z4087,Z291,Z291⟩,⟨Z1368,Z5142,Z1368,Z1368⟩,⟨(R Z2183 u108 108),(R Z6959 u24 24),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3042,(R Z7665 u24 24),Z3042,Z3042⟩⟩,⟨⟨(R u79 Z543 79),Z4467,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u93 Z1490 93),Z5580,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z7239,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3382,Z7835,Z3382,Z3382⟩⟩,⟨⟨Z908,(R (R Z4762 u8 8) u72 72),Z908,Z908⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6188 u24 24),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2532 49),(R Z7434 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3979 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1229,Z4965,Z1229,Z1229⟩,⟨Z1973,Z6528,Z1973,Z1973⟩,⟨(R u56 Z2843 56),(R Z7568 u24 24),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u65 Z440 65),Z4148,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1400,(R Z5354 u84 84),Z1400,Z1400⟩,⟨Z2229,Z7039,Z2229,Z2229⟩,⟨(R u124 (R Z3101 u108 108) 124),(R Z7696 u64 64),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨(R u44 Z575 44),Z4536,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5665,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u45 Z2394 45),(R Z7305 u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3470⟩,⟨⟨Z979,(R (R Z4802 u8 8) u72 72),Z979,Z979⟩,⟨Z1755,Z6260,Z1755,Z1755⟩,⟨(R u49 Z2586 49),(R Z7462 u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4008 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1307,Z5015,Z1307,Z1307⟩,⟨(R u56 (R u39 Z2033 39) 56),(R Z6600 u64 64),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨Z2946,Z7602,Z2946,Z2946⟩⟩,⟨⟨Z488,(R Z4285 u84 84),Z488,Z488⟩,⟨Z1421,Z5419,Z1421,Z1421⟩,⟨(R u44 Z2255 44),(R Z7094 u64 64),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7738,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z696,Z4620,Z696,Z696⟩,⟨(R u93 Z1581 93),Z5774,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z7362,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3528⟩,⟨⟨(R u93 Z1077 93),(R (R Z4826 u8 8) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1817 u103 103),(R Z6320 u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2617 113),Z7491,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3849,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1137,(R (R Z4858 u8 8) u72 72),Z1137,Z1137⟩,⟨(R u68 Z1863 68),Z6412,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u56 Z2750 56),(R Z7521 u64 64),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z244 u77 77),Z4050,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1347,Z5092,Z1347,Z1347⟩,⟨Z2133,Z6704,Z2133,Z2133⟩,⟨(R Z3024 u60 60),(R Z7650 u24 24),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z511,Z4366,Z511,Z511⟩,⟨(R u29 Z1470 29),Z5523,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2319 109),(R Z7215 u24 24),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3324,Z7789,Z3324,Z3324⟩⟩,⟨⟨(R (R Z802 u8 8) u15 15),(R (R Z4745 u8 8) u72 72),(R (R Z802 u8 8) u15 15),(R (R Z802 u8 8) u15 15)⟩,⟨Z1645,Z6128,Z1645,Z1645⟩,⟨(R u113 Z2519 113),(R Z7421 u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3880,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1177,Z4907,Z1177,Z1177⟩,⟨Z1949,(R Z6480 u24 24),Z1949,Z1949⟩,⟨(R u56 (R u39 Z2797 39) 56),Z7543,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R Z295 u72 72),Z4099,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1380,Z5177,Z1380,Z1380⟩,⟨Z2187,(R Z6976 u24 24),Z2187,Z2187⟩,⟨(R u124 Z3079 124),(R Z7675 u24 24),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z547,Z4487,Z547,Z547⟩,⟨(R u93 Z1497 93),Z5598,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z7251,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3417,(R Z7847 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R Z931 u84 84),(R (R (R Z4786 u8 8) u72 72) u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6204,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2552 113),(R Z7442 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3647⟩⟩,⟨⟨⟨Z88,(R (R Z3990 u8 8) u72 72),Z88,Z88⟩,⟨(R (R Z1251 u72 72) u120 120),Z4969,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u39 Z1983 39),Z6548,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R Z7573 u24 24),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨(R Z455 u77 77),Z4162,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1407,(R Z5375 u84 84),Z1407,Z1407⟩,⟨(R Z2236 u108 108),(R Z7080 u80 80),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7702,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u44 Z584 44),Z4564,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u93 Z1531 93),Z5708,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 (R u79 Z2412 79) 109),Z7312,(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,Z3489⟩,⟨⟨(R Z985 u84 84),(R (R Z4807 u8 8) u72 72),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1761,Z6280,Z1761,Z1761⟩,⟨(R u49 Z2590 49),(R Z7466 u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3730⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4014 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1322,Z5037,Z1322,Z1322⟩,⟨Z2041,Z6616,Z2041,Z2041⟩,⟨(R Z2970 u60 60),Z7625,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z495,(R Z4294 u84 84),Z495,Z495⟩,⟨Z1430,Z5434,Z1430,Z1430⟩,⟨(R (R u44 Z2265 44) u60 60),(R Z7127 u64 64),(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨Z3255,Z7745,Z3255,Z3255⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4670,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5802,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u49 Z2492 49),(R Z7391 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3540⟩,⟨⟨Z1095,(R (R Z4831 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1821,(R Z6344 u80 80),Z1821,Z1821⟩,⟨(R u56 Z2647 56),Z7497,(R u56 Z2647 56),(R u56 Z2647 56)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3856,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1144,(R (R Z4863 u8 8) u72 72),Z1144,Z1144⟩,⟨(R u109 Z1905 109),Z6432,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2781 u120 120) u126 126),Z7527,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z267,Z4066,Z267,Z267⟩,⟨Z1353,Z5114,Z1353,Z1353⟩,⟨(R u44 Z2151 44),(R Z6920 u24 24),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u124 Z3030 124),(R Z7655 u24 24),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R Z534 u15 15),Z4426,(R Z534 u15 15),(R Z534 u15 15)⟩,⟨(R u29 Z1475 29),Z5533,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2325 109),(R Z7228 u24 24),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3333,Z7803,Z3333,Z3333⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4753 u8 8) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1654,Z6148,Z1654,Z1654⟩,⟨(R u49 Z2524 49),(R (R Z7425 u24 24) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3884,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1184,(R Z4937 u84 84),Z1184,Z1184⟩,⟨Z1962,(R (R Z6492 u24 24) u64 64),Z1962,Z1962⟩,⟨Z2831,Z7553,Z2831,Z2831⟩⟩,⟨⟨Z300,Z4119,Z300,Z300⟩,⟨Z1384,(R Z5321 u84 84),Z1384,Z1384⟩,⟨(R u44 Z2192 44),(R Z6991 u64 64),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u124 Z3085 124),(R (R Z7681 u24 24) u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u79 Z555 79),Z4510,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u29 Z1502 29),Z5612,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2360 109),Z7269,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3425⟩,⟨⟨Z936,(R (R (R Z4790 u8 8) u72 72) u84 84),Z936,Z936⟩,⟨Z1734,Z6224,Z1734,Z1734⟩,⟨(R u113 Z2556 113),(R Z7447 u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z3996 u8 8) u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1255 29),Z4984,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z1998 39),Z6564,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u49 Z2895 49),Z7584,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z472,Z4170,Z472,Z472⟩,⟨Z1411,(R Z5383 u84 84),Z1411,Z1411⟩,⟨(R Z2240 u108 108),Z7085,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7711 u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u68 Z605 68),Z4572,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨Z1553,Z5732,Z1553,Z1553⟩,⟨Z2435,Z7323,Z2435,Z2435⟩,Z3498⟩,⟨⟨Z993,(R (R Z4814 u8 8) u72 72),Z993,Z993⟩,⟨(R u39 Z1770 39),(R Z6296 u80 80),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2603 113),(R Z7481 u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3737⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u72 72),(R (R Z4023 u8 8) u72 72),(R (R u68 Z189 68) u72 72),(R (R u68 Z189 68) u72 72)⟩,⟨Z1329,(R Z5075 u84 84),Z1329,Z1329⟩,⟨Z2067,Z6656,Z2067,Z2067⟩,⟨(R u124 Z2987 124),(R Z7634 u24 24),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z499,Z4320,Z499,Z499⟩,⟨Z1440,Z5457,Z1440,Z1440⟩,⟨(R u45 Z2297 45),(R (R Z7190 u24 24) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3261,Z7761,Z3261,Z3261⟩⟩,⟨⟨(R u79 Z768 79),Z4692,(R u79 Z768 79),(R u79 Z768 79)⟩,⟨(R u93 (R u79 Z1595 79) 93),Z6048,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u113 Z2507 113),(R Z7401 u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3566⟩,⟨⟨(R Z1117 u24 24),(R (R Z4838 u8 8) u72 72),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u44 Z1829 44),Z6360,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z7503 u24 24),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3826,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1124,(R (R Z4844 u8 8) u72 72),Z1124,Z1124⟩,⟨Z1847,Z6384,Z1847,Z1847⟩,⟨(R u113 Z2720 113),(R Z7509 u24 24),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z194,(R (R Z4028 u8 8) u72 72),Z194,Z194⟩,⟨Z1337,(R Z5081 u84 84),Z1337,Z1337⟩,⟨(R (R Z2082 u72 72) u120 120),Z6676,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z3012,(R Z7640 u24 24),Z3012,Z3012⟩⟩,⟨⟨Z504,Z4342,Z504,Z504⟩,⟨(R u124 Z1449 124),Z5474,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2306 45),(R (R Z7201 u64 64) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3309 124),Z7770,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),(R (R Z4737 u8 8) u72 72),(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R (R Z1630 u24 24) u64 64),Z6080,(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u113 Z2512 113),(R Z7408 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3873,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1167,(R (R Z4875 u8 8) u72 72),Z1167,Z1167⟩,⟨Z1936,(R Z6452 u24 24),Z1936,Z1936⟩,⟨(R (R Z2786 u120 120) u126 126),Z7535,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z282,Z4079,Z282,Z282⟩,⟨Z1358,Z5137,Z1358,Z1358⟩,⟨Z2179,Z6951,Z2179,Z2179⟩,⟨(R u124 Z3035 124),(R Z7661 u24 24),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u79 Z539 79),Z4450,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u93 Z1486 93),Z5558,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z7236 u24 24),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3373,(R Z7814 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z905,(R (R Z4758 u8 8) u72 72),Z905,Z905⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6180,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2529 49),(R (R Z7431 u24 24) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z3976 u8 8) u72 72),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1196,Z4955,Z1196,Z1196⟩,⟨Z1969,Z6516,Z1969,Z1969⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z7563 u64 64),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z406,Z4138,Z406,Z406⟩,⟨Z1394,(R Z5343 u84 84),Z1394,Z1394⟩,⟨Z2203,Z7013,Z2203,Z2203⟩,⟨(R u124 Z3096 124),Z7689,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z568,Z4527,Z568,Z568⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5637,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z7296 u80 80),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3455⟩,⟨⟨Z959,(R (R Z4799 u8 8) u72 72),Z959,Z959⟩,⟨Z1751,(R Z6248 u24 24),Z1751,Z1751⟩,⟨(R u49 Z2577 49),(R Z7455 u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3688⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4004 u8 8) u72 72),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u93 Z1293 93),Z5007,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z2003 39),Z6588,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u113 Z2934 113),Z7597,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z483,(R Z4274 u84 84),Z483,Z483⟩,⟨Z1416,(R Z5402 u84 84),Z1416,Z1416⟩,⟨(R u44 Z2249 44),Z7091,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7731 u64 64),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z685,Z4599,Z685,Z685⟩,⟨(R u29 Z1566 29),Z5768,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2475,Z7344,Z2475,Z2475⟩,Z3509⟩,⟨⟨(R u29 Z1044 29),(R (R Z4820 u8 8) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1813 u103 103),(R Z6312 u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2614 113),(R (R Z7487 u64 64) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3843,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1134,(R (R Z4852 u8 8) u72 72),Z1134,Z1134⟩,⟨(R u68 Z1854 68),(R Z6400 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u62 Z2742 62),Z7514,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4046 u8 8) u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1344,Z5089,Z1344,Z1344⟩,⟨(R u109 Z2116 109),Z6692,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z3020 u60 60),(R Z7644 u24 24),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z508,Z4347,Z508,Z508⟩,⟨(R u124 Z1458 124),Z5516,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2315 109),Z7207,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3319,(R Z7775 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z796,(R (R Z4741 u8 8) u72 72),Z796,Z796⟩,⟨Z1639,(R Z6100 u64 64),Z1639,Z1639⟩,⟨(R u113 Z2516 113),(R Z7412 u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3877,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1172 u24 24),(R (R Z4889 u8 8) u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1945,(R Z6472 u24 24),Z1945,Z1945⟩,⟨(R u56 (R u39 Z2793 39) 56),Z7540,(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩⟩,⟨⟨Z292,Z4094,Z292,Z292⟩,⟨Z1369,Z5147,Z1369,Z1369⟩,⟨(R Z2184 u108 108),Z6962,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3043,(R (R Z7666 u24 24) u64 64),Z3043,Z3043⟩⟩,⟨⟨(R u79 Z544 79),Z4468,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u93 Z1492 93),Z5588,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2336 45),Z7240,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3385,Z7844,Z3385,Z3385⟩⟩,⟨⟨Z926,(R (R Z4763 u8 8) u72 72),Z926,Z926⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6192,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2549 113),(R Z7438 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3980 u8 8) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1248 u72 72) u84 84),Z4966,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1974,(R Z6532 u64 64),Z1974,Z1974⟩,⟨(R u56 Z2846 56),(R Z7569 u24 24),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u65 Z441 65),Z4152,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1402,(R Z5357 u84 84),Z1402,Z1402⟩,⟨Z2232,Z7054,Z2232,Z2232⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7697,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z577,Z4551,Z577,Z577⟩,⟨(R u93 Z1527 93),Z5666,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z7306 u64 64) u80 80),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3471⟩,⟨⟨Z980,(R (R Z4803 u8 8) u72 72),Z980,Z980⟩,⟨Z1756,Z6264,Z1756,Z1756⟩,⟨(R u49 Z2587 49),(R Z7463 u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4011 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1316,Z5020,Z1316,Z1316⟩,⟨(R u39 Z2035 39),Z6608,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u62 Z2953 62),(R Z7604 u64 64),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z489,(R Z4288 u84 84),Z489,Z489⟩,⟨Z1424,Z5426,Z1424,Z1424⟩,⟨(R u44 Z2257 44),Z7098,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R Z3237 u61 61),(R Z7740 u64 64),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z714,Z4651,Z714,Z714⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5778,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R Z2485 u80 80),Z7364,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3531⟩,⟨⟨(R u93 Z1082 93),(R (R Z4827 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1818,(R Z6328 u80 80),Z1818,Z1818⟩,⟨Z2626,Z7492,Z2626,Z2626⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3852,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1140,(R (R Z4859 u8 8) u72 72),Z1140,Z1140⟩,⟨(R Z1865 u108 108),Z6416,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u62 Z2754 62),Z7522,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z247,(R Z4058 u84 84),Z247,Z247⟩,⟨Z1348,Z5101,Z1348,Z1348⟩,⟨Z2136,(R Z6708 u64 64),Z2136,Z2136⟩,⟨(R u124 Z3026 124),(R (R Z7651 u24 24) u64 64),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z512,Z4420,Z512,Z512⟩,⟨(R u29 Z1471 29),Z5525,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2320 109),Z7216,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3326,(R Z7790 u64 64),Z3326,Z3326⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4746 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1647,Z6132,Z1647,Z1647⟩,⟨(R u113 Z2521 113),(R (R Z7422 u64 64) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3881,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1178,Z4908,Z1178,Z1178⟩,⟨Z1950,(R Z6484 u24 24),Z1950,Z1950⟩,⟨(R u39 Z2804 39),Z7544,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R Z296 u72 72),Z4102,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1381,(R Z5317 u84 84),Z1381,Z1381⟩,⟨(R Z2188 u108 108),(R Z6977 u24 24),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3080 124),(R (R Z7677 u24 24) u64 64),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z548,Z4488,Z548,Z548⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5601,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2356 109),Z7259,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3418,(R Z7850 u64 64),Z3418,Z3418⟩⟩,⟨⟨(R Z932 u84 84),(R (R (R Z4787 u8 8) u72 72) u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1712,Z6212,Z1712,Z1712⟩,⟨(R u113 Z2553 113),(R (R Z7443 u64 64) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z3991 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),Z4973,(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨(R u39 Z1984 39),Z6552,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R Z7575 u24 24),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨Z459,Z4164,Z459,Z459⟩,⟨Z1408,(R Z5376 u84 84),Z1408,Z1408⟩,⟨(R Z2237 u108 108),Z7082,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7704 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u68 Z593 68),Z4565,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u93 Z1532 93),Z5710,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2420 109),Z7316,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3493⟩,⟨⟨(R Z986 u84 84),(R (R Z4808 u8 8) u72 72),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1762,Z6284,Z1762,Z1762⟩,⟨(R u49 Z2591 49),(R (R Z7467 u64 64) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 Z176 68),(R (R Z4015 u8 8) u72 72),(R u68 Z176 68),(R u68 Z176 68)⟩,⟨Z1323,Z5041,Z1323,Z1323⟩,⟨(R u56 Z2042 56),Z6620,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u124 Z2975 124),(R Z7626 u64 64),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z496,(R Z4296 u84 84),Z496,Z496⟩,⟨(R Z1437 u60 60),Z5436,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R (R u44 Z2266 44) u60 60),(R Z7136 u64 64),(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨Z3258,Z7746,Z3258,Z3258⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4671,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u93 Z1592 93),Z5842,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2496 49),(R Z7398 u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3543⟩,⟨⟨Z1105,(R (R Z4832 u8 8) u72 72),Z1105,Z1105⟩,⟨(R u44 Z1823 44),(R (R Z6348 u64 64) u80 80),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R Z2652 u60 60),(R Z7500 u64 64),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3857,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1145,(R (R Z4867 u8 8) u72 72),Z1145,Z1145⟩,⟨(R u109 Z1906 109),Z6436,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z7530 u64 64),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R Z269 u8 8),Z4070,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1354,Z5120,Z1354,Z1354⟩,⟨(R u44 Z2152 44),(R Z6936 u80 80),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u124 Z3031 124),(R Z7656 u24 24),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R Z535 u15 15),Z4431,(R Z535 u15 15),(R Z535 u15 15)⟩,⟨(R u29 Z1477 29),Z5535,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z7229 u24 24),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3335,Z7808,Z3335,Z3335⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4754 u8 8) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1655 u80 80),Z6152,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2525 49),(R (R Z7426 u24 24) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3885,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1186,(R Z4942 u84 84),Z1186,Z1186⟩,⟨Z1963,Z6496,Z1963,Z1963⟩,⟨(R (R Z2834 u103 103) u120 120),Z7558,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),(R Z4126 u84 84),(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨Z1385,(R Z5331 u84 84),Z1385,Z1385⟩,⟨(R u44 Z2194 44),Z7003,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u124 Z3087 124),(R (R Z7684 u24 24) u64 64),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u79 Z556 79),Z4512,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u29 Z1503 29),Z5616,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2362 109),Z7285,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3427⟩,⟨⟨Z941,(R (R (R Z4792 u8 8) u72 72) u84 84),Z941,Z941⟩,⟨Z1735,Z6228,Z1735,Z1735⟩,⟨(R u113 Z2557 113),(R Z7448 u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z3998 u8 8) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1281 93),Z4992,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z1999 39),(R Z6568 u64 64),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u113 Z2921 113),(R Z7587 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z475,Z4172,Z475,Z475⟩,⟨Z1412,(R Z5384 u84 84),Z1412,Z1412⟩,⟨(R u44 Z2243 44),Z7086,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z7722 u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4587,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1554 29),Z5733,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u44 Z2442 44),(R Z7334 u24 24),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3500⟩,⟨⟨Z998,(R (R Z4815 u8 8) u72 72),Z998,Z998⟩,⟨Z1789,(R Z6300 u80 80),Z1789,Z1789⟩,⟨(R u113 Z2604 113),(R (R Z7482 u64 64) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3738⟩⟩,⟨⟨⟨(R (R (R u68 Z190 68) u72 72) u84 84),(R (R Z4024 u8 8) u72 72),(R (R (R u68 Z190 68) u72 72) u84 84),(R (R (R u68 Z190 68) u72 72) u84 84)⟩,⟨Z1330,(R Z5076 u84 84),Z1330,Z1330⟩,⟨(R (R Z2078 u72 72) u103 103),Z6660,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u124 Z2988 124),(R Z7635 u24 24),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z500,Z4322,Z500,Z500⟩,⟨Z1442,Z5463,Z1442,Z1442⟩,⟨(R u45 Z2299 45),(R Z7191 u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3263,(R Z7762 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4708,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨Z1606,Z6052,Z1606,Z1606⟩,⟨(R u113 Z2508 113),(R Z7402 u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3568⟩,⟨⟨(R Z1118 u24 24),(R (R Z4839 u8 8) u72 72),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1830,Z6364,Z1830,Z1830⟩,⟨(R u49 Z2682 49),(R Z7504 u24 24),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3827,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1125,(R (R Z4848 u8 8) u72 72),Z1125,Z1125⟩,⟨(R u68 Z1848 68),Z6388,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2731,(R Z7510 u24 24),Z2731,Z2731⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4030 u8 8) u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1341,(R Z5082 u84 84),Z1341,Z1341⟩,⟨(R u45 Z2084 45),Z6680,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3015,(R Z7641 u24 24),Z3015,Z3015⟩⟩,⟨⟨Z505,Z4343,Z505,Z505⟩,⟨Z1451,Z5480,Z1451,Z1451⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z7203 u24 24),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R (R Z3314 u120 120) u126 126),Z7771,(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨Z789,(R (R Z4738 u8 8) u72 72),Z789,Z789⟩,⟨(R (R Z1631 u24 24) u64 64),Z6084,(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u113 Z2513 113),(R Z7409 u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3874,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1169 u24 24),(R (R Z4883 u8 8) u72 72),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1937,(R Z6456 u24 24),Z1937,Z1937⟩,⟨Z2787,Z7536,Z2787,Z2787⟩⟩,⟨⟨Z283,Z4083,Z283,Z283⟩,⟨Z1359,Z5139,Z1359,Z1359⟩,⟨Z2180,Z6955,Z2180,Z2180⟩,⟨Z3037,(R Z7662 u24 24),Z3037,Z3037⟩⟩,⟨⟨Z541,Z4452,Z541,Z541⟩,⟨(R u93 Z1488 93),Z5571,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2333 45),(R (R Z7237 u24 24) u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3375,(R Z7816 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z906,(R (R Z4759 u8 8) u72 72),Z906,Z906⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6184,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2530 49),(R (R Z7432 u24 24) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3977 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1198,Z4956,Z1198,Z1198⟩,⟨Z1971,Z6520,Z1971,Z1971⟩,⟨(R Z2839 u103 103),(R Z7565 u64 64),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u1 Z408 1),Z4140,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1395,(R Z5345 u84 84),Z1395,Z1395⟩,⟨Z2209,Z7029,Z2209,Z2209⟩,⟨(R u124 (R Z3099 u108 108) 124),Z7691,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R u44 Z569 44),Z4528,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u29 Z1508 29),Z5653,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2385 45),(R Z7298 u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3456⟩,⟨⟨Z960,(R (R Z4800 u8 8) u72 72),Z960,Z960⟩,⟨Z1752,Z6252,Z1752,Z1752⟩,⟨(R u49 Z2578 49),(R Z7459 u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3718⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4006 u8 8) u72 72),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u93 Z1299 93),Z5011,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2030,Z6592,Z2030,Z2030⟩,⟨(R u113 Z2939 113),Z7599,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z485,(R Z4277 u84 84),Z485,Z485⟩,⟨Z1418,(R Z5407 u84 84),Z1418,Z1418⟩,⟨(R u44 Z2251 44),Z7092,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7733,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z694,Z4600,Z694,Z694⟩,⟨(R u29 Z1568 29),Z5769,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2482 u108 108),(R Z7352 u64 64),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3512⟩,⟨⟨(R u93 Z1070 93),(R (R Z4821 u8 8) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1814 u103 103),(R Z6316 u80 80),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2615 113),(R (R Z7488 u64 64) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3847,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1135,(R (R Z4853 u8 8) u72 72),Z1135,Z1135⟩,⟨(R u68 Z1857 68),(R Z6404 u24 24),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u62 (R u56 Z2748 56) 62),Z7517,(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4047 u8 8) u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1345,Z5090,Z1345,Z1345⟩,⟨(R u109 Z2121 109),Z6696,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z3022 u60 60),(R Z7646 u24 24),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z509,Z4350,Z509,Z509⟩,⟨(R Z1460 u84 84),Z5520,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2316 109),Z7210,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3320,Z7783,Z3320,Z3320⟩⟩,⟨⟨(R (R Z798 u8 8) u15 15),(R (R Z4742 u8 8) u72 72),(R (R Z798 u8 8) u15 15),(R (R Z798 u8 8) u15 15)⟩,⟨Z1641,Z6108,Z1641,Z1641⟩,⟨(R u113 Z2517 113),(R Z7417 u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3878,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1173 u24 24),(R (R Z4893 u8 8) u72 72),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1947,(R Z6476 u24 24),Z1947,Z1947⟩,⟨(R u56 (R u39 Z2795 39) 56),Z7541,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨Z293,Z4095,Z293,Z293⟩,⟨Z1370,Z5150,Z1370,Z1370⟩,⟨(R Z2185 u108 108),(R Z6972 u24 24),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3044,(R Z7673 u24 24),Z3044,Z3044⟩⟩,⟨⟨(R u79 Z545 79),Z4470,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u93 Z1493 93),Z5591,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z7242,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3412,(R Z7845 u64 64),Z3412,Z3412⟩⟩,⟨⟨Z927,(R (R Z4767 u8 8) u72 72),Z927,Z927⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6196,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2550 113),(R Z7440 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z3986 u8 8) u72 72) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1249 u84 84) u120 120),Z4967,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z1975,Z6536,Z1975,Z1975⟩,⟨(R u56 Z2852 56),(R Z7570 u24 24),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u65 Z446 65),Z4155,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1403,(R Z5363 u84 84),Z1403,Z1403⟩,⟨Z2233,(R Z7068 u80 80),Z2233,Z2233⟩,⟨(R u124 (R Z3103 u108 108) 124),Z7699,(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨(R u44 Z578 44),Z4552,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u93 Z1528 93),Z5667,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2409 109),(R Z7308 u24 24),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3475⟩,⟨⟨(R Z983 u84 84),(R (R Z4804 u8 8) u72 72),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1759,Z6272,Z1759,Z1759⟩,⟨(R u49 Z2588 49),(R Z7464 u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4012 u8 8) u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1317,Z5022,Z1317,Z1317⟩,⟨(R u56 (R u39 Z2036 39) 56),Z6609,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u62 Z2964 62),Z7606,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z491,(R Z4291 u84 84),Z491,Z491⟩,⟨Z1425,Z5432,Z1425,Z1425⟩,⟨(R u44 Z2260 44),(R Z7108 u24 24),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3242,Z7742,Z3242,Z3242⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4652,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u93 Z1583 93),Z5797,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2486 u80 80) u108 108),Z7375,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3536⟩,⟨⟨(R u93 Z1083 93),(R (R Z4828 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1819,(R Z6332 u80 80),Z1819,Z1819⟩,⟨Z2628,Z7493,Z2628,Z2628⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1142,(R (R Z4861 u8 8) u72 72),Z1142,Z1142⟩,⟨Z1871,Z6420,Z1871,Z1871⟩,⟨Z2770,Z7523,Z2770,Z2770⟩⟩,⟨⟨Z256,Z4062,Z256,Z256⟩,⟨Z1349,Z5103,Z1349,Z1349⟩,⟨Z2144,(R Z6712 u64 64),Z2144,Z2144⟩,⟨(R u124 Z3028 124),(R Z7652 u24 24),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z522,Z4422,Z522,Z522⟩,⟨(R u29 Z1473 29),Z5527,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2322 109),Z7218,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3328,Z7792,Z3328,Z3328⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4750 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1650,Z6136,Z1650,Z1650⟩,⟨Z2522,(R (R Z7423 u24 24) u80 80),Z2522,Z2522⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3882,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1180,Z4911,Z1180,Z1180⟩,⟨Z1951,(R Z6488 u24 24),Z1951,Z1951⟩,⟨(R u39 Z2807 39),(R Z7545 u64 64),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R Z297 u72 72),Z4104,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1382,(R Z5318 u84 84),Z1382,Z1382⟩,⟨Z2189,Z6982,Z2189,Z2189⟩,⟨(R u124 Z3082 124),(R Z7678 u24 24),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u79 Z550 79),Z4492,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1500,Z5610,Z1500,Z1500⟩,⟨(R u109 Z2357 109),Z7266,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3420⟩,⟨⟨(R Z933 u84 84),(R (R (R Z4788 u8 8) u72 72) u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1723,Z6216,Z1723,Z1723⟩,⟨(R u113 Z2554 113),(R Z7444 u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z3992 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),Z4978,(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨(R u39 Z1987 39),Z6556,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R Z7577 u24 24) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨Z460,Z4167,Z460,Z460⟩,⟨Z1409,(R Z5377 u84 84),Z1409,Z1409⟩,⟨(R Z2238 u108 108),(R Z7083 u24 24),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7706,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z594,Z4567,Z594,Z594⟩,⟨(R u93 Z1534 93),Z5716,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 (R u79 Z2421 79) 109),(R Z7319 u64 64),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,Z3495⟩,⟨⟨Z988,(R (R Z4812 u8 8) u72 72),Z988,Z988⟩,⟨Z1763,Z6288,Z1763,Z1763⟩,⟨Z2600,(R Z7477 u80 80),Z2600,Z2600⟩,Z3733⟩⟩,⟨⟨⟨(R u68 Z182 68),(R (R Z4016 u8 8) u72 72),(R u68 Z182 68),(R u68 Z182 68)⟩,⟨Z1327,Z5046,Z1327,Z1327⟩,⟨(R u56 Z2044 56),Z6624,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u124 Z2976 124),(R Z7631 u64 64),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z497,(R Z4311 u84 84),Z497,Z497⟩,⟨(R Z1438 u60 60),Z5443,(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R (R u44 Z2267 44) u60 60),Z7165,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨Z3259,(R Z7747 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R Z722 u77 77),Z4672,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5890,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u49 Z2505 49),(R (R Z7399 u24 24) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3563⟩,⟨⟨Z1114,(R (R Z4833 u8 8) u72 72),Z1114,Z1114⟩,⟨Z1824,Z6352,Z1824,Z1824⟩,⟨(R u124 Z2662 124),(R Z7501 u24 24),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3861,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1146,(R (R Z4869 u8 8) u72 72),Z1146,Z1146⟩,⟨(R u109 Z1917 109),Z6440,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2783 u120 120),Z7531,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z270 u8 8),Z4071,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1355,Z5122,Z1355,Z1355⟩,⟨Z2156,(R Z6944 u80 80),Z2156,Z2156⟩,⟨(R u124 Z3032 124),(R Z7657 u24 24),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z536,Z4432,Z536,Z536⟩,⟨(R (R u29 Z1483 29) u61 61),Z5537,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2329,(R Z7230 u24 24),Z2329,Z2329⟩,⟨Z3337,Z7809,Z3337,Z3337⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4755 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1656 u80 80),Z6156,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2526 49),(R (R Z7428 u24 24) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3886,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1190,(R Z4943 u84 84),Z1190,Z1190⟩,⟨Z1965,Z6500,Z1965,Z1965⟩,⟨(R Z2835 u120 120),Z7559,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4128 u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1386,(R Z5334 u84 84),Z1386,Z1386⟩,⟨(R u44 Z2197 44),Z7010,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u124 Z3089 124),(R (R Z7686 u24 24) u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u79 Z557 79),Z4513,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5618,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2364 109),(R Z7286 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3430⟩,⟨⟨Z943,(R (R (R Z4793 u8 8) u72 72) u84 84),Z943,Z943⟩,⟨Z1736,(R Z6232 u64 64),Z1736,Z1736⟩,⟨(R u113 Z2558 113),(R Z7451 u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z3999 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1286 93),Z5003,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z2000 39),Z6572,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R u113 Z2927 113),Z7588,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z478,Z4187,Z478,Z478⟩,⟨Z1413,(R Z5385 u84 84),Z1413,Z1413⟩,⟨(R u44 Z2244 44),Z7087,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z7725,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4588,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1555 29),Z5737,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u44 Z2453 44),(R Z7335 u24 24),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3503⟩,⟨⟨Z1004,(R (R Z4816 u8 8) u72 72),Z1004,Z1004⟩,⟨Z1799,(R (R Z6304 u24 24) u80 80),Z1799,Z1799⟩,⟨(R u113 Z2605 113),(R Z7484 u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3739⟩⟩,⟨⟨⟨(R (R u68 Z191 68) u84 84),(R (R Z4025 u8 8) u72 72),(R (R u68 Z191 68) u84 84),(R (R u68 Z191 68) u84 84)⟩,⟨Z1332,(R Z5077 u84 84),Z1332,Z1332⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6664,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z2992,(R Z7637 u24 24),Z2992,Z2992⟩⟩,⟨⟨Z501,Z4327,Z501,Z501⟩,⟨(R u124 Z1443 124),Z5464,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2301 45),(R Z7197 u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z3296 124),Z7764,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R Z4733 u8 8) u72 72),(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨(R Z1627 u24 24),Z6060,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2509 113),(R Z7403 u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3572⟩,⟨⟨(R Z1119 u24 24),(R (R Z4840 u8 8) u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u44 Z1832 44),Z6368,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2708 113),(R Z7506 u24 24),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3829,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1132,(R (R Z4849 u8 8) u72 72),Z1132,Z1132⟩,⟨Z1850,Z6392,Z1850,Z1850⟩,⟨Z2734,(R (R Z7511 u24 24) u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4031 u8 8) u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1342,(R Z5087 u84 84),Z1342,Z1342⟩,⟨(R u109 Z2110 109),Z6684,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3016,(R (R Z7642 u24 24) u64 64),Z3016,Z3016⟩⟩,⟨⟨Z506,Z4344,Z506,Z506⟩,⟨(R u124 Z1452 124),Z5510,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2313 109),Z7204,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3317,Z7773,Z3317,Z3317⟩⟩,⟨⟨Z790,(R (R Z4739 u8 8) u72 72),Z790,Z790⟩,⟨(R (R Z1632 u24 24) u64 64),Z6088,(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R u113 Z2514 113),(R (R Z7410 u64 64) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3875,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1170 u24 24),(R (R Z4884 u8 8) u72 72),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1940,(R Z6460 u24 24),Z1940,Z1940⟩,⟨(R u56 (R u39 Z2790 39) 56),Z7537,(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨Z290,Z4084,Z290,Z290⟩,⟨Z1360,Z5141,Z1360,Z1360⟩,⟨Z2182,(R Z6958 u64 64),Z2182,Z2182⟩,⟨Z3038,(R Z7663 u24 24),Z3038,Z3038⟩⟩,⟨⟨Z542,Z4466,Z542,Z542⟩,⟨(R u93 Z1489 93),Z5576,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2334 45),Z7238,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3376,(R Z7817 u64 64),Z3376,Z3376⟩⟩,⟨⟨Z907,(R (R Z4761 u8 8) u72 72),Z907,Z907⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6185 u24 24),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2531 49),(R (R (R Z7433 u24 24) u64 64) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3978 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1200,Z4959,Z1200,Z1200⟩,⟨Z1972,Z6524,Z1972,Z1972⟩,⟨(R u56 Z2841 56),(R Z7567 u24 24),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u65 Z434 65),Z4144,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1396,(R Z5353 u84 84),Z1396,Z1396⟩,⟨Z2215,(R Z7030 u64 64),Z2215,Z2215⟩,⟨(R u124 Z3100 124),Z7694,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u44 Z572 44),Z4531,(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5663,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z7299 u80 80),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3458⟩,⟨⟨Z962,(R (R Z4801 u8 8) u72 72),Z962,Z962⟩,⟨Z1753,Z6256,Z1753,Z1753⟩,⟨(R u49 Z2579 49),(R (R Z7460 u64 64) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4007 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1304,Z5014,Z1304,Z1304⟩,⟨(R u39 Z2032 39),Z6596,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2942,Z7601,Z2942,Z2942⟩⟩,⟨⟨Z486,(R Z4280 u84 84),Z486,Z486⟩,⟨Z1419,Z5418,Z1419,Z1419⟩,⟨(R u44 Z2253 44),Z7093,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7735,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z695,Z4619,Z695,Z695⟩,⟨(R u93 Z1580 93),Z5773,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z7356,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3527⟩,⟨⟨(R u93 Z1076 93),(R (R Z4825 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1815,(R Z6317 u80 80),Z1815,Z1815⟩,⟨(R u113 Z2616 113),(R Z7489 u24 24),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3848,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1136,(R (R Z4854 u8 8) u72 72),Z1136,Z1136⟩,⟨(R u68 Z1860 68),Z6408,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u62 (R u56 Z2749 56) 62),Z7518,(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4048 u8 8) u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1346,Z5091,Z1346,Z1346⟩,⟨(R u109 Z2122 109),(R Z6700 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z3023 u60 60),(R Z7648 u24 24),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z510,Z4352,Z510,Z510⟩,⟨(R u29 Z1468 29),Z5521,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2318 109),Z7211,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3323,Z7784,Z3323,Z3323⟩⟩,⟨⟨(R (R Z799 u8 8) u15 15),(R (R Z4744 u8 8) u72 72),(R (R Z799 u8 8) u15 15),(R (R Z799 u8 8) u15 15)⟩,⟨Z1643,Z6116,Z1643,Z1643⟩,⟨(R u113 Z2518 113),(R Z7420 u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3596⟩⟩,⟨⟨⟨Z35,Z3879,Z35,Z35⟩,⟨Z1175,(R (R Z4897 u8 8) u72 72),Z1175,Z1175⟩,⟨Z1948,(R Z6477 u24 24),Z1948,Z1948⟩,⟨(R u56 Z2796 56),Z7542,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R Z294 u72 72),Z4098,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1375,Z5158,Z1375,Z1375⟩,⟨(R Z2186 u108 108),(R Z6973 u24 24),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3051,(R Z7674 u24 24),Z3051,Z3051⟩⟩,⟨⟨Z546,Z4475,Z546,Z546⟩,⟨(R u93 Z1495 93),Z5593,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2338 45),(R Z7247 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3413,Z7846,Z3413,Z3413⟩⟩,⟨⟨(R Z930 u84 84),(R (R (R Z4784 u8 8) u72 72) u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6200,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2551 113),(R Z7441 u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z3988 u8 8) u72 72) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),Z4968,(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨Z1976,Z6540,Z1976,Z1976⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7572 u24 24),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u65 Z447 65),Z4156,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1406,(R Z5373 u84 84),Z1406,Z1406⟩,⟨Z2235,(R (R Z7070 u24 24) u80 80),Z2235,Z2235⟩,⟨(R u124 (R Z3104 u108 108) 124),Z7700,(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨(R u44 Z581 44),Z4556,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u93 Z1529 93),Z5671,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2411 109),Z7311,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3488⟩,⟨⟨(R Z984 u84 84),(R (R Z4806 u8 8) u72 72),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1760,Z6276,Z1760,Z1760⟩,⟨(R u49 Z2589 49),(R Z7465 u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4013 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1321,Z5024,Z1321,Z1321⟩,⟨(R u56 (R u39 Z2038 39) 56),Z6612,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u62 Z2965 62),Z7618,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z492,(R Z4292 u84 84),Z492,Z492⟩,⟨Z1427,Z5433,Z1427,Z1427⟩,⟨(R (R u44 Z2263 44) u60 60),Z7119,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨Z3254,Z7743,Z3254,Z3254⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4656,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u93 Z1590 93),Z5801,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2487 u80 80) u108 108),Z7390,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3538⟩,⟨⟨Z1091,(R (R Z4829 u8 8) u72 72),Z1091,Z1091⟩,⟨(R u44 Z1820 44),(R Z6336 u80 80),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u56 Z2635 56),Z7496,(R u56 Z2635 56),(R u56 Z2635 56)⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3855,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1143,(R (R Z4862 u8 8) u72 72),Z1143,Z1143⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6428,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2779,Z7525,Z2779,Z2779⟩⟩,⟨⟨Z257,Z4063,Z257,Z257⟩,⟨Z1350,Z5104,Z1350,Z1350⟩,⟨(R u44 Z2150 44),Z6887,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u124 Z3029 124),(R Z7654 u24 24),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R Z533 u15 15),Z4424,(R Z533 u15 15),(R Z533 u15 15)⟩,⟨(R u29 Z1474 29),Z5531,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2323 109),(R Z7227 u24 24),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3331,(R Z7795 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4752 u8 8) u72 72) u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1653 u80 80),Z6140,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2523 49),(R (R Z7424 u24 24) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3883,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1181,Z4920,Z1181,Z1181⟩,⟨Z1957,(R (R Z6489 u24 24) u64 64),Z1957,Z1957⟩,⟨Z2828,Z7552,Z2828,Z2828⟩⟩,⟨⟨(R Z299 u72 72),Z4118,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1383,(R Z5320 u84 84),Z1383,Z1383⟩,⟨(R u44 Z2191 44),Z6983,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u124 Z3083 124),(R Z7680 u24 24),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u79 Z551 79),Z4496,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u29 Z1501 29),Z5611,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2359 109),Z7268,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3422⟩,⟨⟨Z934,(R (R (R Z4789 u8 8) u72 72) u84 84),Z934,Z934⟩,⟨Z1733,Z6220,Z1733,Z1733⟩,⟨(R u113 Z2555 113),(R Z7445 u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z3994 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1254,Z4981,Z1254,Z1254⟩,⟨(R u39 Z1996 39),Z6560,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2893,Z7579,Z2893,Z2893⟩⟩,⟨⟨Z471,Z4168,Z471,Z471⟩,⟨Z1410,(R Z5381 u84 84),Z1410,Z1410⟩,⟨(R Z2239 u108 108),Z7084,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z7707,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u68 Z599 68),Z4568,(R u68 Z599 68),(R u68 Z599 68)⟩,⟨(R Z1552 u126 126),Z5724,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 (R u79 Z2424 79) 109),(R Z7320 u24 24),(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,Z3496⟩,⟨⟨Z991,(R (R Z4813 u8 8) u72 72),Z991,Z991⟩,⟨Z1765,(R Z6292 u64 64),Z1765,Z1765⟩,⟨(R u113 Z2602 113),(R (R Z7478 u64 64) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3735⟩⟩,⟨⟨⟨(R (R (R u68 Z188 68) u72 72) u84 84),(R (R Z4022 u8 8) u72 72),(R (R (R u68 Z188 68) u72 72) u84 84),(R (R (R u68 Z188 68) u72 72) u84 84)⟩,⟨Z1328,(R Z5074 u84 84),Z1328,Z1328⟩,⟨(R u56 Z2047 56),(R Z6628 u64 64),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u124 Z2986 124),(R Z7633 u24 24),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z498,(R Z4312 u84 84),Z498,Z498⟩,⟨(R Z1439 u60 60),Z5447,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R (R u44 Z2268 44) u60 60),(R Z7173 u80 80),(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨Z3260,Z7754,Z3260,Z3260⟩⟩,⟨⟨(R u79 Z767 79),Z4691,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u93 Z1594 93),Z6036,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2506 113),(R Z7400 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3564⟩,⟨⟨(R Z1116 u24 24),(R (R Z4837 u8 8) u72 72),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u44 Z1826 44),(R Z6356 u24 24),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u124 Z2668 124),(R Z7502 u24 24),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3866,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1147,(R (R Z4870 u8 8) u72 72),Z1147,Z1147⟩,⟨(R Z1920 u103 103),Z6444,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z2784 u120 120) u126 126),Z7533,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z272,Z4074,Z272,Z272⟩,⟨Z1356,Z5127,Z1356,Z1356⟩,⟨Z2170,(R Z6947 u24 24),Z2170,Z2170⟩,⟨(R u124 Z3033 124),(R Z7658 u24 24),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R Z537 u15 15),Z4442,(R Z537 u15 15),(R Z537 u15 15)⟩,⟨(R u93 Z1484 93),Z5541,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2330 45),(R Z7232 u24 24),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3339,Z7810,Z3339,Z3339⟩⟩,⟨⟨Z883,(R (R Z4756 u8 8) u72 72),Z883,Z883⟩,⟨(R Z1657 u80 80),(R Z6168 u64 64),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2527 49),(R (R Z7429 u24 24) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z3974 u8 8) u72 72),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1193,(R Z4945 u84 84),Z1193,Z1193⟩,⟨Z1967,Z6504,Z1967,Z1967⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7560 u64 64),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u79 Z343 79),Z4130,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1389,(R Z5340 u84 84),Z1389,Z1389⟩,⟨(R u44 Z2198 44),Z7011,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u124 Z3091 124),(R (R Z7687 u24 24) u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z562,Z4515,Z562,Z562⟩,⟨(R u29 Z1505 29),Z5632,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2382,(R Z7289 u64 64),Z2382,Z2382⟩,Z3451⟩,⟨⟨Z945,(R (R (R Z4794 u8 8) u72 72) u84 84),Z945,Z945⟩,⟨Z1737,Z6240,Z1737,Z1737⟩,⟨Z2575,(R (R Z7452 u64 64) u80 80),Z2575,Z2575⟩,Z3682⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4002 u8 8) u72 72),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u93 Z1287 93),Z5005,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z2001 39),Z6580,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u113 Z2928 113),Z7591,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z481,Z4188,Z481,Z481⟩,⟨Z1414,(R Z5389 u84 84),Z1414,Z1414⟩,⟨(R u44 Z2246 44),Z7089,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z7726 u64 64),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z671,Z4595,Z671,Z671⟩,⟨(R u29 Z1557 29),Z5738,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2459 u64 64),(R Z7341 u24 24),(R Z2459 u64 64),(R Z2459 u64 64)⟩,Z3505⟩,⟨⟨(R (R Z1015 u4 4) u24 24),(R (R Z4817 u8 8) u72 72),(R (R Z1015 u4 4) u24 24),(R (R Z1015 u4 4) u24 24)⟩,⟨Z1800,(R Z6308 u80 80),Z1800,Z1800⟩,⟨(R u113 Z2612 113),(R (R Z7485 u64 64) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3756⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u72 72) u84 84),(R (R Z4026 u8 8) u72 72),(R (R (R u68 Z192 68) u72 72) u84 84),(R (R (R u68 Z192 68) u72 72) u84 84)⟩,⟨Z1335,(R Z5078 u84 84),Z1335,Z1335⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6668,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R Z2997 u126 126),(R Z7638 u24 24),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z502,Z4332,Z502,Z502⟩,⟨Z1445,Z5468,Z1445,Z1445⟩,⟨(R u45 Z2303 45),(R Z7199 u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z3297 124),(R Z7765 u64 64),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R (R Z4735 u8 8) u72 72) u84 84),(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R (R Z1628 u24 24) u64 64),Z6068,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2510 113),(R Z7405 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3575⟩,⟨⟨(R Z1121 u24 24),(R (R Z4842 u8 8) u72 72),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u44 Z1835 44),Z6372,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u113 Z2714 113),(R Z7507 u24 24),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3800⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31926 ok31926)
