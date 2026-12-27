import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s30386 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 3342709) (lf 548871) (lf 548871)) (node (lf 1044928033423917192) (lf 8855193846986918133790) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16175079633) (lf 1107970729612066824) (lf 16175079633) (lf 16175079633)) (node (lf 16577896691) (lf 1153035867104346182) (lf 16577896691) (lf 16577896691))) (node (node (lf 11342520455) (lf 774711505823563816) (lf 11342520455) (lf 11342520455)) (node (lf 1466419) (lf 9150395800859894513704) (lf 1466419) (lf 1466419)) (node (lf 2056403) (lf 882796796832153638) (lf 2056403) (lf 2056403)) (lf 8121147509)) (node (node (lf 14295408787) (lf 1135007169977540662) (lf 14295408787) (lf 14295408787)) (node (lf 4362510377) (lf 7822230230848925761582) (lf 4362510377) (lf 4362510377)) (node (lf 7852564549) (lf 7674584199774221926408) (lf 7852564549) (lf 7852564549)) (lf 3547567)) (node (node (lf 1351843) (lf 1008898681950502928) (lf 1351843) (lf 1351843)) (node (lf 1630403) (lf 8855401025763917086774) (lf 1630403) (lf 1630403)) (node (lf 62129722662957) (lf 7305793440084505690132) (lf 62129722662957) (lf 62129722662957)) (lf 3211577))) (node (node (node (lf 1597579) (lf 3408255) (lf 1597579) (lf 1597579)) (node (lf 59926403964965) (lf 9297942726354516951070) (lf 59926403964965) (lf 59926403964965)) (node (lf 134704470319301) (lf 1130494775464869902) (lf 134704470319301) (lf 134704470319301)) (lf 112434676557187077582258228)) (node (node (lf 3020005381) (lf 963864884028997667) (lf 3020005381) (lf 3020005381)) (node (lf 64324987412517) (lf 9298122875837170237480) (lf 64324987412517) (lf 64324987412517)) (node (lf 1826911) (lf 1130531062973005892) (lf 1826911) (lf 1826911)) (lf 140754200461544)) (node (node (lf 12282159251) (lf 963886874261880899) (lf 12282159251) (lf 12282159251)) (node (lf 1548443) (lf 9298023799943902789678) (lf 1548443) (lf 1548443)) (node (lf 7047274567) (lf 9002902895471056437256) (lf 7047274567) (lf 7047274567)) (lf 3195157)) (node (node (lf 99517145063557) (lf 864786790262095888) (lf 99517145063557) (lf 99517145063557)) (node (lf 4765294601) (lf 8855446067257749012544) (lf 4765294601) (lf 4765294601)) (node (lf 16175177901) (lf 7674737329858134196246) (lf 16175177901) (lf 16175177901)) (lf 3260741))) (node (node (node (lf 13221568645) (lf 105564055535632) (lf 13221568645) (lf 13221568645)) (node (lf 25841409253391) (lf 7896161313535881281566) (lf 25841409253391) (lf 25841409253391)) (node (lf 135804116164807) (lf 1130531059751780372) (lf 135804116164807) (lf 135804116164807)) (lf 139104664461493)) (node (node (lf 10671480971) (lf 1008901984982138926) (lf 10671480971) (lf 10671480971)) (node (lf 1098977826827436180) (lf 7822230229749414133804) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101305041) (lf 140754334302278) (lf 15101305041) (lf 15101305041)) (lf 9335178535360133824700)) (node (node (lf 1237129) (lf 1117010363385823299) (lf 1237129) (lf 1237129)) (node (lf 532541) (lf 9150404814656219037748) (lf 532541) (lf 532541)) (node (lf 15503777959) (lf 1153011673955860492) (lf 15503777959) (lf 15503777959)) (lf 3522847)) (node (node (lf 100617059377319) (lf 963870381587218448) (lf 100617059377319) (lf 100617059377319)) (node (lf 14832771269) (lf 9298167937122211463254) (lf 14832771269) (lf 14832771269)) (node (lf 132507192058031) (lf 8560181053094384680996) (lf 132507192058031) (lf 132507192058031)) (lf 3375457))) (node (node (node (lf 4765048839) (lf 783715955963707422) (lf 4765048839) (lf 4765048839)) (node (lf 8781505959233624260750) (lf 6715389554328785485864) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 794709) (lf 140754333909014) (lf 794709) (lf 794709)) (lf 7986667575)) (node (node (lf 3422740499) (lf 1116991674574110772) (lf 3422740499) (lf 3422740499)) (node (lf 135801968418983) (lf 8265096202707324796972) (lf 135801968418983) (lf 135801968418983)) (node (lf 1925351) (lf 1130538762775740532) (lf 1925351) (lf 1925351)) (lf 1157563659344150720)) (node (node (lf 157236471259150) (lf 774706000279355408) (lf 157236471259150) (lf 157236471259150)) (node (lf 12953575599) (lf 9150593965840568942644) (lf 12953575599) (lf 12953575599)) (node (lf 136904835899561) (lf 7231871352502177021966) (lf 136904835899561) (lf 136904835899561)) (lf 3309867)) (node (node (lf 7046766631) (lf 1008923970718318608) (lf 7046766631) (lf 7046766631)) (node (lf 16040730767) (lf 747682759421771784) (lf 16040730767) (lf 16040730767)) (node (lf 17248952559) (lf 1153049059096592422) (lf 17248952559) (lf 17248952559)) (lf 3244397)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342711) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7181017131) (lf 7084324430306089467934) (lf 7181017131) (lf 7181017131)) (node (lf 14430150867) (lf 698136016963354636) (lf 14430150867) (lf 14430150867)) (node (lf 16309182643) (lf 9076897071433748742214) (lf 16309182643) (lf 16309182643))) (node (node (lf 1006739467) (lf 864783498371137576) (lf 1006739467) (lf 1006739467)) (node (lf 92487031301390908245950482) (lf 9150404808059149271080) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6510321749) (lf 1044926383417786406) (lf 6510321749) (lf 6510321749)) (lf 8121131113)) (node (node (lf 14295670933) (lf 963875884313002048) (lf 14295670933) (lf 14295670933)) (node (lf 1405158271735988264) (lf 9297969756748374245422) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 16443580645) (lf 7305658325498614562824) (lf 16443580645) (lf 16443580645)) (lf 3293449)) (node (node (lf 1351717) (lf 783720896249823248) (lf 1351717) (lf 1351717)) (node (lf 15369674949) (lf 9150666024534118629430) (lf 15369674949) (lf 15369674949)) (node (lf 13429734148749317144620) (lf 8560226080294565445652) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3473723))) (node (node (node (lf 872488965) (lf 3539327) (lf 872488965) (lf 872488965)) (node (lf 11068532865973856059428) (lf 8855247890182446678046) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 134704470204565) (lf 1130531059349127182) (lf 134704470204565) (lf 134704470204565)) (lf 136905641320661)) (node (node (lf 94567463469188) (lf 1008913530458210348) (lf 94567463469188) (lf 94567463469188)) (node (lf 7852171285) (lf 9150666016837537234984) (lf 7852171285) (lf 7852171285)) (node (lf 778327) (lf 1130537660042870852) (lf 778327) (lf 778327)) (lf 2072701)) (node (node (lf 14429708439) (lf 1008922877850550356) (lf 14429708439) (lf 14429708439)) (node (lf 1564827) (lf 8265105211006091182126) (lf 1564827) (lf 1564827)) (node (lf 7449927719) (lf 9002947931467330224136) (lf 7449927719) (lf 7449927719)) (lf 3227927)) (node (node (lf 6641602578041397330052) (lf 1080959575597105168) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7047012361) (lf 9298239982621621616704) (lf 7047012361) (lf 7047012361)) (node (lf 16980484269) (lf 8560226081394077073430) (lf 16980484269) (lf 16980484269)) (lf 3293511))) (node (node (node (lf 11074183301) (lf 117653515821072) (lf 11074183301) (lf 11074183301)) (node (lf 1360147563759878182) (lf 9298113863140357341214) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 1108007568553951430) (lf 140754333892628) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 9298276040563618513076)) (node (node (lf 11745222791) (lf 1135002774548742190) (lf 11745222791) (lf 11745222791)) (node (lf 3691405351) (lf 9297969755648862617644) (lf 3691405351) (lf 3691405351)) (node (lf 843877) (lf 1130537660848177232) (lf 843877) (lf 843877)) (lf 210014640652382)) (node (node (lf 1269907) (lf 1080987063388209219) (lf 1269907) (lf 1269907)) (node (lf 8389107765) (lf 8265006135112823734324) (lf 8389107765) (lf 8389107765)) (node (lf 7584161893) (lf 1153029266142167052) (lf 7584161893) (lf 7584161893)) (lf 3260709)) (node (node (lf 100617059360903) (lf 1135007169977434128) (lf 100617059360903) (lf 100617059360903)) (node (lf 15906611397) (lf 9298240000213807661152) (lf 15906611397) (lf 15906611397)) (node (lf 1080995317913796782) (lf 9002947946860493013028) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3514795))) (node (node (node (lf 13355786375) (lf 864780749256523806) (lf 13355786375) (lf 13355786375)) (node (lf 12953444521) (lf 9150359772062875484200) (lf 12953444521) (lf 12953444521)) (node (lf 1549304248956272724) (lf 1130511269615927332) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 136905775440087)) (node (node (lf 12013723795) (lf 954863187500105782) (lf 12013723795) (lf 12013723795)) (node (lf 855784546461073558) (lf 8265105209906579554348) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1990891) (lf 140754334695542) (lf 1990891) (lf 1990891)) (lf 3187075)) (node (node (lf 12819095695) (lf 864777994168942608) (lf 12819095695) (lf 12819095695)) (node (lf 12819226783) (lf 9298276004821570879540) (lf 12819226783) (lf 12819226783)) (node (lf 1080992019110461608) (lf 9076545759876487626766) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3440941)) (node (node (lf 7046766601) (lf 1080987063388209168) (lf 7046766601) (lf 7046766601)) (node (lf 122059750949006) (lf 891797947497889800) (lf 122059750949006) (lf 122059750949006)) (node (lf 16175177961) (lf 1153056755678101542) (lf 16175177961) (lf 16175177961)) (lf 3285391)))) (node (node (node (node (lf 1335429) (lf 3375485) (lf 1335429) (lf 1335429)) (node (lf 11611234443) (lf 9150359766565317345310) (lf 11611234443) (lf 11611234443)) (node (lf 14430134419) (lf 1130512367516958732) (lf 14430134419) (lf 14430134419)) (node (lf 68727329415221) (lf 1153049061915164752) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 11476770955) (lf 1134999476013858856) (lf 11476770955) (lf 11476770955)) (node (lf 12282388627) (lf 9150449844055423057960) (lf 12282388627) (lf 12282388627)) (node (lf 761941) (lf 1130538757541249062) (lf 761941) (lf 761941)) (lf 136905775554793)) (node (node (lf 30238650327059) (lf 1008911876090257472) (lf 30238650327059) (lf 30238650327059)) (node (lf 1405189058732654632) (lf 8855256906177794457646) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 15906676933) (lf 7305793433487435923464) (lf 15906676933) (lf 15906676933)) (lf 3244303)) (node (node (lf 55528894341157) (lf 954857684640038928) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630279) (lf 8265096213702441074752) (lf 1630279) (lf 1630279)) (node (lf 16980484331) (lf 8560027923010472411158) (lf 16980484331) (lf 16980484331)) (lf 3375425))) (node (node (node (lf 2483134469) (lf 94560953065488) (lf 2483134469) (lf 2483134469)) (node (lf 11611234469) (lf 8264961087021922041886) (lf 11611234469) (lf 11611234469)) (node (lf 1098995421161226388) (lf 698140415546802196) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 134706483601589)) (node (node (lf 17043571204103) (lf 1135001672419401772) (lf 17043571204103) (lf 17043571204103)) (node (lf 134702322573477) (lf 7084333445201925619756) (lf 134702322573477) (lf 134702322573477)) (node (lf 1843423) (lf 936857584546742342) (lf 1843423) (lf 1843423)) (lf 14020088509751603462204)) (node (node (lf 100615985488019) (lf 1117009263874179139) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056371) (lf 8855446057362144362542) (lf 2056371) (lf 2056371)) (node (lf 16577798375) (lf 1153051256106614792) (lf 16577798375) (lf 16577798375)) (lf 3440925)) (node (node (lf 8412526040113556504708) (lf 954862082686615568) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 860229) (lf 8855446078252865290324) (lf 860229) (lf 860229)) (node (lf 7584211047) (lf 7674593222366639472676) (lf 7584211047) (lf 7584211047)) (lf 3424597))) (node (node (node (lf 1006706695) (lf 123158389325840) (lf 1006706695) (lf 1006706695)) (node (lf 11745452175) (lf 9298122870339612098590) (lf 11745452175) (lf 11745452175)) (node (lf 1108007568553853078) (lf 1130494776001740822) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 9298276040562678857908)) (node (node (lf 44531361898509) (lf 954870335466537012) (lf 44531361898509) (lf 44531361898509)) (node (lf 7986405415) (lf 9150404810258172526636) (lf 7986405415) (lf 7986405415)) (node (lf 843843) (lf 1130533264412213352) (lf 843843) (lf 843843)) (lf 141304224686305)) (node (node (lf 156136825323532) (lf 1135030259721961539) (lf 156136825323532) (lf 156136825323532)) (node (lf 12953559221) (lf 8265096207105371308084) (lf 12953559221) (lf 12953559221)) (node (lf 66528037642281) (lf 1153051256375050252) (lf 66528037642281) (lf 66528037642281)) (lf 3211559)) (node (node (lf 8486285992611741450374) (lf 1080969471201902608) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 120960239304844) (lf 1130480481410842632) (lf 120960239304844) (lf 120960239304844)) (node (lf 62129856913489) (lf 1153051257985663012) (lf 62129856913489) (lf 62129856913489)) (lf 3260771))) (node (node (node (lf 11208417415) (lf 963859941058854942) (lf 11208417415) (lf 11208417415)) (node (lf 16174653609) (lf 8264925063722461151272) (lf 16174653609) (lf 16174653609)) (node (lf 1558297154291384394) (lf 1130517866685792292) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 135805189939383)) (node (node (lf 1220629) (lf 1008906378532012067) (lf 1220629) (lf 1220629)) (node (lf 1107989974220062870) (lf 8855446056262632734764) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1876069) (lf 1152999579059339272) (lf 1876069) (lf 1876069)) (lf 3260675)) (node (node (lf 1843359) (lf 1080950779503951888) (lf 1843359) (lf 1843359)) (node (lf 1581247) (lf 8855301946572114755638) (lf 1581247) (lf 1581247)) (node (lf 7449976939) (lf 1153029266276384782) (lf 7449976939) (lf 7449976939)) (lf 3408175)) (node (node (lf 128104447402149) (lf 1135039055815114768) (lf 128104447402149) (lf 128104447402149)) (node (lf 1712209) (lf 1044920334828765192) (lf 1712209) (lf 1712209)) (node (lf 17248952553) (lf 8560226106682844512324) (lf 17248952553) (lf 17248952553)) (lf 3482023)))) (node (node (node (node (lf 1335431) (lf 3506557) (lf 1335431) (lf 1335431)) (node (lf 15771984011) (lf 7895990176750040891422) (lf 15771984011) (lf 15771984011)) (node (lf 7852433477) (lf 1062934733606715404) (lf 7852433477) (lf 7852433477)) (node (lf 68727329300565) (lf 1153055660864077932) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1140957195) (lf 819749701120606252) (lf 1140957195) (lf 1140957195)) (node (lf 3557187621) (lf 8855392010868080934952) (lf 3557187621) (lf 3557187621)) (node (lf 16980386013) (lf 1130512371275055172) (lf 16980386013) (lf 16980386013)) (lf 1153058410315284712)) (node (node (lf 47832447049751) (lf 1116998268757762112) (lf 47832447049751) (lf 47832447049751)) (node (lf 172627352502314) (lf 7896071250339426730030) (lf 172627352502314) (lf 172627352502314)) (node (lf 15369543845) (lf 9076680864566774104072) (lf 15369543845) (lf 15369543845)) (lf 3457297)) (node (node (lf 88255274414894044026257412) (lf 1116987273641295888) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15503777927) (lf 8265105220901695832128) (lf 15503777927) (lf 15503777927)) (node (lf 16175177957) (lf 1153012774138593302) (lf 16175177957) (lf 16175177957)) (lf 3522881))) (node (node (node (lf 4630814725) (lf 98966985670672) (lf 4630814725) (lf 4630814725)) (node (lf 15906218125) (lf 8265006123018195828766) (lf 15906218125) (lf 15906218125)) (node (lf 5839052823) (lf 747682760227078164) (lf 5839052823) (lf 5839052823)) (lf 136905641205973)) (node (node (lf 25840603750407) (lf 864786796906020910) (lf 25840603750407) (lf 25840603750407)) (node (lf 134702322458773) (lf 8855220876281263800364) (lf 134702322458773) (lf 134702322458773)) (node (lf 1843297) (lf 1130533262130511942) (lf 1843297) (lf 1843297)) (lf 9445872513900345131228)) (node (node (lf 118209782210711) (lf 1008923970718318659) (lf 118209782210711) (lf 118209782210711)) (node (lf 9224227824150015983770) (lf 7084369478396991160372) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16040911047) (lf 7231763265011608305676) (lf 16040911047) (lf 16040911047)) (lf 3359007)) (node (node (lf 88859811120685952419553314) (lf 1116991671687872528) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 663561) (lf 9298239993616737894484) (lf 663561) (lf 663561)) (node (lf 13503521126143666995246) (lf 7674728330355460833316) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3391835))) (node (node (node (lf 1543626759) (lf 138549404860432) (lf 1543626759) (lf 1543626759)) (node (lf 12819226767) (lf 9150666011339979096094) (lf 12819226767) (lf 12819226767)) (node (lf 8120885333) (lf 1130531059885998102) (lf 8120885333) (lf 8120885333)) (lf 8121147447)) (node (node (lf 1225023080250851340) (lf 1008905283517022260) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 65424633258007) (lf 8265006130714777223212) (lf 65424633258007) (lf 65424633258007)) (node (lf 1925349) (lf 140754334580840) (lf 1925349) (lf 1925349)) (lf 141303956250817)) (node (node (lf 1302559) (lf 1135039055815114819) (lf 1302559) (lf 1302559)) (node (lf 16980091061) (lf 8265105214304626065460) (lf 16980091061) (lf 16980091061)) (node (lf 132506789404841) (lf 7305649321597894688782) (lf 132506789404841) (lf 132506789404841)) (lf 3326247)) (node (node (lf 2751782949) (lf 1008922871206674448) (lf 2751782949) (lf 2751782949)) (node (lf 14966988999) (lf 698140414741495816) (lf 14966988999) (lf 14966988999)) (node (lf 132507192107241) (lf 8560181054193896308774) (lf 132507192107241) (lf 132507192107241)) (lf 3211625))) (node (node (node (lf 1122313) (lf 1116982328389730334) (lf 1122313) (lf 1122313)) (node (lf 131953073684648) (lf 7084360464600666636328) (lf 131953073684648) (lf 131953073684648)) (node (lf 1810587) (lf 1130537657895387172) (lf 1810587) (lf 1810587)) (lf 1117028512710705334)) (node (node (lf 5704425477) (lf 1080963977066709046) (lf 5704425477) (lf 5704425477)) (node (lf 8120623157) (lf 9298239971626505338924) (lf 8120623157) (lf 8120623157)) (node (lf 7047258149) (lf 1153003977105915912) (lf 7047258149) (lf 7047258149)) (lf 3350935)) (node (node (lf 303139) (lf 783718697226534928) (lf 303139) (lf 303139)) (node (lf 581699) (lf 8855392018564662329398) (lf 581699) (lf 581699)) (node (lf 1941613) (lf 7674584206371291693076) (lf 1941613) (lf 1941613)) (lf 3424565)) (node (node (lf 11342749833) (lf 6715371534432717832222) (lf 11342749833) (lf 11342749833)) (node (lf 62128917192721) (lf 1071941932593037320) (lf 62128917192721) (lf 62128917192721)) (node (lf 7986913395) (lf 1153052359644790852) (lf 7986913395) (lf 7986913395)) (lf 3178869))))) (node (node (node (node (node (lf 155659) (lf 3211639) (lf 155659) (lf 155659)) (node (lf 1400875) (lf 9150341752166807830558) (lf 1400875) (lf 1400875)) (node (lf 16175079633) (lf 1130538755527983112) (lf 16175079633) (lf 16175079633)) (node (lf 16443662547) (lf 8707908146763358076998) (lf 16443662547) (lf 16443662547))) (node (node (lf 11342520453) (lf 783718705078321192) (lf 11342520453) (lf 11342520453)) (node (lf 3691421747) (lf 9297969753449839362088) (lf 3691421747) (lf 3691421747)) (node (lf 1728667) (lf 1130511269750145062) (lf 1728667) (lf 1728667)) (lf 8121147509)) (node (node (lf 117110136283283) (lf 954868685058244672) (lf 117110136283283) (lf 117110136283283)) (node (lf 8120705077) (lf 7896017207143898185774) (lf 8120705077) (lf 8120705077)) (node (lf 7852564517) (lf 8560027915313891016712) (lf 7852564517) (lf 7852564517)) (lf 3383707)) (node (node (lf 1368227) (lf 1080956277062172688) (lf 1368227) (lf 1368227)) (node (lf 1728707) (lf 8855446061760190873654) (lf 1728707) (lf 1728707)) (node (lf 68727060930605) (lf 8560172037099036901396) (lf 68727060930605) (lf 68727060930605)) (lf 3277113))) (node (node (node (lf 1335443) (lf 3441023) (lf 1335443) (lf 1335443)) (node (lf 59926403964941) (lf 7084360459103108497438) (lf 59926403964941) (lf 59926403964941)) (node (lf 117112149942421) (lf 882790748645785614) (lf 117112149942421) (lf 117112149942421)) (lf 112434528969722038816768052)) (node (node (lf 9887652990688889487364) (lf 1008900880973791267) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 64324987412501) (lf 8855446054063609479208) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510338135) (lf 1062957274601717828) (lf 6510338135) (lf 6510338135)) (lf 2072827)) (node (node (lf 14429642899) (lf 963886881576763476) (lf 14429642899) (lf 14429642899)) (node (lf 2056381) (lf 8265096203806836424750) (lf 2056381) (lf 2056381)) (node (lf 7047274535) (lf 9076689871766028861448) (lf 7047274535) (lf 7047274535)) (lf 3277077)) (node (node (lf 125906229469349) (lf 954858784151683088) (lf 125906229469349) (lf 125906229469349)) (node (lf 663623) (lf 9150593972437638709312) (lf 663623) (lf 663623)) (node (lf 16980484325) (lf 8560181045397803286550) (lf 16980484325) (lf 16980484325)) (lf 3293509))) (node (node (node (lf 10000375941) (lf 105557613084688) (lf 10000375941) (lf 10000375941)) (node (lf 61026049810447) (lf 8265096195010743402526) (lf 61026049810447) (lf 61026049810447)) (node (lf 118211661586583) (lf 1062934734143586324) (lf 118211661586583) (lf 118211661586583)) (lf 139104664330421)) (node (node (lf 11745222795) (lf 1008901980485607470) (lf 11745222795) (lf 11745222795)) (node (lf 9002857884217955877012) (lf 8264952087519248678956) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 17248821469) (lf 1044949473161969744) (lf 17248821469) (lf 17248821469)) (lf 25636552814)) (node (node (lf 1220745) (lf 1135024764781297750) (lf 1220745) (lf 1220745)) (node (lf 8389140541) (lf 9297978767246163886132) (lf 8389140541) (lf 8389140541)) (node (lf 9076870068535266164902) (lf 1153012773467504652) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3178789)) (node (node (lf 96218610196615) (lf 1008906378532012048) (lf 96218610196615) (lf 96218610196615)) (node (lf 15906513093) (lf 9150666042126304673878) (lf 15906513093) (lf 15906513093)) (node (lf 16175194287) (lf 1153030367264423972) (lf 16175194287) (lf 16175194287)) (lf 3408225))) (node (node (node (lf 9597689991) (lf 810737553727979550) (lf 9597689991) (lf 9597689991)) (node (lf 11745468585) (lf 7822194198753371848744) (lf 11745468585) (lf 11745468585)) (node (lf 8120967253) (lf 747687708499165220) (lf 8120967253) (lf 8120967253)) (lf 113038991888536552793096246)) (node (node (lf 10109185075051545919507) (lf 1135006073083625524) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 105015642742935) (lf 8855392013067104190508) (lf 105015642742935) (lf 105015642742935)) (node (lf 1990887) (lf 140753864188020) (lf 1990887) (lf 1990887)) (lf 1157563658807279808)) (node (node (lf 1288081172555022350) (lf 783713199668314128) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 12953575583) (lf 9298167918430513791028) (lf 12953575583) (lf 12953575583)) (node (lf 136905372803241) (lf 7674593210272011567118) (lf 136905372803241) (lf 136905372803241)) (lf 3326251)) (node (node (lf 57727112241161) (lf 1080981565829988368) (lf 57727112241161) (lf 57727112241161)) (node (lf 14966907023) (lf 1130494775062216712) (lf 14966907023) (lf 14966907023)) (node (lf 16175194321) (lf 1153051258119880742) (lf 16175194321) (lf 16175194321)) (lf 3260781)))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 1106053) (lf 1106053)) (node (lf 7181033515) (lf 7822194193255813709854) (lf 7181033515) (lf 7181033515)) (node (lf 16309199059) (lf 698139315498287116) (lf 16309199059) (lf 16309199059)) (node (lf 9224480056519836713138) (lf 1153055658313941062) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 2885787659) (lf 1008898686447255592) (lf 2885787659) (lf 2885787659)) (node (lf 12282405043) (lf 7896071247040891846696) (lf 12282405043) (lf 12282405043)) (node (lf 8389402717) (lf 1130531060959739942) (lf 8389402717) (lf 8389402717)) (lf 991349)) (node (node (lf 117110136283269) (lf 963875879145463872) (lf 117110136283269) (lf 117110136283269)) (node (lf 1405189058732671028) (lf 7084369475098456277038) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 15638241477) (lf 7674593206973476683784) (lf 15638241477) (lf 15638241477)) (lf 3178765)) (node (node (lf 29140078370853) (lf 810742494416699408) (lf 29140078370853) (lf 29140078370853)) (node (lf 14295801989) (lf 9298239977124063477814) (lf 14295801989) (lf 14295801989)) (node (lf 139104396091627) (lf 9076734914359372414996) (lf 139104396091627) (lf 139104396091627)) (lf 3506491))) (node (node (node (lf 2483101701) (lf 10939293712) (lf 2483101701) (lf 2483101701)) (node (lf 11068532857727317475340) (lf 9150395795362336374814) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1098999269653364932) (lf 1062934733740933134) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 136905641320629)) (node (node (lf 1171471) (lf 1080958479508570156) (lf 1171471) (lf 1171471)) (node (lf 64324987297813) (lf 9298239969427482083368) (lf 64324987297813) (lf 64324987297813)) (node (lf 6376054815) (lf 1130538759554515012) (lf 6376054815) (lf 6376054815)) (lf 1711436585663037500)) (node (node (lf 12282159239) (lf 1080980466318344259) (lf 12282159239) (lf 12282159239)) (node (lf 2056383) (lf 8855401021365870575662) (lf 2056383) (lf 2056383)) (node (lf 7986798631) (lf 1153035862943596552) (lf 7986798631) (lf 7986798631)) (lf 3277079)) (node (node (lf 8412526040113757855906) (lf 1116988373152940048) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 663621) (lf 9298276011418640646208) (lf 663621) (lf 663621)) (node (lf 9298240007368016167084) (lf 9076734915458884042774) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3342663))) (node (node (node (lf 13221666949) (lf 123151745048592) (lf 13221666949) (lf 13221666949)) (node (lf 1360147563759878158) (lf 8265105202209998159902) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 999917328870719638) (lf 738675561106538518) (lf 999917328870719638) (lf 999917328870719638)) (lf 9298276040563618382004)) (node (node (lf 11745353871) (lf 819754099167117364) (lf 11745353871) (lf 11745353871)) (node (lf 3691405335) (lf 7822239236948668891180) (lf 3691405335) (lf 3691405335)) (node (lf 942181) (lf 140751448268880) (lf 942181) (lf 942181)) (lf 141304224751857)) (node (node (lf 1269899) (lf 1117015860944044099) (lf 1269899) (lf 1269899)) (node (lf 499757) (lf 8855301945472603127860) (lf 499757) (lf 499757)) (node (lf 8121032805) (lf 8560181039900245147660) (lf 8121032805) (lf 8121032805)) (lf 3309861)) (node (node (lf 127005875364007) (lf 954868679756480528) (lf 127005875364007) (lf 127005875364007)) (node (lf 14832672909) (lf 9298276029010826690656) (lf 14832672909) (lf 14832672909)) (node (lf 1974385) (lf 9076734923155465437220) (lf 1974385) (lf 1974385)) (lf 3162467))) (node (node (node (lf 10134610055) (lf 864777994370547742) (lf 10134610055) (lf 10134610055)) (node (lf 16174669993) (lf 6715398561528040243240) (lf 16174669993) (lf 16174669993)) (node (lf 778333) (lf 891802896575283236) (lf 778333) (lf 778333)) (lf 136905775440055)) (node (node (lf 14161207443) (lf 954870335600754742) (lf 14161207443) (lf 14161207443)) (node (lf 1107989974220161190) (lf 8855401020266358947884) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1925283) (lf 1152998479547695112) (lf 1925283) (lf 1925283)) (lf 3195139)) (node (node (lf 14966841503) (lf 954849988058529808) (lf 14966841503) (lf 14966841503)) (node (lf 864796144030826654) (lf 7822284278442500816950) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1117020816129425576) (lf 1153012773601722382) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3457325)) (node (node (lf 10920940888539839889416) (lf 1117015860944044048) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 130855843971214) (lf 1130512367248523272) (lf 130855843971214) (lf 130855843971214)) (node (lf 17248952557) (lf 7674737355146901635140) (lf 17248952557) (lf 17248952557)) (lf 3375473)))) (node (node (node (node (lf 1597573) (lf 3391869) (lf 1597573) (lf 1597573)) (node (lf 15772000427) (lf 9297933719155262193694) (lf 15772000427) (lf 15772000427)) (node (lf 16309182611) (lf 936833944040112140) (lf 16309182611) (lf 16309182611)) (node (lf 68727597867093) (lf 9076897076931306881104) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11476787339) (lf 783720904101576748) (lf 11476787339) (lf 11476787339)) (node (lf 16308953267) (lf 9298023796645367906344) (lf 16308953267) (lf 16308953267)) (node (lf 1024093) (lf 140748629696550) (lf 1024093) (lf 1024093)) (lf 141303956300009)) (node (node (lf 47830836371475) (lf 1008913531800387648) (lf 47830836371475) (lf 47830836371475)) (node (lf 499763) (lf 9150404811357684154414) (lf 499763) (lf 499763)) (node (lf 15906676901) (lf 7674728314962298044424) (lf 15906676901) (lf 15906676901)) (lf 3375377)) (node (node (lf 88255274414894044227608610) (lf 963864884028997648) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12027736550504384708614) (lf 8855392024062220468288) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 139104127639725) (lf 9076536757075279380502) (lf 139104127639725) (lf 139104127639725)) (lf 3408193))) (node (node (node (lf 4630618117) (lf 94568939094032) (lf 4630618117) (lf 4630618117)) (node (lf 11611234445) (lf 8855256897381701435422) (lf 11611234445) (lf 11611234445)) (node (lf 1098999269653250196) (lf 1130485979774369812) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 139104933028069)) (node (node (lf 25839664226311) (lf 810743601377476654) (lf 25839664226311) (lf 25839664226311)) (node (lf 134702322573461) (lf 7822203208151649861676) (lf 134702322573461) (lf 134702322573461)) (node (lf 1827031) (lf 1130517868967493702) (lf 1827031) (lf 1827031)) (lf 141304224719085)) (node (node (lf 118208171532435) (lf 1135023665269669972) (lf 118208171532435) (lf 118208171532435)) (node (lf 1400987) (lf 9150593962542034059310) (lf 1400987) (lf 1400987)) (node (lf 15638257863) (lf 1153052355618258952) (lf 15638257863) (lf 15638257863)) (lf 3473693)) (node (node (lf 1368103) (lf 963869282075574288) (lf 1368103) (lf 1368103)) (node (lf 565257) (lf 9150593983432754987092) (lf 565257) (lf 565257)) (node (lf 7584210991) (lf 8560036937906308562980) (lf 7584210991) (lf 7584210991)) (lf 3424599))) (node (node (node (lf 1543577607) (lf 131948911812624) (lf 1543577607) (lf 1543577607)) (node (lf 12819226791) (lf 8855446048566051340318) (lf 12819226791) (lf 12819226791)) (node (lf 9076798001593970114710) (lf 1130512368188047382) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2023543)) (node (node (lf 44531361898505) (lf 963869287243235380) (lf 44531361898505) (lf 44531361898505)) (node (lf 7986405399) (lf 9297978762848117375020) (lf 7986405399) (lf 7986405399)) (node (lf 942147) (lf 1130534363923857512) (lf 942147) (lf 942147)) (lf 141304224686273)) (node (node (lf 156136825651220) (lf 1135030264486920288) (lf 156136825651220) (lf 156136825651220)) (node (lf 12953559213) (lf 8855392017465150701620) (lf 12953559213) (lf 12953559213)) (node (lf 7584161833) (lf 1153055654421626892) (lf 7584161833) (lf 7584161833)) (lf 3227943)) (node (node (lf 8486322021408760414342) (lf 1116998268757737488) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 129756332327052) (lf 698136016694919176) (lf 129756332327052) (lf 129756332327052)) (node (lf 1657386792662171728) (lf 1153052357497307172) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 3309923))) (node (node (node (lf 13355901063) (lf 963857187447791646) (lf 13355901063) (lf 13355901063)) (node (lf 16174817453) (lf 9150368779262130241576) (lf 16174817453) (lf 16174817453)) (node (lf 1827037) (lf 1044925283906158628) (lf 1827037) (lf 1827037)) (lf 1117028513516142806)) (node (node (lf 3556941843) (lf 1008906383028650038) (lf 3556941843) (lf 3556941843)) (node (lf 9076653868811560468630) (lf 9150593961442522431532) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7315726437) (lf 1153002877594271752) (lf 7315726437) (lf 7315726437)) (lf 3293443)) (node (node (lf 1843393) (lf 1116979577059786768) (lf 1843393) (lf 1843393)) (node (lf 1581245) (lf 9150449851752004452406) (lf 1581245) (lf 1581245)) (node (lf 7315742763) (lf 8560181040999756775438) (lf 7315742763) (lf 7315742763)) (lf 3457327)) (node (node (lf 11342766217) (lf 1135043453861691408) (lf 11342766217) (lf 11342766217)) (node (lf 7584096337) (lf 1130531058946473992) (lf 7584096337) (lf 7584096337)) (node (lf 16175145169) (lf 1153035866970128452) (lf 16175145169) (lf 16175145169)) (lf 3539313)))) (node (node (node (node (lf 1597575) (lf 3539325) (lf 1597575) (lf 1597575)) (node (lf 8633859947400709554314) (lf 8264925058224903012382) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5704818709) (lf 1107970729880502284) (lf 5704818709) (lf 5704818709)) (node (lf 68727329300533) (lf 1153056760509939822) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 3020005387) (lf 864785697394393132) (lf 3020005387) (lf 3020005387)) (node (lf 3557187605) (lf 9298113868637915480104) (lf 3557187605) (lf 3557187605)) (node (lf 1810645) (lf 936856485035114564) (lf 1810645) (lf 1810645)) (lf 140754200477940)) (node (node (lf 10256632915856606773254) (lf 1135012670153392192) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1564861) (lf 8265006131814288850990) (lf 1564861) (lf 1564861)) (node (lf 9003074085041038983332) (lf 1153029265873731592) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3490065)) (node (node (lf 99517413531813) (lf 1135001672419213328) (lf 99517413531813) (lf 99517413531813)) (node (lf 1035945575395639430) (lf 8855401031261475225664) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132507057823917) (lf 7305793441184017317910) (lf 132507057823917) (lf 132507057823917)) (lf 3547567))) (node (node (node (lf 9463472261) (lf 98960543219728) (lf 9463472261) (lf 9463472261)) (node (lf 130303739076749) (lf 8855301933377975222302) (lf 130303739076749) (lf 130303739076749)) (node (lf 7986667543) (lf 1130494775867523092) (lf 7986667543) (lf 7986667543)) (lf 136905641205941)) (node (node (lf 81604190059559036492267526) (lf 954858784151683107) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 846776247694688404) (lf 9150368781461153497132) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1585320401457348688) (lf 1130534361642156102) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 9445872513900345131196)) (node (node (lf 7896026205551422750854) (lf 1008923977362178134) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548349) (lf 7822239241346715402292) (lf 1548349) (lf 1548349)) (node (lf 16040911015) (lf 8559928838321111941132) (lf 16040911015) (lf 16040911015)) (lf 3408159)) (node (node (lf 88859811084653856798556166) (lf 1135006070465789968) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047094281) (lf 9298276022413756923988) (lf 7047094281) (lf 7047094281)) (node (lf 16175194347) (lf 8560172045895129923620) (lf 16175194347) (lf 16175194347)) (lf 3490139))) (node (node (node (lf 2617368583) (lf 138546787147792) (lf 2617368583) (lf 2617368583)) (node (lf 16040583343) (lf 9298239963929923944478) (lf 16040583343) (lf 16040583343)) (node (lf 794711) (lf 1062934734277804054) (lf 794711) (lf 794711)) (lf 7986896983)) (node (node (lf 1225023080250851336) (lf 1008905279020490804) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 65424633159703) (lf 8855301941074556616748) (lf 65424633159703) (lf 65424633159703)) (node (lf 1990885) (lf 1071986464089030764) (lf 1990885) (lf 1990885)) (lf 141303956119745)) (node (node (lf 157232243326990) (lf 1135043456478969976) (lf 157232243326990) (lf 157232243326990)) (node (lf 16980091053) (lf 8855401024664405458996) (lf 16980091053) (lf 16980091053)) (node (lf 136904835915945) (lf 7674584203072756809742) (lf 136904835915945) (lf 136904835915945)) (lf 3375401)) (node (node (lf 22542605918217) (lf 1080980466318344208) (lf 22542605918217) (lf 22542605918217)) (node (lf 16040730823) (lf 1130485978969063432) (lf 16040730823) (lf 16040730823)) (node (lf 16175194349) (lf 1153030367398641702) (lf 16175194349) (lf 16175194349)) (lf 3260777))) (node (node (node (lf 1140924421) (lf 1116979577060089886) (lf 1140924421) (lf 1140924421)) (node (lf 131954281660588) (lf 7822230227550390878248) (lf 131954281660588) (lf 131954281660588)) (node (lf 1827027) (lf 1130538757407031332) (lf 1827027) (lf 1827027)) (lf 1112522164304265398)) (node (node (lf 5704687637) (lf 1080963973643788342) (lf 5704687637) (lf 5704687637)) (node (lf 4362526761) (lf 9298276000423524368428) (lf 4362526761) (lf 4362526761)) (node (lf 7852630117) (lf 6125057697579801018376) (lf 7852630117) (lf 7852630117)) (lf 3449251)) (node (node (lf 319523) (lf 819747494782369808) (lf 319523) (lf 319523)) (node (lf 614467) (lf 9150539923744552026166) (lf 614467) (lf 614467)) (node (lf 68727060930667) (lf 8560027921910960783380) (lf 68727060930667) (lf 68727060930667)) (lf 3408183)) (node (node (lf 15637749925) (lf 7084306415907579953182) (lf 15637749925) (lf 15637749925)) (node (lf 1513271053890756624) (lf 1130534357481406472) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 7852679251) (lf 1153055658179723332) (lf 7852679251) (lf 7852679251)) (lf 3195253))))) (node (node (node (node (node (lf 548875) (lf 3252619) (lf 548875) (lf 548875)) (node (lf 3154485291) (lf 9297915704756752678942) (lf 3154485291) (lf 3154485291)) (node (lf 1728595) (lf 140747891343368) (lf 1728595) (lf 1728595)) (node (lf 16443662515) (lf 1153049061244076102) (lf 16443662515) (lf 16443662515))) (node (node (lf 92368171745412) (lf 810740302842593320) (lf 92368171745412) (lf 92368171745412)) (node (lf 3691405331) (lf 8264961092519480180776) (lf 3691405331) (lf 3691405331)) (node (lf 1126021967398977690) (lf 1130512369261789222) (lf 1126021967398977690) (lf 1126021967398977690)) (lf 8121147497)) (node (node (lf 12147925125) (lf 954868679756505152) (lf 12147925125) (lf 12147925125)) (node (lf 8120606761) (lf 8264952088618760306734) (lf 8120606761) (lf 8120606761)) (node (lf 6778560549) (lf 1153011673687425032) (lf 6778560549) (lf 6778560549)) (lf 3178761)) (node (node (lf 1400995) (lf 1116985074618007568) (lf 1400995) (lf 1400995)) (node (lf 1613893) (lf 9150593966940080570422) (lf 1613893) (lf 1613893)) (node (lf 68726792429613) (lf 8560181044298291658772) (lf 68726792429613) (lf 68726792429613)) (lf 3359035))) (node (node (node (lf 7158066364012550996100) (lf 3473791) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926403915789) (lf 7822230222052832739358) (lf 59926403915789) (lf 59926403915789)) (node (lf 134705007206597) (lf 1130512367651176462) (lf 134705007206597) (lf 134705007206597)) (lf 112434676557187076642734132)) (node (node (lf 11610988683) (lf 1008900885470511148) (lf 11610988683) (lf 11610988683)) (node (lf 3557072917) (lf 9150593959243499175976) (lf 3557072917) (lf 3557072917)) (node (lf 794719) (lf 1130533261996294212) (lf 794719) (lf 794719)) (lf 2056435)) (node (node (lf 10671546503) (lf 1008922875703066708) (lf 10671546503) (lf 10671546503)) (node (lf 1564851) (lf 8855392014166615818286) (lf 1564851) (lf 1564851)) (node (lf 7986864231) (lf 1153030365385375752) (lf 7986864231) (lf 7986864231)) (lf 3293461)) (node (node (lf 99517413499013) (lf 963865983540641808) (lf 99517413499013) (lf 99517413499013)) (node (lf 860231) (lf 9298167925027583557696) (lf 860231) (lf 860231)) (node (lf 139104127590573) (lf 9002902903167637831702) (lf 139104127590573) (lf 139104127590573)) (lf 3342661))) (node (node (node (lf 11074117765) (lf 116559171977232) (lf 11074117765) (lf 11074117765)) (node (lf 61026049777679) (lf 8855392005370522796062) (lf 61026049777679) (lf 61026049777679)) (node (lf 135804653068487) (lf 1130537656821645332) (lf 135804653068487) (lf 135804653068487)) (lf 134705544077493)) (node (node (lf 96217938911367) (lf 1008913530592428078) (lf 96217938911367) (lf 96217938911367)) (node (lf 1098981675319459988) (lf 8855247897879028072492) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 17248821457) (lf 1130531063778312272) (lf 17248821457) (lf 17248821457)) (lf 25636552798)) (node (node (lf 10067542152) (lf 1135024762163740739) (lf 10067542152) (lf 10067542152)) (node (lf 4094074925) (lf 7822284277342989189172) (lf 4094074925) (lf 4094074925)) (node (lf 1908841) (lf 7305793435686459179020) (lf 1908841) (lf 1908841)) (lf 3195173)) (node (node (lf 100616656707719) (lf 1080963973643681808) (lf 100616656707719) (lf 100616656707719)) (node (lf 14027366541) (lf 9298239994716249522262) (lf 14027366541) (lf 14027366541)) (node (lf 16040943791) (lf 8560226089090658467876) (lf 16040943791) (lf 16040943791)) (lf 3473761))) (node (node (node (lf 10134560903) (lf 810734798842003486) (lf 10134560903) (lf 10134560903)) (node (lf 12953444525) (lf 7895981175048344272936) (lf 12953444525) (lf 12953444525)) (node (lf 991317) (lf 1130494776941264932) (lf 991317) (lf 991317)) (lf 136905775538391)) (node (node (lf 12013707411) (lf 1135006070465912884) (lf 12013707411) (lf 12013707411)) (node (lf 135802505322663) (lf 9150539918246993887276) (lf 135802505322663) (lf 135802505322663)) (node (lf 1892547) (lf 140754334679156) (lf 1892547) (lf 1892547)) (lf 1157561459784024256)) (node (node (lf 10671546511) (lf 810734797835190288) (lf 10671546511) (lf 10671546511)) (node (lf 12819292335) (lf 9150666023434607001652) (lf 12819292335) (lf 12819292335)) (node (lf 1117024664621465828) (lf 8560036925811680657422) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3375405)) (node (node (lf 2751766537) (lf 1117010363385823248) (lf 2751766537) (lf 2751766537)) (node (lf 16040648847) (lf 882790748243132424) (lf 16040648847) (lf 16040648847)) (node (lf 141303419347177) (lf 1153052357631524902) (lf 141303419347177) (lf 141303419347177)) (lf 3342701)))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 1138821) (lf 1138821)) (node (lf 90068884478223274941366282) (lf 7895981169550786134046) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14295916691) (lf 738675560435449868) (lf 14295916691) (lf 14295916691)) (node (lf 2007157) (lf 9003056057440805912656) (lf 2007157) (lf 2007157))) (node (node (lf 2885804043) (lf 1008913530189774888) (lf 2885804043) (lf 2885804043)) (node (lf 12148170899) (lf 8265006128515753967656) (lf 12148170899) (lf 12148170899)) (node (lf 794717) (lf 1062940781927301158) (lf 794717) (lf 794717)) (lf 991337)) (node (node (lf 954862087049461892) (lf 1008911876090232867) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1405189058061565992) (lf 7896026214343152943150) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 15638241445) (lf 8560036922513145774088) (lf 15638241445) (lf 15638241445)) (lf 3244301)) (node (node (lf 24741763391493) (lf 819749693805658128) (lf 24741763391493) (lf 24741763391493)) (node (lf 15369543813) (lf 9298276005921082507318) (lf 15369543813) (lf 15369543813)) (node (lf 16175177963) (lf 1153051256911921172) (lf 16175177963) (lf 16175177963)) (lf 3522875))) (node (node (node (lf 4630585349) (lf 89620801110032) (lf 4630585349) (lf 4630585349)) (node (lf 11068532865973856059404) (lf 9297969747952281223198) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 990909030104334484) (lf 140747891392526) (lf 990909030104334484) (lf 990909030104334484)) (lf 139104664576213)) (node (node (lf 17043571204107) (lf 1116987276527599660) (lf 17043571204107) (lf 17043571204107)) (node (lf 93091568025196665124454420) (lf 6641611587432091074604) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 778271) (lf 140750642962500) (lf 778271) (lf 778271)) (lf 1711436585662906428)) (node (node (lf 14429642887) (lf 1080980471888609364) (lf 14429642887) (lf 14429642887)) (node (lf 1466539) (lf 9150548926545760272430) (lf 1466539) (lf 1466539)) (node (lf 6912794663) (lf 9003056017858387312648) (lf 6912794663) (lf 6912794663)) (lf 3375389)) (node (node (lf 8412490009117514285188) (lf 1135002771930857488) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7047094341) (lf 8265105231896812109908) (lf 7047094341) (lf 7047094341)) (node (lf 1957999) (lf 1153035863883120662) (lf 1957999) (lf 1957999)) (lf 3293515))) (node (node (node (lf 13221798021) (lf 123156241842192) (lf 13221798021) (lf 13221798021)) (node (lf 1360147563759845390) (lf 8855401012569777553438) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 1108007568553951382) (lf 1130493676490096662) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 9150688575524852891828)) (node (node (lf 783713206178758790) (lf 864790095440904244) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 7986405427) (lf 8264961094718503436332) (lf 7986405427) (lf 7986405427)) (node (lf 827427) (lf 140754334384208) (lf 827427) (lf 827427)) (lf 141304224751841)) (node (node (lf 6241296397) (lf 1117015865977405536) (lf 6241296397) (lf 6241296397)) (node (lf 8389107757) (lf 9150449850652492824628) (lf 8389107757) (lf 8389107757)) (node (lf 7047258153) (lf 1153030365653811212) (lf 7047258153) (lf 7047258153)) (lf 3326245)) (node (node (lf 6715398561535624495238) (lf 963875879145439248) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15906414733) (lf 9298276037806919712880) (lf 15906414733) (lf 15906414733)) (node (lf 62129856946281) (lf 1153035864822644772) (lf 62129856946281) (lf 62129856946281)) (lf 3195235))) (node (node (node (lf 11208351879) (lf 954849988058832926) (lf 11208351879) (lf 11208351879)) (node (lf 16174817455) (lf 7822203205952626606120) (lf 16174817455) (lf 16174817455)) (node (lf 761939) (lf 1130512369127571492) (lf 761939) (lf 761939)) (lf 136905775308983)) (node (node (lf 14161436819) (lf 963870386754863158) (lf 14161436819) (lf 14161436819)) (node (lf 1107989974220161174) (lf 9150548925446248644652) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1990819) (lf 6124958618387998687240) (lf 1990819) (lf 1990819)) (lf 3219847)) (node (node (lf 8191210140077751713934) (lf 963857187447488528) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1581121) (lf 7896071254737473241142) (lf 1581121) (lf 1581121)) (node (lf 1117024664621465768) (lf 7305793436785970806798) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3506477)) (node (node (lf 11342766245) (lf 1135030259721961488) (lf 11342766245) (lf 11342766245)) (node (lf 130856783577230) (lf 936833943771676680) (lf 130856783577230) (lf 130856783577230)) (node (lf 16175177937) (lf 8560181070686570725444) (lf 16175177937) (lf 16175177937)) (lf 3408241)))) (node (node (node (node (lf 1138823) (lf 3416479) (lf 1138823) (lf 1138823)) (node (lf 11745452171) (lf 6641611579735509680158) (lf 11745452171) (lf 11745452171)) (node (lf 8929188018558074372242) (lf 1044920335097200652) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727597867061) (lf 1153055658985029712) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 765696608578928779) (lf 810742501865848876) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 8929043885775664726162) (lf 7896161319033439420456) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15101305045) (lf 140754334040102) (lf 15101305045) (lf 15101305045)) (lf 141303956283625)) (node (node (lf 30238650327047) (lf 1080969474624847936) (lf 30238650327047) (lf 30238650327047)) (node (lf 499755) (lf 9297978763947629002798) (lf 499755) (lf 499755)) (node (lf 16443547845) (lf 8560172030501967134728) (lf 16443547845) (lf 16443547845)) (lf 3408145)) (node (node (lf 88255274378863047984037892) (lf 1008900880973791248) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15503909063) (lf 9150539929242110165056) (lf 15503909063) (lf 15503909063)) (node (lf 15906726061) (lf 1153011674626949142) (lf 15906726061) (lf 15906726061)) (lf 3473729))) (node (node (node (lf 2483200005) (lf 95668450738192) (lf 2483200005) (lf 2483200005)) (node (lf 11611185293) (lf 7822284265248361283614) (lf 11611185293) (lf 11611185293)) (node (lf 1761367) (lf 738675560972320788) (lf 1761367) (lf 1761367)) (lf 139104933028053)) (node (node (lf 25840603766799) (lf 810743594935025710) (lf 25840603766799) (lf 25840603766799)) (node (lf 103915996881045) (lf 7895990184446622285868) (lf 103915996881045) (lf 103915996881045)) (node (lf 14967038111) (lf 1130531063107223622) (lf 14967038111) (lf 14967038111)) (lf 141304224653501)) (node (node (lf 118209782145171) (lf 1135023662652096579) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056363) (lf 9298167915131978907694) (lf 2056363) (lf 2056363)) (node (lf 15638257831) (lf 1153055654153191432) (lf 15638257831) (lf 15638257831)) (lf 3490077)) (node (node (lf 30239724216359) (lf 1008905279020367888) (lf 30239724216359) (lf 30239724216359)) (node (lf 7046995977) (lf 9298167936022699835476) (lf 7046995977) (lf 7046995977)) (node (lf 7449960495) (lf 1153012775078117412) (lf 7449960495) (lf 7449960495)) (lf 3211609))) (node (node (node (lf 2617319431) (lf 131952334995472) (lf 2617319431) (lf 2617319431)) (node (lf 11745419407) (lf 9150593953745941037086) (lf 11745419407) (lf 11745419407)) (node (lf 6510272597) (lf 1130517865746268182) (lf 6510272597) (lf 6510272597)) (lf 8121147507)) (node (node (lf 44531361882121) (lf 963869282075697204) (lf 44531361882121) (lf 44531361882121)) (node (lf 30239992635415) (lf 7822284272944942678060) (lf 30239992635415) (lf 30239992635415)) (node (lf 106994141370981130044981282) (lf 1130537662458789992) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 141304224555201)) (node (node (lf 156136825651212) (lf 1117024659922944112) (lf 156136825651212) (lf 156136825651212)) (node (lf 16980123837) (lf 9150539922645040398388) (lf 16980123837) (lf 16980123837)) (node (lf 108807751488355205487820840) (lf 6124994650483552600078) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3260711)) (node (node (lf 8486322024707295297670) (lf 1135012667535654928) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129757137731724) (lf 698139315229851656) (lf 129757137731724) (lf 129757137731724)) (node (lf 1657386792662138960) (lf 1153055656032239652) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 3342691))) (node (node (node (lf 13356032135) (lf 1008893184392585246) (lf 13356032135) (lf 13356032135)) (node (lf 16174817449) (lf 9297942731852075089960) (lf 16174817449) (lf 16174817449)) (node (lf 1810643) (lf 1130531060825522212) (lf 1810643) (lf 1810643)) (lf 1117028513516142774)) (node (node (lf 5704425491) (lf 1008906378532118582) (lf 5704425491) (lf 5704425491)) (node (lf 4362526773) (lf 9298167914032467279916) (lf 4362526773) (lf 4362526773)) (node (lf 7852597349) (lf 6124994647185017716744) (lf 7852597349) (lf 7852597349)) (lf 3318163)) (node (node (lf 15033958558) (lf 1134993975837704208) (lf 15033958558) (lf 15033958558)) (node (lf 2105537) (lf 9298023804341949300790) (lf 2105537) (lf 2105537)) (node (lf 16040960235) (lf 1153030365788028942) (lf 16040960235) (lf 16040960235)) (lf 3506479)) (node (node (lf 15637749927) (lf 6346436652957855711262) (lf 15637749927) (lf 15637749927)) (node (lf 6510223377) (lf 1062934733338279944) (lf 6510223377) (lf 6510223377)) (node (lf 17248952529) (lf 1153049061109858372) (lf 17248952529) (lf 17248952529)) (lf 3391859)))) (node (node (node (node (lf 1204363) (lf 3359103) (lf 1204363) (lf 1204363)) (node (lf 1417261) (lf 8855220868584682405918) (lf 1417261) (lf 1417261)) (node (lf 7852433429) (lf 140747891376140) (lf 7852433429) (lf 7852433429)) (lf 68727329169461)) (node (node (lf 1140957189) (lf 954857684640038947) (lf 1140957189) (lf 1140957189)) (node (lf 7852171315) (lf 8265105207707556298792) (lf 7852171315) (lf 7852171315)) (node (lf 16980353237) (lf 1130517868833275972) (lf 16980353237) (lf 16980353237)) (lf 136905708437736)) (node (node (lf 10256777044238822162438) (lf 1135012667535679552) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1548467) (lf 8855301942174068244526) (lf 1548467) (lf 1548467)) (node (lf 1892455) (lf 7674737322161552801800) (lf 1892455) (lf 1892455)) (lf 3358995)) (node (node (lf 95119098552453) (lf 810743593928343568) (lf 95119098552453) (lf 95119098552453)) (node (lf 581701) (lf 9150548936441364922432) (lf 581701) (lf 581701)) (node (lf 16980517101) (lf 8560172038198548529174) (lf 16980517101) (lf 16980517101)) (lf 3178821))) (node (node (node (lf 10000343173) (lf 100066497314832) (lf 10000343173) (lf 10000343173)) (node (lf 8707709974640019669132) (lf 9150449838557864919070) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 65426780905495) (lf 1130517865612050452) (lf 65426780905495) (lf 65426780905495)) (lf 136905641074869)) (node (node (lf 9961448974183116652550) (lf 963865983540641827) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1098981675319574692) (lf 9297942734051098345516) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 15101321425) (lf 1130538759688732742) (lf 15101321425) (lf 15101321425)) (lf 9445872513900345000124)) (node (node (lf 1237141) (lf 1080981565829988387) (lf 1237141) (lf 1237141)) (node (lf 4362575925) (lf 8264961099116549947444) (lf 4362575925) (lf 4362575925)) (node (lf 16577781959) (lf 1153003977374351372) (lf 16577781959) (lf 16577781959)) (lf 3473695)) (node (node (lf 88859811120682653817520134) (lf 864791188308672528) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 860169) (lf 8855446079352376918102) (lf 860169) (lf 860169)) (node (lf 132507192090799) (lf 1153029267752779812) (lf 132507192090799) (lf 132507192090799)) (lf 3539291))) (node (node (node (lf 2617434119) (lf 756694358199435294) (lf 2617434119) (lf 2617434119)) (node (lf 16040452239) (lf 9298275992726942973982) (lf 16040452239) (lf 16040452239)) (node (lf 8120967255) (lf 1130538756467507222) (lf 8120967255) (lf 8120967255)) (lf 7986896951)) (node (node (lf 1225023080250834952) (lf 1008913530995081268) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 11437512780695877238806) (lf 9150449846254446313516) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1876163) (lf 140754334613612) (lf 1876163) (lf 1876163)) (lf 1157563659344281824)) (node (node (lf 1288081172555022350) (lf 1135043453861691459) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1135012671898681516) (lf 9298122882434240004148) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 136905372803301) (lf 8560027918612425900046) (lf 136905372803301) (lf 136905372803301)) (lf 3424553)) (node (node (lf 57727112241189) (lf 1117009263874179088) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027382927) (lf 738675560167014408) (lf 14027382927) (lf 14027382927)) (node (lf 141303419363561) (lf 8560226090190170095654) (lf 141303419363561) (lf 141303419363561)) (lf 3178861))) (node (node (node (lf 2751602697) (lf 1134996726899245086) (lf 2751602697) (lf 2751602697)) (node (lf 131954281660584) (lf 8264952085320225423400) (lf 131954281660584) (lf 131954281660584)) (node (lf 2056415) (lf 140748495478820) (lf 2056415) (lf 2056415)) (lf 2039929)) (node (node (lf 10182981059645083369476) (lf 1116992774085738550) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8120705079) (lf 6715425586424339398702) (lf 8120705079) (lf 8120705079)) (node (lf 7315693637) (lf 7231862342004387381256) (lf 7315693637) (lf 7315693637)) (lf 3482023)) (node (node (lf 352291) (lf 954855485616750608) (lf 352291) (lf 352291)) (node (lf 680003) (lf 9298113876334496874550) (lf 680003) (lf 680003)) (node (lf 68726792478765) (lf 1153011674492731412) (lf 68726792478765) (lf 68726792478765)) (lf 3424567)) (node (node (lf 128104447385737) (lf 7822176178857304195102) (lf 128104447385737) (lf 128104447385737)) (node (lf 1843409) (lf 1098963530357309448) (lf 1843409) (lf 1843409)) (node (lf 7986896947) (lf 8560226107782356140102) (lf 7986896947) (lf 7986896947)) (lf 3228021))))) (node (node (node (node (node (lf 548883) (lf 3277175) (lf 548883) (lf 548883)) (node (lf 3020251147) (lf 6420241643651337650206) (lf 3020251147) (lf 3020251147)) (node (lf 5839167571) (lf 140754333794312) (lf 5839167571) (lf 5839167571)) (node (lf 16577880275) (lf 1153051260267364422) (lf 16577880275) (lf 16577880275))) (node (node (lf 1138699) (lf 819747502097350696) (lf 1138699) (lf 1138699)) (node (lf 7717969971) (lf 8855256902879259574312) (lf 7717969971) (lf 7717969971)) (node (lf 1810525) (lf 1130517866820010022) (lf 1810525) (lf 1810525)) (lf 991351)) (node (node (lf 14295408773) (lf 954870336271843392) (lf 14295408773) (lf 14295408773)) (node (lf 8120705065) (lf 8855247898978539700270) (lf 8120705065) (lf 8120705065)) (node (lf 15906709733) (lf 7231871349203642138632) (lf 15906709733) (lf 15906709733)) (lf 3211529)) (node (node (lf 1466531) (lf 1134999473395925008) (lf 1466531) (lf 1466531)) (node (lf 11953940565910645915652) (lf 9298167919530025418806) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13429788193594314408036) (lf 1153030366190682132) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3391803))) (node (node (node (lf 1089541) (lf 3506559) (lf 1089541) (lf 1089541)) (node (lf 11068316684945203691532) (lf 8264952079822667284510) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 121510330671253) (lf 936833944174329870) (lf 121510330671253) (lf 121510330671253)) (lf 139104933028083)) (node (node (lf 11610988677) (lf 1008900880973979692) (lf 11610988677) (lf 11610988677)) (node (lf 7852171301) (lf 9298167911833444024360) (lf 7852171301) (lf 7852171301)) (node (lf 6510338079) (lf 1130534361507938372) (lf 6510338079) (lf 6510338079)) (lf 2056427)) (node (node (lf 12282224791) (lf 1008922871206674499) (lf 12282224791) (lf 12282224791)) (node (lf 1564843) (lf 9298113871936450363438) (lf 1564843) (lf 1564843)) (node (lf 7449927751) (lf 8560226073697495678984) (lf 7449927751) (lf 7449927751)) (lf 3211543)) (node (node (lf 125906229502117) (lf 1008901980485435408) (lf 125906229502117) (lf 125906229502117)) (node (lf 581641) (lf 9150666030031676768320) (lf 581641) (lf 581641)) (node (lf 15906676909) (lf 1153030366324899862) (lf 15906676909) (lf 15906676909)) (lf 3162439))) (node (node (node (lf 13221601413) (lf 116553870237712) (lf 13221601413) (lf 13221601413)) (node (lf 1360112928808026126) (lf 9150539910550412492830) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 135804116066455) (lf 140747891441684) (lf 135804116066455) (lf 135804116066455)) (lf 9298276040563618513108)) (node (node (lf 10671480967) (lf 1080959579020197934) (lf 10671480967) (lf 10671480967)) (node (lf 1499191) (lf 9150395803058917769260) (lf 1499191) (lf 1499191)) (node (lf 1153045214564942032) (lf 1062963871671484496) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 25636487262)) (node (node (lf 1302683) (lf 1080987063388209187) (lf 1302683) (lf 1302683)) (node (lf 499765) (lf 7896071253637961613364) (lf 499765) (lf 499765)) (node (lf 66528037642343) (lf 8560172032700990390284) (lf 66528037642343) (lf 66528037642343)) (lf 3227941)) (node (node (lf 127005875314855) (lf 1116992771199516688) (lf 127005875314855) (lf 127005875314855)) (node (lf 15906513037) (lf 9150666047623862812768) (lf 15906513037) (lf 15906513037)) (node (lf 16040911023) (lf 8781587017975575740452) (lf 16040911023) (lf 16040911023)) (lf 3490145))) (node (node (node (lf 11208302727) (lf 819744752982736926) (lf 11208302727) (lf 11208302727)) (node (lf 16174669997) (lf 8264916056523206393896) (lf 16174669997) (lf 16174669997)) (node (lf 991329) (lf 882795697320525860) (lf 991329) (lf 991329)) (lf 136905775538359)) (node (node (lf 14161191059) (lf 864791194952532022) (lf 14161191059) (lf 14161191059)) (node (lf 135801968320663) (lf 9298113870836938735660) (lf 135801968320663) (lf 135801968320663)) (node (lf 1892515) (lf 140753998405750) (lf 1892515) (lf 1892515)) (lf 3162371)) (node (node (lf 14966579351) (lf 819741997224149008) (lf 14966579351) (lf 14966579351)) (node (lf 12819292319) (lf 9298239976024551850036) (lf 12819292319) (lf 12819292319)) (node (lf 9150666052579048063144) (lf 8707610878401625505806) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3391789)) (node (node (lf 7046766629) (lf 1135024762163740688) (lf 7046766629) (lf 7046766629)) (node (lf 130856783577286) (lf 1130511267736879112) (lf 130856783577286) (lf 130856783577286)) (node (lf 132507057856721) (lf 1153055656166457382) (lf 132507057856721) (lf 132507057856721)) (lf 3211631)))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 1204357) (lf 1204357)) (node (lf 11745468587) (lf 8264916051025648255006) (lf 11745468587) (lf 11745468587)) (node (lf 16309215443) (lf 747682759690207244) (lf 16309215443) (lf 16309215443)) (node (lf 68727329415253) (lf 9076843033735778336848) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 9597722763) (lf 1080956280485314600) (lf 9597722763) (lf 9597722763)) (node (lf 16308936883) (lf 8855301938875533361192) (lf 16308936883) (lf 16308936883)) (node (lf 8389369941) (lf 1130537658029604902) (lf 8389369941) (lf 8389369941)) (lf 141303956300021)) (node (node (lf 1237015) (lf 1008911880586788928) (lf 1237015) (lf 1237015)) (node (lf 1405189058732671016) (lf 8264961095818015064110) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 16443613413) (lf 1153012773199069192) (lf 16443613413) (lf 16443613413)) (lf 3162383)) (node (node (lf 55528357437477) (lf 864785690750451728) (lf 55528357437477) (lf 55528357437477)) (node (lf 1026937276495052932) (lf 7896161332227578953792) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 132507057873069) (lf 7674584207470803320854) (lf 132507057873069) (lf 132507057873069)) (lf 3350935))) (node (node (node (lf 1409392645) (lf 92369915805712) (lf 1409392645) (lf 1409392645)) (node (lf 11068532865973856010252) (lf 7896026205547059920926) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1098999269653364884) (lf 140754333843470) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 139104664576181)) (node (node (lf 25839664226315) (lf 1135001675037114412) (lf 25839664226315) (lf 25839664226315)) (node (lf 99517816152213) (lf 6715398563727063498796) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101321431) (lf 140754334285892) (lf 15101321431) (lf 15101321431)) (lf 1711436585126035516)) (node (node (lf 14429905047) (lf 1117009266760155220) (lf 14429905047) (lf 14429905047)) (node (lf 1466523) (lf 9298122879135705120814) (lf 1466523) (lf 1466523)) (node (lf 16040927463) (lf 1153049057083326472) (lf 16040927463) (lf 16040927463)) (lf 3391773)) (node (node (lf 8412526037914533249156) (lf 864790088797028368) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5436383241) (lf 8855401042256591503444) (lf 5436383241) (lf 5436383241)) (node (lf 7584211051) (lf 9076897045045469675542) (lf 7584211051) (lf 7584211051)) (lf 3211601))) (node (node (node (lf 1105927) (lf 123151745310736) (lf 1105927) (lf 1105927)) (node (lf 11745452199) (lf 9150548917749667250206) (lf 11745452199) (lf 11745452199)) (node (lf 1108003719927611542) (lf 747682760361295894) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 9298262528114529304756)) (node (node (lf 9346855575561) (lf 954862087988478004) (lf 9346855575561) (lf 9346855575561)) (node (lf 3691307031) (lf 8855256905078282829868) (lf 3691307031) (lf 3691307031)) (node (lf 942183) (lf 1062977065811017832) (lf 942183) (lf 942183)) (lf 141304224751809)) (node (node (lf 156134677839884) (lf 1135030262339436640) (lf 156134677839884) (lf 156134677839884)) (node (lf 1024061) (lf 9298023803242437673012) (lf 1024061) (lf 1024061)) (node (lf 8121098345) (lf 1153049057351761932) (lf 8121098345) (lf 8121098345)) (lf 3162407)) (node (node (lf 8486322024707362447522) (lf 1008911876090232848) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 129757137731780) (lf 698134917183275016) (lf 129757137731780) (lf 129757137731780)) (node (lf 62129856946257) (lf 1153049058962374692) (lf 62129856946257) (lf 62129856946257)) (lf 3228003))) (node (node (node (lf 13355835527) (lf 954870333990141982) (lf 13355835527) (lf 13355835527)) (node (lf 12953428137) (lf 7895990182247599030312) (lf 12953428137) (lf 12953428137)) (node (lf 778323) (lf 936838892849070116) (lf 778323) (lf 778323)) (lf 135805995245751)) (node (node (lf 7748434236364146507923) (lf 963870381587324982) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107986125593821334) (lf 9298122878036193493036) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8929278100447367282850) (lf 8559928836122088685576) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3227907)) (node (node (lf 1581215) (lf 1008893184392282128) (lf 1581215) (lf 1581215)) (node (lf 21475369020) (lf 8265006136212335362102) (lf 21475369020) (lf 21475369020)) (node (lf 1117024664621449384) (lf 8560172033800502018062) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3359023)) (node (node (lf 92919941079177) (lf 1117024657037197328) (lf 92919941079177) (lf 92919941079177)) (node (lf 130856783495310) (lf 1130517864806744072) (lf 130856783495310) (lf 130856783495310)) (node (lf 141303419314385) (lf 1153030369411907652) (lf 141303419314385) (lf 141303419314385)) (lf 3457393)))) (node (node (node (node (lf 1204359) (lf 3473789) (lf 1204359) (lf 1204359)) (node (lf 15772016811) (lf 7084333437505344225310) (lf 15772016811) (lf 15772016811)) (node (lf 1744981) (lf 1130531059214909452) (lf 1744981) (lf 1744981)) (node (lf 66528305913909) (lf 9076897090125446414440) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1155085) (lf 810742495423397932) (lf 1155085) (lf 1155085)) (node (lf 1482805) (lf 8265096200508301541416) (lf 1482805) (lf 1482805)) (node (lf 1843421) (lf 891820488761327684) (lf 1843421) (lf 1843421)) (lf 1153058410315284712)) (node (node (lf 47830836371463) (lf 1116998271643877440) (lf 47830836371463) (lf 47830836371463)) (node (lf 417835) (lf 7822284274044454305838) (lf 417835) (lf 417835)) (node (lf 16443547813) (lf 9002893888271801679880) (lf 16443547813) (lf 16443547813)) (lf 3440913)) (node (node (lf 88255274414891845003001860) (lf 1080958476085461008) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14430036103) (lf 9298113881832055013440) (lf 14430036103) (lf 14430036103)) (node (lf 139104396091621) (lf 7305658333195195957270) (lf 139104396091621) (lf 139104396091621)) (lf 3506497))) (node (node (node (lf 4630683653) (lf 98959536447504) (lf 4630683653) (lf 4630683653)) (node (lf 15906218149) (lf 7896071241543333707806) (lf 15906218149) (lf 15906218149)) (node (lf 7986667591) (lf 1130493676355878932) (lf 7986667591) (lf 7986667591)) (lf 139104933028021)) (node (node (lf 25840603750411) (lf 819750800632234030) (lf 25840603750411) (lf 25840603750411)) (node (lf 134702859460757) (lf 8264925065921484406828) (lf 134702859460757) (lf 134702859460757)) (node (lf 1826975) (lf 1062958374113345606) (lf 1826975) (lf 1826975)) (lf 139104664527037)) (node (node (lf 100615985488007) (lf 1008923975214694486) (lf 100615985488007) (lf 100615985488007)) (node (lf 2056347) (lf 9298239972726016966702) (lf 2056347) (lf 2056347)) (node (lf 16577847527) (lf 6124958620587021942796) (lf 16577847527) (lf 16577847527)) (lf 3522845)) (node (node (lf 88858040197222780681601030) (lf 1080962874132037648) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 860241) (lf 9150666041026793046100) (lf 860241) (lf 860241)) (node (lf 7449927727) (lf 7305793448880598712356) (lf 7449927727) (lf 7449927727)) (lf 3359067))) (node (node (node (lf 4764803079) (lf 136350381572112) (lf 4764803079) (lf 4764803079)) (node (lf 16040452263) (lf 9298167906335885885470) (lf 16040452263) (lf 16040452263)) (node (lf 712789) (lf 1044920335768289302) (lf 712789) (lf 712789)) (lf 8121147479)) (node (node (lf 1224988445433233416) (lf 1008905279020367907) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 65424633258023) (lf 7896071249239915102252) (lf 65424633258023) (lf 65424633258023)) (node (lf 1892581) (lf 1130538761970434152) (lf 1892581) (lf 1892581)) (lf 141303956250849)) (node (node (lf 1279072875734794252) (lf 1135039058432458864) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 12685058221) (lf 9298113875234985246772) (lf 12685058221) (lf 12685058221)) (node (lf 136905372803303) (lf 6125057700878335901710) (lf 136905372803303) (lf 136905372803303)) (lf 3309863)) (node (node (lf 1384489) (lf 963886874261880848) (lf 1384489) (lf 1384489)) (node (lf 129757137633420) (lf 1130484879457419272) (lf 129757137633420) (lf 129757137633420)) (node (lf 1657386792527921232) (lf 1153029267886997542) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 3178857))) (node (node (node (lf 7305658333200028598407) (lf 1080953531370700830) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 105564794618024) (lf 6715425583125804515368) (lf 105564794618024) (lf 105564794618024)) (node (lf 2056413) (lf 1062939682415673380) (lf 2056413) (lf 2056413)) (lf 1117028513516011702)) (node (node (lf 3556941829) (lf 1008913531129298998) (lf 3556941829) (lf 3556941829)) (node (lf 3691421737) (lf 9150666019036560490540) (lf 3691421737) (lf 3691421737)) (node (lf 7047258181) (lf 7305586267904576503816) (lf 7047258181) (lf 7047258181)) (lf 3326211)) (node (node (lf 1335331) (lf 774711497837576208) (lf 1335331) (lf 1335331)) (node (lf 565315) (lf 8265096208204882935862) (lf 565315) (lf 565315)) (node (lf 1126030764565946538) (lf 1153049057485979662) (lf 1126030764565946538) (lf 1126030764565946538)) (lf 3326259)) (node (node (lf 128104447402121) (lf 6420223629252828135454) (lf 128104447402121) (lf 128104447402121)) (node (lf 7583965201) (lf 1130533257969762312) (lf 7583965201) (lf 7583965201)) (node (lf 9445818464107210014928) (lf 1153051260133146692) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3539315)))) (node (node (node (node (lf 1335435) (lf 3383707) (lf 1335435) (lf 1335435)) (node (lf 24741897609229) (lf 9150368773764572102686) (lf 24741897609229) (lf 24741897609229)) (node (lf 102762974726246480931749908) (lf 140754333827084) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 112434676557187077582389300)) (node (node (lf 3020038157) (lf 954870334929666092) (lf 3020038157) (lf 3020038157)) (node (lf 29140480991253) (lf 8855401018067335692328) (lf 29140480991253) (lf 29140480991253)) (node (lf 2072797) (lf 1044942876092203076) (lf 2072797) (lf 2072797)) (lf 140754200477928)) (node (node (lf 10671546515) (lf 963886879429279828) (lf 10671546515) (lf 10671546515)) (node (lf 1548459) (lf 9150449847353957941294) (lf 1548459) (lf 1548459)) (node (lf 7449944167) (lf 8560181037701221892104) (lf 7449944167) (lf 7449944167)) (lf 3178773)) (node (node (lf 125905692598437) (lf 819750793317302288) (lf 125905692598437) (lf 125905692598437)) (node (lf 7047012421) (lf 9298122889031309770816) (lf 7047012421) (lf 7047012421)) (node (lf 139104396091565) (lf 1153029266813255702) (lf 139104396091565) (lf 139104396091565)) (lf 3195205))) (node (node (node (lf 11074084997) (lf 100060054863888) (lf 11074084997) (lf 11074084997)) (node (lf 1433647) (lf 9298023791147809767454) (lf 1433647) (lf 1433647)) (node (lf 103367511432038389123694614) (lf 1044920335634071572) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 139104664461525)) (node (node (lf 96217938911371) (lf 1008901980485435427) (lf 96217938911371) (lf 96217938911371)) (node (lf 1098981675319574676) (lf 7084360466799689891884) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 17248821471) (lf 140750777180230) (lf 17248821471) (lf 17248821471)) (lf 9445872513899808129212)) (node (node (lf 10134659209) (lf 1117010366271782998) (lf 10134659209) (lf 10134659209)) (node (lf 4362575917) (lf 8855256909476329340980) (lf 4362575917) (lf 4362575917)) (node (lf 16577781927) (lf 8560027917512914272268) (lf 16577781927) (lf 16577781927)) (lf 3490079)) (node (node (lf 88859811120685952352403462) (lf 954863182198259728) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1486246156182241290) (lf 9150593984532266614870) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 16175194343) (lf 7674737337554715590692) (lf 16175194343) (lf 16175194343)) (lf 3318163))) (node (node (node (lf 4764917767) (lf 774708756708950046) (lf 4764917767) (lf 4764917767)) (node (lf 131403384938639) (lf 6641602578033813061672) (lf 131403384938639) (lf 131403384938639)) (node (lf 991319) (lf 140747891458070) (lf 991319) (lf 991319)) (lf 7986798647)) (node (node (lf 1543675923) (lf 1080962877555081268) (lf 1543675923) (lf 1543675923)) (node (lf 100617327796375) (lf 9298023798844391161900) (lf 100617327796375) (lf 100617327796375)) (node (lf 1876131) (lf 140754334629998) (lf 1876131) (lf 1876131)) (lf 1157563659344281792)) (node (node (lf 157236471259158) (lf 756691601501437968) (lf 157236471259158) (lf 157236471259158)) (node (lf 12953575607) (lf 8855446060660679245876) (lf 12953575607) (lf 12953575607)) (node (lf 132506789388457) (lf 1153011674090078222) (lf 132506789388457) (lf 132506789388457)) (lf 3244331)) (node (node (lf 2751782921) (lf 1135023662652096528) (lf 2751782921) (lf 2751782921)) (node (lf 14966988943) (lf 1130493675550572552) (lf 14966988943) (lf 14966988943)) (node (lf 16175194345) (lf 1153035864956862502) (lf 16175194345) (lf 16175194345)) (lf 3195245))) (node (node (node (lf 9740061023700435124228) (lf 1134993975838007326) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 131954281644200) (lf 8855247895680004816936) (lf 131954281644200) (lf 131954281644200)) (node (lf 1826971) (lf 140754334023716) (lf 1826971) (lf 1826971)) (lf 66528440393833)) (node (node (lf 12147925139) (lf 1135007172595253302) (lf 12147925139) (lf 12147925139)) (node (lf 8120623145) (lf 7084360467899201519662) (lf 8120623145) (lf 8120623145)) (node (lf 7315693605) (lf 7305649318299359805448) (lf 7315693605) (lf 7315693605)) (lf 3514795)) (node (node (lf 417827) (lf 963862685005709328) (lf 417827) (lf 417827)) (node (lf 1614019) (lf 8265105215404137693238) (lf 1614019) (lf 1614019)) (node (lf 68727060930661) (lf 1153012774004375572) (lf 68727060930661) (lf 68727060930661)) (lf 3178809)) (node (node (lf 15637749897) (lf 8264898036627138740254) (lf 15637749897) (lf 15637749897)) (node (lf 1974481) (lf 1130537656016338952) (lf 1974481) (lf 1974481)) (node (lf 13651122103080490516530) (lf 9076734941847163109446) (lf 13651122103080490516530) (lf 13651122103080490516530)) (lf 3277173))))))
set_option maxRecDepth 524288 in
private def p30386 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x31c66e28f091e3931be6808f071b6237143d58533070231c4637839b086a3c542598f1b1b9220246e5844708820ecc6dc850b028a012c1c7842709093c6e6e28f1b1e3b34046e287ab076636e478e8f2c9013077c02a852b0d062022783c7ab1b8a01d47838f549d5312947544f558f563714299838100ea0e6c25983ed1b8a1eac03a8f308f67050c3d94dc786be0bb26adc5df0ad11eae6df8f551eb234040338db10a5a05ec0318d5b00ca363c02783791b8a0b3c7ad852f0a62371c6e58245087a1eaa7adcf551eb234040338db100ca363c1678dbf0a5a05ec0318d5b009e0de46e2839d087236e428581ff0ad2177c6e382450f553d661d38dbe9eaf0aa43418f4e8fbf203c3ef4f559b7e37141d3839d1a0236e47a9c04103fe02123d5c7ab037d3d467848dc49e9f077c1688eb71da11c3e406870e8f571d643c787ab07253bfe3958efe8f0b207c3c283189e9b15842774f2d8a663cb27a5c0df1e93106c01b80fc9e8f0d5c1614f458c0219ca7a1c35905753d061678f0a8f6736e46bc841b1b920b0421887b29cf7060c73d48099da217e433188090eb110ce33682ee886310c423a84329e7f19b42274f3d8076021279dc43b0cc5133626684c91e730b3c0de4f37883a188a78ac2d1059e3c546e54f358ae21622799c0df02393b46295817b1da13cc612a8ea29e5f139427380249e5b142c2b24f2b88821212794c4b309093c9e0fa85e90acd0b9617082e506713c9614b836d061120263c788089e47203c3e684d483a7060c0e94f218a663c7e285856a9e3b17c46e642338086024411980a89e371a546e64f1982f601542958ed09e2f111c1cd4f15888e363a789c5dd0ac93c4638d873a9e1f085c19c4f0d87020e6a785c17b0a5a06f2784c6931b993c1e12b8ea29e0b012c0a24ef5859e1a241548eb71de93b1627485c888a30e04762444f889e11ec2284f0388121132780c6010a2a13ba77fc1431af11f2e1bf87ca9dfb0b6c77a47098f7e1c22178c53d00d20e6a177c2ef064a0bc227cc17909f13bee323828f0c953bd60bd8ef49df31d4c388c8050e213bde27684e304aa01b40e84ef58a4601740de472b82f6037c16781bd023a1d54162c7e90e55042e0d0810b05830b1418e82c09de71294778c6c51ddf38cc0af4e7b80ea39ea776c129096a1132775ceeb169e0d3455f4eeb86860cf419f8ac88ca3060402281a88c97194426d864a9dd3205c3b5c7f10ed53b9e30a8617172d3b9628c81b09dc7108c2424ee1811e02a276fc6010a2a192276ec36505d1136626b84d90b91391e723824a9db71444738419582f200c411281948cf3023c06646778cee138c33c4ed98306075629f81d49daf20a43c6c3190f361e3276ac8230efb202c3be4ed38816182a3fdc80f0ff508460c2821100493b4616881bc9d9f00642774ecd8e921ffe3f487fe9d970a2c19c4ec986421212763c4b107d131161528c448f63202c3d84ec580820e3a761c4ef0d4a181c2424ec182f239d40cc47a7901a1e9a75fc47907a13af60bc81949d771a94301848489f30a9427c8035032d3ae60bd805d059e06ec75bc30d0e9f1d3c406877e8127024c0664eb58c861af2759c129096a05b2758c63f0c5a13ba757c4bb1d5b0dbc3e387c90f2d3aae351849d0c6a1b02376c41d02a51afe24f86be8dd7002437686ea9d5312ec3638ea79c621f02392c50d03e215a237ac6f50e491096210842509093a9625c81749d47060c29a81f503a13a8624d83d49d3f18f434e4e9d870214cc1cd4e9b85160baa74cc34306dd383e34686871c1d3a5e3a287808f071fa43c14e9586fe0e3a749c37f030201340124e9188121212747c49b09091e8e1a881748e9b1efc3d14745901e1d1237cc6f90e993a36012809582960252129c253049e0ce23d9c2a916a91ce63d987389d17125c1fe83d08e071ce438187c109753a2629f81d29d0f040408380249d0b126c2164e779cee12ea741c1830a820752386c8050e191c8e3f487228fc320143f04e818c02191a3dac7b51792168457a47b58b3a16a457847218f6a1c8273fc49906b239f635186be9cf715040e94e798e361f0a3b3c8150ecd39de40987c28f67207c40846fb8df61eca73ac7a30f7e1d2a717c49f07ad1ed640787b48fbb162426a8e2f0fb939ce30a83490d5939c62ba85aa9cdf20742e94e6d8a6215922b7c4d70ce915b62b684d70add39ae71288189cd314dc33a4e678baa207640e881f0fd51fbe085838b08651bf637e87ee9cab0d2c72a4e659c62204272ec3471cb9398e179832d04c139860c2818706711e763a7880d0f39397e351835b0b521b0272ec4930c2a1ab272dc6fd0e320362397c7930e37205439746ff8dfe1c6a72cc3830909395e078860d085d395624985830d5d394e1458e51841e0d5c19c4e4f8926054a726c8130f25392e0cd827c9c93124c35647cb8a2a0e3a3ccc80d0e9d1c0638087988dd31ba43e584d49c8f390c3634e458496390e41287738fe21dca3b7c81f0edd3906204842e9c7f06841004e3d8ba61abc3f68813902a204a71dc36f1c73058471bc7911c6b207c39c4e33904e1cfe3e4873e9c63207c40e4e2f901a1f2a716c36f1c57207440f87909c530d041b7809f1c4f1e5c0aa8e258dfe1cd2711c09f02aa0364710c72f102a1c5270fc48d0682054a70ec4a702bd) (ReplayFast.packedGroup 6 0x14b40dd425f80da097a7cdc7850eca08b27ccc04503593e5e0fd85689f2b1e147c9c79106dd3e2e28c8f8a9f23181414a4f8f8f060c327c6c37504f93e2e0268e949ea33d440cb4429809610a27c3c2a71f0d3e2628486950ac93e1e28181969f0b0fc41e94f8382120afa7c0c5330ad13dfe14582ec9d2f3a5c1864f519ea203f27bec54103a13dee373870b01453de601b82a5032d3dde02e82cf03793dd6145836505d93dce239844c9ee304247204f6f824603ba7b6c50d03593dae2048f289ed30a9427c8f679d2e0c42789c52f1e253d9628c81ae9ec73b5c3614f618e1a1bba7afc5f30ad13d760f980671e793d6e28c81ac9eb3037c6c9811c9eaf00dc1bb80df0fde3d2a7aac4b308913d4e03480849ea31c8c3a44f4f808202127a0c06301093ce611a80a89e6327944f5845513b9097e12f87f69e5b0d9c1764f2b8c4e13ba793c37502e93c763b587609e370a2c15d4f178a7e074278ac21709dd3c2e23d83ec9e1311fc1f44d91896e05b26c7c4391e6535ee38d8e1e9ab30d041b78e2b0d8d1f3602e87cc907f125c1e74815896e0d9c0b647f59e1602f21cdc27502e9046e1c787f5071e046c6ac80691d3a205208dc11b073520360fb8d8e8fd314c43488f4487370e3c3f4850b1e11046e41f8143007605041c7806905e23a741cd881f1e1a02141778d7b1b22203428e81d701be01641f684b1059e1cac0de8755058a116c08d89c3016a0fdc587826b17053c2e38886ee907f20fc3fa838e9a7f07cc03388048feb1fd40348e9d1a7d3c263e883ea9b63019c6d84f0181121baa77cc51107a910a621487ca9ab30e8c6ac4e6380d23a7241fce6300d20204020883f0a163a5424d83eb0a5e15a42ec83d49d6b050c2174e639ea620fe1c7883f00d21fa241fc041107e0212635cc6b18da12126c9c2c5001131be1b28e62907f0e3c3f48815071e31bc0a08f0d05e2147441f4c6f81a231ba41fc1f303ae050c6bd883f01be36461db8d90907f0bbc4068d7b18de0224017883e9af70edc6bd483f80b620fc16782d11b2520fe0bd883f037a388e37987569abb141c2ec85689a7f0edc1d58dba98df0edc69f481f8a723c3240ac3b71ab920361db8db290171a84300869e901311ec1f44807817a3be40dd480584ae1fde29d81d08feb0eac1d18db68fe311cc1f447ef8e4600223f4c3b707463702376c48d0dd903ae72c80ea8fab0d2c71147d380aa3d3a3e8c52f18dd1f3e16888088f9301547ab44cd80ba13323e3c5071e4d1efe1bf8f008f7b01847a047bb8d463ad23cdc49b0fdd064e0bc8192833305e40cc419782f2065a1c3c377070d06fe0bd81be836f05ec0db41bb82f606ea0dcc17b03710e4e1bc83928e831e6c3a047378f361cda3bbc7c90eed1e3e3e487c685131e3c14446f18f1e1bc237bc78f0ded0efe3df83be8de71efc37947a98f7e1ea238cc7f10e311de640587788ebb202c3ae47b7902a1eda3b1c8150ec51d7e40a875e8f0f207c3c340e3903e038a3dcc7e9100d1c76402871c8dcf203437345ff8fee17fa3dbc7f50bfd13563ea84d48f5b1f4c26a478b8fa213523c4c7cf09a911c63de84708f0f1edc23847778f7611c23b1c7b908e10efe3d683be86331e2c18c47618f120c623afc78706310a263bb8288841b1d84106471d8ebe0832378c7630419038e38e80e280131bc400446ef8dde0022373c6e700111bce37980088def1bdc00444e989d216aa783c0611e150bc61c082f09dcb06047724ed38d4a3b4a0cac4ff03293ace0a38eb28d7f1a8c35f44f983ce13e2392c5350e4903be0a480ee8c171a94305421b830a086a0e8c18303a1073e0c181ce836306040d841af830206ba0d5c181035506b60c081ac839b060c0e645778d4e15da35ec6a30d791aee35186ba8d731a8c35c4295830e0a5220ac383082906a60c081a882db051c0b646c18d461b02724c34f1c910b9e03882e68f3f14f43cf4eff80da3cc2741c0751d05397e24f8e5e9deb0cb419382ea9b9710242244dbf823e0092638c6e50c6a1b8a1c7cc7102820e3a159c2b3067136e628a842508a1363e0338084871f0e3c6c78c7100ce0ec46dc80411b6307cc0424d8f98e2363c6d8805d1b7e0e3c29181e11dfe0e04638843508760bc46e54ee389660fb2744c0890179394e1b28e528e6b1cd418c87c90f151d663c787588f9b07843e64dcd8aea0f9a6dfcdbf074a0e3a6e4c1e11de90b9e0c182e71d113716259844c9a0312dc1f34c719a020ef41c740eb9d7612140758414901f08e413f480380ea0e6e1c085410735039e07384848fcf127c3714427884e3b8a0dec17b03791f360bd85231e710756038818305ce07523d9c0c300491eae2228f2a87c70f8c242479f870201cc78b45b98b7213543f3880f0f990e3e6e287ab0a660e047838db1071e01a41cd84351e2a1ecc33e8dcd09e2142c28485611b7237241bb841918e2372c2fc8f090a56198c401880f0f3e0e1a784c027010937363d58dc50a660e3c6e681ff0be215a2395c05d0e5535e624d842e98e33d443d94c6f83fe356a3d9cc711b921a2c6e2838f18de142c3d94c6f8f5637142998c6f071d31c63d58dc50a660e3c2848c6f83fe15aa1c7cf071b621eac1c08dc51a0201540ef8c6f001601cc6c782cf18e2372c295843b076620243958db91b9235e42858429071d)) (q (ReplayFast.packedGroup 6 0x9c2e8807903ce0ec482845d186420cbc15d8c57187e31cc60a80df054a327c2828c3f08f2120c2168f4908361bd44d8874b013e0662268c1d702920c8423c832f0906052c2e88c3f09a20aec63981d9054a32240c1806720c2009464f842d083623422e8c1d709a2079c0a4847f08f2120c0a58c4b186a0784631818300ce4184012842d18ce0e04825841b20ce31aa268c03f00f502ee2f485071f0101ee11b900880a3014403d8c2b00de018c05d41e38a060aac7a8407b80a201ec62d806500e602ee5fa83a7196d01ee2688ca30ba2331c05d807b17ea00a483b407b8176310c2688ca30ba2331c03d83c517ea30640178f968177134465180510ba2331c0f180bb078a30640678bf500d207fc65b83a5199d02ee0f180510102174466384d119460f1460c808903c6075c08780ab20de3234028804f17ea01dc7ac870519b602ea7acc051009e01fa621c05100d241bc65b810f191a11fc194832f0906112c1748439059e27020f1c05103c62fd40348cb706f241bc646817b09a2328c02785d1198e0f1460c80890286310c21c82cf1eb1078e2688ca30ba2331c0f180cf20ef0f1460c41e3a0de043c02880ab00f201dc2688ca30ba2331c83b81e30a6641f62f98fa0a0ef41bc0878051015601e403b8c8d0ba2331c199832920ee25e483dc3db04c141de2e88cc719b7091466d506f89a2328c02885d1198e01d40338cb717ea0ea4667850b0a6a07d47af4cdb87b6336a7cbc1431885134626883b317e931de28685f31f2d13460288069073a32da028c4d100a211e41eb405189a230640288ccf0ba2331c19981490642052c1bf8e93047a31dc012907720f60f6c837507b9856060c64683330652336c1308245106a41e604f8892a0ef014466785d1198e0f74837c3a5196d31de0288ccf00820ef45fa44d180a2333c2e88cc7078a0ec4651405180a213445fa81ff1e79134602885d1198e0f141d98ca280a317446638c1920de32dc1ee83db1856336c0448c7717ea033c028907703ae07d42688c8ca0ef174466385330be611e4839cfa107ad31de0ff8c76a0df0e9c5fa81ff1e9e0e746514c778be60ccc0a48321065211e40a583d71d26142c7af823d0a5e14d413082788ba311fc1f885d107d231dc8378c19008e41cc0a5814906fe01a401284df07e2174423f83ed0fa20edc6674f398292052c0c18075004931de1f88479079d17461f8847918ee17441e74c77996e0fc44478063074e2fd2447c47f0296051c066825d07cd17468378c19008e0dfc1f890751e7231dc0a4814b028e01bc06680251e5e097412a826704c6336c6468fa1199e07742e8888ea0eb11e40a580a9008e0f3a79cd06f183201140a58f38a0e70ee45fa507198260fa2837c3f108f2201e04b83d489a309142948806817705ec3878799037606dc05d84d102221b9a7bec4ad02c1078e64681e3199d309e249834f0d5d304e03a8f7c81a7309c06980cf01a22fb2069cbcf01a6304a613cbd318120354613506d828e05d2835c36d02e91fbe3f780fca0d3141c2b44a2f945e02d458650678872248a832c38107cd418e097866d05d941860a4814b06fe0104012505f8c4e182a7e0c4ad1f8141763cf8144a0b704bc0a25059874e0ecc64b50458092411282bc38b08593cbe0a4814b1e5d415637c84d4a0a70b4453b5051a0a201340208bdca0a32f9401f8c668f7712741ac87baa09f118c4f7504d8b1a1664277504b87060e0422550498d4e1212823c4a5091a1d8a822c2b92059410e2cb858b09dd4106317864109dd40fe2469034a07b123481a8e79097508be03e80dc845708bc18a822aa07738c471a900d02c216b405583eea07312cc1f7503787fe0fb281ac34b013e0552819c3630dc940c61d783ad1a5d40be6f98d1b077637d277dcefb057540b628b81b0a057158c34f5029862e0ab2813c4b302461132812c06f1e19408e32982eaa0431fb42ea501f9c561b1280ec76f048d406e29f81cea03310440775017872e0fa280ac3551cf9404e03681cca02308140da8248a01f16cc806c4ad0d8d402e14c8784a013144c0d64fcb81e23f2a762c4e31d89401e32c82831dae1b12802c6070829400e31b82bc8eeb1dd412550018a2606aa3bac73f0ee93ffe2d986c29ffb12947d54ffb840a08b27fcc39907d53fde3668ff58c6e1af27f9c5ad0d8d07260e48edc8b1f166c2c784ee9fa712a47e94ff18c1a39227f7c81b1f653fb61a4861d0d593f561ad8fd49fd7066c15d4fe98b661b1a7f3c28b057d3f962888e949fc7194c08782ee9fc312b47d54fdf9c9a1aba76aced50d893f76084842e9fab12647ea4fdb8a76073a7ecce310d8d3f5e20680ee9fab1b447e24fd38cae1b127e8c34f092615e43574fcf83360af27e6c40908953f2e30682be9f9316cc7374fc7872e04b42274fc58b3e39f2737ce6f0d8d3f0e3b982489f831b147dfce3302c13ef675d864c9f771bc426a4fb99042204c7394fb7881210aa7dac48f0c261ab27d9c6131c913ec673286ac9f5f1ddc4134fad8cc21b127d5c6590d893ea607d81569f4f39943624d978a2e06aa0d4c049035133de0878cf58ca60bb202fc50d0355015e38c873c80a7014c02b806100be33d202bc0531a12017467b405380a6015402b8d969f4b14347d1c03f03593e8628585689f3f3e1c1538e969f3b) (ReplayFast.packedGroup 6 0xc7c078860d0af215dc16081a321b9396e72d873ca1f7158c13b50f9a1022ba287bd081141d43d68408ab6a17b420456647e5818e42f2378c0971d4116262b986f10fca1622879c7930f223d44878c2810f0943be56c87b3a0ee2e82064c0c90f6543b67d690eb8576183407890e989260d3c8708152818b091c18b82dc817f031405f50e7834a041416050e59bbe0b3c6d650e383120aea870ce6b1c91437e3b58732a19f437c8678aa4a1bf0c1c17d8b84a1bb42a427782051189436e2f5823c8b370d5c2cd81a7047942fe1458343217d43667a8873aa1af01c40e8501d9d32081480e8790a1ab124c71450d38c8e0afa868cf5b0575433e17e8a84a19b43240ba50cb8e5e0dba864c12719b538de71b836ea18f0b047ad8430a18b15dc27750c3825205d2860c0b514a542fe1b7879306ae3d4285ec0c1004942ee83b8ab6a1730a2c7a850b784060ce285ace4b058142ce5e3907715e50cce196831f06663c52858c13d058142be196831f057902fe05f80248c170a3c30550ad851e42ae15e82bf009206b2854c8a5115213ba853c6af214b423440d50a3851a0092850c8f705f6223284fc24705aa056a600c34d0926300484046ff8dfe1e5a83ac47920ea0f5278ace611e2a0ce284ec0451ed9426e1478338a13302d40b05097966602d452a50958672398410984eea127181c277509180ce0732847c09718e54236380836ea117084c2bb508985163222843c1190956057a842c1090861420e329869ca103124c81a507f851641ee09382eca0ef39542498e6b206941be2778fed20cf072c1755051865a08f2825c0f11c9d409e0c4822a9fdb199c33584ee9fbb0a0415f45c18b8217da7e7c76f0f213ce62dd85bf09dd3cb61458f2c8b8314dc2dd84ee8b7b16f42e084ee9d93127c76448df806a237a194cf3906513f2e20890269f5b0d5c7e7428982fe0a22106c17d04191bc60be86f08e3b05f438e43bf86f60efa7d2c4ad0d893af62588ebc98cf12c46334c8186b23202639c34f18e531ae24b8c6a9f4301a479e4f9d80c23e727cbc48f1fd93e062998fa08f8f14d43e34cdb896e336a79cc3811e713d6e0268f5a9ef307f47d24ee5809a3b92764c6a307863b2473e4f599c6a38c425686c502be194c087844c9eaf206c3808e989ea30d3c249871b1026054c7e58e489e930d640848643057d3be60e08edc9da312a47d64ecf8cce19ac8264ebd87fa0fb2748c49717f93a2624890349cef12b471a8e3102be0b4c3624cdb86d2032c0b64ccf8a7a11047864cc78c7a10ba65bcef907a132c627786a5051e394240ac1391029319e24b8c66994738c436182d70f09015e0b0805701b51fbe044802f0fdd327e75386c4992f11cc23d8c8d8c7a3f72644c12706ce0ba2640c6370d7531ce249815498d70ff41ea4c6787fa131a62dc15518031cdc40d86ae97fb10042634bf980da3b625eacbd507d92f862d486be97bb1c0c0b04bd987fe0f525eac67900de0f9a5e9c20506322f3e164824680f700fc0fc807a87930f2424248df883a0aac07e47539cc612cc28584510ba3126c74843298a1601d474a8e9d00b7126c7b5405180b601445f883b117c90146028805b17e20f0c1db8bec864318d435e405b80a2016c5f4839d07462f941e18bec837301ac09d405b80a2016c0dbc1f50ba1016e1998329036e0f7483d8051036e141c29985e90aca19f45f083dd17a6016c08a83db17f214a412281bb0eaa1ee40dc80730f3e3a74600843505a2198c2fc8c050d2a2ff20dccbe1022a06dc1ee8bd307b62fe4122805b0a5206ec3a887450a6631dc5ee8329065e2f6417482cf133e045402883c3078e2f945e7809f188506de5f68be10a6601442f48507022a11e40a58147036e01bc1f28bf90a5202ec2b28f0d03f619f421a8bdd019a08fc1908be50ea62fd4395874317b21e643cf81b905a23002190cbdd0a663c3421a838106422f54152872b17b21e7c60082d1061a1d3c0dc432197ba0524190832f0296012c214802517fa0af4153883907ee237a3a9cbd507a21346028804309a106de5f08bd300b611fc1f68c5b047e04543a981b71da20b3c600879f17b11d4e5e98bed00a21d4c38883ab17ca0f340698e89179d316e29980510aea176262bcc5719620eac64b4c57873a0e8c64d4c4f82821132621c0390a0a3af2615c01b1d9d17662ec85c897eb14147bc423b9cee1aba0d5c045047504560288bf5188606ac08a8c188357310c0eb807b009230ac2838237035617a462784e10b5618dc2b64c4f8bd241a2621c1d70ba130fe026807a985704540eb8321065e306415f823700bd2fd65fa80508e0b01b43824bf5822a30ac468c8d117ea2fc2615c11503ae062403d804d185641441d88bf0985707a41d98c9e982b30545f881e117c1306660c8bdd03b22f82268c14b09a130660f281df18c523460f488d0982b07a40ef8c8897eb079c0f48bdc91a32fc40f28c728e0b052c0a382550199134611c80a88477144c11d81ac822b05040a184d103ae0454283847f010a018c03486f58fa20fba08ac1d7022a17462f485070a6a15a208ac48308f2010401d8321065e00fc15d807903ae11fc19482e9022a414405d839d18d504562418479085a051c0bc81d9189e30e46408c0f054a106c59d89b1144a045404c8f5689a3134401d803f0082))) (q (q (ReplayFast.packedGroup 6 0x38d4718871b0ece44e41458f492266342c2d991750d8633d6093836719e944c61a0836f0f2644e41b787930ece1c6c3c88e311c6a44cc89d8d0b0b663fa4361846b0952194c7148acd15d2283c32c8129226218dc160869d1ef205128a1c589219e45c41a08359093e44a42ce86c10d96190c1b787910f2638c438d914306ca0a2c1ac836f0f261c6c3c88e310b3a127c360864322e63be40e0812705d645d43298fa4a2e70d64145836f0f261c6c89d82bb0b3a127c36086410c8606b4022914aa28744dc8a1903515e619647d2910f22e945c6867834106de16241ac849f0b3a1b04321917122e60a2c24f87930ece1c6c3c88e3506b244ec89982bb1a1645d40938c8903de05128baca0f1d12290a8b9c3590b3a127c360864322521b2c1a0836f0f261d9c38d87911c62450c8998e2922621194570517184ee433e86791570b1145be2cf86cb190145b60aa914389222ecc23584910d8a19645bb480787fe201a867d0cf228616228b5c7e502d945a638d8152a25b04f466d50cf84ce09c42c490cf05160d64351912d1cbd433e13890cea2b312440a951519e22342a866c6591ffd428625988028b13162486690a09f0b2a9c57a82c103123d6c11585790d423db40228f85045d42868ac85889e5b18f486345898b123cb485091511669459e31e916582120b028b1ce891769457e37983f1005603728a7c72d1d11438e04f87910f261e1438d8767050244ec8718226a1433cb42c48953129e0d5c850914f22b316241a08b8706de1e447188ed1223a2f028a7c3571e5a16244a9894f229e428614590a0a29f162459a8341229e456452b8e371a15453e1a0914ea2b30d041b78589170e2cd41a08953129e1e443c98e310e36457c5e48fe90b663b4423586c3178205543298129012e45647e58145010602043f28025042202528b0c07d154d457e1389158a2bb0d5c82882baa2b701e40a25159970e0bec5534f2d8b120d045e58f2d15ea0dbc3c887931c621c6c7e990351d122f042358bb50d8a10243298eed02e93cb6370858917963cb459a82fd170e0a2c1838175225e2a9a796cbcb06820dbc3c887931c6a38c438d8d0b1fa6295c5e084b50252456432986591e5a2e1a8acc21d0d8a1b0c23585ad0b6605545e487b5012e0ffc2fb83e707a609c47905027813e0cfc1ac871b0ece127c89d9026a2af18dc72f5155893e1af28a9c63b03460b028a8caf5040a027c1a0836f1c521e4c248871b0ece2ed489d82270c7a445a8a7d0cb229b03c4084815309222ed28a5cf8b07ad3fe62e3802501923fe28a4c2170aed451e2bc86bea28b432c74451438dca45061ac8be09c7712ac71d513f808e02a20d0c1a1058144f60c482bca27703c40848153029e124404f8ae0a2731d9c38d835915e244d404f849f0c8604248135137959a3a245bb513595e23a245d8513195e63a241029131176544ce1ac8ab7013e3a240a78b2301e2190c813c6c1058215e481351318f0a0a047a4512d8c5e1904896512f83823222896c175028e049c644836706720bb429f821318560742895c3592253167435f512789220552892cc730b420ffc378512394e202d44ff51218ca61a6a88fca0f20ee294a88ed11302e943e683b8b82a1e743cc5664e8d87d639ec13045899d1a16241a190f905160dbc1b287910f2638d4718871b219243dc2568cf79f4a33dc0af510f896e170c887511b88ea0f5a87cce8d0b1205d41a1836f0f261c6c3c88e31217a3b4488990f8a23332240ba511783120b0288ac79306dd443e0659036a147061c85150a1a13e443c0ba4e8d8b1243342c482630b1205d41a1836f0f260d5c7a8834306de1e4c4098ff121ce1c6c1078187051a31cc8508097017e336c0928e8ca22704a466d50bf88e60f5285dd0bb166116262c4827b0b120d0c1b78793216b204c7f8871b216a393a80ec7e51d6516262c490bf203944460d9824721fb02ac6c8501d86860dbc3c9871b21ea0d0c1b787911c6a342c3c9871b21ee0d0c1b787911c620a2c1b38c89024e06cc0c182ed0ca614fc36286c3094212a42d6816d015601b480e81d115d219bc87e50bfa17e1622887c14706ce049c1768fed221b1a9c1098338a13f0d5c0d3863b057923de71a876f213e1e122c4c58906860dbc3c9871b11ee43d2885c4b3206d43ce5798fe1141d23de2c4834306de1e4c38d87911c6a23dc6dfd0f71a1712b484c4ca39946092247bc8f70b120d0c1b787930e3642f4825834306de1e4c4098ff10f2238c4768871b05824204574812903f2051247bc58904ed1bfe37f80da8b1305d447b858896ff04946df45898b960d0c2c448f79d321e4c38d834320963a643c988130e3623dc0558357068609c47f882bf064a12dc6c890f318e640dc1ff8141048203440678fdb1a1516261b7849306ae08743c990f30e36204c6398e490d5e022c27d858891ef0d0c74c87930e36412c74c87950e321e4c40987911c620d5c1388ff121ce0afc0c38325051a44348858b7f11ee2a14254807d0d8e036c2d683f1221312dc884510b9da2442a886ceb302523d040a2510b85f62a72884c7e507d943068608b30a16b03c485a5107a196393a882c1430581440e1ab83390576069410851018c76157435050ff834e18ec16050fd86863a643c8879309261dbc38d88131ea2091c0a986ad0d5e) (ReplayFast.packedGroup 6 0x3bbc8064cb1a33605d48cf9089233646045b7811f04c62a34881919b2302047c4878913028e336c2e285c7027a43fc658519f823e083c8cec0cb04c1466e132811ea32f0a2c1744c5b869e124c62d5191a1c231ca83dc81b0d61399e733828b03a214fc83d518d8fca36428b5ced11731430623983eea07345fc5514f6386ae40e2797c65322463f044ff4e6780da399a6b5c64705792fe64098e4891a30b247b142af954a077632c8fc0838b0774687415b89660f9a08fd183038a047c139815b03060abc1458d6b22d60dd479782ed0a7e074400d806d00ce0a2c1ab88d117f2159c81cc1a70a120af25fcc8d105160d5c5fc8691221a0af411a9021a04230b2468c28b06ae23448868bf91c36075419c90c1212e08c42a88d2f03ca373a5fcc28b17f12346468823503aa408660280cf18393cbe08f8375230607140ad82af1ad60a2c0388ea303a20504797501b99b2079c63f4f2f86ae04f415d81a504623cbc19c8e1b99b207a46034de98a7e01b40e84d6b84e629c4551919704e62a8c0d98357051616cc7a888210ee23fa412684a90156205454e42af838a056c609811f04e6073c7ed901b2122404c29a82af233235ac6f49039233937a60ea919b218202d481c85b31496198470d42af82b6071481041d599e207a46bb415b823e460c157815b03aa0dd46f4504b8b5a0faa6f4c28b05d20bac1ab812b025e050409e82bf057618040d286731e5e46420eac28b05d619b484f865305d20d5c0a0813d057e0aec3488181182a44340ea8fec82b70abc14582e9021e45ac0e2918306ae448c4ff90d902b50abe8d182af22d6047c13984691bd20bfc5994fef8a6219d26f4c2ff178e45fc52a4d99869e393c39b8fee9aff018c042800d019935ae1ba811e8e430fdc2a785d488d3466c58742afa2d6047c139918306ea468c15784351ad61c845878a1b069e35fc6cc82d31cee37a4396904b08d135fe1678d7ea1b710743f74d7f895a057c168873f104e3e92390c3572336467c6cc8c9519260b4c6f484690286436c8c944699926325433e8357052e35fc8c680df046a08c46a18339005e0ac46f3841d01fa1c842344d6b855e043c0a0812d027a43fc6b5919f143612b40af873b0e7e204c4138ff1234b44847d24d6b86ae32546498d0f2326398411a8231046e350c19c80cf01aa0a3c1588d6b1bbe1a6c06683e10cd2008486242afa34a46748cd919f1b32324c1698de9234e464c8c882af0289469e6498c9506ae050c8c6823106720a3c158867b0a621a828d2c14106ae46748cf8d0f192a464c64982350462350c19c80cf051a06e46b551a3823e07148b591a184e646628cfc1b5233546765878b29143612ae2558ed102323bba8cdcb8322fe28c28ccca711546465e8bf89fea3230d5c8c8833904620af48c987e903c2077c6975191980e077c64a41d5927612a40ea518f911a222c7f6516b82de047a86dc231216b0abc19c4f6385a209047b1501d8c1a1a7208fc175038a047c1458127216a322208fc1c5204246040e28a8d16362dbc13e91912302460c0da8147121e244c1ab901d034a08c486d85f50bc2442414680ff023e463a86dc07d1a1d40768c984b7121e244c1ab901d057603fc09e810522d54076487891306ae0cb414690db012e31cc39687371c62206c7688ff11732439c80e51939a1e07946da5191a302071413e835723260694118890f122646428cac54503d5464e8c0890f12260d5c0a182bb065a16848ae803b2321390e72186c8a323051c0a081431b221f94146918f81de120419c518d9b6a0b040f386911bc1440e17f8ba2a16b0bb429f81d100da3642810c1cd2026399e0388d9097f3427c7f641d58d8a3d4441041c584de05d473381f5230209bc1388ba11636244c0cd8357028e1b8c2d981d5051607140e382bb221a03fc2e48cdf220507568c086e323062dbc0ea8bf90d3e2e8a5fccb1b231a2e820eac1d517f23642733c26f02ea42248c0826f04e22e8458d819b230616cc7338079040215148104e6784de09c4371918117422c6c2d9918f17462dbc0cd91831cce07fc34f90b50ca620843614e678402343c2a282d10d860fdc733518fa30209bc58d8b6f04e22e848c1918da19a208485ac34f216940861a790b507ee40828c5c71901b546260558fc0a30746045d2918314ae099413991871669440e1ab8339220604141085187a2fe2f228c2c06703a5460e8c0816f1749054638d8150a3030db42c4517f8b66342c719900ca2fb44342778fed038e0baa8bdc4a91fd145e6336813905d9450e7ed9142a2ef082c2da8248a2e72024225517185020aea8b6d01b1d060734038844ea2873a0c80983ea83bb34140ee8d2ea273342c52b513389363902898c7931d31438e1a186aca19f07b413047758b661dd2813ca0f1a162ada2c4d0cf068216248a1836f0f261c6c3c88e3122620d64351913b204e0a2c1b282bf0c6e18bc32086e50d7e41b42c883390406438c57990a91fa6072c574812f1db9409e86783410b12450c24f836f0f261c6c89d87911c6238d489883590d4644cc31b90270d820afc56685a30b220cbc1478ed121522ba47b585c7072a444c25983ef22ea02ac7be5133a19e0d048a1858906de1e4c38d87911c6244c437287bb226e45b4768809f223a2ba2898c49f06820dbc89887910f26)) (q (ReplayFast.packedGroup 6 0x1dbc38c876b0496091c06b822d044e16dc02a81db09fe00ac0cb87430f322f4c0de5097a102458a848c60d023e16245d28d3715b141ee87d85f69c8b16cc7228fe8a047126c1e74f2f88d61b1a6e3c4b7206d36fe25a813902d934e679c9036810f05bc0438d391b7e0814321863706a2047c8768f2f05160d7c6e3917514a61cb42d98e310ede092436181b320453cbe6e38a5522ea294c518872d1c6243326e3d1b30e5a45fc89a4dbf9a72190c31b8b231d121cb47188e351666286c256815f021e3e943298659161e35a61458dc69a73047c5078ab71a720d448764d678a7e19d2043c16f010d086e7128826810f183408f80871aae086a6b2c7131ac30fdc06c4d57823e355469dcd3b0bb606326aad18714ad34ee5078d39a2fe2bc269bd0e12101021e13a80869a1b20447f84cfba04e38cc8794cef979e342a676d0df044d2f3e39d873d0ebe1dcc5e74c21823e2bd486c90268fe343e4566421b966a2adc59890f509260d3c2c1873720f5021e08f808704f1063688f8a56810f05bc0434179966a438487a408784360d440bc828b06be0aec043813d0516465c6f482ec810f047c306808702f20d7c3f8818d11ef2a9c53389ff0bb74544840418d8c1a021c0bc835f0fe223dc10d835105160aec30687f10516047c09e919705da060c609853f045e06341f585bb0f7e176a47bc11f0c1a02d452b90e121ed1fc608f8b35143643d4249834f095a1cb439b8e351036057c358810f0af2465c1ff83d518261fc20c6c3f10319176e2ed83d2831b01f406d41798436047c0bc80ab0fd2404c1ba8d7f236a02ac0c681b52325075604f8af4839f33ec0f38d0c82f3021c10d811f06a205e43f491b5031a23dc0e7853521220dd40ea48f7836a34e46ab8d3719da0bfc0f381411aca35542f482d31ace35a4112869115e505e608f88f7016a295c50790f7184205e247bc11f166a2c3c50d90f5095a1cb40bc8e310c7a3eac84b418d954e299c4ff834d040a23dc8404179823e448c0c68d63236a02d405980af02f1063646088c5143602b40c6408782de047c10d835106e2021c14582bb020a02a400a813d232e3c5c17641c987fe0fb42df84ef209a14541e7408786a2086c043811f012e1fa48da822f01ae34ec00680130016004408280cd039a0aec69c832d051e33bc0e44d3b812e047c3f491b5045e035c77080a9002a007c0108091039a34e40e4862b19dd34e60da81e51aad33be03c811f0c7618f48a08c158bd2155c2ef90c4845f1c4c71a91390e2a1c6c3898e351b7d021e08f80ab07fe021c05480130022041415d8281045e02d452b8a0f21ee0d3c1028734810f0ffc055811f003e00840438c15016a295c507818d21ee30861a782050e5a1e140849170982b008400f822e8fd32cd450d90f51e223df20c6c11f22460ffc1178d63236a02d4059817982f206d452b8a0f10ea45d41a78205031a063c39687850ede0a14143917704921bdc2db84d4845f047c59a8b0f143643d4256872d1c6a38c40af8fe102322ccc594863b0c563ce4771421b82de047c13c822f0a2e047c0d6800d0016033415c803f008a0dc41588f5b03120d448938d631a721fa40e884e309c2191c10d8c150672120c23c842c982b120423b842c8fd3047c8cb82eb025e180433987e909c2086c7978c1519de308419c4d398db234e40e88ea30cd61a7a69cc2eb0d2234e469d8cef013e299a677c1e103be33ba69dcd610762359269ccd3b076234e2117c517023e06b4006800b019a00fc0228f5b031207348db8279039208bc893d1ab0af246ea117cd63236a06d411785f3224d46de08f8517035a00fc022800d001603347ad81890c7a073413c91b70af217a48dd8d63228246d28ddcb35156e43d48dcc09f0e661dac11551b7a35609e28dacb87217a454451851b39c6a342a8a0d127154e299c4ff8a97069e3a2410288f791ee1cb2893c1b51aca07a46764d63816a295c87b8a0f069e0abe399809f040a1dac113422f9a6e358c06a8cec83932a144ff9123055d047e08f835717c2450411781c904e21b92881d1b302e9399e1a091269ca339ec1f741c9a282047c35185890392440c1458175028e32247288e66a20745042c48a8d2282162408f8e5f023e45045b78637220546ce09e918c839305d41b3836904fa45bc5d18a8d05fe2dba095c12b039146b629d85c8a2830dd48a051a9a21a17228a0d141023d468e29a8566a07340e45385183895a0a2c17591971de3194c0878ef0a1db1b4c894422fa2ae047e08f822f06c20da40ba422f823e0c948c18357045e066c8764e1b869e393a117d1811c36047c13e8a8d23460d9c0b4816b16de440c2d0811f064a427c1ab822f21ce0af415f8235021246b2117c11f064a427c193862b235208bc8d8c5f5235f17841f651a98c7a0d5c11e81a5235908be08f83272302244c4878325213e46a48c1809718e61ccc38c85c107e208ba2e0c5c10d3d46b674a91ab87fe0f4a8d4c5df0aae3d8a8d3c68f057d468e70d8174a33f155c34f519b881e1994315860a9ec7163c86246ef8e3a1bba729c2af13fd386e1b8811e996311f40b6411fa33605d40a391812336047c1318a8d19620954133890f12260d5c371919f0516072c729910d08fa1a940b684ef02823d8c70d519f84c639ec12a8257096e0fba844c4ad1ddf) (ReplayFast.packedGroup 6 0x21c31b8ba3222611645cc4e8d823e06ac13f8cb1835605d40888359010e3a341458cb09d1b162408f8ad90222021c5b78e8d0bd608cc5c88e890e5a38c4768911317313a3689581109a9f012c15d41ab810e09a40d543c78042004c05442e59d2a38ba0d5c11f010e04441ac836103560a2c0b78d4f045e18bc320859105ca027c1e342e5810e0d840888359023e0a2c11786b30d460b948e9816f183a33ac12991831a86077c4ff4e53895a057a6a7c11106b213461ba86be878f283c85481cb23050b961458f99020a04f40548edd05da052c10a82e483570dd40d5423386b2190c24e86c08357471408f91cd013e047c088816f238a0d6474686bf239a1eec0d5823303d2077c6a787c71a8508ce54289ff152e39dc8a741aba38a047c088816f06b23a3424f86bd0d7e18bc2bc85a3010e0d8435183c7035608cc0c3832d09a201e405582551ca644de0ef91929d1b471408f91cd013e047c088816f06b21afc24f86bd0c5e168c04383610f76473c05591d123aa061c196913701ba0fc41e88e8d06fe46fa89bc7130e2a1c6c8ba8e77226d475667591d3828645328e8c11f02de04443dd91cf01560d6435f849f0d7a18bc2bc85a3010e0d8435183c70466061c19684d189a23a3400991bea39f035c38987151c6a1c6c7be917489a33b840548e8d004246fa119cf990466134419c51cd959a299c17f8af2a38b04448b0c3590c6e1b3c8aa514d835a00fc15d51399c623f82855d077154539460388260984339441304953a0ee2ba23adc5c3206d04463ad913902de1d6c89c875b14ae047c3ad8af50696021c134837502220d444a9894f06ca0a2c8c18cf704aa1cb48a682bb02ce06b401f8c21008a40823adc75b010e432408850978b063372658c14706ca049c64482551962094a7f8c1e11a1d1d6e3ad817498430a2c1b28f0f0396093c84d84ee8eb7021c134826d06ea04441a8811f031a1d6c08f90b3010e0d941458c2119ee472a3adc28b023e1d6c306808706ca0a2c67b88111c911d6e85582bd0a1a1a82088c1110b122e9408f8ad9010e47140ba81118222021c13682690eb51ece286850905811d6e8b0875b20ee01f4551475b823e01f45334111823e04442c48ad9174a1ecc043910f02ea04463ad816f010e09a41368111170e2a9c17f8bca8223047c14b87f1031a42cc32c84ad1fc23f0441088271c6202c438d88130e7e057c08891cb114e228c1a78e4f18e63ecc3f7475b810e09a4136811f0eb62bd40ea8bc9212e1ccc38c83f701b91d6e08f808704da1fc40b7818d04d20d841a8875b1cee472a3adc4ad023e1fc45338af10aa60fdc02b80ab1cee0d3c043811f0e5a1d6c3f58811227617547f882bf058216b4196818904c206cc0f551cb8e5a42028b9c4b322e5472610a80949f7f40342568fbe835b0aec0b381aca38f144c2d551c5a0ee443c5d051c38cc21b228e0c21b0d8d41be145863b0c5641ba787c6a71e1d46fe2e285c709dd46f6198805aa36f13842d550978696047c84b914d1e5946ae718900c9a1b39dc3964131826e04c40124c218516283c6108cf71a1a0afa8c3c5350d3944be145912e85b312b47d282d902bd426e352909a9ca7394c54251818c0215bc3235179882212128b8ce2b22c70cfc1b75151821e45160d982e8a283144c15e513d8302061c15e51398b122e9288bc36722f143861ff83e8a1b338ac7684f9982ce3e6415d4f858c1a44f2774c2d7048d33de2568e351c6233da2ddc5e117a9059e15d8517057d03ae0b380ea85130a2426a41c987fe0fb42dd81c899db3ba43584775816a1dd4685422f857a144c8554087845e0d6404390e121b20d2c04f82051f0a43c467650d9a22e436289ac49f2269438688b90e0a26b167436050b7a16e33b288bc375222d449e7188fa4a23f127c3605117845e0d640439154a207437c11650fb83660baa738c5131ce1328e3b78ca2834304140d0422fa30208ba87cc57921ef0ffc7504f8586961cb43b2814f1f0a089a676c34b057a0afc0c480f119d943ce04f90cd840a089a85dd17b00b62ba2848c6530d8533b6676814e9f0b03c488b4d9987aa355e1e78cfb808e3b82117c087023e08bc5d28b1b15b20d34840809f040a1cb4399876b044e0624160810501fe43c415e831b121e244c8814c2181e204246cc8ae0845f047c1178c1502de355a60ad0bb166908be1a890cd045e05bc0438c15040a3084140820506961e143af872d0e76420489c4c21813e0d2c08f82bd057e0624676913a982b047c610828b19f508be36c90cd06a2021c08f816f212208bc0c38281065a0a3c13a8c15040a027c1a5811f0f0a1cb43b29081229a3e1260ac8a90d42157460a50cd86a2021c08f8b3521ea1cb439b8e31103643345998fb31646042415f828b161e3f840b78a1aa19b1b6459a811f21ea1cb471a8351010e05bc50d87e9095a02ac0af83ff21220a2c587811916523b8c2ef86a0a1230af415f81050d42158c7b64087810e424486690d9013e0d2c321863706b2162458d8b911d121ccc3b58ffb0af21b9435f50e18b122c6a866d0910c86021c08f90cd21b2027c1a586410c5e190c14b85891226243c5c88e8903b602ac05a8a39096e34e286cc11f0b122b62866cb1b156e2c8c862c34122894246043909097a719e40058ee083b7081439687331c4a)))) (q (q (q (ReplayFast.packedGroup 6 0x30543f88a5703aa1c5c5e48ef504d22cd2030c0611c463e7277ac0b51acb3eec6b24d3b8c1a390260ac7f120d61fc438b839b1a76305413490ee8fe305bc3f881d515ea2e940438b631dea42ae17a8b869deb2e941a5836f06ce0d2c3c987950e361c640a780f1024e051403c90fd01ad1fc60b787171dea1fc2838c205048e1d7c0d9828119113bd61a780871dea2d2456190cb21013bd677a907121532b3417a8ad8a0e30d3c840871b0f260dbc8878b6f22562c6a81cc34f22753bd677a834f09261c6c409908118e646643578ae1012e43e2813c2911df13bd63c9826b1de93d961b78ad89deb0d3c1b78ad916364204396876f024e0d9c10290b70502444464447f182de1fc26b1c25d04f51fc68588d6321de0bd43f84d63824e336c13d4d558e5a1ccc3c2876b0ed123de7e98b5907fe2f646ab88148ed30c5c14c82268ebb03cc07b86f68d571e3440d86aa8e2f1d7438b81748ebb06ac553849314ce40d4399876b0e5a027c0438a7d068e432453882052016089a38bc08d154e1c5c533875d04da42aa3aec8f714e11c5e0b789ff04ca09cc81c408d82de02322b9c1cb09dd02361ba808c83d714340d7418d852618a4769408d9aaa02340d5835f031a295c132808716c62bd40c581d517920d1c2568305179607ac11587650ed21db471a8e3119ee1d747128f7d02be3e94806832d029e02ac08786530b5a098407881b30d3e456c8ca41eb810e2d8c57a818b095a0fdc2b98fa50ca601f43778057015607aa377c24f1de907ae2b9900d0b5a173413081b303d515ce256808716c60d1c4108825104e1c6c38c873f029e03740af80f1021e456a0f5c0dd03d61d7438b418d9aaa02340d5835f04ca06ac0c6823f0dde3eec2b946ef89261bbc840872d0e6e38c440d90b11a6e3e94739860d0ca61a6c85946ef815a02c41a7808715e22b0c45388a30ae63d946b18cf70b5e393c14080f301ee1bbc3c24fbb9c6a3df27b2d1ab0ae53556136808c8fd30cbc8de462595860c145794573869e021c39688112102393c72482a9158502360b7808c82370bbc2198653178212a4364408d823602346aa42af9cba39947e9408d83560d7c08d862504f2087404683490ae61fa4157429d8cda04bc2198c13089d02361a488bf1186286c598808d095a027404c829d1ac7124c1a4872d0e6e38c467b881b201a0a0435786ad0b6216bc3c2857f0c223eea6aacd5516691fa63968e351a161fa45294573869e294c2d987e91c9e46641548a431c9220447188fe922f61b0c2508a4b0ca615ca3f4c5b30e5a1cdc718881b1fd245ec3618f970942292c3298a430ae704bc78142af9c9e0aa472491b310210a7672780f305360aa472488111c6a38c43c28161201a02c42d786ee811b12b446188bf069e124c63991910e5a1cdc308861b053a38d4718881b0f0a05847d2900d0d5e15cc046871d0a4a1e2208dc08704e6046c5b18b3515ea0d1c0c590f30eca1db471a8e25206a11ac0b78a571ac6058208dc37304e60dd40d5835f02de046a0bcc6530d3d046e0d590a9069e124c08d8179055e2bcc81387391ce5046e854834f02360abc1a788a5115247446399199012e2b8424d8bd91d9e17a434f42af855e420208dd0a9069e021c87a87e914362adc7b2872d0e661cc425680ab0316027c2bc8e351c621dac3bc815f044e0ffc0878203062e41d4838833102360ab430691a482370ffc07880fb1646126c02d814517b2194408d507186720ba423e907082f32ccc30a8178a3ab183434d51d18e5a1ccc71a876b204e43ce0c590f2a39f04bc8e6c4b31e0547162d090f6a37700fc0a251b98812126c7278e571c9146d625b8f02a3330d1c24880fb02a5460e7ac872c8c4b021c5828625144d3ee624984699f723f820d5c08708d229f45538a850356460c13682652156299a8c1c2f5151911a604384690b1145d6887827ea29f444c7688b5888d3021c2348b6305ee2e1a85ec5310cf511a6234826504da42f2858c087216142f68a78087167a2e0c56690bd0b06062c8dc514f810e0bdc858cac320ee2d7a234c08708d216227b2c08721622c1278ec04d1ec933be78e822688d311a467750b1956e062c8dd4469a16209cc0b784689fff3ffc5c1513b8e36204c72782a91c9142c604382f702de2c1451382730c4906ae0d5913b216209da89dc08714fa299c5388aa7150a44ae1418205216f0d3439a9080a16306ac67742af83160aba854c08716c62c1451385db158533be0b78cef236a2c3a677c08705ee2c145138ac3069602d41028cee81d303a466d46398a1219220d5c1ab010e18e4746ca7d151a32c617a8a848c7306ac04385898b122cf41808b6e8b130bdc17d8b48835709940b782732332021c23481ab0b120bdc312c08722fe2d7a310c63909dd162617b8a2683570bdc582411f87060dfc21541118c4a132c3104087835604441ac86a3010e047c0ba814706d216247308ad91226027c746912f16de32c485490b1034242dc14680bf1d662e64372811f0b122b641a5809f02220d6476888210e361d9c89d8e8905822e440c48eab0af208aa858c1110c6e1b92854c1ab0b12021c0ba8e8d023e2b6404f891306d204441ac86a3028e39843dd8b911d121ccc3b590a90d7a068435d90b708e615e4146822b017e0624858816ca153162408887bb1722) (ReplayFast.packedGroup 6 0x1b2c38b8913096a36fc09c866d086602ac78181b31a722d7c1a085b306de3f3c1264d39867a0dbc3c887930ede1c6c12685b323322ec2489c08712262d7c5ac83411c5a45ea489c33d06de1e443c98e310e3646644898c711cbd244e5d8917b17591c5e1b386a3028e0d6c73080871692244c1a385a91cbe3aac30686270c662e448be919901f60a0419682910e621de415681890e2e08f2677c0af023631be1ad8be0977f049c6c845c18156170247bd0391041235e336869e823705bc043811b166a2c144628b1a8237049c0b780af04e20d9c043811b16c62d245af8e990b661e446c88e310ede02ac8bd824d16b206cc219411b82de02bc13886e311ae0d9c1a388f7174a046c7c948f78b66049c1b3903910421b0c3298d9105de031c751869e91af2f245d088c5a07244c2190c49d06411ede0a386a3096e127c2428e591cbe16a420684211c5e1c5e05380a5026246320eac29105d9046e3b78e31179207542d98dbf027202ac08d85c1836609320eacbc922f62f02057c1d5015e17040ba80871586432485446558b3a1ae22e0c1d50caa299a0eac5c103aa05d21bcc2f505fa2d82030c37900c1161e1818b8483ab07541a587b706de1e4471880af010e161c8a78b3c8b0f1edc0ea80af06d212dc66d80cb2226043c1a580af06de1e4c38d903508da23042c341d58f6e17040438b49015e0da40a381d50d46127c25b8cdb0196043c2429113080a230438b488d9c6a38c47be900d015622322c0c49f0b011dee86c836e8b0f0d2c2e080af0e2e161c10182610b5a0dbc3c887931c621c6c79790348e2f027c1a5823f121a24445b78b9905061984254871705ba0884101820704c216b4364882110461c6c37d814f087e03cc07b80608443027c11047178ef61df438b88230406223436448c184ae200c1f748bf8c6a1a6a3dbc5c10f6e05d2446c5ad04c11ede86480ae8cd719ac2a347b58cae46222e0c3750b81195613480ae8c0b016c5df45c1815e07540b78269013e27fc0438a7d06960d5424f86bf0d7a15e43028e89029e2a5c31a8aa5054a0be41158a850b821d92302c3550d7e15e404f84ad010e0d2c1b0872d0e6638d4718876b1efa057c11680ab04061704542908705a62a7436484b30b5a30822e0c4ad1c6a057c0878f7d015638c41aa86bf0b46127c35e83610d4617045528cf71fa60cbc3028a9d00b619322e0c6bf0b46164424f86bd111a222c3138547231e46fc0e58c6e841315e480a40af841207540578a0f156e021c56183470d52342c71a8791093e45fc57887b50b821b4c7b245c1a02a3d92104c0af041205d22c0c5a30c661ae22a3c49f0d7e1af42c885a31e5508863f88d54841307541aa90ed015e021c1048a2716be2c1410287748413170459888c3117e02bc50d8a71013e0d2c0ea835511ae02b405882211d1240d46aa814f1646121c2368317041203cc07b82a505521d74375872711821b3c59988f70eca1fac11585810caa13542d8854707ee175232ac6550f6e20847d248c1918a23048a386bf0d7a08ac2c8876519de3ac2110c0af03aa286c256809f06961cb439987310fe238d471886fd0ef20c5c0af810f1a721b3c7d28b330ca6195c3428683165212cc7818b2301f60fdc15682210bad34e604f80af0fe21cb40ea8a71118a230450d83550d7e16442d18d3916660be45878cef06be33dc14984ee9a730d5435f85a30b22127c35e8a1b1182189c86e8cef895a38d40af810f1c623e9473b8653161e071c17748f7895a38d4718815f1fa63e9432c811c91af027c6b247618a6613ba2e0c205015e1c5c3b8873b10420d2c6858a530b6609240d985c1206a11ac7f445c18e5a1e14140828314620d7c84882ea815f07540b780af0b822b640438ac3068e0dbc0438ac3114a22a435187930e36466424f8ae10b3a051c3b045c1815e2adc0b78ad9028e07543518af1010e2b0c1a3836f0f221e4c718871b2176466457044ff86de1e443c98e310e360a167f4846b02a9076e24f859d17b1064624f859d1b3102ce1f8857920f502be677816f03aa02bc5388b1b010e2c1418182f516662c3c365856303222c8c744812706ce43f405941918c6a1a82059c09f0e661c6406c83f10ac6231446086cb0d421a7c31986270cd6410c2e040af99de05bc0ea8191010e2d2446d88d7040a027c1a588f7167a0bf45b086cb1a721cb439981db0ede1e1438c876b015e02cc1648287050a089c116824922ee13fc2bc85ad0b6e1eb48af907a91ef021c5a4809f06960d9c09388f721fa076a47bc34b010e127c69c8b610b3a0dbc71588f69a731b2c0438e89093e2d442ce87df8c6a1ae23b0c4b707fe2f641e7848507160e242058ee11a7106460c882050b0f1c5c125c79322c506460b7820519de172c0a381d50d52092c0c88b6e84971c5c410834b0d460a0c18c8e251d122e4402d916a8323081438b87710e2a027c1a582c706ce049c6c880ab0496091c06b85b70b6a06cc02a81bd19121d4414087df0ec23e6c3b582270322161a77ac03b02891c5e04f87169c4700ec02181449aab027c1a5829b029d33be0b7827a982b1cb438d8e310f260dbc5d085b322f6328c3c28b9916de0a0488b429b854a0a6c67747f1868a355238bc34b0e361d9c60a875e83ab1c5c3f8839b03a930560a7829f853e089a0eac7f102ea)) (q (ReplayFast.packedGroup 6 0x438a6b5c46108ce277252ac4e309ae191a3f8c181030e1fc24a6c06b00c6051246ec60d10a122a652e8463149121461a190a521c51fc627684df1ad51f7e233846117291dc622e84551729180615f86010e5f059c86946ab867e0d0c4cd46519e22421a314c01700160432310c6290c4118961f68485081646fa1e3c72f22c50c8624e87de85b73d6c800865107a5082623c82090229017e16d808d136a26040b7896f05ee0c144e189eb095a0b6c0468851109a26d4355826500be0d5419089d923321cb471a83c680bf02344da8981132a062c4f489ed0b0639544088e310d8a194c02f8dd10c4a16ac27090690d3d1aae04689e91096213c13c89a7043a1aac63789ec8d5716cc1a3900d1042209c38d873f18e6393c7be808901ee03cc05180b91ec10c6673286ae85b702340b7896f095a09bc4ca8269134e08144f485b3136a0d1435589c305060c643c6875f0e7e20a43b886c905b60922355c26f04d202344da816f12de12b44ca89a7040a27a42d9835f201a2084412882717c21dcc39f8281049245440af466b85062f8202fcd9700be1a62312c5070a1e1a6208dc5170c910396072811b16c5039630a80e48a8f1a346bb40218b82008427741b98a8e06e22c4c5891d1915ce8558b628a8f007400b80cc85373964849848485330c041828ba2804330ac01080cc845b169431986ba84430d1c2488fa88417048481341ab8c7a3e0a057c7f10536055a046c0af02ea06ac637808c835738ac0d590c9015e38ac13e40af811a31bc751408d9c5602341b6827e811b38ac043808d015e2d22072c61316a102be0438a7d01ca42c45b183550d7e021c5b09147022a1a8c24f86bd015e117c5ac40e5810e42c45b18ac306aa0c845a88e890e5a38d40b78a27095a057c087808715860d548a3809f06960c845a88e890e661dac7fd8b0506c21a8c53e8115045a080c19c88d911ba19ac76140af8a1e36fa046c0e51c5609fc715808d015e021c312408d815e021c0c5808d0d460d542a38c7d04f20c1404f894d02de295435f85910b4608842bc820304561d943b68e311c4a0a64744820a85330d7c7308339052615cc446421f868a087c15382990d550396715827f1c5602bc0728ea311520bdc56648a986aa0c8457091990e5a38d445288a904f205bc50784ad078f057c087866a81cb38ac05780870316023435183550642151c63e83c706e20bdc5bb809f044203ec6a082031afa0ce402180e502190f1e057818b010e0d542a38279013e0f1a2a3cd9720021aea1e3c35506be1a8c63e8d411cc20f1c33585470282072c89b8d049d87021c59e8ac306aa0c845a88e890e5a38d4351849f0d7a3e44076816f010e289c8438f2916b1023604680ae8cd70d54335854703960bba751c0af1c560232735c355064138ae0eb80ae9b7f12cc7b58fbc9b331e448b14d6589663d6216dc2db02bd355619e833f1585107e20f8b0480ef0e5c03b4d3b867a0dba658c665196134e6332840f089132c6334904c982b14f47614be1840a0d143af4b8586921ac254ec365038212b477c8ef105d50a863b3875f054208a254bc73b0e7a1d7c3b9828121f6091a489cebb0c9d24361ad83388f6f0f841ea47b1a0721cea2e0c01f0032033218bc317050245141234587824e0bba156c5c105dd046e30b8bb4815f046c05782ad04ca05d2156c2ad023605bc0438a7d151a432465843798b0e2d241bc8b3c8b0f1ec41bc85868f632e8c17c8b6e8e2f11cc1f642ad8236098c057411b810e046c1568a7d224627fc1a38f7d1c6a1e4438b836f15191c5e8d080ae8c0b0d041b744ff86b61b3c5f0446f8952470a156c11b015e09bc0ba411b82de046c5388a8d055a021c53e8cb10682222c0438a7d015e0d9c1b787930e3646643db8a96855b2a341a0808714fa2a9c24988f719de3a6454b87930e36204c63986af0936025c2bc82ad17b22a748bd8aa2883f0bd4587420b970a2ecc76886048237046c0b7820b083e1b92105c0af18de046c0b7820b010e0d041b787910f2638c438d881308de2d8c5b08e491c9e3f4c7d9860d01e22d648998b5088df082c1a0836f0f260c0c81c8bca8417021c5a48ba3174a0d1c72e8cef102220645c88e311c4a3f4c7278b9901e2102424d842f085a3b7c776411b82de021c08d820b160a2c3c17a8b1a855b393c72480f11a75082e08d816f015e082c156846f0d96244c365835b0d46051c043834106de1e4438b8b5f167a16cc27f805b0b52127c65180970406452c11e471786820dbc3c9871b23320d6c2d48eab05ea2dda237c6e3083f09c405742ad815e31bc105811b015e09c4043834106de1e443c98e3110260ab45b18b5f1c9216cc30691210d850ab61a0836f0f26204c3c88e3105ea2e1c7ff8e490ca64752105c11b02de02bc0438b4916de1c5c69c86cb174216cc1ad8283068e2444486821d0b52397c755860d1722466424880fb0e5a1cc460a8e310ef21ec41058fe90d860ab4237865f0cba107c2829055188534e613886e299df46647358f968e2f31bc138808716de2e842d987171da23fa43618b990942194c0948eed0d3e1a6c781840f0ac2193a38bcba5010e23dc5a4424d8e5e466208dc36702361a8c0a380af06b639840b78087049a2c1458d834106de1e4c38d91990f6e2c8a126c11b06ce05bc057808719de) (ReplayFast.packedGroup 6 0x118422d89df13ce459c33689bb05ee2722101c173040533fe6ed839d1bad080e34986910a1a142c283912300ae15740ab807d011a33fc6828c7f18fa44ac230879f1cc6080c6ca866d00b636d41678b7c99ff1a4c348850d0a1615840ab807d03b2345c67f82a71a6a080c6f34d1786a20af4882828b1b6e464c1ce8e7b1a4933fe34986910a0e448c02b855d011a0fdc329816f145a123467ec4a709763a9c7d24a63854e345a185ccfd073a33fa02bc6930aba0c2c02b846114c52c966db84191a6a07946ea40578616055c285855d0a1a1a443498057164936de6e88d1a964b36dc5925137894a12ea6dbc1731546122c8b3843101e2116c0b7913700fa36dc4db89e312e2111422083492306054a89bd1371af936de1d983a703ca36da6becd7d21b707646824d7da326346c401839d1a492c9632981731afa2a8a02bc30b0aba1a4c02b8a6382e62a8a02bc30b02ae15842ae850d0d221a4c882805714c62d4c13289db15c61e840c5809f1a81015e03c855d02de298c59289db148a0fd405a84a700ad3d9e2578fcc9e7b12542158e7988f6131a6bec9db07ea122c7604aa3811a27a2531c50b0d22050c21847a1802a3cf2185c6930a1a141c0ab830b14c634c41018a6486171a4c286855d0a1615840ab8e7904ca2a8c349869109e214342ae850b0ac2055c2c18e791ece436c13291050406453c6da8dd508320c2c1c3912b004e3d4a185c36d0cfa1e843c1830b0552050c6be430b933a06d4185514f807207648a78de722a31d2c20c874d070d436e349855d0d2213c4286850b0ac2055c2c18e7902e6099404683f308c22a8c7b38a6f04060ddc1ce8143028245141ee8fa11ea6009c1c387a50df2453c6ca8d5f1b6a35046ea8d7d00ba05ec15480df21b5453e0cc81d9054e379a8a2d12b03b2376a7dbc1431a693d9e0ab850b0a1a1a4c6de81d903ca375c1018d1a9cf305cc2c18e790916194c1f98ec1894a327a73cc08d1329378e24d842a954300e420c82a715412a8e55183b31ba307946de4aa39a3634141ce81d91a4a304c6874a6f871e37cc70a8a6f00721064550cec1070d29be1c782a71c2929966e881d91bc5298e0f28dd08eeb19b473d42038ac214c403381d30cda398c28585071dfe34fc7ae90c107ad055e3498c670a8a1a4c348850d0aba141c285856115422a8c8a284610cfa0db47b38583228a298c24582650406025c3ba849b086210ac078840920460fc453284a309760d3c73c815694cb29bc1a781570e661bf42d985d48eeb25f4536816f22fe27f2101c35307ae08f424d820312fa29b40b7877513f9298e531845b09363edc5325145811a2602551c6910aba142c2b091451545452601c8f871ceb39d41c3514588c2116c54c9137153d3d9e70c8dd11bee0a9c01c8f671f0d44ee76681109543158434885070d26448c285913b15422a9a89dc69318cd2a8622d846115422a6c89bc49b1f6d44ae6e1839d1b79308618f831b0ac20f741ec8c2104c219b4401512386aa1aea888c6d50d7943f624a8e409f070a2c7c14fdf8686160c7ef9162a1f71b3c80a50f58c6e409a879c59d064143b61aa90ec9cd71b3c73543218d960c82877c5910aed18fe2d1863f0d813b5e1028ed71fd1438e1a381529f9f0d047e7422d86b608b286ec0c3239117162e29148a1b300ac1c7503b895a40ea11dc48b0475434e15e8429057542ee1a686aca16f0d2c0aa4f3f825e3cfa859ce95079d3cb60848f2ca1630c6c1764fcf86963f3a491c45b08c2248a778c0ff1de13ffe2858ffea15711f41f650a98966112a852c47b07dd428e0398f0c802b005400580a89ddf3cac2538eeea12b15042774e939d26424e25c8f26a1232c9c22a8b2ea0d30b9c2244219843215da54ac46108b62a527b1c63b034e146a109c4ef04263d8a832c4a51b21415626b8f0c9d273a4c25b91b0a04f0d643604c9f993e12ea7edc3411af70dbc6bd87929f4712943624d9186823aba5dfc367177d05460a8882083a30c9418d82bc826f3f6c0e88367026e3642761c4a51d5d3a4e2f08e930db23b0c7524e939d2612e47d14fcf869e2b7a081c00f051a040c0d64ec39d863a4a7d1c5eb06ea08cc37042b9851e0ae27cdc59f04651f5624687d49d27409c36c84b902ea409c36586d91f9e0d5c25c8147096e032c06383ff0b420f9c832848d0be209c46098fa31f36004423b8e93079d409e7e782731f9e0d5c25c86e10b3e0ffc24f91351ede0f543208fff808e3a527e7cfcf0db217c42fa8ea5096e032c83282771eca3e8a7fdcf8b07a13bc62088ef09f9f12e40c883750dc106461ff81909f7b04bc8cb4fbb8a12143415e4fa98a163a5276ac6590cc22e7216eced505b93e8e7278e649e573cac22e846314813cae5238455149d3a4e0ba80c11cca428c07f8e4f1d260af40e7860d1e553e6e0ba81691cca39847274f6f893e0f3a7b2c181030608027b0c46717393cbe84389089e57224442888889df3144c7d14ef1851a3dba15cc6311da503367ad842d057210aa006c00d0016033276fc35721293b0e0848e649c4f389c1b74ea380d23a3601f80849b670b3c7cf4d03807e3d020e7cd0303d207840e74d039a0607640f281ce9a0736cc0ef8d029ccb05940a24e4f820a03fc3f24e2b868205523b8c771173a118c5c74dbf867e0d0c4574d778916))) (q (q (ReplayFast.packedGroup 6 0x4e02e8011002600cc29885690d26187c05d83911cc619942228f3904260fb427785e90b8a00340b7827687230e4470083ab1bdd187e01985311ebd064e7058ddb1b66369a02ec0330a6215a4349819300ba17cc05d4529876637ba05dc0bb1a360eac69540bb87720ecc6f9405d8d2614c40c9861f00ba0ee40198e95093614c42b486910d2619f483e85e91c02333470a83d50f3e0ca43d390e51bbe43641c781df1f3d01760198e95093614c42b486910d2619f469a8c071a4a0ca43cf8d0f19f20174167907d0176177c1ea8d330f4e14a468282a703b20c343a781bc8c3f0fac1d183a720fa34aa1f5c39d074e346a0c9c0330a621a4c0c983eb00ae0e461c883a30c3d0fae0c980330a621a4c7a98def0756015c30f419387d6064c0198e950a6215a434886930cfa3d4c4068f4f1bb6382c6a680651b4e0b3c3d08f7914ca00c40ec8f9e8f43126c29885a120fa0f520c9c3eb0d26064c3d38a6483270fac3e883cd0d221a4c33e87a1043a3d4c4068f4f1bb6382c703806509f60a9c6d38193059e3a5a443c88711120bd444247d18d261f42532cc7f18fa1d4c6e147d19ea620346ed81d90f4e370a1f5ca6500660f141c887d11e820faa532c0331d2a126c298856900ae299214dc49b1af2390423d848108160a6c2bb832d064e0ba433d4a658bd20f523d3c2351eb5055e11a909c80af07fc7af403382ae066401980570ac2142c2ae850d09e21a4429886930cfa44ac13e827f047e08743d3839d0072310c8a88e0a8f4f37bc6fd82a703261d0c3a487990f063e7418687a71bad187e6f9839d1c01055e0cc803302ae158428585070a1a1a4429886930cfa1e7c731861f0cda461453283ab071e00e48728f9f1c2929966cf8dd7059e37cc1f9883f15091e9e16391848c3f066402b85610aba09f4610827e8a4f188c2678f76833300cc0ab85610a16141c28684f10d221a4c33e81990a4e187c69a8d050f3b00e420c82a722763e1a30fc6930d2213c4286850b0ac2055c01985070332346c293c3a7076636f46fd867d00560a9c0cb8f9f0e861d2416387990ffe187c2678def0f3e39ec6eb8f771b3d0b9e76681968333066469883b31bed066633e8199074e0ecc6f78dfb1b7a1e7c0158d9f1f3e0b1c1678e7b1bad06662c18d051a6a346c20c8c43007239d2019c5610a1614342988693006636dc1d9839d1afa341433681d92326349403a81d280672a7c0ab85610a16143427886910a621a4c5328583006637ec6de8d1703b2375c77f8f5d1a7e0b9c8c28d711a9237e46cf866d00b200c473181991bde1d0c21c85270f4e0e4a019ca9f02ae29942c185610a16143427886910a621a4c1d5839d14de2a843369185228a453c6da879f1f420f741ed8dd51a82357c6ca805d1ba600cc16782450a520e1c3ce81be95430e742788e631ba22a847054a658ac2142c283850d0a621a4c6fb8a65073a019c0e98e070cda398a54fca9f16e2015c2868693164a118422d8b97173e459c3368b4f05ee2dd2592cc6717492a7e5dc8b7100ae1584285855d0a1a13c434886930cfa09fc5ae8cff1d4e0c0417d8fb71e7a2c945ab8a9f16f93a9e2308ea69f6f2d8c54f8b8699ff2dc4285869119fe050c7db4cff8d261574283850b16e22d74230883f203d2d7634986910a1a1574285856100ae2dc413f909f164a09f46108dd506020bec0ec8b5d007a203467f4b5d8f662d0c336845716b9427e34986910a1a142c5dc84f10cfa3a9c34986910aba158402b8b7104fe09f4610850b0a1a44ac84f803d101a076467f509f8a163ede3d98fb6a03f02344f64fb788620c045ab4c21841e1584283850d1f420f6c610823c9f4f00e40cc4ea79b6e0ecc6828d3500720c040888ecd033137566de84191ba92ee602b85610aba2e2e10e827e96e31a4c2c04aa3858203c41a19106953f0a2c84f4a8f8e3644c2101c4a9203e3a620abc6930d2214342ae850b0ac2055c10191051b6e2a8c54f8457151d2a8e3368a871a360e9c6f7879f1cf6367c1678dd68407080c348850d02ae0b0434983b308323eda101c1570ac21574286839d0766080c547d1671531080e286855d00ae055c54782fb0406459c5bc42038d261a44286856102ae0b04336828b057a080c285850d228a34940338b8a951f459c5c941578d261a442ae850b0ac2015c2c08157151e2d2c53f8aa3086203c432982fb167e19b45ad84a90d8a208438d8e1a954715745478b530aba2a3c2b08a7f00ae2d2c17d8b3f0cda115c5ad4a8f8d261a44286855d0a16015c5518a8f17722dc268bc2a71b792dc621882f716e219b468b81431b6d345e21883b3028635f25dcc301151f15742b08057151e2ee468b86930cda0a9c6e8c50b0a1a36f489583b31cc634125dcc5610aba015c54786930b02055c32982f5150e19b454f84a91f4e3922551c55d0ac2015c5518a8f15322ee468bc2f5150d2ee63368457153d2a8e2ae805715452e2e01e808495472a8c1808b929547115c18082f7173619b45b8420386360c743cf880305d1055e02b85610aba14345d48aab02ae2ee48b3830116cd055e22b8bc50cda0bec5c5405780ae157434885070d26448c101850d02ae345c5e2866d17160bdc5b3916702e62ee42308aa29a2f116c0b98bc88407080c34986910a1a141c0ab80572246345c0b989ec9a2f) (ReplayFast.packedGroup 6 0x133c603802d075a23ec5fb84f30ae214843ec8f230cb60e545c0402d87be14740fc81d704e217ac7728bf7052e14847c787da805307ec0fc81d70d4e1a940c080530ca60e7c2658c8b00aa3c643a887570e120f846508377005a01fc1e083af070233141848297008a06c40cf802909dd06c6295817b205a06c466a84f10a2617e46688f230ae20f6c6694045808a305c06783dd18510c2678c87550f060b4435187d3061219f41b68cd90bea1b7a1f0c1d703f6322c78c87570e12194c1ef80291dca0a5c34387d2805307ec645805503ae08d460b802900fe033c06a8c29198a0f741f085428997014c1de839e875b1a9c35183ac873f07ec0fc8bf317c62f6c342839f0996133c5fd853909ef0e945f544cb83ae3bf43cc87d70eaa1ee416886850a4615542658f3a899f1a9c35185cb0b9a2fdc1d6c237238d0e7e0eb8efd0f321f5c29181f90d4e1a940c083df17ce13dc1cf8555075a2fac5f7838109de144c5fb85cd07b62fea029c1fb03f2014c2678bf3180614f41ef84d387622f9a267c4cf0a7a0ef466b44cf87be0ef40dec3b31941014e0fc805307be1322029c1f903f6014c6458be307523212029c1f903f6014c29b8cd718060ea465e405383f2014c0fd833106560ba42a181bd059e2f6c62c83a918a506f623e84810896075c28e81bd0f321f5c3aa878309ae07ec0fc86a70d4619dc33e84d3099e098c13585ab0a022fcc5fd8bf70a4313cc2e6855489a707e465a83bd17d5133e33b867d03ae14740de87550f0607ec0fc84d3099e09c428083a517e514060fc81d707520c341e082971dc9134e5ed83a918b1133e26784d317f60ea466944d38b6610e45c044cf88722c32266cb130cae2c321d0ccaf0742301a264c4c917ce0e9c64c44c9873a0ecc5f5442787620edc64e43eb874a0ec464c43df8d4e1a940c0837f0a3213ba1ecc5210a4632121e0ccb519420e845f9432986aa44420f7c067007e07bc042431188321404311429b8b663aa2120c3f9016a065a0fbc4a71d5d06ee1a685830475065e253848b17b9064e253823a82230d6424c8ff680bb1e4c018c71b1026004e3768e4880071a44349801303ae000c018805d03fa07dc6eb8de71b6a140420c914880bb1a4c0018031002601740fa83b31a1d038e1f585291a4901760fa8dd6806319f434986910026000c01881d70a6201746fd8df303fe31dc1f58d1b1b7a37bc015879f1f3e0b3c6cf405d8d26004c1d9839d00ba1e7c0ff8d2480bb004c07181fb00b9038e349869100260ecc0ff8d3480bb19f4349801308320ecc0eb805d054e04440ff8cf880bb1a4c00981ff1a0900c61f881ff0175000e0098693000600c402e80e30746065c3cf8192832f1d3c0fb8dda8327064c0fb8c930ea5064e1dc8d0f1e0a0ca2071c1f51bbd0176349800300ba1d3c0ff801280bb00c400180130d221a4c071805d0326332c63e83b903fa30120c9c6930d22000c01880e300ba004c0c983b903f60e3a0c9c0310ea61a4c348800301c6017400981fb1a090446167830d0efe04443cc84cc81c7385467183b90ea634d202ec693000600c43cf80e3059e004c0eb80330cfa0a9c281805d1d2a105c18681118f021dfc3fd87990a4d038e6d68c5f07721d4c67c405d804e3e7a018c00306fe00cc34885310d260c8c35286a719ca333427783b9074606040c1913d180e330463f8c951cc61e7c153866d18c20b3c465400386fe00cc2988693078a000c1ee805d00620cac19186a5066a1a9c61783db09de337c0c08183078608f463f8c9504c233741128245112500c602e80030f3e004c0eb86910a621a4c33e803119c6317c04583291926038c0ff8c0481c70b3c0148f9f18ee31f2045c04b00820512018c00301160ca4018408b80061d4c3cf8f0480bb0f14009869300ba07d46a1405d878a1a4c001879f1a7a30743488d53183e004c0eb867d03660b3c0188027009a3e7c6a0403187b21e7c01986910a623a541e183c1084e390474e801907b60a6a001c01303fe1a4c3488013078a075c02e8003032e00a401887470ea100c60018693078a065c014867d0d2200cc00981d703ea0174018808b058e3e7c1ef4031805200c402a805d1d2a3e2c025861f04820a9c2818f870e921d2c3ff870900fe033c071823f0376133c79b40e3874e064c6ba81650019022e0018693078a065c33e86910026075c0fa8031078201742988417099203c4014805502f631dc30f82a70a063e1c7cf87430e920b2416787830ffe0c4408886230686134c2fd836f0f22038c373808b0f09132620b80290d261a4402e801303ae19f4720824105521c1c26484cf0c46200437c86fe8e0f00a402a81d71eee06ec11f83a71b4e1c1c03f80cf0fa235d2383c02903ae1c1c3a3c7450dff3e1c1efc1fb0c3d09061d38d86832f0e9c6a64031874e376a001c6930d22017433e8033002607d41e281d70a6233ac6878d2518ee187c153850300621e840cb82c90e861d1c3a487990e1a1c8c3c187ff1f3a0c44001824106823e52001c3c31a6208946028c0707e233c40018cf300963a541ef8426800700c420e88df0222000c74c86ff01451f460b281b88f433adc783405d9a6a0e9c70540138d260174009804b008214c483e905d0e9f1d3c1d383b91c011d3e69583a31a49187e68283a71b8511168c981df21b5)) (q (ReplayFast.packedGroup 6 0x1376818902e89a70d647fa44cf8b5a3aa2265c48d068207da260c36720fd12f61ad859f0d7511ce1ad8fc4888f0a2c20d443d86a23f9a20dc63706b20afa1d6c6e501190e461af82e88707066c16043818c7a42121bfc8211026309a0d7c1fd035d047e32786a081c712bc22540d581aa047c25e80e306fe0e0c0a18e84823f0e041c1811f215107c624c84af098d047e0a080e386fe0e040f883af0722139426e83ad0aca038c0018f89087a047a1d6c37f070207c41d683af0bde038a1d7c3a7077a0ecc6f641f1875a07c420d85ef075d106e1bf838101c50ebe1c0837f08360c2e1ce83a51a2907c61c0837f03e213941d7839d0762111c68f41f1872207c408fc11f097907c626e84e507020ebc1ce83b11a3e1594690837f070607c42158473000611220f8c4dd09ca0e041d7839d0762347c2b2856908323cfc47581f10982241a0f8c1d70cfa0e041ce83b11a3e0dfc17a80031a4617e416880391a1207c418544c187020ebc1ce84dd09ca0ec468f85650ad210641c88929125a19f40b7886f094e075c20c8381073a0ec468f83ab075a13941bf8c7704de0c2c44f81bb0f3912f6491893b08ae24a2223cf8901c510f61c083831ea90ebe26e84e506fe0e0468883a51a2a15a41d681f518ee341c185837f09ba13941c08d11074a34542b481d70aca19f407180031f123464531843c87230dfc1c084c9075a0ebc1ce83a717ca0e4220dcd1107830ec468f43af875a0dfc1c084c9075e2fa41c843af875a0dfc1c084c920b20e461c1841a81ab0ebc1c0837f01aa0e4462b84c5073a32fa06ac3af07020dfc06a84c5073a33021c8c38106fe0e0c1e083910837130425e8484875f0e041bf8383075e0fc41c884c3097e035462b8484875b0eb41c0837f083510f616887a08837106c68883a31a25106e1d583e1873a34721d6c3b307590f7e14583571fd50f660be817f0ebd047e24d811e875f0f6426284c1075d0f661bf8df3193a326c1e0c4bf098639621ddc419083643a21d7c37f195a32bc25e8e58875b0e041bf83b905cf0e9c6f540398a0600e41738310873f190c7c14385869a160c24586ae86ef1a247cf432989320ca2184c53d0f7d07b6043898083d719a422441578d1a336208dc5cf1e69015612a90aa8093178c3538257235900a61ba86e28037006c02a80291f161322014c157023600a4024810903d506fe1848beb077232ca0abc11b005207b42b68157037d0c261d383a317dd06fe0148477037e3d6c1e885e707ad07b600d8055005207b478e84c883db11dc2408cc6837f11dc2d085f307a9046e0df801b00aa046c5f941bf803601541de84f680370154014803f003607ac78e81bf07d632d20dfc0550052006c78e803f03d60e741f58ca0803707b4031847d00aa0fa40f6806308fa006c02a86a70d4a06040df8377196a143418484ee86ef07b4032805518a6019c6428063184a0a5c014847d06560cc41ec816d03c20b3c174897b13f202d475c8a6b07de153c2e18a86837f0e940f6806300ca019c027805506ee322c62c8385047e14b416781bf0eaa0b140a18d8f18810e1662c8c8b18520cac23e816d0d4e0cc424083850bc6172429b82f319ae114c21e82d1145e27021c2c47d07dd0dde0f6806300aa11f428686f4861314bc1f741ed80523a32030c17b00c106c61db83a31969035606a83ab073a32ca06acc990746327202ac02900aa3a8c0d8405581aa01541de8ca103da00a423b8c3f0f4e0f520f6c3bd00aa0354650847d0702060423b86a7066e146460a8cd7009a322c0148f1d052e077c18441bd8ff21ff4374870d000a028a0d8c0d500aa00a45f98be71eb63c747c581b10a9a13cc27a85490a962fdc5ff85a10c7a2aa20d8c18101aa2f9c28c804d17c611f41c084770d4e0cdc60a8c0300523c7414b805517e60edc5f781b10fc61e0c34281e105a20c320d8c3df0a722fec0148f5b043a01545f983c317ee133c79a40d58762015401483b31d462fca02ac1810a1a014a026c6a70d4a0e0484a402983da00a2016c3b717dd00a6014802d00aa07ec64580d50cfa06c466b81bd009a0e7c1c2837718810e7e23b8271046e09bc11a8f8b07aa1a7434f84c518e10e16822869c86ef1f243e98cd5052e40b20d8c47d06ee060423b86a7066e06c4650837f182a046a0d8c1f9070a06c21bbc1f90a3206c63cf83c081ab07ec02a802d0052075c35386a5030203541ef8ca106ee06c41c084ef09e2144c28b819f19a233541cf84470ce50e7e645817b06561a8c19882eb19ae14ac1688f190d0617e43ac8b8d15a215f426a41b183f600b406a83df03f20f0206ac055005a07ec06a853d02370e9c65a40d5805a07ec64580550052075c23e832b06620bac66b82d11e321d543c1811b04d633642fa85e1198a334c3438b13138e091406a8c29182e05945ea411b83ae1a9435183ad19a206c43418cd919aa1b7c792811a83631a8c5c48b8d0b062b4466c826f0dbd01fe36e81730dbd015601681f903f62fca029c6a70d4a0e043b0402d83f200b426983a90d1a00b401481d7076a320c64c852300a63c643cc87d7077632741ed8ca70a4232942f683ac80a732643cf8caa808b0e0460a402d874a0f7c28e851906fe07e40eb86a7066e11f41958477066206041de8be317d605ec60a853905d6300c5fd868505a2) (ReplayFast.packedGroup 6 0x3c520fac0d5066506fe06a8ece837b03542c741b781aa16f20d8c0d51fd906be06a8e8683330354821419581aa41320a6c0d5208104fe06a821080ab0354758404f81aa13ba012c0d50049013636e808c809306f4311403980d23c3402d8450805b00fc0d7402b80863b82014cf1705da0732013c0390056009c01683eb077a0ec40148be6805b009c01580390d1a006c1de83a5076e00b46368beb1966079c1e18cb9009232ec28f85210fb21d140ca8f5d182100b61de804d009e0154016404f87b600a45fd404d8306013428883bd009e00a45fb404f8a3e0ef4346801b005200b45ef81e70a421f643a28195078a2f42014c6a30052015201cc02b0a8a006c19a83230662053401c8201005a04fc02783bd17be2ffc1d88be708520f0c1e282bb17ae2fdc5e8823d054a089452f413f877a2f8a027c01b06620c8c30682bd0a8a08040a6832b077a2f7c15383a5037e2fac3cf82e917b60b3c53b4039804e11dc01c85eb0bea013c138813f07aa055e01d8ee0827f009c01c847d2361013e01c80270bea00ac0a6801b064611f41958331084e0dd40208f410282050c174816d057605d436b813f05a6013a0a6c01b03ce0784632406789562a2201cc02b004e00e40a08066827f1a9423b86a30902192432585150859019e03381e7027e3144346814d028630ea0a6c6a309f20a947b4874906da1e0c36f830d0d1e06c209fc06703ce04fc0a681431865053634686a309f20a947b4874906da1e0c36f830d0d1e0b4462e413f8d1a1a8c16787cd0ea21d541db87450f0613e4187836d0dc604fc21483fd187904fe3518029084d019e00d83230662019c15d8429076231a2033c01b18ca019c0a08c4c80cf148c0f0801b0d4a1a8c1d88c690852145461b86490e561a3c21d8c7a8073050401580270d4600a401c8143076e332462a8dc91879014e13180848057009c09f85f1005607fc2b6869500a6050c1694053827e009c2f8802b03fe15b434a84770902014c28580411d6a3a52029c331027e009c2f8802b03fe15b4349832b0d2a014c175801b06460af435384770d461204215814d16a629ec59d80670af2141c0ab819905f62d120ccc6db16a20fcc2528fc904ca2c02033c4770d46019a0a6c33106560bac00d8323057a13940cc8419191e0534670419986620cac1758c83029a32aa033c029079d014e0ff84770a6a3d740db9072805704fc01385f100360c8c23b86a3066212040298bdf00ce15b40cc869518060af45ff82a7037e14d40db856917ee142c2158be7083200ac5ab41bf9806006c5ef832b06622f8c175814d83b2414a033c5f100361a9419186a3066207d40338bff06223e2415d853308521322033c0d517c6006c5ef86a70d4a0c8c19583310c1a1a2c15382bd029a300c349853100ce2384277850b0991053606a865305a20bac465814d1681019e19583310f3e0ba40334053804e1a8c0df813f004e17c4351807f0be214cc7c4837703ea1a9c352847d08ee1204349856100a630ac0088e9d086a11341c98e95027a10ba1c9c3b3195232ac3e78c8286ef0ee42f883771f021a8c0dfc029037d0dde351802907663272188c6950c710b4e00d82d318f20aa461b42d3854e31120d8c2d31921055e2f285aa829b156c7a640678d26019a09fc027029a2fcc09f83b91989053600d8c75004e0c8c198813f198a0dd40a181410576310401a82a502ae305c0d88055029a0c4202ac1f31a7e0152188cc59003631d419586a306620ba464581d9059e2d0c59c88510d163e7a0abc01b18ea0a9462c832b0d460cc404b8f5d05d2322c1678b4316722a3c639413f8d4600a62fa84c5005100b61de802c80ab01546094039876e321a015c5f90a061a041888b551002157437c8b530b063e9a013c02b19b2009c1de8c06805700ac09f801b18fe009c60381e506460cc40ab8ce906ee339415e869b054e17e447087d300720e9c64a8caf1982142c0264377804e301c284837700a60e4a1bbc15719d2009c603802b027e006c63f8183192a1f4c15283b3189210a465741578056000c033413f8cfa055c033868719d100ae0138c07075233641d08183027e3304026801b18fe00ac0f282c706ee339428a83b5195d0eee245885087530e840c1813f198201340138c070a160ecc657413f81aa0e840c186a70d4a0ea466c8535027e13ba1d4c0270752301a1d0c027180e0cac19882eb05d21e7c1c9c3a7198104fe013850b0741019e3528fee809f29dc53c82fd1501009e00d8c7f0a9615240338c95004e07fc66c85230d1a0e941d88cc1195e0f6c1e18cdf19ba04fc290402780ce32542a48027009e01a40328cc118c214b43de87570f5210e41c940278a92006c63f83230d460cc4013808480cf152400d8c7f06461a8c198806703e636c4013cf4f004e00f46578c49057614145fa82a50e962a0c3a683bb070d152600d8c7f03ae406c0ec8c951eba019c0db8f4f0a9104fe3ec87d70e8a1e6427c87cd189204fc630454b999a152c1d58cae8a9733342a581ff00820e8c7a98cc08a970edc66c454988ee0f5a295c341091a389a294c3f91d5d149e35186d304120ce228ec32d063e0aea0ccc56d0a6206642b445198e021812280c3f909ef123414d44f5894a3fa2279c3f9053513c60f481e71a09139600d8c69083231e218cc3192019))))) (q (q (q (q (ReplayFast.packedGroup 6 0x121417284df0022192c1e18e9508421ae2325c4bf00a241b41b181db096e1a8c27380190c963c341f48d631a01192e26f801100b63a52172c4bf00a2076c172890f11362454310c3f9094a40f2172c051097e076c351906d0c42398419d82e506c60dbc3c9871b0c9609fc326864f0282336a327c3f906de1e5437e8183030a060410085450baa16b48ce464da07e22aa325c05103b609ea310c05103b60d8c2a3c36904f50b960ed836300a212fc1728367100240ca172c4bf010e1ef4028836320da1a8c26f80111cc21ad4172805b126e1f343bd88f286c7014444f40cf88c2240a028c6a306aa0dc41ba8e61041201441348625183901461b1837106ea1a8c1aa8e61093e1af4876887109be004413c8051028605040ff88630e1a033c2a38e6b1d2a3afc1f886210c9e225432587d48c43027c44c45c1988e0a9463e454790c6170423f848309be13b43268e851d9218842a380d11995033e2e0818118121bfc3254051a1da09e41b185c106aa1afc2bc849f0d7a01440698f650786139c26f80110046159433e8e6b0c6e1a4408687d3019e0ecc61147d3830606046078c1b0dfe1f4a44fc4bf02e9222e2468e2890e312fc0c2818706ea0d541b8854904ea149c445486f86e2082473046f98df2233417d88ca90c7061c0c08f428deb126438444bf98ce05c425f86d50da2203427384ed10c6245c43487f110de3e94413873f1ca6043c43886750dea3c0c232890290df060c0c386530cb2195c473886f1211218e0b886d109d6139c43188798b92170475e48718306061c76e486382e220341a0836f0f221e4c718871b10c6194c43884e510f121c67188fd305fa13940c1818710e2219c437c12f06ca0bca431cfa50d8a11ac0aa9035012e217c2d48c6a901b04443a346398306061431c4363828e1a8c1b148018d9a1fee48788f3010e0bd446c47f98b5208f23f8c8b9108224548bf88688fdf0fc41f647e58c92253a3f1c7bf1199186e0c1835306ea0dc464a8c931cc1135630d861109a91f6e0c3818106ae0aea3dfc74f0c9223643df88e28f9310ec7d247bf86820dbc3c9871b102646e422d88d28e9f19243df874f11b2238423188ce8e9f1efc181874e8f7f060c3df87c91266238c22a894305ea1a2447f47c98f92233c1a0805d06dd1f360c1818719111f26677818305ea23a4344845b123d1efe324894f11b233bc492477f8c1a1efa3a7c95b11c233bc49746498fb61dfc3e6864912b60c0c47146498926137c276864906820dbc42887930e9e1c6c3e4477f8fb61f340c1877f06363ef43eb895b05fa23fa3edc17103061f343a386890302459c3ed83570fae24cc45790c510b11f6e1a0818703020aec3ac80f110fa24cc47f84911a1a054a3ecc3570eb11f3e0c381811e8d1f363e687cf0e8e1f5e0c087d18fa2183455147d1892621423e7c1810e8e459c1a08183030e250c49984a9092205c443e87cf0fa21f5c18d835705d222bc087815f0e761c6c81a88588faf1d1c1a0818703020aec0788153224e1cb23e8c943095623fa3e7c4a90306061c0c086530cc223fc17782eb021e0c6c0af82bb0e7603c48b447cd89ce13b433987cd0f9e24fc254895b0306061c17782eb021e0c6c1b3877f10f223843d8815e8f9f13b427386730306061c18182ef05d6043c18d83670efe218c4698fd31c66394a3e6c7cd12b624fc47e866104051f3617e88ff11da195c10147618ec2256a3e4ce1b0f7f03c487e47bd867a0cfc44a47a9840a16cc65147a1813e053a3cec02700b51e663c9871b207d1e0e1a6858307e608ea3c0c10f0e191dfe0c38181057604243f847618cb223fa3acc187030243ac15e47578d8e173c25d474f8e9e256c471861712651d3e3a788cf0c2623823a7c6150c3a24ba1b1c36306aa3982383c4b10e0d1d1e0b987470d0a1d3c48d817110fa0cf43aac36f09ca1e423a7c7450e9d1d4638d881308f91d3e0b888690e9b1394264474b8dae3a423a3c68511c605cc466874586821d0e249872ba19631cc04b8c6b0af21552386c183030e0e42384c4b117f91c1e36b8bfc838b004400f8c6f015101f603e81c48dff302c1528c0c8df30bdc18088e68deb3cbc47346e9a332240a344c12f08651a163668c668d0721f41b488c88c9f060c0c0864f054a312c1678c628c9f30e41678c308c97218c05a88b28c7f1b9473e463986ca0982312c09f1101188604f88ac8c3f190c7b845fb83823a6a2f9c9eb0cb2270a2f7c30b1a21179e24787628bc738dc84c4217842e43ba2e6c6a300b516f62848e8082671044099844c85430a845c2458f894e42622adc09f220640fa2aac343214d153624f863f0d46051c25b8e8f08160fb41f4854d0a421084360454d87da0fa429090228a971c6c4098e1b1cae1ab22a4c08d109914b64478f088a4714bc6ae45218aea14e4027451f9d761094327450381ae38840aa44f9877e0832277ce1b0fde31ca272c4ad084d1326396881108fb31cc613842b812e15e463544279c6a38c47be86c7083302ac1f5c5ad1d79035606a8ede8427035410943a981aa393a1d0c0d50c490e4e06a862082630354098437781aa2dfa199c0d519610cae06a906e864703548df41c981aa0722188c0d522110c3e06a8f38861b03548c640c981aa0322169c0d50fc90a9e06a8ff8817f035405f421181aa) (ReplayFast.packedGroup 6 0x41dc48d4021807205dc1ba802102e61522010c02102ee09bc1ba836d09d6139c01c85c902ca186c0b4848b05e60b441678ef302de071443b42f3907a22dc27988f882ef059401c802302ee239c47f88b711f23a64324879111e638c427a4177804600e40bb86e30a920bcc1b18859119214044ab436389160d0c028885106de18343c88e31094a3e8c7fe8ec30d8e194c2e7869b12a90bce01c8169122a210445c8245891613ca0bbc023007219240b887f082d3059401080231236232447f826f0c3606d4448416582d205940c18187223105a6010837506e20dcc137870d030605040c0813d0fb6009c7308c190b8222120b2c17109d6139c43c8039804209cc01c88b904e6008c48d884102ca21a40ba8d0b1c6a13220b2c2730046246c2d0816510421c6c4098c731c36392404b80f10c1a1f3c46690f70dd105960b28171121d05961ff84b709be060c0088187094a1b1c36285ad0ca640dc0b4816505e6239c7688909236a113423a90b28073008c01c81770c92253c10fc4a5068212341fa8eae82ef3a643c988130e36008c0108c731c363924613809701e218342bc87cf21ee1d3a01cc0210b960874011817710b220ac41a8e990f221e4c71888130c922134252848b1f4635dc36385550a4a13ec2fc85b50fb9008601184eb09ce137c0c184ed007200841b1837506e20dcc3e987d510b220cc4168835069a087c7308c950a76091441e87812111087e41980110302007c63e80a9183a1d6410f88388fab0d8c1b9837106ea008c008801f0faa1f5c73080a920f230723ebc893119213ac26f8183192a08940ec888304ea16ac84b88c68fab00e427684df09d6139c010836306ea0dc41b987d3016a1f540138e608fab217c008801f0152027c60e47d3985a30bc73043638072008c0ba864910d2210448d889b0bb622e201cc03906c61d860a380230022007c42c891b115e0dd41b883731cc202a404f8c1e86c700e40678011003e02a426f816f04f6226c600857907fe43dc74a83d2819f05bc420403980460db46df827704f6033c01c836f0f2238c40c18187094a1f4c7d186c702d2059432985ad05e60d8c81587608fa70dbc3c88e3108ef129436385ad1b8d0d8e1b787911c623e8c3c98813091635dc2aa8ec30d0215e41f885f70ac60fd442b40cf804619243f2884d21aa229201cc4b90022007c0548f2706ea09ec2fa85eb0bc241b401187d3019e00e442c40cf80460dd413d85e10bd617d43e98363019e43dc422436380460dd413d85e10bd617d43e9906d0073139c26f83d507a643dc680847700720d8c3a747d3896e41b427384df108240dc1ea83d31a0205a423b80391cc20d8c1ae462587f206ea293ce350b1d12fe44086250b0635420e2c18310ce217425f8860819f0d0c1b7879310263e5c3eb883880a3122c2aa402380a2008c1b88841019e215c0e283670a4d0716028802306e221040c1882d0682071441e836f0f22132e71a8e311ca63f8c7d241c580a2008c1b88841019e0bf442b40cf80460dc402884cb0389008e02880cf0d46060c0c381810fa621041ba826906aa09bc41a8e61106611e4102834b0d7a1f5441c80230c6a215c17c883d05d204f42e04023907200440118181108a04348cc80fb0e5a402c61a47d580a2132c3218857108a319c231884c8fa701440c1818706da071443184cb027a215c174852785fa20f20e2c8410306061c41c82f5060620f442b8c890fa5033e028882f038a149c42080cf101a1f52067c051105e071429386a3019e41b40ba827d06d23982293c6a306ea21ba067c1c500a220bc0c28187019e0dc429340cf838a014441786a3108241b473080cf02e90716028882f06e60d6442083011071033e1b48277019e1f5436581c48fab0c1c42b454786d2151a3bac4091e061dd422541eb881212cc1ca81ea8fa71d1c0ba42e39cf641a216fc2e305be0ce2373c0df00b21b9a286c05901121fd2016c02d1ef214340c08e630a6615a42b5919b042517fe3c685fe8f9b14cc02d90a28f7b1f843fe41e381be078a3bdc66705260bb234bc49d0c6a1b2c19085970b161af434b831d0aae3b4c027476988163a3a001c69b00061a8237fc52f0a1a07ec6ad46f98cda473a185c3a706151ade37c8886826f097c09b44cb86b2132a099c4b502651ad61af8e9a873f0d641cf45058a0a3e9a0b1c4ad02c507d619381f4805b1434016464f8b2a422a112c01b18fd087e112821e815f0d2c057453b848a2342195c365065504de29d813684270c3c109433584aa2302189c3130ed10a9e27382a683eb0cd40fa464b89661d6a2a3c6a31219132e0c38181200512fe2d981b51bc90f0e1a084a709960dbc0688e3885cb1234832416b81f635ea067c18503020d6c2cf823c80a312fc351805106b6033c730906d06ea31ba067c37100a20d6c0c281810ff2227c0b4836909d6139c1b3816b0a8e17241e187ef00a20d6c25f80970c96127c2d482e51d5609f47b2807901ba1c643ca8605019d192e25f86e50389151e028835b030a06042cf823d236207121e1c4bf0ff50146008801f015201421b1ce93010d0b9635f86c10d2a1b92028c4bf0d46127c028906d06c612dc0ed848505ca446c1e186b704f6008c2768cdb222604f42188414878706140c3854706710b9624f8363096e12fc028906d0d46)) (q (ReplayFast.packedGroup 6 0x3b8a35bc42706fa0dec82387930c0a109c252848d06fa0dec82387c309760fd442145218c7a10f2238c427091a0df41bd84a508e112fe0f186990aba063402742938526417a0a6d19b190218dc0a686690d3511fe3348665009d109e213847f12220d043a084bf0922249c1b787911c6a38c4362852110ea394c35b843b12711ade2048d648a43109c23f891106820dbc3c88e310a42230c88990c90d6e24e2290c4270a42252c25f8491124e124c4a890f3129211fc48886351cbe229c3a091711fd112fe213847f122212fc3a0c427095a12a443a89390e82213a0dbc6a3028e16041ff81db093e167424283cf081e104402381b1036d1d06213847f1222021c46d814706820dbc3c9871b23321e7449346e9812e076a290c4270a42213a25fc341097d1486213847f1222021c18188da886704bc2198f3f21421dd223fc427109e109c29089270dd2124c4a886a30e8224e42e6847f0c711d062138521124e1ba424989511cd6117c4a546e9884e0dec1be86e90f0e1cb4238874102de21d468590351186099445346e9884e12b43bf4521884e1244290872d23321ba2290c4270a421dfa3dfc60d1fcd182e207860a8f031694360477f82de21d231cc49b0c711ba637488da8a430df41bd85208417020c105808100491a5e8b186970f211d86230886c8eb30fc4771475782de1b8a38bc71710d91d3e1cb90a88e8f251422e895c8e2f118c43d470d8e1a250423189208e1b117422a893089bf0df41bd8faf09bd1ba6043884e8d6f3b4447a46978996070413f46839d1e10340cc46558dc6023223ec06920aa1142213c1730d0611f448c847d084e1a1448e44278caa11f448584a9084d1a0e0b9865508fa117c485465588fa05cc24b84af06fa0dec0138639120a05c4248886b095a1ddc23888270e82403420c8f7c8c9b204c38d8e1b0efe392223ecc6706e619340b8847d08ca21b2326c4b10986009c31c837308fa05c422f88728c9312bc78146399ed610240a581490c3604b41cb8fcc8c37059482b80248b93190c72f41858c4e0612201c403092e167436881db1ede1ae42e0c0470f95137e3e484de8b231264383454d8da23a422a4c027090911f60b8847d06e621ea23ec6050f26204c38d879118ce1b3423e84e510fd14ee41d88b5016a2192290c4ad0f0d13b61be837b09523ebc76844bf86fa0dec25f44eb8516445a273c5ad01963c2a26fc37d06f611c43a0815e89bb184c42840d186fa0dec23887410e6e05840688154897f4234238442786fa0dec249878709910ed625a8fcc87530d44765416d8516059c0c18f7e817f02fc0b643a1810e27b20efcd2f03be37821b9c4ad06e50e4e213879086ef0ff476343738682109c7c9423b869e08ea1b1c591009d0cce2ea881d20190cae0378e9c864707448cb40e581ca2d845d9861d17950c461a1848b0d0e1a2c7d88fa2861f397c371430d8f2e1e3c3c88e31094a122c3ab8050861312c41fe83e685e70fe481e42d388ea0f52008c0110d2d0b46008854c859f0044290425980220c22109c0110425089600883a883ef00441d041e380220e4a022c011008904c6008813083b300441bb41c980220cca0e2c011065506fe0088322837b00440e441b780220c420d8c011061d06be008830c81930044064419980220b4a05fc011017d065600881be830f00440de4185802206da0c1c01103610606008906082cb00440d7414d80220662067c011032902a6008814c80ab004402a404f8022013a012c011004901f624f8654806b107401a81e280a70cf47614039a05e137470883b51a55008e24985548043037c017850c803f1c5c269401983b23782008c183030a0084008826d04ce00642e18023003e21a4420889b07fe00e412c888d239500e601188690c723b8c47384ab1211008e0c1818506d2467200fc16500330084008826d0046246c3f28021002209b4011891b04ce22bc8b187911c62060c0c284a50d8e16b400c888d04c2032c43e40198042004413680231236099c45791630f2238c425286c70b5a08fc1b282590d0623fc255910b12850046010802309ce137c0c180110032060401c84b9003e21644ab80a920da033c13188910dc6014c2b4807c819f246c11f8dbf019e21f43418183030a12941b78791019638c47f98260819f22bc6df83f903ee458c2448791126638d47188e1d0f3a3e9421d89428153007c011802104ca22bc1b6803912ae21641fc876110fa129c81e401f807200840c1818502ca033c0e2801f108220b41b88265111a20cc4088384803f033c01c84b902ea00e40b281c5030e008c01084eb09be060c00880190302007c1ba82650b5602a425f808508890716067803902ca00840c1818510aa245443b837104ca2234396864c819f059406781c502de24520e2c03902ca0fe40c3816f00420da40a380230072059424584b903061b8c44484a509761f0c0e28e61044a076464a41c584fe008c1ab90390fc5061e010826304d2226c0bbc4a50c4905a62c18e3c82cb008c0c088c50fa21efa01cc02302ca0dd4371816506ea008c01c87e5123500e61ba802300720dd401186df0fb21d1a0b2c54902ca05dc0108263004605cc0b441778a9205cc010816504c6060c0c38181088a05040a18edd0fb61ada0b4c6491111059601181730073192444d89151082) (ReplayFast.packedGroup 6 0x397c12189cd0dca31c41a090f513ae05ac4d942d5800e25b425b837b13c612341a58243139a458c76182d50f210dee01080110da62734246800712da0dec4c9837f8b3e12dc35181471cbe076c1ff8f6f0a2a10940538e9486f7076c04b83c7216d008600884b9000e25b43ab89e7069e004424684b9000e25b425b847107fe38c436386c50b5a194c1f68d01018e090c4e686e11d3a407442840118022008463789e680430044003896d06f6278c01089a50486273486489c105f6098c4bf402189ea20847188813184e15e4010437b802216841a7800712da12dc23883ff1c621b1c2d68d010bee0a2619583ec8023090c4e689930512279c351834b091a001c4b68147093e00444f191631d861e441f88e31096e3fa4363848509ce2692008c243139a264c14489e722520d644d9837b1c621b143298fdb01f6275c00884de8513001c4b684b70512278c1c281bb10220b561f88e311fd226940658ff307d90a26003896d096e0d2c23883ff1c621b1c2d68d0107da090c4e680510af2092619585f68487001c0b7896c80430d3c245872d0f82204463984bb1c92025c1f886ed1d42275a003c021134a001c4f1900f10521c0412186051399090e12189e70042269400389e3201e208438d8249051226cc8cc89d71cd6279463786d508ce2782144c24313ce092463785a90daa1b3c11983ba84872124124821d000e278c01089a501c316cc844900f10421c6c413873f1efa02e405b8001069e124c70d815501be00bc7bd400780020b544e6824901c2279c7ea89e1004226942568849091a0d047ed836f0f221e4c71a8e310e36394c7be86c702aa037c05c80b7048600bc16c800681c300844d284ad10920b544e68e991eae0d0c3c887931c6a38c47298f7d0d8a1b1c05c8525048616d416c875f01c217f40008e49184e0e4c27d828885ab09cc124c021134a12b44c982050492273419f91630f2238d4718878505b2394c7be86c701c202ac05c80b70b5a00048b187930e360cfc4248ebd13c23f6c2468f3302aa1c9c05086ea849300844d28993040a12b41bf89e3201e16cc41290890ee609240d9810f13c626941a58ed705020b541c889c089ab1e141408cf686ff0dfc87689e686ff264c01089a509aa278c2c1837f201d0b6671a8e3105b21e1226ac993069a00844d2820508e238d4718878505b20a044e0835f19ed11c63968811099231cc6138e4913c2025c2bc86ed21ee275a213c35105163d4400943bb93c2279423189d686fb0a2c54e437b8e5a466418189d721e62792010c37b13660d1c01089e106fa1d544e6439380020d1c1b787930e36124c428855518e6386c2b880890eba13521bec02102e62782010c37b13660d1c11f8849091a0df44e6836f0f221e4c71a871b1ca63df40108e2a86fb0dec4d9837d13ce09944c9849f072627944d98269060a25fa1c9c355068e1b3c73590fb04d21af44eb857912fe183407d919903161ccc398876b0ef240a4114437d86fa27347ed82a907750df611f884904ca264c1be826d13c50c361868e9886f712b41bd8993084e27840b989cd0726458a213c37b132608fc424842713c60df44f3847109bf119c4f24471893e11c425c81590d9e05d2238c7bb13ae134c23189e486fb0004246834b070a160c408881918b638d471280a11ca63df41be8152884f056425c826d02e90dee11f884904ca27341a0836f0f221e4c71a871b1ca63df41bd802109ca27821bec0df0a19008600080211c3d0dee6398e2b13ce12442e489d681a3000430a80591cba43a440c80df01ee389408e8c731e021c9a009c73b10423e947298653021e35a2003cd931e6500160a3805a8003109c2468007000a00041be837b094a411c23888210e761f0c25d86b7002614ec2e78681201a137c7be8e531f4a043c329870d12823ff4477811d06be0e7c176872911aa0a0438883470f1a034412180bc8e1b0df41bd8427208e2084340873b201a129424687c309763df435fc0ab0b5a1d62340c0130d6e109c0b786808b9f1adc2e7816f0d7d173e0098427094a12341be837b208e1f0c25d83f10eee206439d8821201a3df47d285ad01563b8c26f87470b9e250235fc013084e1a06233887a8b9f1a04724453b80261adc21384a5091a0df41bd90470f8612ec1f8873b10421c340b7871709db40347be85ad0e81004e27686b7084e1294246837d06f6411c3e184bb02de004c3b080d108c2211a009c6b7002605bc367842706fa0dec25290470e7620841a3834b0d8a194c34d863710ca225c7be82650a75004e1bd837d084e123425287771032004c61384ed0d7d004e2768427094a12341be837b0eee2064009860d1c92173c35fc4611269173e2bc86b70d9e0d5435f40138af21adc00986cf2245004e27686b70b9e004c36c80028b9f109c252848d06fa0dec82387c3097620842e786c680270dec1be8427091a12943bb881908e21cdc4958959069e004a276c6b7084e1294246837d06f6411c3e184bb07e21ddc40c84710e6e39ac2768155012e1dd435785791d411dd63bf877510fd1dfe0b786b68eeb109c24684a506fa0dec82387c30976034442d44ed8d6e39ac213848d06fa0dec252904710420cec1a3834f06961b1447288b10ca6459c64b83810c7a3a7c7c1819b0d36240436c84ed1f02372c4a247418156))) (q (q (ReplayFast.packedGroup 6 0x29428a83c50c5a10940a4834106de1e443ca86fd08321714153804e8833139434043c586820dbc3c887930e4e1c6c7334055848a2e6c1e28b9d02e2001c16a8245146e45fc58c805515ae027c1fb854f0c061064199405587fa12c424c86a31cbe16a463583cf0b8a029c052842f084a01540a482a6885f16a463580a709320ff41e787cb1cbd0f1616a868504890e6600b8f0c85cb05c4122c17505ca0b54122800717320dfc5748e2908d60e620decebb03790e6616a859d093e0ffc5ec84b7079e011c77090370b5a3562122c2e505aa09142ce849f17b2025c295424585ca0b5400384a5048a31bc3658f6085cb001c1728bbd17320b54351808716b20cf429d8ae9013e0eb4714836f090e11ac24887910f2605ac5d68e310e362ca431a86c50d8e053c32985ad01e2085c2c7842f0862292c23d840d08160e241c5903b009e17241cc83c521ba009214fc767067a081414f8be08a772e640438b59067a0d6c1d6836f0f261c6c2d491991d562eb2172c00705ca087c5cd42e5800e0fe4172853a8b1f051c06584b719b61a743e683ee8aff0fe4172453b85aa001c252848d207a12ec56b87c306b61c6c63785a91cbe1b947558637171e46645a34527866a098227bc0ab177d13a608e82c5001113362d28593009d0eee252816a85ab0eec08d82d502e62e7a16ac11b05aa2bbc1dd84e922c50eee08d82d5000e2f0426683bb04da2bbc81f872d1c6a2cbc2c784f68777046c5e08007099a0b541dd84f782de294216ac2d502e613da26fc4ad09bd13de08d8b9f05aa0d041b784e98f2205c42728a5085ab0b5413984cd823613345cf44df8682178a266c11b1782087c00342d5899a099416a44cd82362f040038bc507f20b945cf42d582362f0408d8bc5000e0fe427b8b2e8237046c0b982d4877f136c27443938a2a3bea16ac11b0e8a05c43a68a3682370b541b6811a85ab0e4c003808716b2046c24983bf1d3233bc2aa8793175a15e416a43bf8726195400343938236001c16bc48b06860fd476141778b4e191a08dc11b02ee09b400382d7177a09944a942d7800e09940b783f505ad0e461df871085af122c252839109761f043e18e351c621c6c409908118e6386c6138e4911422bac04c809d0afe15ec67e8f7d1ca640342fc85250162037c0f4c6f30e2105de08d81e905ae2e640038b9b072605dc56b43939732001c5cd83f9173a122c1c98b471cba20643c7913687272e743b8848b06ae042425284bb0f821f0c71888131f5639243df8b6c83d3046c0f482d7a21e05d20f4cb99000e2e6c1fc848b0dc6129425d87c3102639240cbc60d0005046e08d81e9032d0b5638d824787fe423c75041e9800e07a4594816f149609cc2ed8ae883d3001c0b78273094a07a40da8ab483d3122c1fa84bb207a1f042938a0c832f001c58c8b99032e28dc2c7873b0e3607a481f8ad683d3001c58c8b99032e28dc2c7873b10261c6c08d85a1069e31cc72486ed012e43dc5c741978236001c0cb8b99173a12dc252846303d22e3a0cbcb99094a065c122cad7036b0fd481e41979732129425b81e9171e33bc5a3819702db0d5c0a3828b024e0d9c5df910d044a05b20cbcb9916320ffc5b68271032e2a2c8a181b507ea377a0f4c34f09360fd42dc419796da0ffc58c82711516450c0da8b99094a0ffc25b848b0be2178481b80ab07ea12ec6ee87c503d2462a08dc0070a7605bc08d804d048a091c24583f922fe33f41c984cd06a6065a123c4671785065e1fc848b094e090425d87c3102642e416a411b82de001c122811b165245fc5de411b800e05bc12284ad0cfa122c08d84df07260d34595893d016a163c1028fc10e761cf4723875f10261dcc2db85b50bfa1abc123858505ae198a08dc16f000e091410e811b084e065c5958b5b0b631ec42c74197891612b41fc917f09762c0c81c87c282370d3c24584ad032e2cac49e8b81016a163c7e0873b1c6a1cfc32f865d10261f044138e49184e12ec36384fb023615c43734197891612b41fc917f03263aa40cb8cfd097622f4586857f0af616c4056865d0f820b6438e87168e634264788903e8cb307a47f8453b800e2e64245853a899b2cb432c84cc8e07129c381858e848b091452547298ac61a62393c4e514811c8635b87908cc7198c3dc870c8dcf1f8438b400180021b9a286c0010a1913be00084ee8013000400446f780021bda38bc0010f111c4600087ac8e1b00043c546f380021bca375c0010dd51ade2728a0c8d0328645278a4d0b661c8230acc6b1fca3a2a2e7cc6b0b9e3a2a301ce5b1ef9173e0068fe48b933c2c20680c88b73122c25d8ea90f861f142d688130e3240dc35780ab0af2201c06c453b963213cc5cd44e78ac63a7a26fc4df07f22baa26fcab505362baa238cf350f7a188a1e3c001069a122c25d8ea90f821f0c71888131f4a42ec35785f90a4a13ec2be85b887870f0c29543bb894e2f141798aee848b294450c824514990e4e25382410c4a2ad216ac2d516590e46506862514990dee68580b5040a3f043298a9685ab39cc58142d18e3638ac04b8021893e397c2d484850c06446c212851500233a540078414800f0044003896d094a0082121c64306b21e6c0cc82d082d738b47f4402182e22782008c01113c2001c0b8896c80230dec01080110972127c16a89930b52) (ReplayFast.packedGroup 6 0xfc88d80950245006600c81e103ce36d2228c48d0d421834139826f0797077c16fc3f5094a0b7c0d384bb016a1f0c5fc8a74803300646e7438d82de0012187c16f1e4d0b7e1fa848d0d02069a12cc4b30c723b8c1f484d91d8a01a422882cf0796021211ec26f000907ae7418ed9089d047e405811e834b1a6c34f85090349069e4fb829b140101ae33c806b072e113a0d2c4b30d3e11241ca8568827f0dd40024135826a04fc16f418787f22a620bbc9d3137a0be44d74151877a0ec4689400582a2001425c825882a305440bb87de82a306940a88187061e00120a8c18702ee31bc0a889a1139627444ea8031869e00c427a415189720fd40ba848d000a12e40a8823d099e193a0c3c187034b12e488e4031806220820c3c71d000a12e40c38f9b02121b8487f919b03d5061e002871d0972061c370859f07fe076c72f8f6f014e1f2a0c3ce931de2466c0c38041034a0e3409484d7034d11fe24e861e84b739a412d909a876b11d41e7438d8966084c0d8839500a50c3e880919b061e19a4109430f8d361a7c31d85570425069623d84b307fe061c74a87cb0b76166a0c3d19b0966061c2df83950bea0f9a0bbc4b902ea444c25c800504b205dc6b58005097205d40d2830f1de204a433481a7a3360ed40c381a70c760e340e881ae861f069425c800502ea04a47788635089e16845ec8397014e1c9a11ec30f08fe18ec11e41a582ee12e400282591ad612e40d2817482a33bb42078129089e18d48ab86e30d361a7c31d85330b2a013c32783db02a242ca1dac5c504250aee2f285570c5905de00284b902ee096624d840902ea051c25a9049081204240948eed1d0a35e412c83b483d707ac1094177897205d40bb8005068216841ff90cb091a38ac70f809701e20f4c7c5915c82ef444c0d2834106de12e43728c6f0682123400287911c62146c15d81771029146e2bf834108c601745e642bb85760fe476142bb96f23ff45db41a586820dbc3c9871b1c3e03c42468e2b012e00148cd81290b8a1654725915c82ef030406383571de2089401281a5014e439c15d915d051e16a40bb44bd8b5a4702239d1b508a719a42dc444d87160f2e05383d2841f0a742b188d6833b083c2a34005897200140ba405387fe0f9a002c00500a503be23389d280a703bc6b580ef091a014a077c4b3033a03ba0e6c59f064103be25c8175079603bc0e68453089a16b425286c708c226c447b89de88a703bc1e5848d089a16b41fa8ea8889b0ffc2d084b307da193c2fb80c70aba11fc22641cd84ce12cc239822d097a11d43138213036219a42ab83950a86114c0388271027207321e5cea5000a12e40ba80ef0d960f2c1cb844d0ca6146c25284611362277c47b86c48a3703bc1e58397089a194c2468517894a0fd464f444d8b4204a47e586350e4e029c5ec43e59c5a1b121e5c3ff0bc234020cfc4b3033b009c31c40ef81de12e40ba8005804e0012077c0ef1ad612e40ba819d18de03bc0cf83f3064f26dc4ed8cef13e1067e0779113091a04ce2308132833b12e40ba812909721bd2099c9db0536268a077c6b7026603bc227405387ea1f7c233846100a62d52099c4b902ea0e5c0cf8727026603be32980ef0339067e1ca80ef0d6e1134329819d9f4620a428c87de81df1adc25c80ef02ea12cc2258483090211d469c85c5091a05441f183ef22e616b41f88ea882a311d42ca80a7033a446c3db871081df12e40ba84b90e3a1adc3908027072e171425991130e4e04cc38b866d0cca067c04b83cb01de025c2ca865301560f94327804f0066054428b866300f2035c3898e311f45054611a851a81df04cc3298411091a3acc19280ef01e212940a886c4833f17141cb8727026619942ca911318de0c9c1e983dd033e3aca193c7cb1d2a08f601986a0833f0c6c193823d04fa07ec0cf811e8e4f06642d247218b8a029c22686650b2a1c840ba819da226067475947218b2a029c1ee83e507a61c46327838d009d067618d8327047a067413e444d814e12cc31a844d0e22103c1c68595009e0f541ed864e8e3b12e435b86f50dc91c5e0a491788deb0c3c22785c509660c3c226840f0b2a120c31a8fcb072e009c37a85a501920f741f1867907a91bd637a8174861f1a3c18747118c6a11341eb840f0b291bd605384b3028e1b8c2d48e5f1c5e36e478246b78972430a357c35b0c661e022d2c5a5014a0092340c4a717b9090653689fd1536090454c46639d06080413e43c5878a291a32fc463162d187632f8b4d175618745ca465f9dce2d3c3098b448247048c854465d88c225aa32ccf9712c918d623a8f728c5b15dc02745a792d6118c4b9459b834e42bc2cd45958b4e165402745a58b4a00920efc65903bd17f600d90b487c7066420883e3215117161ca8669089d02fe1b480be8b7310240f1847f0712378a2d2c13f0129163e85290a88a7704bc7ba4123825a048a0c3c187042615747b1452b946a118c51e447b8812126c64643c58c3a184c5154123824600921b9c24518de0b52172c16f00a909161ba805585aa091402a82a78da21bd202ac055054e0b94526837304890a9e02a8007048a0b541728685054e0f141a0836f0f221e5471886b70e3238a420cc46b0d8e16b475e80ab1ac10f161a0809f0e420dba153c3fd096212643518e5f0b5231ac1e78097014e)) (q (ReplayFast.packedGroup 6 0x90c24683411c520dbc56287930e361ba4715430d840a079a121c36d091a0d047ed8e2901e2106c146830d00aa128c22a8eaf07e2134c1218ae2861b106c14683250c6e0b040948145007e06ba016c4e7005a0c341dd898b13760e147269162877700b418683bb161241dc55643bb86da3bac1dd430d861a0964002835702da128c2e5836d09721b8c2fe848d08e20d0c29485f688e311c40d389ac88e30d04294430d85ae0c3430589ac85af0d041dd402d805a0b5c58485ef155a096433e84708bdf00b416b8b09091638a44ce42d789ce0b5c4d48b370bf62ae216bc2d7131217bc16a91711f463b4432984c1133d17be2528989025217bc6cc42d785ae182e4458abc831b199c0c644718916115423845fd8c7a06ac7c186a10d360a3c85e44718686128c1b7885100a211c43c8457d8c7a06ac7c1869b0d420a3c2ab867a805b00b4273c45b04b111c671884fb04061b1c32d8470805b19f4273802d1376262c8b187911c6201442c2857d0916214441b84a50d8e3e8c2db85f90e1a1ffc02e8622805b139c355802d13e20dbc24588510f221834718836d09721b8c8908fa28bef0dbc3c884551c62012676889be805b1234355867d06de1e443c98e310e3600b44cd883110a201447ed8e2b094a1b1c7d184fb005e10742db85b50bf20122016c5f7091a214430686ab06de1e4471884b7094a1b1c7d185ad0ca6371c029869d044a399401682c08bef0814355836f0f261e443b78e31094a1b1c7d1875f0b5a194c6e384c101563ba44e444e789ce17dc5628b670bf7122c71445f786da3bac1b787930e360db4775848d207e38ac564809710a20144376857921ee2b02273c36d0972139c371834106de1e4c38d87911c623e8c329903f15f2122c8ea885089cf17dc16a834106de1e447188ed11f46115432984c10bf62b4c56587d10c7a1e6c74f84e71ed917ee3cc836e8bef1294094834106de1e442f7ce310d8e3e8c2d686531dda18d424083e3a33604a40a385c51b8e033c11283e31dea2f622ecc0ab1b8d134e365849f09a516f624d861a8a8733b411442a18692204c150435d86ca33da18bc0ab062d091e7e88246801f003c005813a86730d7419c41518b7a05442a145bd87560edc1dc8d148b2f349c1d28d1c8523165c5074101852204047eb45bb840a1e122b3c28b1f76159c8d185310d6916e63358820842f095c10b459f9f8620922cdc3ed00ae0fa22cbc18b13fd163e1ac90f50c7d0a7e38d829f029d15be317860a89d303d4274429986da0a642b78b60885b08540ec422f8d9608ba190c6cb064210b445f41d18e4a074214cc29906062a922c5c0ff020a00922bac739210d15be1838a7c82ff05f40bf87848ab716cc18c446f88de421a2a5c34f0a95151e60980ab20950ab61a390068273205409c82ac8a8737c41d98d268a3f0ebc2f744ef81be13ba276c10f0c9108be1ac863719020a2c2cb858b045e060c394446f8e7e209c2374371842a0dc215fc32d063e0afa189c31317c1136676a865716e510b62cb858b03050f2e34f82ed05d6158c2ab90d687530fc409a40d19cba204471a8e5301a23df21c6c3f10e3604d21b9c5110a2a448a1b8c3651d950d4e37b87a4864f1cd481a42e1a20206c202bcec500ad0ad615a85fc829b1b2c0a642c386be0ea2149c6a50ed1046e354811a84b300141b942418cce0a4a11ec6910b7907f61b285fa805b07f40164237867e41c2118c5150a3d01761a7805c83cf0d2c2ad41a7868205aa09fc0ab1e163d6209ac8210e7613b2099c2c30af2414204ac3590c821aea02bc4d9059d00ce1a38eea80333f3c0aa4005800a099400c40318a66112200cc00504e6067c11e8019000a0d4c8b6835f025e45b460982e11bd2113a00cc031003235aa018c13f18de006411e8005027e00c424680270006025431d919b006608c40a081350b8a165402b8542806708f400c81df02660fc4019403198de260c4bc8031130d04d61188258812b123419383f3026501b61f9829a806300c44be406b93e2403c4ba4019800a0994259823d000a01b411880191a7e304c1f74019800a08f403682310966009c31c816f04e601ac2b6813f18de09641f88135003208dc04a4135891a44dc3e18813034e0e34381842c80db001409f8c6f0966009c31c816f04e601ac11e8353048200340f3901300da1c146098de90269090663784b3004e18e40b7827303ce45b40978c1304e60d4c1b882e083cf12342b683f50796077c0f381a704821c0c3098a748a87025400c451b825a1d3a0f1c1e3089d04d609a844e899f13c469744518abe013a058c5750a5e1762056c0b1015a1bca170c4b3089e112c2c782e10a7e120c8d4442d94ea3ecc536438d95520a6c53942df89b615ba118c16f1afd079e53987031405078e2078674807b010401e842c834b12cc31c4123948e39cc524406b800a099409f8c6f00d500ce01981e280d701ac204800504de09cc091813f034a00ce33480330ad1078e34d85090ad207861ca852f02b501ae246838d02460014139826f027e000c30685090d220b7c2b481a5072a14bc29a8475214a01ac6bf8445046e452a091c13f0d3e19a435084b30246078c353863882470014137813f0d3e19b48b686a10c1a19a4405838d04e612342ca84511afe025400c82de812b08c411a8ea31f16) (ReplayFast.packedGroup 6 0x1eec1ac86a301d50ebe1f984ba870b280425e89f48617147c1d7830b0781071678781c4866f42dc6398ae681d7127c35e80eb19b50c360ef8f6d088908be1a5848d02a5089e3228631037d03ae0a380ea83cf1a8c36e41e383c6112a09aca45070a282a006c38508ed00160068005045e43b416a400d84b200b4022822f000a003416a9161026a001c12284d90f762eba09ac48d0446001a006c351000e0b541228259141a451c1864005866e089c117802d033e001400690ed000a0ffc09a871b102611c470d8c73184e392407880970af218341e981e7058111c6238903f13be118c4f94337808a089c23d819f000a129c2308337091a088c4ef823b132111ee1178227008a458423f848d000a129c273847b066d139e002847b209e136625390990e76118c38d903f15ed11ee1118d6a866f276c3988ae2844f08bc022802d044d0b862ab85df0bd218b2113c227000a0cdc006c6d9220211ec8cd84b307fe0b840d8800d17a6014c74a8395019e0f4a19bc47b091a19742798336844f1364002835109ce067c2d383bb1a6e40fc04f8205069a183439687330ed6089c0c490f10579139e876819f115113660cf848d0b4e13cc23b44bd870a281223bca5908c62912123c71b1026091a238cae708c62bea20bc08f004910162308a0a878f118451a43bb9422118c505438d87fe0f3a19bc461148908ee2c1834d0ab5088e1fc870283770cdc0d24045808a088c0dd8aff04e601144ce8b0707f20e340dd8aff04460eec0168a15094e123425d87c309fe2c2411d8763080a101c580849b0a9508ee0168045142a129c4ce8b0707f2088c0dd8aff091a12ec3e183bb09fe2c2438d8c73013208ec2bd834f071a1f0471a908715fa0d7c10e84f909a90e3612c8223808a088c0228aad133a00b40228a150703129c16cd03d071a40fa111c45b160506ee022899d005a0f0c50a4045877600b411784e7082e01142e581bb094e118411189a3156622ec1fa83c68447459c1c081e784ea3d6a0ddca07094a06d44b14045882e11c423084a70d52122c0dd898915722acc1fc81090976148423d804505a906ee25381bb0f060fd44d441bb869e129c24584bb03761f043e181e70e36204c5888c73184e088c16c4471882e281c50e84a50c4a258a20bc35108e211dc36c9161157a105c5938c9722ce06ac2be801b065e174220bc9ad082e12f2170c3ff23360b8477144bd891a40d438d84a7207a0fc409a909088ef11c425384bd22c211da25ed161135911de55e82f3166d11c68b08a2087c70d0475643bb805a119c50f83bb09ce2aea1ddc9ab0623129c0da42d788ba0b52168c05909de054a14ac34b216e026c0a9802f09d108be0168ea4843704bc33882ef0a82113a0f3c7c306a242e202ed16f045d01163e087c31c62204c7688aaf1caa2c52016c045005a01740b78afe80bb05bc4d0848d00ba12940da8ab102da096458586610a2d01764d08b1f00ba2c842528463162e079c16b8ab083cf051c83b8d37207a2c7430683f1096e079a02ecb1f0972017432f4045808a00b414a8045005a086c0b785011695086e10d8005008a00b40b78b4708aa0b445a2421b808a00b410d829582de26ba112c6090529086e0b78045005a2afc09bc4a5036902ce25b8c13026e014a022c02d008a05bc07784e70166015410d86530982136210dc4a50d8a208422e871b207e2b72059c1471de204a413b80b306ce2efc0d7822501063992059c31101661e745ca8ad51ffa086c81f4311882e1f7a059c79d16d501160b7802d008a02cc1dd898f13a213d441084711026395418843bb894a123427981b515b50c464ea83590c6e447a022c045016700141884045805a011418881470f3a11844e54045896e051c1f18055008a1b2c7498fcf0166115456a83ff0c7a079e0ed83bb07d902ce03c81e6808b0f8c02a80b308aa011456a40b3894a40fc25e80b287c71234094802707ea3b0475486530b5a18d41f141e7891a40fc04f872d0a0638c405584768167081481e80b303cd11c62bc84a513a2263c2d982051f92391c1f880ab096e166a0ccc1991b8d11362d685d884930ffc0ed8052808b0ffc25b81470936076c31e82491a0216642c685e9008a1a62124c3ff096e051c0ed8dc704923402168c5a107fe12dc0a381db089a0b4481b43bb896e051c3cd82d1804e1a0a02ec35900b9076e2df82930362033c1c4902280a3127c2d4858e805b00b40ed805108ce051c25b89b90d4612341a08e2906de2b1c3c9800505a1076e02881db000a0db4188c45b00a9076e1b6827b028e12dc0ed424388c22b920edc49f06b244a40ed91351d26055c0de405d8c861eec89a86e480a300b410f84e704860c441a1836f0f261c6c0288579091a26647158fdf012e27bc87b805d13b90b5e22e82588487051c4f9836d08ba01543ce846313bd073681f8afa805b00b4121821f039a455c4ce41cd805a090c10f915704b2128c1a081cd02d626da0e6c02d0486087c8ab8259039a11c2121c24307760b5c4c4833f091a134e1f98ec2877715fc121c02d06da090c1dd89a9133a1b2c0a687bb00aa11544d143bb848600b41dd89b70d960db425b81b721e60154238c45513610eee31b83590776265c102834122c63f6c3c880f11fba1e121ddc34106da08bc365814d0f7617dc02a4243805a)))) (q (q (q (ReplayFast.packedGroup 6 0x12006c4b9003e00e40068f2d02ea459c0d181090c7a0afc085835106c206ac147828d01790036007801f097200340ba400f8072007c25c800f1cd605d2007c0390c860424007810b1e92459415f8325051e0a340d180bd837e0324867409b891612245734039803e00e420280cd013618dc05e86cb000502f624680cd013603f4253803922c203bc1f184bb017a0fcc56740bd894e123425d83f10136033431b8e770e5a387c71580f1012e0b0424f8ffa8137030c01cc039013612340668359017a18dc36586bb0bd21a8205ec01f017a38a42d340bd84da28d42958455029a28da01cc01f013612341a5803908c2134c52240398072007c04d80cd22c20f1a01cc01f0136123401c847722c61e5c3c783f3226d00e600f809b091a14ac79583610b4e003c81a8039094a1cb41798e3114b23ff4519409b857203ac11f8297013608fc05e40fd86b21a8c095844681eb39dc7c940bd8786123419f84a722c63f6c3c8879301f203d471a871b1c3a058485b83d90a19026e1e1848d094e458c7ed87910f2638d438d8e1d02c242dc02c80df0142026c07e80bd0e1e1c7a075c0cd08c203ac08191611725040e25382f322c2272a075c10301d62e4a081c4a705e635aa075c269001d033606680eb08c22642075c01f019a197415c80ea81ff0b4472940eb819a03ac23089de81d7129c230878313b50036134800c819b033424680eb01fe0a5c081846115cd040e253834f02060fe425d87c10f8638d438d88131c36392420e889d1ca60b447be410388c22b8a07fc3c304da03be2308ad481d70334075826d091a40d438d872d1c6a129c81e83f901de0b54843845500262de2077c381019903ae24690350e5a1c6c253903d078603ac1d482d481d738d4843845516d60a2c1ae40cd803e101415b826d003e03343108a5a819b123481a873710360adc136801f08c204d205fc66d0a7500e60e08fbc801f003c0068039021208cc3218ef9058100e601c8d6a80cf394c2868f7c807300e425381b5018500e60078079003e0eec04f903f0e661c641fa80dc801b003c03381090072003422d82d501de0d443f4914c80cf35ac006c00d0212003c06680eb056e0d4403390c7229a183419880bf08ba34dc0e68651171903ae066800d0212007c863860d08ce34dc52e40cd801a042400780cd056e0d4403390c7229a183419780eb0f3a0b52075c45d15f62b442ba8e48819b007c2338a10801b003415b80670186129c00f82d901d5030e233824280cf0d44033800e801b00e400f852b11520eec81f8737103609b400640bf834a0b52038c0ad0419019e14591d280730db415b400f803e12e43d180670d46003c01c810502ea0d8407f8209061a093c15a81c303ca1f1c35d4039828a0ae400780670972007c3d18175007203fc1048071025a01dc35181d30a6a094c0f282b122a900e6351828b0ace0dd410480be801f019c35184b9003e1e8c15c800f0212041409581752126030c01c83731d29030e24684a5226e1f043e18e310e3607641e0903d0835003e03382b9028a007c25280c3001e11fc08784b902ea033424680ff02060fc401c83731eb60b0431781bf1dc602ac0ae873b0e7e1c6c41381d908c6061c1e04103a26e1f0471a8e5281ff007c84940cd93fa118c501400f821e12e400f87a3001e09fc1ba81ad06c21eec14682570b5a3bba061c145073e04bc54a40678972007c3d180cd05721b7403380c30212041409e830d042203ae16a8f2b08aa11742558b7a8187033425c82b90dba019c0a2801f0f4601c40b380778ada077a038c00f035a0c3414680710275019e15b83610972007c3d182b9019a129406180ff0212041409e80670192084403b84b301fe041406481090b16052c10a82610b8e096c0f1856d1ad60f6c1fa903d1c1e29a2061c01f028a094408190c70c8a18c41138257025a059c06182610a3a07d41ca80ea8187102406185bc84af003c09d81ad065a10b2128c4a5028a043c24684b90dba094401c84bb0f821f0c71a88131ca60e1201cc56d007109467ad8393058100e61f8803882cf095c0b3406785aa3cac22e8066842339ec22791811ace136c85641e5899e07942788dce82cf12cc73d8255214a0b8a066c4b9003e1e8c15b82b9019a009c09540cd86ca12e436e828b1fce3c6c0a281671f32006c09780cd0c021cbc74d8ef704a6339c81086871e61033600d828b06ca18c411380cd058608443778251056503362418479019904ae145812b06d2162a216c94d1ca1106e7fe8a6083b3076453443719f7615aa1b4c14b06e10ae613682b78972007c0ba42b38a7a03aa0ecd03f1309007e864801e83870adc15940eba14a430406640bf84a6077a00fc01f02de12e405f8cdb225a443c0a086e322ea454c07581bf0c56202c37f82c08343070c10040bf82de02fc66d9113225a050433b80eb03420b040d181bf057211c20d0d11302de089c23840eb99b6049488984b701960da41f788031d3a38fc2168260817f05bc8ba401f81d618dc05f8369003e06840658cdb096e44b40ec841b22a6085414781bf0a4d007e075863706b205bc065827f088a1b2c2e1801e817f12d40948ef1017e04148dd82c081d7443c075447180aa12e43b8845d08aa12347988e2915c911162fa85ed0d750f067fe897a81d705bc25c86e52226) (ReplayFast.packedGroup 6 0x85407e8c6705c100160028298852300141484421800a1952026c0050099039600280e483db00140f6441f800a17ca1d6c0050759017e002805e811b0014046441d800a16221bcc00506f1106e002841e880b001447843fb800a228a1fcc00510950fd600289c287e700144d343e3800a2ada1edc00514350f660028b34878f00144a343c5800a27a21e1c00517910f0600289ce8777001458743af800a2cf21d4c00516dd0e860028b86872700144ec4385800a290a1c0c00516ed0dce0028b9086d300145914365800a2ed21aec00517790cde0028a3086630014513432d800a28e218bc00514a50c4e002896e862300145d2430d800a2e82179c00515850b9600289b485c700145a442e1800a2d7a16cc00516c10b5e0028b6285a300144ca42bb800a2b3215cc00515e90ade0028a0e856b001456c42b3800a2bc2151c00515c10a6e0028af2851f0014538428d800a299a12dc00513fd09660028aa684af00144c04251800a0fea127c00513d5091e00289ec848700145984233800a2c6a117c0051665089e0028bb0844b00145c14223800a2f1a10fc00514ad0856002817316bd08461a587a0841b12b432688210e763e940af865309d903f60028b5f01fa2d943668b67000a1d345af4209800a05c45af40fd969626dc25680fd060e29fc1a085e3160e098c34b8ac483cb1a7436f41df800a0ff45d2404b809618520edc4990d9a131a0ecc1830b0d07360028b831792294c5af8cef09562ec43ce824483870d0c02441c1800a2d6451384ab167906f67e38024836f00145618af51f2e2b820dac68b0d1a1a1c70b41ad800a35520d5c00505322e8c5a483051519068e00289b5139e0c0c4f5419d800a15ca0cbc3c514b9064e2588484830f00141d04087800a021a0bfc00513860bdc4c041798ece0c4a0b4c005011a273a0b3c4ab1379034624d80d102c20fb2056c1270ca60bbc13880ac82c30f3c1c5802700cd05768768174800b116c0024021812e0082002c259000904ee0d8907a826f14d417741358306419a096c317177d048e24f84b7032206f2090d0f90d6104760c1869e821716340ca919f097d04261028326820b0c74858409585160d6404a86412281040e71a8e3109963df42a3900c81fb2d2c17e8b3e81db10d408e40e78aba0b82068c3ff03b502ce1a8856680db15740364067896e019a056d10f016502760a3819c808b0114582409981da0892038c0410f96108403481811d1d01b62ee82ba80d7123c26e401f8966007a033c1470d0500863518020800b116c056802700e200140d2846715d9003e7dc80d0800b001403886a9013900160028099094e06d4038800f021227ca007c105001d001600780fd04ea026425381b5000a01c407e8e6b1376261c17b89c908b610cc16a400f801e026423384a7036a12344f7806d094e06d424680e713dd003e04c84a7036a01c407e8e6b0132123425389f107e612ec3e08e31001e01ac03340998206026407e807121da04260cf82d68207003c056813712e502b607e80711cd601c404ec45b033e0b5204cc00f013a0fcc04c848d0212129481f878312e9026600780fd00e202747358098813b04dc4b8409988ce1294179897280e311840818005158226440388099001e282c57380fd04da16c4559409b9022309a04cc10500e3040c007846114162644253800515822b8c1fc80ad01362b9c11184bb0692064c3e087c30af62b04573881306921ab438d8991113a0cdc0a9809d013203cc1518e351efa01c43c240ad8206118457180fd08c2040c4c883f9001e282c2538005158212341a3822309761f043e187c51c621c6c37e815302aa03cc07b809902162b947188e3501fa11840818ab306c2003c5058991113a3df48068ffd015a16bc565820d09a9042e24f8a0b0d9e43ec2bc8fa50bae15140bc41098e361f0c89b4103800a003c07e84610206042418881031ad504264b5848d144a40fc38d87370f86206c091810921da2912084c3f9226d041e73b88108207118407e800f020604dc246896b13be041c4ed86d90212042c0cb90ba8217129c40888191c6a38c43c78f7d201a1afc25d410988b60b52083c4a70f06277a081c0fd21da040c230800f06221884522410381fa1184007896b091a040c87689da8207129c1f98102820b43b407e410389760a6c033410183b617245ea40fd801e3a92077c121020103ae78580571011039e1d780678f8238d472987c30e3612341a5822f216e028406f8e3502fe019a066d1990e361e4c69d40c3821a0524073400f88b6003c0a3879d05c902f624d8147096a04a4204844b1e0611cc35387aa8093091c88a40399b5610e46ff402d820e0e2c218400f88c205bc00784a5043e06d456a400f807200b41a3800f02de11844d189911396458c10282f50f261d7c4df828106ce418c6b54039a226003e230800f009200e40b7802d068e123458b8ad5094a081481f83270e5a0a041418e3116d633d43624049801e118401c816f15aa1294179910f172500e6007846102de272a007c48d06da0154251800f07ea3642007c039005a0d0423089a31322458c102800f0f221e140938367177e1dbc18b403988c2001401c888b15820bd48648aca8073118400289b105ea43244df401f8d9606da007c9bf0b720122006c34d02d1001614b800d08b6)) (q (ReplayFast.packedGroup 6 0x276043810280a303a41868061056a048c04e816907820eb40288e5f1f221a3c72f8627093e1abc2c381cb042e013a074c30d00c20ad409180e90139048e21083c0823f010c0ba40fb810e03ea06bc4970325033e2ac8450818f13140ad40c184de0bfc12b40bd808a46641b4407781e6095a036c46b1c51010e0b7800302e2001200fc37f0245000e889816f003e000c13e40338b460d8a001c1470252000c0b78171003e10842e686a3222612d424f8f290e2e00cc0368083028a010c88d85a904f501b6094800302de05c400f8421028e173488980870d4612d424f871701860514040872704f500ce0458115063606ba00fc1292226007c1b388150cda0a7479f80c1018e0f742b180770116020c0a8401f817a05c40018087025205bc00f86cb00da0ffc07d803301ae054403c80ce81af1a4c2f286350719033e1ff80870d3a194c0e4819d07a63a6404b87910f2a38c438c86c3089a035a019c16f02e2000c043801f0d9603ec1ff9113025212d47c5808b1d2a1574067814301ee09c401985e103324064140836f08361e443c988130b7606da07dc2e306e633bc18840f7810a3d0480b40cf828a18a40f58201083901b600f80270d9605c40018087025212d40a3868f0c6a08c4489850f0719007e0b88003010e04a42e2911302de007c1ff806d0c1a03ec405811f019e14541e78487026608cc17183a906e60a0c07b841d04e20ad2099c851033903ee25a81470aba08f431a891280db0ffc34d86a10cca07242ae82130275000e001911302e203ec10786f909d61b2c1c982e519de091a001c17107ea000c05e83928007444c0b880fb02de0f04001814d05ea0b92001c1710922444c07d816f07820d041238cef05ca2374001806d01e22a3c0a9406da3363bc4094814505820afc036803f035e0c9418d91a680db1a74036869a81f705bc1e0834107e604a425a81030b6605ac235836f0f221e4c718876f0e361b0c0aa81530ca6025c0788f03027205141c983f501f61ea417282d104fa07e41c181330c6e091a07bc347040a027c3c2872d044103ce18082e480c3018411982050782021c17183450b960eb4079828105060ea41b38bbf20c602ac0cd805481e7081476b846b064d01861e0809f010e0b8c1a2823f2226015466d90c9021e0ea414184a91da2198417b882110460b7438d875f0df640d40a7820708da03dc079806083130cf407e413386ae21442aa860d026504c609883b9076e0e8c68f41318b2e0ef41d38dfc82573e2c6a781159fca1f2c88f41118a16420a081c10312e205c41e24103878a05cc08189d102220c0c4f74111878a04544f886cd18ce0f12081c12b022227bc08183071305040e081899701fa04444f782fd138a0a2c09889f106823eb41ef864301e2432c8ac89da8207040c1e2411181fa0f14088813113e1045608a89d082630454095c9d102e60f1208ac493069e214c1b788510aaa1e443c984fb1c6a38c438d8c731c3600bc25686c5201a394c7be85250bf215c402c80df011207a2081c4e51b3102ce059830d07861b3c11140b381662e9c3668ba881671b6c36a8bcc80ef04c40ea80248037040c13681a3046e040c059826d0036095c03b83f505ee0bfc1729161049d01de1aa86a300ee0b94182824f020f1b3c02f40b3846e040c1ba824704ae062408a826d0036017c05983f502de0c4c0838c26816702cc1b083510516071415e40b384ae0f1412783050aa20b941a88f1b01663364095418984ca0b4413683c50af2160c123835509a101de0958f1a803709b40d182650036365c800826d00ee0b441e28583048e026e1aa911e80ef006c17282651b2e06a480083751b1a0aa470c401b80ee021c123826d078a0994168825700363d6c0c48583184e205c3b586fd0456025c1e983f10aa6175a03bc35109a2006e043801b02de0c4a00dc57903da045413682652012002c289801b06c201dc0c383bf035a39c40e981f504aa223404d40778af207b408a826504da0dd477c83510036127c8b086bd0562094c03b41d386c20efc0d681f504c20b0c0e94103843a040c1f1421d86ea09cc1334103846e087413c823707e605bc1ed810321020a62081c72d010e011414782f707760ffc0814299a1da0f62133c08d07e508de134827502e6068c1f9405787fa12c41bb805707d908be1fe84971aae31aa104c015103e0dda0d6c4d7236d068e1ba808c833712a4722417984e60c8418880ef078205e40cd8367024e2efc06081af018e05940a2803b2389066e1968f7d0e761c6c892417981562efc19680b504ce08ca054c71b0682027c840829f05ad001600283790152021c12740a9835600141bc82fd010e0fd2002c1ab0152068c1d6800504d6066c0bc81a3075a06ac1388004833708bc181804482f306ac05481a302ea06b41b787910f261dbc0cd83030536027c0bc419b84120bca054c0870356093c1838257051641b40ba8367191244bc0e383f3042a0b441ab819b1f5a443478d860d015203c48748246842b458c3c887930ede082627b823683570f041048087035508261e08209010e0de2104c3c1075a09ac1e0808705c60eb410482710759082611983c1056a027c1028179015e1cec249831103222efc685832c81ff20844138fc10e36204c39f8fb301fd0186030843e81fb03f41048a2881fb) (ReplayFast.packedGroup 6 0x24e07581bf1e1501f624c800e80ef02fc14e4067895e153202fc3fd045e0f541048ebc80bb1a8c72f85a906b60f541e780a7084a0452022c4751cf100be35485cb005e164400f402f8b3a00bc365805d045a0114845804f0aae047202ec6cb008a00bc876858122520c7418d831f0aee013c0c1813505d6071c13b404d86360c740f9814105d10116313824108ea1ae2017c0450d52172c2c8801f0d9601f4894802f0d220c7418d83ca808b1b2c350880b0c6606c2017c633030900a604c833880273e2c8694009861e0022007c0870001002600082730119000e33e800502de0004043800306620be419b40038cfa00040438003080a0ebc029801f0b9645fc004400383ba000405a867d0006007c2e5800980360eb2001c0b5015619f404386a9009a000c89c881080073974022864b038100061fc8003049e019c189800f07ea004c14b800109260d3c20f80768003004c007805d0012019c00182470f760e4c00f831307ea093c20f84ad0d8a3f0441088270e361cfc7298001069631bc168400189220fe40aa8153005e022417f800104ae1c2c13483f3015e028a009c00300ce002402e800f049e0fd4172831300be3ee4123400f805210d402e800900ce0c4c001824f07f2004c172800f048e017e876805e80270024014805d06be0b1c21a806706260fe414584270026006c123871b025e11fc04a86a31ad20e4c329866f0ce212447d28fc1009e209c05c873f1ca60a54168859301aa11e480a402980ba002403383130006093c003809300be09d40144093849e024c21382470f7611641c9409389560fd2004c05d0036000c127806706260024172809303ce00b42568fe910421c6c22f91990141024e1fc86d3048e014e157800e8013024c1fa80670626002408186d3084e091a004c0670626024c1fa80530b96000c1fc86dd0b66004c7df90890e3602e405b8009073e0e4a004c35f0516043c17482ed0a7e12440a980f101f2037c21e80091e8a0b14076405385160d7c18a84ad0b66422408782e905da06cc32980528127019c1898003049e006c04984ad0b664224062834b01820b42062c2ff04ae09bc16880af85963b5a050c007034a0e4a049c2c7049e0fe400f8493069e107c234807781fe3f82033c16f00bb000c002402985ca0c1412b4003805205bc02e83f5000600a403b809304ae019c13183f281270bec1e04067878200b403381a680ef000c02e83c107ea0bec138825680bb01741e08341000600a40b682e500ee09c4180825680ef0f04033802d02d643241f9405d82de00a2001c00300ba0fca001c02900ce000c01682d1069605bc0b583c080bb0174864802880bb0fd4168802902de0f048b18791008638c47688006800700a4001816f0782024c13582570142001c03b84c100ba194c1018246814313ac07940938052000c0b783c107ea0bec135825680070b441a5802902de0fcc168820500ce0f0410a83f50006208441188250ebe1df43b982cd05960b24029844d0189000e768800300a9014e2cf86c880530c4c1fc817502760fcc0148053005a0384083824680a70ffc0ba90ed048e124c36c85cb00520b9409d83f306260fe413a827304ae0b4416d818b040a0e3c12887af01261cec02982d5041e05fa049c4930e360a8463991990af2025c87b839280a70814256815f1efa044c08b80b70dd60284057402982760fcc0ba8313095a0fe41a89161048e0384081805306be0a2c139827505a208141ff80930e76057c7be810f015635a48cb8029032a304c00a90bf21c1024e249871b01ea386c639857901e2025c86883d280a705d41fc831302760fcc8b0824701c2040c36c834f092612b41fa827504e6095c79682d1072608140948053000e421c23786610232101c39d85b70b6a04e407485e680a7466c07384b3220206c40299037072e024a09dc175047e006a09cc60f050e17fa094c18f0c3216142a140e7a336039c34f91010ca60724334804f0aee16b4721901081c3124c11d80e081cb1b440f840cd827604a430e80cd01ca04e4072874d177504a6094813b82e6039209cc171032d04a65b48b55091e18741a1872b01c902761a3834105c5007e04e802d0252051c1bf84b7003e064481b85e100f904a6016815d013b00b4094809c8267061c16b4129873605bc0c3819d0621048e0b7821e813b09641d0818705ee0b5a033c4a90086001a016c10300ce00b4112809d0619019e033835d02de00b411284ab062d03d64098767069a1ac47c2822881d30e4405b8bcf02c5019e0338043062e00b411280e9062a006c07a830c81d30c5c2568103011a090c016822501d20c3404380fd05060ab41a380b304ca124c19382b281d300b4112809d810e0bd407e406780ce040c05a8043062d019e0218317095a019c18681030bc6021c0c4406780ce0234081406780860db40338103010e0f0c021802d01fa33bc0e681bb044d019e18b802d044a1aa4081808d03ba02ca016c067005a05d2033c103011a00b418b809d01fa019c111801b016a342c7e0873b0ca6195c38d82452332473c1134067811a0d7c1b6802d062e027407e83c70cfa02cc00d83471a1602d41bd873b1f7e204c2da85b7184e392427d8f350c221b9a016c09d01fa0d1c081808d02de0c34210836f0d461e4c38d9199044e2efc638802d00cd))) (q (q (ReplayFast.packedGroup 6 0x23404382e300120bcc04c82d70d9e0b641a58003000a0d7c198837b00350266043800f05c6002417990770059003e046906b00860914007836d013a12dc021800506de1e4c38d87911c620db43728159005a3b44254811722f60ebc04c80ad0d8e194c8cc8125019616b41c083ef18e23a7434e409982b200b48bd8cdb0159025604a8099139502e62568ebd09ca16b43898e6f0856037204cc0e106e641dc5cb80990d0a2e5204cc09f07ee180c05583730a9e0fac199409582e20dca03bc41101c5013607383fd007b04bc01e8e2301ce04bc01e808b1d15012e69683b71a5100f6073812f01de011401e8fc7072e19b40ad9173017e03d201ec0e701de011401e812f01860a2c025804d0d1219b483181050132004c0a180ff0d2a0742026c0e7008a05cc09781090dbe01dc1ac81430131012e061804b01ce03bc2088025008a103c23a8707019e01dc0a1804d013101de14580e7008a00f4097813101fe110408280128097039c061821b051603bc2088025008a00f40b984b3025e021403b8145012a012c0a880bf06e2031c22081048097012c2148f8b011e0c8c75e875b0fed025636f80b90129030e01e80ef08ea120425980c308220094073812f0c2a023c1bb8441028a36c41774113958e088457240ef825e1d3c08980ef029604660a480248227319c07340ef81ce130c0138f28807b473c09780e708121d3c24a8f6701de009c3d5814b004a059401e814481cf0004073811e821315b404d80db026e159207bc3b907460eac68840e9806a0e3a067c0bf0bca086406740db8ada026c73640d181a2330c1de8bec81a30ee41db8bf0817b010408a40af806601f204cc4af20b63c6c262803f03f203da035c99901d2263c03583410132264400080af12c212b417e8303131a262c05e898902d6040c368899b1eae3ed205ec0af12c20df418389768133266405e800701d2263c04c847f01a1026605e800701b60002035c001017a001c03589910132036e4cd8171041a2582035c99901d2263c04c806b1335026607480bd000e26644c7800106060bf44c5898d1cfe086c04c40d18606262a05ec0bd01d2263a05ec9990cae0d0408b40af82e20002056c3db077600160b780048153051c25b83ff01a10016002816f015202f4057802f015a05e2054d0c9017a003c04e8001015e02a406d809f03860ad2054d0c90002003c057802f05720c441ec80a90495036e0938367092631cc396871b0ede1e4c74c8233056a04b408440afa19202f40c68001084202bc638849d04f61abc1ad86c10b2613340ec8183230d018603082b4817b047408c8367022600b4000812702de003c1d690c9177e02ac0578043048a02f406d84b70dc61a8c3bd814507ee036404b803307ae022c06140db80f20fdc06d40bd8e261c54718871b22f602f208ec16f02261f9c0574119822602bc864816f00020eb426b84e103b2071c7c6411789520f92089c16f01f7172c089801f001e05d407d82e3075e3a643c88e3100863b4402a40fb8002044c2e5801f0d5203ec2e58113003e33bc17a8380822700140078001005e045c248811305c638a405682f2822f0d941b984931c5202b41514113801e02748cc871b0f260dbc000802f01f502fe05f809b1e25043e19e83490621042e24b83d48137042c2af809b07fa02ba085c1ff0a1602ec04dc09b098a141c285883f0137141c284855f0ac21b7404d86e4820f041c1738d12820f0ecc1f040ff898a054205fc5dd0ad902b6835800f068202b416b8001177e10841ff85a1017e0dbc1268364815b010c0008055084202b410140f382ae03ca028c23300a205d2073c0e7034503ae09884c501d60e9c69283bd1c0903e62578e35027e3df201cc039087610dc6d040f580c604c2050c0c901ae028418440f3879a17940a840ed81da35b41d88d7281db0e741d28d6e81d734bc1d28d24818303046a5839d1a8d03061d283b11a89028e06080a281cf039c074c1730001039e0b98052816b2f4c2e7405382de006c075820502fa03b4074829701ce09cc13a80f5056e02d402983751abd014e13982b704da09d45e98f7d00a61cec14d871b0db2386c8cc80f1054643dc6bf858d0bd2042c34f814508a606e2075c0e701d2006c076834901d609cc00d80e701d203cc0b7835f06920fec15b80b500a63df414d873b152e1c6c0ca919918e60ffc37882a281e703cc07680e701d20d2400d827305ee03ac15d40f587fe0b6a079c16f04ea09cc14680e701e6096a076c27501ce03b4139828d01d205bc14880f38bb6006a076c16f04ea09cc07482910316039c1a4801b1a161cec38d8813092631cc8719199012e0aac09082a281d7027c86690df210103a6073801b04e6003c17990810e5a38d4685816f0661039e876813304e643b415c834504ea09640c5801b013e43343b68e250eca38d485b846b2132048a070c0e701d2038451a40e781ce0a9c1c240e781d2039c51a40e982e60e12073c96b148a039c50591630f2a1c643c88e31070a38a404f841881cf0e1421780e194920d0c3a1838481330264337803281ab14e485140c59b820e746dd40c1887210dc6d740bf8936058205cc359025501f603e9026816f091402a901505a902be0468000814738246d2844f0876015419482d48143104c0df40998ade00ca04ac56d02a1) (ReplayFast.packedGroup 6 0x2744b4403b813600ea039cda30762366a01dc03b00a22f642f580ce80cf01cc74e403b8142020c01d812100c602f201dc0b50106019c0228051079a02dc050803b015a1f2c74a8f8b09b6135c33981410286028c16081b502120332033c06701060f3403f4067810602b405081ff00ce3c7c07440bd911e030c12440a1816a020c09880ad019e02fc05040ad815a033a041c0b500a202f407a8082817b014400a881f00be033c07980e68107027405a80510b42029405380c30236009c0418149004a01a403780d1017e0fb2041c0e90186020c0808e8e816b031c05a80510002009c0cf80bd01be011c05280e39f521c5c00283970049037e04d802300a22f6205ec0b5013601440118bd9018e038c04d8cfb235d02ee0008150816b000404d80bb00a6026c08d80010be20542020c0a9016a014407a8040816b01a40008e9d030211f4178869d0186009c21240418082000404e8055017a030c07f8105023a02ac2d684a91f7e02d452d40bd813a0fdc06180ff020a047405585ad09523efc4ba80b59fb203ba020c1410002015401c80410a6e0412020c0550072014402080c301fe041408e8063111e3d04013809d090a181c33d80b50b2a3b6a05ac06300a20f5402f80a5041619e2050c0c30512041202cc05901be0d4c1c340919f52011c065408780a202641e740838196035c0238e9509b6135c1cc8414810314bc001407f804e01dc04e803b00a203fc1e780630cf2141c44780a080ef03dc08340678a5e0412000c067000201b4038c0411e8203fa036c0411ea5011603683b7008901b603683a3075637b2036c07f1be10006000806781320392014c029073a0ec46c240299b060e946c0400181320204041814100460004854807705a6009404780fe800301440638087004e02040c08753004600a40268083028602740548079033e02d406580711f16104422080970582009434e81b5011e029436f80bd0676031c1f685ad00ce05dc51e8ba707ee0002033c36f0f221e4c718871b022604d4363806d12e500a602680810106050c04e80a9018e019c07d809b033e008c01380e51d2a3e2c0c087cb05be0b04627841105a6009404880a5005209ac1b540e5804603a205ccdef074a37d205ac0c7025e0464794407f873a37f2022c3a5076237aa01ec03d0f66036c072803d033e0114298823d0ad607ec1604045818e112402285dd02b500f601e80c7027a113c29881e28063050c0a84023818e02e400f8023006610246f19133004e00c41e4814301a100ce03f85a30b5202e404e80f9081e00cc0498395020a06fc05a407f818e0144043801f017201fa097c0510296121206dc1e1000500c6063800301b600c207cc051003e02e4063851b004e121438b814b0a5a00941ca800301a2060401d80088047143c00f80b9018e014406786b3033e29547408647081e3aec627800301a1007e05c809d0152031c08e812f004603e451f8a5b06820dbc3c9819f0e3603848cc8491145a04cc00f40f9804604bc063811d017202a42bc81350e5a1e443f58605175245fc1fb8b210bae154c0cf8a93172e3a241318ade8047008c2bc834f0926309c18c80f9102104d6718900d01f316b407c4133a33616542e28395028204142978130804702a405c809d001a15e4011400d801a28ea097c0c7023a02740548579025b04a4613881b0e023a64095c11112d104a64ba89d5024f0d04092c36f024703ac3c840b9818e17ac07140018172000203bc0770001042e08580008147028c00040f981f2000205ac0b500010286050800080bf017c000406780ce0002022c04500010396072800082433b1c00040d781ae000208fc22f0001015e02b8000823b076c000411b8e120002088c74d0001043e30a80008213100c00041058612000207fc377000103ee3a5800081eb1c1c00040ef89920002075c4e5000103a641f800081cf3af400040e39d220002067cc670001032e6358000818f12bc00040c389620002056c6d7000102a60b98000813b05c4000409b8802000204cc3fd000102363668000810f131c0004061898a0002029c4c30001014624b8000809300042588497071207da017c657022d00866d58d8b01d2384a009c00107fa12c41f4825d06110036009802d0019004e00085cb0d520ff4258849712d2009c38b90771412124c01084c9033e38c463380e10dbe33bc51183572336004c19780d7005e16b40df86c30c760442017c00107fa12c41f38ebd0886022c064402d8ea20002006ca170b6620843f6917b1fd21b0c08d84a108d6194c000849712d20fdc013800d0ba61c5c504857918d6029c05281bc8043000424b83d1107e025c2bc8c5b147e0d04713401f9f9e007c51f90771411007e000836f1c521e443c984e50ea2284a00dc5ab001f141c287869c80133a2c000400581d60002001c56d01361592000c0010006014c00481750006172c002801b003d00260d580090006172c007801f000a41aa007c003005e0084087800f001100860048087000600bc16b801b8686000c007c04901f500260ba8003005e00141d48311000603ec02182d51da220844098c270af202a2001c1a3001e01440ba800307ee00b2001c02d001e0184210835b011a1b9400283a9028e000c02184b7048a3b4425488211f921c6c2bc8eab06e600841104003801e)) (q (ReplayFast.packedGroup 6 0x103c2e08047015e043400b80030772006402586170606003200bc007071e008400b867f0089005e6c48da9006a3832008c0cf0152003c0038051002616a403080a7010e0d6c08a819f08be0912007c67d000d003656a80950035001e04e8007068200340928006801b003c003800d0682000c1b787910f2a38c438c801114220094017801d08d602ac36385ad01cd0046003800d001e0d041b787930e361e44718836d019e004c0318a0300a216a40308263012e0a1450f400f8132033c00786930d2a004400f8017027a44cc0488086802f007c6e291cd006e0ed2008c007001a0264067800f0d26000c1b68055002200e42a2832b01ce16b42ea85190fe50046007814100ce013c067800f0d2a050409e80671af21034205803f129a03fa007c0cf0132009c0088001008200a417880690012021c40f802d0472003a008c053000a03440a8803d00221a7400b879f08460512008c429009a004201ec0d101ad00460618010807700ec06d400387ee000a019c0c30e2d00c60618292805f38a4001402d81862f52015c0d30005009604f8002803b0364001401b80762e4a00cc03b01f9004e01d86de801b001c00680990186047400c80130036018c088805880270064009803b0006137c59b401b8186047400c8263022200ec57c812322c50066061803b0132047452d8013868600b488a400d8076001c0938a58800f02a401d8007147600ec06781110165001e054800d0026001c001806322fe2a441318b1e800f004c0068007000600ec56e809f0d460fdc04c917f01d6180c58f87130e5a02ac06e8e8901ce01e45ca808102a2034402440138186001c04c811c801b001c51e808d019d001e0038a3f001a000c02a84a920ee282403180ef13f638c47f48263142d003601d800c800f000c08881df22fe2c840098001026a1cb406780530186009c0118063033e032c0438a930e2e2e5c7c580971ffe011c24881a1000e0062009c00322fe2c8403180eb15261c4c396826315be027c10880f107ee000c30180dd015601e407380ff01aa0512003c0250b4a023c0854003803a026400380030712143c28380310861001e01d80cf0132018c00e804306da040c013802f0dbe004c83a819f000e117c4c28341095205ac13189aa8027030c04c80510025000e0678003011a15e4021836d0036051c096401b804e000c00e805b0035004e02d805d00bd000e01d801d00860db406786df0d4602642d486b300d60cfc01580d71af2050c02b801300060342015c03b00860db406786df0b5201ac19f86b3003a0264205840d012600ac1c580c900ad00ae004802b086100be00e8027034a006e003809d019e0234021806d0036018c021836d04c604a4088895e8037010c1a0800700a2017c0078653022d003e01d80c3019e02340d683bf0132003c00d81bf1b9a40941f6401d807a00bc00e80c3013201440008033010e032c05380a5004e038a00ec0c301320144000803320ea021c065811f227e011c1f4801d0a920434026c443028900f6061803b005e00f4067809900860db4028803320ea021c065811f008e0fa401385c11f521eac03e81e4807b033c04c80011de200cc06580a7014a00947e3839702621a4c01e402f813a030c04c8007009a0384017811d08b225ca017c03b0086033c031895f005e2584254810312ea0d0c0b5896300c6098c4af402f807612a4081833f22c6045c017816b0f26194c330897312c6204c4b3808d03fa19644ba404d8086033c075879122c601340358111011a266a026c04301d61e440328e5f0b52021c2e080ca808702a40268043000e117c4e9404d819e02a4046806f13a9010e026805101520264013807100aa010c0d2802312d2272c030808701d6044424880970b821cb44ea90b71cbe263a038c0a902ce01fa037c09d025501b601d810300da16cc4b18111135901b625486c710521c04032c36d1d3204a202bc03b013a008c1228057015638ec01789728093026402440178882005a030c09907a9016601d8aaa809f041404c80c307d2014409880771ffe0f5412e80b0807f041404c80c307d2014409880770a5e142c01f804f1b9a0f52022c3bd1a5100fe0238416806f022c7d440119d7614542428425002100a6185814300c200a402280a900aa115c01b839d087236740a0830a806f0c2c04d8ded006e0314152803f0e921c8c7a5814100e500fe1528bf50a0a075c5c540379bda00dc18581ef00f607e401f8dd91c0609fc681808502f613f411a80ed00ca0304044805900e5018602283b100c202e2031c1d70186018c038806d015a028c005806f01ce02d403a80a18a220b3a03ac07100c6075c06180ad00da01d404c805101420f5205ac0990186136c74a80d1052502b679080fb1f01028e067802703ae018c038806d0132014401d8f8101a2035c05183d5196e008c786881f09c600441c585c91f19028e038806303ae01b401d8f8100ea02863d381ce80e3026402881d7010e0f4401d80a9101d018e082809900a2075c03183d500e2148c098407183ae018c038800880c7026407f8063010e01dc11c815680c7026404e80ff014204c403180130cf1028601d81050a1614bc2b4407583ae028460980750132030c19a880504aa3b8a050c0ff04be041200bcccf002e4012001c5330005020e054805480ff) (ReplayFast.packedGroup 2 0x38001013a000c23280e08007001c0cf845f0105000600880070152000402a87b500a2017c04c80ff01ce207c005801500d20024087802b00620282000c00f000e033c0138063013201440cf80330076004c00080d1004602ec00280d701963e2c1ca84430f56))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30386 : (runProg 6 (evenMask 217) (s30386,get4 s30386 0) p30386).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h28 h31 h36 h44 h63 h64 h72 h76 h80 h88 h92 h100 h102 h103 h108 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s30386 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3849,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1039 u92 92),Z5204,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u103 Z2064 103),Z6022,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u113 Z2921 113),(R Z7775 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z175 76),Z4254,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1254,Z5349,Z1254,Z1254⟩,⟨(R u109 Z2323 109),Z6410,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u44 Z3055 44)⟩,⟨⟨(R u76 Z489 76),Z4507,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u28 Z1424 28),Z5514,(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u49 Z2530 49),Z6798,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3339⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4794 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5694,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2747,Z7248,Z2747,Z2747⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3882,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1102,Z5233,Z1102,Z1102⟩,⟨Z2170,Z6120,Z2170,Z2170⟩,Z2969⟩,⟨⟨(R u14 Z264 14),Z4345,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1316,Z5406,Z1316,Z1316⟩,⟨Z2382,Z6548,Z2382,Z2382⟩,(R (R Z3104 u92 92) u108 108)⟩,⟨⟨(R u76 Z541 76),Z4651,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1487 93),Z5540,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2578 49),Z6853,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3413⟩,⟨⟨Z923,(R Z4815 u72 72),Z923,Z923⟩,⟨(R u36 Z1822 36),Z5743,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u102 Z2776 102),Z7362,(R u102 Z2776 102),(R u102 Z2776 102)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4006 u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1160,Z5292,Z1160,Z1160⟩,⟨Z2229,Z6212,Z2229,Z2229⟩,Z2990⟩,⟨⟨(R u103 Z341 103),Z4402,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R Z1357 u92 92),Z5436,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u80 Z2476 80),(R Z6600 u64 64),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3209⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4683,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5595,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2617 113),(R Z6958 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3467⟩,⟨⟨Z967,(R Z4843 u72 72),Z967,Z967⟩,⟨(R u102 Z1961 102),Z5855,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2820,Z7533,Z2820,Z2820⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4198,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1200,Z5315,Z1200,Z1200⟩,⟨(R u44 (R u36 Z2253 36) 44),(R Z6292 u64 64),(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,(R u63 Z3018 63)⟩,⟨⟨(R u1 Z420 1),Z4458,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1401,Z5489,Z1401,Z1401⟩,⟨(R u113 Z2511 113),Z6704,(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R Z3313 u127 127)⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u31 31),(R Z4769 u72 72),(R (R (R Z748 u13 13) u16 16) u31 31),(R (R (R Z748 u13 13) u16 16) u31 31)⟩,⟨(R u93 Z1581 93),Z5644,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2669,Z7097,Z2669,Z2669⟩,Z3524⟩,⟨⟨(R u28 Z998 28),(R Z4889 u72 72),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨(R u103 Z2013 103),Z5978,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u88 Z2875 88),(R Z7622 u64 64),(R u88 Z2875 88),(R u88 Z2875 88)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3857,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u29 Z1051 29),Z5211,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u109 Z2110 109),Z6030,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2939 113),Z7794,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4270,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1278,Z5360,Z1278,Z1278⟩,⟨(R u45 Z2330 45),Z6426,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u28 Z3067 28)⟩,⟨⟨(R u76 Z501 76),Z4530,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u28 (R Z1434 u12 12) 28),Z5519,(R u28 (R Z1434 u12 12) 28),(R u28 (R Z1434 u12 12) 28)⟩,⟨(R u113 Z2550 113),Z6809,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3357⟩,⟨⟨Z883,(R Z4799 u72 72),Z883,Z883⟩,⟨(R u102 Z1755 102),Z5702,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R Z2757 u38 38),Z7266,(R Z2757 u38 38),(R Z2757 u38 38)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3886,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1117 u24 24),Z5243,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2182,Z6148,Z2182,Z2182⟩,Z2975⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4352,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u28 Z1323 28),Z5412,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6560,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3158⟩,⟨⟨(R u76 Z545 76),Z4656,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1491 93),Z5572,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2588 49),Z6860,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3425⟩,⟨⟨Z930,(R Z4822 u72 72),Z930,Z930⟩,⟨(R u36 Z1828 36),Z5748,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u102 Z2780 102),Z7371,(R u102 Z2780 102),(R u102 Z2780 102)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4025 u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1170 u24 24) u31 31),Z5296,(R (R Z1170 u24 24) u31 31),(R (R Z1170 u24 24) u31 31)⟩,⟨(R Z2236 u108 108),(R Z6232 u64 64),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z2994⟩,⟨⟨(R u103 Z345 103),Z4414,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u28 Z1362 28),Z5441,(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R u49 Z2490 49),Z6620,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u63 (R (R Z3237 u31 31) u61 61) 63)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4695,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1507 29),Z5603,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u36 Z2640 36),(R Z7000 u64 64),(R u36 Z2640 36),(R u36 Z2640 36)⟩,Z3493⟩,⟨⟨Z979,(R Z4847 u72 72),Z979,Z979⟩,⟨(R u102 Z1967 102),Z5864,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R Z2835 u127 127),Z7543,(R Z2835 u127 127),(R Z2835 u127 127)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4210,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1232 88),Z5324,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u44 (R Z2265 u12 12) 44),Z6364,(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,Z3033⟩,⟨⟨(R u65 Z446 65),Z4486,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1407 u92 92),Z5494,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u113 Z2515 113),(R Z6712 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3318⟩,⟨⟨(R u80 Z758 80),(R Z4773 u72 72),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1593 93),Z5650,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2677 u100 100),Z7105,(R Z2677 u100 100),(R Z2677 u100 100)⟩,Z3530⟩,⟨⟨(R u28 Z1009 28),(R Z4894 u72 72),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨(R u103 (R Z2025 u101 101) 103),Z5994,(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,⟨(R u88 Z2879 88),(R Z7632 u64 64),(R u88 Z2879 88),(R u88 Z2879 88)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3873,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1076 93),Z5219,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z2122 109),Z6068,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2953,(R Z7807 u64 64),Z2953,Z2953⟩⟩,⟨⟨(R u65 Z226 65),Z4306,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1292 93),Z5370,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6444,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3080⟩,⟨⟨Z524,Z4535,Z524,Z524⟩,⟨(R u28 (R Z1439 u12 12) 28),Z5528,(R u28 (R Z1439 u12 12) 28),(R u28 (R Z1439 u12 12) 28)⟩,⟨(R u113 Z2554 113),Z6839,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3385⟩,⟨⟨Z901,(R Z4806 u72 72),Z901,Z901⟩,⟨Z1765,Z5733,Z1765,Z1765⟩,⟨(R u102 Z2768 102),Z7314,(R u102 Z2768 102),(R u102 Z2768 102)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3989 u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1122 88),Z5253,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R Z2186 u108 108),Z6170,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z2982⟩,⟨⟨Z305,Z4363,Z305,Z305⟩,⟨Z1342,Z5420,Z1342,Z1342⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6570,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,(R Z3183 u61 61)⟩,⟨⟨Z550,Z4663,Z550,Z550⟩,⟨(R u93 Z1495 93),Z5577,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2603 113),(R Z6877 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3454⟩,⟨⟨Z934,(R Z4831 u72 72),Z934,Z934⟩,⟨(R u44 (R u36 Z1832 36) 44),Z5843,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R u63 Z2792 63),Z7493,(R u63 Z2792 63),(R u63 Z2792 63)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4032 u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1177 88),Z5301,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R Z2240 u108 108),Z6244,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z2998⟩,⟨⟨Z357,Z4444,Z357,Z357⟩,⟨(R u28 Z1369 28),Z5451,(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u49 Z2497 49),Z6656,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3304⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4703,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1527 93),Z5633,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2646,(R Z7030 u64 64),Z2646,Z2646⟩,Z3500⟩,⟨⟨Z985,(R Z4855 u72 72),Z985,Z985⟩,⟨(R u102 (R Z1972 u101 101) 102),Z5956,(R u102 (R Z1972 u101 101) 102),(R u102 (R Z1972 u101 101) 102)⟩,⟨Z2846,(R Z7560 u64 64),Z2846,Z2846⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4230,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1240 88),Z5335,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z6372,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,Z3045⟩,⟨⟨Z459,Z4493,Z459,Z459⟩,⟨(R Z1411 u92 92),Z5499,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2522,(R Z6747 u64 64),Z2522,Z2522⟩,Z3323⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z4780 u72 72),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u88 (R u80 Z1640 80) 88),Z5659,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u49 Z2682 49),(R Z7136 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3538⟩,⟨⟨Z1019,(R Z4899 u72 72),Z1019,Z1019⟩,⟨Z2030,Z6006,Z2030,Z2030⟩,⟨(R u88 Z2884 88),Z7742,(R u88 Z2884 88),(R u88 Z2884 88)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3878,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1088 93),Z5229,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u44 Z2150 44),Z6082,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2963,(R Z7847 u64 64),Z2963,Z2963⟩⟩,⟨⟨(R u14 Z249 14),Z4322,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u28 Z1309 28),Z5399,(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨(R u109 Z2358 109),Z6536,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3100 u92 92)⟩,⟨⟨Z531,Z4543,Z531,Z531⟩,⟨(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),Z5536,(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61)⟩,⟨(R u113 Z2558 113),Z6846,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3395⟩,⟨⟨Z908,(R Z4810 u72 72),Z908,Z908⟩,⟨(R u103 Z1810 103),Z5738,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u102 Z2772 102),(R Z7331 u64 64),(R u102 Z2772 102),(R u102 Z2772 102)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3998 u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1137 88),Z5263,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u44 Z2198 44),Z6182,(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z2986⟩,⟨⟨Z317,Z4378,Z317,Z317⟩,⟨Z1353,Z5427,Z1353,Z1353⟩,⟨Z2435,Z6584,Z2435,Z2435⟩,Z3205⟩,⟨⟨Z557,Z4675,Z557,Z557⟩,⟨(R u93 Z1499 93),Z5587,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2613 113),Z6891,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3460⟩,⟨⟨Z958,(R Z4835 u72 72),Z958,Z958⟩,⟨(R u44 (R u36 Z1836 36) 44),Z5848,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R Z2810 u39 39),Z7523,(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4042 u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u88 Z1182 88),Z5307,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u44 Z2245 44),Z6272,(R u44 Z2245 44),(R u44 Z2245 44)⟩,(R u63 Z3006 63)⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4450,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1376,Z5459,Z1376,Z1376⟩,⟨(R u113 Z2507 113),(R Z6672 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3308⟩,⟨⟨Z724,Z4715,Z724,Z724⟩,⟨(R u93 Z1533 93),Z5638,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2661,Z7086,Z2661,Z2661⟩,Z3506⟩,⟨⟨(R u28 Z991 28),(R Z4884 u72 72),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R u103 Z2008 103),Z5966,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2867,Z7599,Z2867,Z2867⟩,Z3794⟩⟩,⟨⟨⟨Z141,Z4242,Z141,Z141⟩,⟨(R u88 (R Z1250 u72 72) 88),Z5341,(R u88 (R Z1250 u72 72) 88),(R u88 (R Z1250 u72 72) 88)⟩,⟨(R u109 Z2317 109),Z6392,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3050 u127 127)⟩,⟨⟨(R u14 Z477 14),Z4498,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u28 Z1417 28),Z5504,(R u28 Z1417 28),(R u28 Z1417 28)⟩,⟨(R u49 Z2526 49),(R Z6778 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3328⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4785 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5689,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2734,Z7207,Z2734,Z2734⟩,Z3566⟩,⟨⟨(R u88 Z1027 88),Z5196,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z2050,Z6014,Z2050,Z2050⟩,⟨(R u49 Z2895 49),(R Z7765 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3852,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1042,Z5205,Z1042,Z1042⟩,⟨(R u102 Z2070 102),Z6024,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u113 Z2927 113),Z7782,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u76 Z181 76),Z4258,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u29 Z1255 29),Z5350,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2324 109),Z6412,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u28 Z3056 28)⟩,⟨⟨Z495,Z4526,Z495,Z495⟩,⟨(R u28 Z1426 28),Z5515,(R u28 Z1426 28),(R u28 Z1426 28)⟩,⟨(R u49 Z2531 49),Z6800,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3341⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4795 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5698,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2749,Z7251,Z2749,Z2749⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3883,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1105,Z5236,Z1105,Z1105⟩,⟨Z2171,Z6130,Z2171,Z2171⟩,Z2970⟩,⟨⟨(R Z270 u38 38),Z4349,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1317,Z5408,Z1317,Z1317⟩,⟨(R u45 Z2383 45),Z6550,(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u76 Z542 76),Z4652,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1488 93),Z5567,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2579 49),Z6854,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3417⟩,⟨⟨Z924,(R Z4819 u72 72),Z924,Z924⟩,⟨(R u44 (R u36 Z1823 36) 44),Z5744,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u102 Z2777 102),Z7364,(R u102 Z2777 102),(R u102 Z2777 102)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4007 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1164,Z5293,Z1164,Z1164⟩,⟨Z2230,Z6214,Z2230,Z2230⟩,Z2991⟩,⟨⟨(R u103 Z342 103),Z4403,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1358,Z5438,Z1358,Z1358⟩,⟨(R u80 Z2477 80),Z6606,(R u80 Z2477 80),(R u80 Z2477 80)⟩,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4686,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1504 29),Z5596,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2626,(R Z6970 u64 64),Z2626,Z2626⟩,Z3488⟩,⟨⟨Z968,(R Z4844 u72 72),Z968,Z968⟩,⟨(R u102 Z1962 102),Z5857,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u103 Z2823 103),(R Z7538 u64 64),(R u103 Z2823 103),(R u103 Z2823 103)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4202,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1228 88),Z5320,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u44 Z2254 44),Z6350,(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3023⟩,⟨⟨(R Z429 u13 13),Z4462,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1403,Z5490,Z1403,Z1403⟩,⟨(R u113 Z2512 113),(R Z6706 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z3314 u127 127)⟩,⟨⟨(R (R Z750 u13 13) u31 31),(R Z4770 u72 72),(R (R Z750 u13 13) u31 31),(R (R Z750 u13 13) u31 31)⟩,⟨(R u93 Z1582 93),Z5645,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2672,Z7099,Z2672,Z2672⟩,Z3525⟩,⟨⟨Z999,(R Z4890 u72 72),Z999,Z999⟩,⟨(R u103 Z2021 103),Z5980,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u88 Z2876 88),(R Z7626 u64 64),(R u88 Z2876 88),(R u88 Z2876 88)⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3861,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u29 Z1057 29),Z5215,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u109 Z2115 109),Z6034,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2942,(R Z7795 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u1 Z200 1),Z4294,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u93 Z1281 93),Z5367,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2332 45),Z6428,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u44 (R u28 Z3068 28) 44)⟩,⟨⟨Z505,Z4531,Z505,Z505⟩,⟨(R u28 (R Z1436 u12 12) 28),Z5521,(R u28 (R Z1436 u12 12) 28),(R u28 (R Z1436 u12 12) 28)⟩,⟨(R u113 Z2551 113),Z6810,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3372⟩,⟨⟨Z894,(R Z4800 u72 72),Z894,Z894⟩,⟨(R u102 Z1756 102),Z5703,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2762,Z7270,Z2762,Z2762⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3895 u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1118 u24 24),Z5244,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z2183 u108 108),Z6150,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z2976⟩,⟨⟨Z300,Z4354,Z300,Z300⟩,⟨Z1327,Z5413,Z1327,Z1327⟩,⟨(R u45 Z2395 45),Z6564,(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨(R u76 Z546 76),Z4659,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1492 93),Z5573,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2590 49),(R Z6862 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3427⟩,⟨⟨Z931,(R Z4823 u72 72),Z931,Z931⟩,⟨(R u44 (R u36 Z1829 36) 44),Z5750,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨Z2782,Z7375,Z2782,Z2782⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4029 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1172 u24 24) u31 31),Z5298,(R (R Z1172 u24 24) u31 31),(R (R Z1172 u24 24) u31 31)⟩,⟨(R Z2237 u108 108),Z6238,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z2995⟩,⟨⟨(R u103 Z346 103),Z4422,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u28 Z1363 28),Z5447,(R u28 Z1363 28),(R u28 Z1363 28)⟩,⟨(R u49 Z2492 49),(R Z6626 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3301⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4699,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5604,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u36 Z2642 36),Z7003,(R u36 Z2642 36),(R u36 Z2642 36)⟩,Z3495⟩,⟨⟨Z980,(R Z4852 u72 72),Z980,Z980⟩,⟨(R u102 Z1968 102),Z5866,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2840,Z7544,Z2840,Z2840⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4211,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1234 88),Z5328,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R u45 Z2297 45),Z6366,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3034⟩,⟨⟨(R u65 Z447 65),Z4488,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1408 u92 92),Z5495,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u113 Z2517 113),(R Z6730 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3319⟩,⟨⟨(R u80 Z760 80),(R Z4777 u72 72),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R Z1604 u127 127),Z5656,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2678 u100 100),(R Z7106 u64 64),(R Z2678 u100 100),(R Z2678 u100 100)⟩,Z3531⟩,⟨⟨(R Z1012 u24 24),(R Z4895 u72 72),(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨(R u103 (R Z2026 u101 101) 103),Z5996,(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,⟨(R u88 Z2881 88),Z7733,(R u88 Z2881 88),(R u88 Z2881 88)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3874,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1077 93),Z5220,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z2128 109),Z6070,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2958,Z7815,Z2958,Z2958⟩⟩,⟨⟨(R u65 Z232 65),Z4314,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1293 93),Z5371,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6446 u64 64),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3083⟩,⟨⟨Z525,Z4536,Z525,Z525⟩,⟨(R u29 Z1469 29),Z5529,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2555 113),Z6840,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3392⟩,⟨⟨Z905,(R Z4807 u72 72),Z905,Z905⟩,⟨(R Z1791 u39 39),Z5734,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2769,Z7318,Z2769,Z2769⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3990 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1124 88),Z5254,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R Z2188 u108 108),Z6172,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z2983⟩,⟨⟨Z306,Z4370,Z306,Z306⟩,⟨Z1343,Z5424,Z1343,Z1343⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6572,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3195⟩,⟨⟨Z551,Z4666,Z551,Z551⟩,⟨(R u93 Z1496 93),Z5578,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2604 113),(R Z6880 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3455⟩,⟨⟨Z936,(R Z4832 u72 72),Z936,Z936⟩,⟨(R u44 (R u36 Z1833 36) 44),Z5844,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u63 Z2796 63),Z7495,(R u63 Z2796 63),(R u63 Z2796 63)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4033 u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1179 88),Z5303,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z2241,Z6260,Z2241,Z2241⟩,Z2999⟩,⟨⟨Z360,Z4446,Z360,Z360⟩,⟨(R u28 Z1370 28),Z5452,(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R u49 Z2502 49),Z6660,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3305⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4704,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1528 93),Z5634,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u36 Z2647 36),(R Z7035 u64 64),(R u36 Z2647 36),(R u36 Z2647 36)⟩,Z3501⟩,⟨⟨Z986,(R Z4856 u72 72),Z986,Z986⟩,⟨(R u102 (R Z1973 u101 101) 102),Z5958,(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7563 u64 64),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4231,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1242 88),Z5337,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u109 Z2313 109),Z6378,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3046 u127 127)⟩,⟨⟨(R u14 Z465 14),Z4494,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1412,Z5500,Z1412,Z1412⟩,⟨(R u49 Z2523 49),(R Z6763 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3325⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z4781 u72 72),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u88 (R u80 Z1646 80) 88),Z5660,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u49 Z2688 49),Z7139,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3540⟩,⟨⟨(R u88 Z1021 88),(R Z4901 u72 72),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u36 Z2047 36),Z6008,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u88 Z2885 88),(R Z7747 u64 64),(R u88 Z2885 88),(R u88 Z2885 88)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3879,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1091,Z5230,Z1091,Z1091⟩,⟨(R u44 Z2151 44),Z6094,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2964,(R Z7851 u64 64),Z2964,Z2964⟩⟩,⟨⟨(R u14 Z255 14),Z4326,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u28 Z1310 28),Z5401,(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z6538,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,(R (R Z3101 u92 92) u108 108)⟩,⟨⟨(R Z533 u12 12),Z4546,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1484 93),Z5537,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2574,(R Z6847 u64 64),Z2574,Z2574⟩,Z3397⟩,⟨⟨Z920,(R Z4811 u72 72),Z920,Z920⟩,⟨(R Z1815 u100 100),Z5739,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2773,Z7353,Z2773,Z2773⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3999 u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1140,Z5264,Z1140,Z1140⟩,⟨(R u44 Z2199 44),Z6184,(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z2987⟩,⟨⟨Z321,Z4393,Z321,Z321⟩,⟨(R Z1354 u92 92),Z5428,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6588,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3206⟩,⟨⟨Z564,Z4676,Z564,Z564⟩,⟨Z1500,Z5591,Z1500,Z1500⟩,⟨(R u113 Z2614 113),Z6895,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3462⟩,⟨⟨Z959,(R Z4836 u72 72),Z959,Z959⟩,⟨(R u36 Z1837 36),Z5850,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u103 Z2816 103),Z7525,(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4043 u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1183 88),Z5308,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u44 (R u36 Z2247 36) 44),Z6274,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,(R u63 Z3011 63)⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4451,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1380,Z5460,Z1380,Z1380⟩,⟨(R u113 Z2508 113),Z6674,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3309⟩,⟨⟨(R (R (R Z745 u13 13) u16 16) u31 31),Z4722,(R (R (R Z745 u13 13) u16 16) u31 31),(R (R (R Z745 u13 13) u16 16) u31 31)⟩,⟨(R u93 Z1535 93),Z5639,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2663,Z7087,Z2663,Z2663⟩,Z3508⟩,⟨⟨Z992,(R Z4885 u72 72),Z992,Z992⟩,⟨(R u103 Z2009 103),Z5968,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u88 Z2870 88),(R Z7604 u64 64),(R u88 Z2870 88),(R u88 Z2870 88)⟩,Z3797⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4243,(R u36 Z154 36),(R u36 Z154 36)⟩,⟨(R u88 (R Z1251 u72 72) 88),Z5345,(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨(R u109 Z2318 109),Z6396,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R Z3051 u127 127)⟩,⟨⟨(R u14 Z478 14),Z4499,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u28 Z1418 28),Z5506,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u49 Z2527 49),Z6793,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3333⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4787 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5690,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2736,Z7209,Z2736,Z2736⟩,Z3574⟩,⟨⟨(R u88 Z1028 88),Z5197,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R (R Z2054 u38 38) u39 39),Z6016,(R (R Z2054 u38 38) u39 39),(R (R Z2054 u38 38) u39 39)⟩,⟨(R u49 Z2901 49),(R Z7767 u64 64),(R u49 Z2901 49),(R u49 Z2901 49)⟩,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3854,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u29 Z1044 29),Z5206,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2083,(R Z6026 u64 64),Z2083,Z2083⟩,⟨(R u113 Z2928 113),(R Z7786 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),Z4262,(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R u29 Z1266 29),Z5358,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 (R Z2328 u101 101) 109),Z6416,(R u109 (R Z2328 u101 101) 109),(R u109 (R Z2328 u101 101) 109)⟩,(R u28 Z3061 28)⟩,⟨⟨(R u76 Z499 76),Z4527,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u28 Z1428 28),Z5516,(R u28 Z1428 28),(R u28 Z1428 28)⟩,⟨(R u49 Z2532 49),(R Z6805 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3351⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4796 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1712,Z5699,Z1712,Z1712⟩,⟨Z2752,Z7259,Z2752,Z2752⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3884,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1114,Z5240,Z1114,Z1114⟩,⟨Z2179,Z6136,Z2179,Z2179⟩,Z2972⟩,⟨⟨(R u102 Z283 102),Z4350,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u28 Z1321 28),Z5409,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6552,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u76 Z543 76),Z4654,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1489 93),Z5568,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2586 49),(R Z6855 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3418⟩,⟨⟨Z926,(R Z4820 u72 72),Z926,Z926⟩,⟨(R u44 (R u36 Z1826 36) 44),Z5745,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨Z2778,Z7367,Z2778,Z2778⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4022 u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1167,Z5294,Z1167,Z1167⟩,⟨Z2232,Z6224,Z2232,Z2232⟩,Z2992⟩,⟨⟨Z343,Z4404,Z343,Z343⟩,⟨(R Z1359 u92 92),Z5439,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u80 Z2481 80),Z6608,(R u80 Z2481 80),(R u80 Z2481 80)⟩,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4687,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u29 Z1505 29),Z5601,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2628,Z6992,Z2628,Z2628⟩,Z3489⟩,⟨⟨Z970,(R Z4845 u72 72),Z970,Z970⟩,⟨(R u102 Z1963 102),Z5858,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u103 Z2829 103),Z7540,(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4203,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1229 88),Z5321,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u44 (R u36 Z2256 36) 44),Z6352,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,Z3028⟩,⟨⟨(R u65 Z440 65),Z4463,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1404,Z5491,Z1404,Z1404⟩,⟨(R u113 Z2513 113),(R Z6708 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R Z3315 u127 127)⟩,⟨⟨(R u80 Z755 80),(R Z4771 u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1590 93),Z5647,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2675 u100 100),Z7101,(R Z2675 u100 100),(R Z2675 u100 100)⟩,Z3527⟩,⟨⟨(R u28 Z1003 28),(R Z4891 u72 72),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R u103 Z2022 103),Z5990,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2877,(R Z7629 u64 64),Z2877,Z2877⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3866,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1065,Z5216,Z1065,Z1065⟩,⟨(R u109 Z2116 109),Z6046,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2946,Z7805,Z2946,Z2946⟩⟩,⟨⟨(R u1 Z206 1),Z4296,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u93 Z1286 93),Z5368,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6430,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,(R u44 (R u28 Z3072 28) 44)⟩,⟨⟨(R Z510 u78 78),Z4533,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u28 (R Z1437 u12 12) 28),Z5526,(R u28 (R Z1437 u12 12) 28),(R u28 (R Z1437 u12 12) 28)⟩,⟨(R u113 Z2552 113),Z6812,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3375⟩,⟨⟨Z895,(R Z4801 u72 72),Z895,Z895⟩,⟨(R u102 Z1757 102),Z5705,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u102 Z2763 102),(R Z7286 u64 64),(R u102 Z2763 102),(R u102 Z2763 102)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3982 u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1119 u24 24),Z5245,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z2184 u108 108),(R Z6166 u64 64),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z2978⟩,⟨⟨Z302,Z4358,Z302,Z302⟩,⟨Z1332,Z5418,Z1332,Z1332⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6566 u64 64),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨(R u76 Z547 76),Z4660,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1493 93),Z5574,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2591 49),Z6871,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3451⟩,⟨⟨Z932,(R Z4824 u72 72),Z932,Z932⟩,⟨(R u36 Z1830 36),Z5838,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2787,(R Z7376 u64 64),Z2787,Z2787⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4030 u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1173 u24 24) u31 31),Z5299,(R (R Z1173 u24 24) u31 31),(R (R Z1173 u24 24) u31 31)⟩,⟨(R Z2238 u108 108),Z6240,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z2996⟩,⟨⟨(R Z347 u72 72),Z4426,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u28 Z1364 28),Z5449,(R u28 Z1364 28),(R u28 Z1364 28)⟩,⟨(R u49 Z2494 49),(R Z6628 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3302⟩,⟨⟨(R u14 Z689 14),Z4700,(R u14 Z689 14),(R u14 Z689 14)⟩,⟨(R u29 Z1509 29),Z5605,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u36 Z2644 36),(R Z7008 u64 64),(R u36 Z2644 36),(R u36 Z2644 36)⟩,Z3496⟩,⟨⟨Z983,(R Z4853 u72 72),Z983,Z983⟩,⟨(R u102 Z1969 102),Z5869,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2841,(R Z7545 u64 64),Z2841,Z2841⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4227,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1236 88),Z5333,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u45 Z2298 45),Z6368,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3035⟩,⟨⟨(R u65 Z452 65),Z4490,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1409 u92 92),Z5496,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u113 Z2519 113),Z6735,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3320⟩,⟨⟨Z776,(R Z4778 u72 72),Z776,Z776⟩,⟨Z1606,Z5657,Z1606,Z1606⟩,⟨(R Z2679 u100 100),Z7128,(R Z2679 u100 100),(R Z2679 u100 100)⟩,Z3533⟩,⟨⟨(R u88 Z1016 88),(R Z4896 u72 72),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u103 (R Z2027 u101 101) 103),Z5998,(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,⟨(R u88 Z2882 88),Z7735,(R u88 Z2882 88),(R u88 Z2882 88)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3875,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1082 93),Z5222,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2133,Z6078,Z2133,Z2133⟩,⟨Z2959,(R Z7816 u64 64),Z2959,Z2959⟩⟩,⟨⟨(R Z244 u101 101),Z4318,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨Z1304,Z5397,Z1304,Z1304⟩,⟨(R u109 Z2356 109),(R Z6448 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3089⟩,⟨⟨Z529,Z4538,Z529,Z529⟩,⟨(R u29 Z1470 29),Z5530,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2556 113),Z6842,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3393⟩,⟨⟨Z906,(R Z4808 u72 72),Z906,Z906⟩,⟨(R u103 Z1808 103),Z5735,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u102 Z2770 102),(R Z7319 u64 64),(R u102 Z2770 102),(R u102 Z2770 102)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3994 u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1133 88),Z5261,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2189,Z6178,Z2189,Z2189⟩,Z2984⟩,⟨⟨Z308,Z4371,Z308,Z308⟩,⟨Z1350,Z5425,Z1350,Z1350⟩,⟨(R u109 Z2421 109),Z6580,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3199⟩,⟨⟨Z554,Z4667,Z554,Z554⟩,⟨(R u93 Z1497 93),Z5579,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2605 113),(R Z6882 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3456⟩,⟨⟨Z941,(R Z4833 u72 72),Z941,Z941⟩,⟨(R u36 Z1834 36),Z5845,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u63 Z2802 63),(R Z7500 u64 64),(R u63 Z2802 63),(R u63 Z2802 63)⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4034 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1180 88),Z5304,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u44 Z2243 44),Z6264,(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R u63 Z3000 63)⟩,⟨⟨Z366,Z4447,Z366,Z366⟩,⟨Z1374,Z5457,Z1374,Z1374⟩,⟨(R u49 Z2505 49),Z6664,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3306⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4710,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1530 93),Z5635,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2650,Z7055,Z2650,Z2650⟩,Z3503⟩,⟨⟨Z988,(R Z4857 u72 72),Z988,Z988⟩,⟨(R u102 (R Z1974 u101 101) 102),Z5962,(R u102 (R Z1974 u101 101) 102),(R u102 (R Z1974 u101 101) 102)⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7565 u64 64),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4235,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1245 88),Z5338,(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨(R u109 Z2314 109),Z6380,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3047 u127 127)⟩,⟨⟨(R u14 Z466 14),Z4495,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u28 Z1414 28),Z5501,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u49 Z2524 49),Z6766,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3326⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),(R Z4782 u72 72),(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R u88 (R u80 Z1652 80) 88),Z5661,(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨(R u113 Z2708 113),(R Z7144 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3542⟩,⟨⟨(R u88 Z1022 88),Z5193,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u36 Z2048 36),Z6010,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u88 Z2886 88),(R Z7758 u64 64),(R u88 Z2886 88),(R u88 Z2886 88)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3880,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1095,Z5231,Z1095,Z1095⟩,⟨(R u44 Z2152 44),(R Z6098 u64 64),(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z2965⟩,⟨⟨(R u14 Z258 14),Z4341,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u28 Z1311 28),Z5403,(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨(R u109 Z2361 109),Z6540,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R (R Z3102 u92 92) u108 108)⟩,⟨⟨(R Z536 u12 12),Z4547,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1485 93),Z5538,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2575,Z6848,Z2575,Z2575⟩,Z3401⟩,⟨⟨Z921,(R Z4813 u72 72),Z921,Z921⟩,⟨(R u44 (R u36 Z1820 36) 44),Z5740,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u102 Z2774 102),Z7356,(R u102 Z2774 102),(R u102 Z2774 102)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4002 u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1146,Z5265,Z1146,Z1146⟩,⟨Z2209,Z6204,Z2209,Z2209⟩,Z2988⟩,⟨⟨(R Z323 u39 39),Z4397,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R Z1355 u92 92),Z5429,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u80 Z2470 80),Z6596,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3207⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4677,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1501 29),Z5593,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2615 113),(R Z6931 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3464⟩,⟨⟨Z960,(R Z4838 u72 72),Z960,Z960⟩,⟨(R u44 (R u36 Z1838 36) 44),Z5853,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨Z2817,(R Z7530 u64 64),Z2817,Z2817⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4190,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 Z1184 88),Z5310,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u44 Z2248 44),Z6288,(R u44 Z2248 44),(R u44 Z2248 44)⟩,(R u63 Z3012 63)⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4452,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R Z1386 u31 31),Z5461,(R Z1386 u31 31),(R Z1386 u31 31)⟩,⟨(R u113 Z2509 113),(R Z6688 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z3311 u127 127)⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4723,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R Z1552 u78 78),Z5641,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨Z2665,Z7089,Z2665,Z2665⟩,Z3510⟩,⟨⟨Z993,(R Z4886 u72 72),Z993,Z993⟩,⟨(R u103 Z2010 103),Z5974,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2871,Z7606,Z2871,Z2871⟩,Z3810⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4246,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u88 (R Z1252 u72 72) 88),Z5347,(R u88 (R Z1252 u72 72) 88),(R u88 (R Z1252 u72 72) 88)⟩,⟨(R u109 Z2320 109),(R Z6398 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3052⟩,⟨⟨(R Z483 u12 12),Z4502,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u28 Z1420 28),Z5509,(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨(R u49 Z2528 49),Z6796,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3335⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4792 u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5691,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2743,(R Z7214 u64 64),Z2743,Z2743⟩,Z3575⟩,⟨⟨Z1031,Z5201,Z1031,Z1031⟩,⟨(R u103 (R u102 Z2058 102) 103),Z6018,(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,⟨(R u49 Z2908 49),Z7770,(R u49 Z2908 49),(R u49 Z2908 49)⟩,Z3845⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3855,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u29 Z1050 29),Z5208,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u45 Z2084 45),(R Z6028 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2933 113),(R Z7790 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z194,Z4266,Z194,Z194⟩,⟨(R u29 Z1267 29),Z5359,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2329,Z6420,Z2329,Z2329⟩,(R u44 (R u28 Z3062 28) 44)⟩,⟨⟨(R u76 Z500 76),Z4528,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u28 Z1431 28),Z5517,(R u28 Z1431 28),(R u28 Z1431 28)⟩,⟨(R u113 Z2549 113),Z6808,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3352⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4797 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1737 u38 38),Z5700,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2755 u38 38),(R Z7264 u64 64),(R Z2755 u38 38),(R Z2755 u38 38)⟩,Z3591⟩⟩,⟨⟨⟨Z35,Z3885,Z35,Z35⟩,⟨(R Z1116 u24 24),Z5242,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2180,Z6138,Z2180,Z2180⟩,Z2973⟩,⟨⟨(R u102 Z292 102),Z4351,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u28 Z1322 28),Z5410,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u45 Z2386 45),Z6556,(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u76 Z544 76),Z4655,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1490 93),Z5570,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2587 49),Z6857,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3424⟩,⟨⟨Z927,(R Z4821 u72 72),Z927,Z927⟩,⟨(R u44 (R u36 Z1827 36) 44),Z5747,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u102 Z2779 102),(R Z7369 u64 64),(R u102 Z2779 102),(R u102 Z2779 102)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4023 u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1169 u24 24) u31 31),Z5295,(R (R Z1169 u24 24) u31 31),(R (R Z1169 u24 24) u31 31)⟩,⟨Z2235,(R Z6230 u64 64),Z2235,Z2235⟩,Z2993⟩,⟨⟨(R u103 Z344 103),Z4406,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1360,Z5440,Z1360,Z1360⟩,⟨(R Z2482 u108 108),Z6610,(R Z2482 u108 108),(R Z2482 u108 108)⟩,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4693,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5602,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨Z2633,Z6995,Z2633,Z2633⟩,Z3491⟩,⟨⟨Z971,(R Z4846 u72 72),Z971,Z971⟩,⟨(R u102 Z1966 102),Z5863,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u103 Z2832 103),Z7542,(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4206,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1231 88),Z5322,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u44 (R u36 Z2259 36) 44),Z6362,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,Z3029⟩,⟨⟨(R u65 Z441 65),Z4470,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1406,Z5492,Z1406,Z1406⟩,⟨(R u113 Z2514 113),(R Z6710 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3317⟩,⟨⟨(R u80 Z757 80),(R Z4772 u72 72),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1591 93),Z5648,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2676,Z7102,Z2676,Z2676⟩,Z3528⟩,⟨⟨(R u28 Z1004 28),(R Z4892 u72 72),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R u103 (R Z2024 u101 101) 103),Z5992,(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,⟨Z2878,(R Z7631 u64 64),Z2878,Z2878⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1070 93),Z5217,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z2121 109),Z6050,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2952,Z7806,Z2952,Z2952⟩⟩,⟨⟨(R u65 Z221 65),Z4298,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1287 93),Z5369,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2335 45),Z6440,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3079⟩,⟨⟨Z512,Z4534,Z512,Z512⟩,⟨(R u28 (R Z1438 u12 12) 28),Z5527,(R u28 (R Z1438 u12 12) 28),(R u28 (R Z1438 u12 12) 28)⟩,⟨(R u113 Z2553 113),(R Z6817 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3382⟩,⟨⟨Z896,(R Z4802 u72 72),Z896,Z896⟩,⟨(R Z1762 u100 100),Z5732,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2764,Z7312,Z2764,Z2764⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3986 u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1121 u24 24),Z5252,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z2185 u108 108),(R Z6168 u64 64),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z2979⟩,⟨⟨Z303,Z4362,Z303,Z303⟩,⟨Z1341,Z5419,Z1341,Z1341⟩,⟨(R u109 Z2409 109),(R Z6568 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u76 Z548 76),Z4662,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1494 93),Z5575,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2602 113),(R Z6873 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3452⟩,⟨⟨Z933,(R Z4827 u72 72),Z933,Z933⟩,⟨(R u36 Z1831 36),Z5839,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u63 Z2789 63),Z7395,(R u63 Z2789 63),(R u63 Z2789 63)⟩,Z3690⟩⟩,⟨⟨⟨Z88,(R Z4031 u72 72),Z88,Z88⟩,⟨(R u88 Z1175 88),Z5300,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R Z2239 u108 108),Z6242,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z2997⟩,⟨⟨Z354,Z4442,Z354,Z354⟩,⟨(R u28 Z1368 28),Z5450,(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R u49 Z2496 49),Z6654,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3303⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4702,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5606,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u36 Z2645 36),(R Z7026 u64 64),(R u36 Z2645 36),(R u36 Z2645 36)⟩,Z3498⟩,⟨⟨Z984,(R Z4854 u72 72),Z984,Z984⟩,⟨(R u102 (R Z1971 u101 101) 102),Z5954,(R u102 (R Z1971 u101 101) 102),(R u102 (R Z1971 u101 101) 102)⟩,⟨Z2843,(R Z7556 u64 64),Z2843,Z2843⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4228,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1238 88),Z5334,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u45 Z2302 45),Z6370,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3041⟩,⟨⟨Z455,Z4491,Z455,Z455⟩,⟨(R Z1410 u92 92),Z5497,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u113 Z2521 113),Z6742,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3321⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R Z4779 u72 72),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),Z5658,(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64)⟩,⟨(R Z2680 u100 100),Z7131,(R Z2680 u100 100),(R Z2680 u100 100)⟩,Z3536⟩,⟨⟨Z1018,(R Z4898 u72 72),Z1018,Z1018⟩,⟨(R u103 (R Z2029 u101 101) 103),Z6000,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨Z2883,(R Z7740 u64 64),Z2883,Z2883⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3877,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1083 93),Z5224,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2136,Z6080,Z2136,Z2136⟩,⟨Z2962,Z7840,Z2962,Z2962⟩⟩,⟨⟨Z247,Z4319,Z247,Z247⟩,⟨Z1307,Z5398,Z1307,Z1307⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6534,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,(R Z3099 u108 108)⟩,⟨⟨Z530,Z4542,Z530,Z530⟩,⟨(R u29 Z1477 29),Z5535,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2557 113),Z6845,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3394⟩,⟨⟨Z907,(R Z4809 u72 72),Z907,Z907⟩,⟨(R u103 Z1809 103),Z5736,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2771,Z7323,Z2771,Z2771⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3997 u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1134 88),Z5262,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u44 Z2197 44),Z6180,(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z2985⟩,⟨⟨Z314,Z4374,Z314,Z314⟩,⟨Z1352,Z5426,Z1352,Z1352⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6582,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3202⟩,⟨⟨Z555,Z4674,Z555,Z555⟩,⟨(R u93 Z1498 93),Z5582,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2612 113),Z6888,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3458⟩,⟨⟨Z957,(R Z4834 u72 72),Z957,Z957⟩,⟨(R u44 (R u36 Z1835 36) 44),Z5847,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R u63 Z2805 63),Z7522,(R u63 Z2805 63),(R u63 Z2805 63)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4038 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1181 88),Z5305,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u44 (R u36 Z2244 36) 44),Z6270,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,(R u63 Z3005 63)⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4449,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1375,Z5458,Z1375,Z1375⟩,⟨(R u113 Z2506 113),Z6668,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3307⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4714,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1531 93),Z5636,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2659,Z7082,Z2659,Z2659⟩,Z3505⟩,⟨⟨Z989,(R Z4883 u72 72),Z989,Z989⟩,⟨(R u102 (R Z1975 u101 101) 102),Z5964,(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7596 u64 64),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,Z3793⟩⟩,⟨⟨⟨Z139,Z4238,Z139,Z139⟩,⟨(R u88 (R Z1248 u72 72) 88),Z5340,(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨(R u109 Z2316 109),Z6382,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3048 u127 127)⟩,⟨⟨(R u14 Z476 14),Z4496,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u28 Z1415 28),Z5503,(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R u49 Z2525 49),Z6770,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3327⟩,⟨⟨Z830,(R Z4784 u72 72),Z830,Z830⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5688,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2731 u101 101),(R Z7162 u64 64),(R Z2731 u101 101),(R Z2731 u101 101)⟩,Z3561⟩,⟨⟨Z1025,Z5194,Z1025,Z1025⟩,⟨(R u36 Z2049 36),Z6012,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2887,(R Z7762 u64 64),Z2887,Z2887⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3881,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1101,Z5232,Z1101,Z1101⟩,⟨Z2161,(R Z6100 u64 64),Z2161,Z2161⟩,Z2968⟩,⟨⟨(R u14 Z261 14),Z4344,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1315,Z5404,Z1315,Z1315⟩,⟨(R u109 (R u102 Z2363 102) 109),Z6546,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,(R (R Z3103 u92 92) u108 108)⟩,⟨⟨(R u76 Z539 76),Z4650,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1486 93),Z5539,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2576 49),Z6850,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3412⟩,⟨⟨Z922,(R Z4814 u72 72),Z922,Z922⟩,⟨(R u36 Z1821 36),Z5741,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2775,(R Z7361 u64 64),Z2775,Z2775⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4003 u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1148,Z5266,Z1148,Z1148⟩,⟨Z2215,Z6210,Z2215,Z2215⟩,Z2989⟩,⟨⟨Z340,Z4401,Z340,Z340⟩,⟨(R Z1356 u92 92),Z5432,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u80 Z2471 80),(R Z6598 u64 64),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3208⟩,⟨⟨(R u76 Z593 76),Z4682,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1502 29),Z5594,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2616 113),Z6953,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3465⟩,⟨⟨Z962,(R Z4842 u72 72),Z962,Z962⟩,⟨(R (R Z1894 u38 38) u39 39),Z5854,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u103 Z2819 103),Z7531,(R u103 Z2819 103),(R u103 Z2819 103)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4194,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1193,Z5314,Z1193,Z1193⟩,⟨(R u44 (R u36 Z2250 36) 44),(R Z6290 u64 64),(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,(R u63 Z3017 63)⟩,⟨⟨(R u1 Z408 1),Z4454,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1400,Z5462,Z1400,Z1400⟩,⟨(R u113 Z2510 113),(R Z6700 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R Z3312 u127 127)⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u31 31),(R Z4768 u72 72),(R (R (R Z747 u13 13) u16 16) u31 31),(R (R (R Z747 u13 13) u16 16) u31 31)⟩,⟨(R u93 Z1580 93),Z5643,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2667,(R Z7094 u64 64),Z2667,Z2667⟩,Z3521⟩,⟨⟨(R u28 Z997 28),(R Z4887 u72 72),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨(R u103 Z2012 103),Z5976,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u88 Z2873 88),(R Z7611 u64 64),(R u88 Z2873 88),(R u88 Z2873 88)⟩,Z3811⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4247,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u88 (R Z1253 u72 72) 88),Z5348,(R u88 (R Z1253 u72 72) 88),(R u88 (R Z1253 u72 72) 88)⟩,⟨(R u109 Z2321 109),(R Z6400 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3054⟩,⟨⟨(R u76 Z488 76),Z4506,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u28 Z1422 28),Z5510,(R u28 Z1422 28),(R u28 Z1422 28)⟩,⟨(R u49 Z2529 49),Z6797,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3337⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4793 u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5693,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2745,(R Z7226 u64 64),Z2745,Z2745⟩,Z3581⟩,⟨⟨(R u88 Z1034 88),Z5203,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u103 (R u102 Z2059 102) 103),Z6020,(R u103 (R u102 Z2059 102) 103),(R u103 (R u102 Z2059 102) 103)⟩,⟨(R Z2916 u61 61),Z7774,(R Z2916 u61 61),(R Z2916 u61 61)⟩,Z3847⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30386 ok30386)
