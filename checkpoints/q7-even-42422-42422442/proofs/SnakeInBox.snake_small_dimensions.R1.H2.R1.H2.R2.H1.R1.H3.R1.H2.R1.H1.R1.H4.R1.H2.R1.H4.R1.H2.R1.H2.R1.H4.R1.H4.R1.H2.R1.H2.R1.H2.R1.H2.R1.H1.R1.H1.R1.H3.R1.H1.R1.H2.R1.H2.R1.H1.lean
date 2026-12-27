import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s40060 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293521) (lf 91270471270436) (lf 57349)) (node (lf 86441664369572064459407374) (lf 117657408552976) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4228243487) (lf 8855355984270085161004) (lf 4228243487) (lf 4228243487)) (node (lf 7315693605) (lf 140748495478820) (lf 7315693605) (lf 7315693605))) (node (node (lf 1122313) (lf 1080943082922598416) (lf 134155988795496) (lf 1122313)) (node (lf 1044936279962452104) (lf 1008911876090232856) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 127557845942408) (lf 8855355995265201438784) (lf 127557845942408) (lf 127557845942408)) (node (lf 132507057823917) (lf 1098987171132375110) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9961448981879765196810) (lf 878297596391964716) (lf 1098997064119550032) (lf 9961448981879765196810)) (node (lf 92487031301390908245950482) (lf 105563585773596) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102762974726248130400632852) (lf 891797947766325260) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986798679) (lf 101164197019656) (lf 7986798679) (lf 7986798679))) (node (node (lf 98966046916740) (lf 1080943082922508304) (lf 98966046916740) (lf 98966046916740)) (node (lf 1515577) (lf 131951999451166) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 10403102742) (lf 1810525) (lf 1810525)) (node (lf 3424537) (lf 135249460641806) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1335435) (lf 3375457) (lf 118758396592166) (lf 1335435)) (node (lf 10773132750418740527108) (lf 774706000279355416) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 140750441922748) (lf 7896071250339426730030) (lf 140750441922748) (lf 140750441922748)) (node (lf 7449944167) (lf 1098969578946330662) (lf 7449944167) (lf 7449944167))) (node (node (lf 1138699) (lf 112163272884248) (lf 9076689887159191650340) (lf 1138699)) (node (lf 130303739125925) (lf 756691609286066204) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344237589254090412032012) (lf 1080981565829988436) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175194343) (lf 135250333057104) (lf 16175194343) (lf 16175194343))) (node (node (lf 11745222791) (lf 918829992434565166) (lf 8781713156148537688168) (lf 11745222791)) (node (lf 93091568025198314593337364) (lf 864783498035593246) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441748167) (lf 1130485979371716622) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852597305) (lf 9002893888271801679880) (lf 7852597305) (lf 7852597305))) (node (node (lf 100615985488007) (lf 7084261372214724771856) (lf 100615985488007) (lf 100615985488007)) (node (lf 105565532897460) (lf 918833291304992820) (lf 105565532897460) (lf 105565532897460)) (node (lf 6376054815) (lf 1130537656955863062) (lf 6376054815) (lf 6376054815)) (node (lf 3309861) (lf 130851816718356) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9463472261) (lf 3309933) (lf 17181376568) (lf 9463472261)) (node (lf 8412526040113556504708) (lf 810742494416699416) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11953940565910645915652) (lf 7527136372163099492404) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040911015) (lf 1130534360702631992) (lf 16040911015) (lf 16040911015))) (node (node (lf 42333143932933) (lf 810737553593761820) (lf 9002893914660080746552) (lf 42333143932933)) (node (lf 7449468943) (lf 918826693429919772) (lf 7449468943) (lf 7449468943)) (node (lf 13624729743) (lf 1130494775062216712) (lf 13624729743) (lf 13624729743)) (node (lf 132507192107241) (lf 1130537662458789992) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 79724123619464) (lf 12885450816) (lf 79724123619464) (lf 79724123619464)) (node (lf 9002857884217955877012) (lf 7527055295275178770462) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1777753) (lf 1130531059349127182) (lf 1777753) (lf 1777753)) (node (lf 17248944320) (lf 101164465455116) (lf 17248944320) (lf 17248944320))) (node (node (lf 48929945329673) (lf 6641602564839673528336) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564851) (lf 123156577386580) (lf 1564851) (lf 1564851)) (node (lf 141302345474265) (lf 2056272) (lf 141302345474265) (lf 141302345474265)) (node (lf 3359031) (lf 9076897043945958047764) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2617368583) (lf 3408255) (lf 17181491270) (lf 2617368583)) (node (lf 8486322021408760414342) (lf 819754091852234776) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15503909063) (lf 7896071254737473241142) (lf 15503909063) (lf 15503909063)) (node (lf 7449976939) (lf 1130534361507938372) (lf 7449976939) (lf 7449976939))) (node (node (lf 95118293049477) (lf 1080971123556745246) (lf 1153049060304551992) (lf 95118293049477)) (node (lf 4362461229) (lf 6715425576528734748700) (lf 4362461229) (lf 4362461229)) (node (lf 1513262256791060496) (lf 1130537656016338952) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 2007157) (lf 6789032397843495747592) (lf 2007157) (lf 2007157))) (node (node (lf 7748434236364146507923) (lf 15033172035) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091735) (lf 8855256897381701435422) (lf 105015777091735) (lf 105015777091735)) (node (lf 12765570287955020955674) (lf 828747553519894548) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3211529) (lf 972854491232206860) (lf 3211529) (lf 3211529))) (node (node (lf 1286173) (lf 8855247882485865283600) (lf 1286173) (lf 1286173)) (node (lf 4094074909) (lf 810742496564248620) (lf 4094074909) (lf 4094074909)) (node (lf 1990887) (lf 747687708499165220) (lf 1990887) (lf 1990887)) (node (lf 3293509) (lf 747680006884605974) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 548871) (lf 3391829) (lf 11006509092) (lf 548871)) (node (lf 999903581552459926) (lf 92369445945368) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575599) (lf 117659287601196) (lf 12953575599) (lf 12953575599)) (node (lf 15906709733) (lf 891803996086911014) (lf 15906709733) (lf 15906709733))) (node (node (lf 1188959098322862084) (lf 9664225296) (lf 135255768875116) (lf 1188959098322862084)) (node (lf 11611234443) (lf 963882476215304216) (lf 11611234443) (lf 11611234443)) (node (lf 12175328511995280900106) (lf 12885590080) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1080994218402152620) (lf 140750777180230) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 9731956875) (lf 819749693805658147) (lf 1071984262045827152) (lf 9731956875)) (node (lf 12282388627) (lf 963856087936303132) (lf 12282388627) (lf 12282388627)) (node (lf 48934106587207) (lf 1044920335097200652) (lf 48934106587207) (lf 48934106587207)) (node (lf 135805928259766) (lf 129751499767816) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 17044108140563) (lf 6346382602065745772560) (lf 17044108140563) (lf 17044108140563)) (node (lf 35737953558553) (lf 1008900885806055468) (lf 35737953558553) (lf 35737953558553)) (node (lf 6241820749) (lf 1130504671606538262) (lf 6241820749) (lf 6241820749)) (node (lf 3440925) (lf 9003074035555431710734) (lf 3440925) (lf 3440925)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 134151559610406) (lf 7158066364012550996100)) (node (lf 88255274414894044026257412) (lf 86867055984664) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 581699) (lf 7896125293534955274286) (lf 581699) (lf 581699)) (node (lf 7986864231) (lf 140754334040102) (lf 7986864231) (lf 7986864231))) (node (node (lf 11476770955) (lf 131954482479128) (lf 8707908128071660404772) (lf 11476770955)) (node (lf 130303739076749) (lf 6715326497336932417564) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871693) (lf 16107044948) (lf 130305886871693) (lf 130305886871693)) (node (lf 1080995317913796782) (lf 1130531064315183192) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 9346855575561) (lf 11678277678) (lf 1153056760107286632) (lf 9346855575561)) (node (lf 101716973740181) (lf 1080956280149770270) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804250415303) (lf 747682759824424974) (lf 135804250415303) (lf 135804250415303)) (node (lf 1693418338862694456) (lf 140746615816200) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 819742003734659206) (lf 86871082516496) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 516157) (lf 864791195288076342) (lf 516157) (lf 516157)) (node (lf 15101321375) (lf 16845668388) (lf 15101321375) (lf 15101321375)) (node (lf 3227943) (lf 9002839851673342902292) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000375941) (lf 3342703) (lf 127556503011396) (lf 10000375941)) (node (lf 10847144907794593103878) (lf 94563637493784) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15369543813) (lf 105565196386356) (lf 15369543813) (lf 15369543813)) (node (lf 9076870068535266164902) (lf 140749837656120) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 86321394720907) (lf 963856087936163868) (lf 972878680488017976) (lf 86321394720907)) (node (lf 131403384971431) (lf 11275567132) (lf 131403384971431) (lf 131403384971431)) (node (lf 16040845455) (lf 891797947497889800) (lf 16040845455) (lf 16040845455)) (node (lf 132507124990184) (lf 1130537662727225452) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 9731948680) (lf 13691543628) (lf 9731948680) (lf 9731948680)) (node (lf 34638441930791) (lf 8855220868584682405918) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510288983) (lf 1130534357884059662) (lf 6510288983) (lf 6510288983)) (node (lf 141303352131776) (lf 118756651761676) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 10330573028832560988180) (lf 774698306382430224) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1466539) (lf 14362673238) (lf 1466539) (lf 1466539)) (node (lf 140752589668568) (lf 15570526312) (lf 140752589668568) (lf 140752589668568)) (node (lf 3506491) (lf 101165136543766) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4765048839) (lf 107212047581200) (lf 15972810832) (lf 4765048839)) (node (lf 128104447402149) (lf 963869282075574296) (lf 128104447402149) (lf 128104447402149)) (node (lf 13356277897) (lf 918834385179476022) (lf 13356277897) (lf 13356277897)) (node (lf 15906726059) (lf 1130538759554515012) (lf 15906726059) (lf 15906726059))) (node (node (lf 6346382602072256233604) (lf 94569275613228) (lf 1153055657374416952) (lf 6346382602072256233604)) (node (lf 7583834159) (lf 7896017197248293535772) (lf 7583834159) (lf 7583834159)) (node (lf 1728595) (lf 698136016963354636) (lf 1728595) (lf 1728595)) (node (lf 134706416615604) (lf 1152998479547695112) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 46731190509587) (lf 16107724912) (lf 46731190509587) (lf 46731190509587)) (node (lf 100617327796375) (lf 7896071241543333707806) (lf 100617327796375) (lf 100617327796375)) (node (lf 2056413) (lf 891797948303196180) (lf 2056413) (lf 2056413)) (node (lf 3490059) (lf 9002677718788222386190) (lf 3490059) (lf 3490059))) (node (node (lf 10478164998020038606860) (lf 819734302656217104) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953559197) (lf 7084369473998944649260) (lf 12953559197) (lf 12953559197)) (node (lf 1925315) (lf 882795697320525860) (lf 1925315) (lf 1925315)) (node (lf 3227975) (lf 9002839852772854530070) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204357) (lf 3359063) (lf 130852890460196) (lf 1204357)) (node (lf 319523) (lf 819740897712504856) (lf 319523) (lf 319523)) (node (lf 12819226783) (lf 7084369475098456277038) (lf 12819226783) (lf 12819226783)) (node (lf 16443613413) (lf 972868789379727398) (lf 16443613413) (lf 16443613413))) (node (node (lf 92918464454791) (lf 107212987154456) (lf 135256305746036) (lf 92918464454791)) (node (lf 8633859947400709554314) (lf 123151745450008) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1925323) (lf 123158187999296) (lf 1925323) (lf 1925323)) (node (lf 1080994217999302828) (lf 127553751547984) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 96217938927759) (lf 918828892922937388) (lf 1099008059235991632) (lf 96217938927759)) (node (lf 1482805) (lf 8855401011470265925660) (lf 1482805) (lf 1482805)) (node (lf 47834326425623) (lf 1071941932861472780) (lf 47834326425623) (lf 47834326425623)) (node (lf 1112522164304265398) (lf 17180983304) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 47830836387863) (lf 702640712344371216) (lf 47830836387863) (lf 47830836387863)) (node (lf 4362543157) (lf 864786797241565230) (lf 4362543157) (lf 4362543157)) (node (lf 15101304989) (lf 1130512368188047382) (lf 15101304989) (lf 15101304989)) (node (lf 3408159) (lf 91269397528596) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2483101701) (lf 3178857) (lf 108863999754296) (lf 2483101701)) (node (lf 99517145063557) (lf 10603446296) (lf 99517145063557) (lf 99517145063557)) (node (lf 1630403) (lf 1080959575597416494) (lf 1630403) (lf 1630403)) (node (lf 7986798631) (lf 1130512370469748792) (lf 7986798631) (lf 7986798631))) (node (node (lf 7453250302387237781643) (lf 1597464) (lf 9002839861568947552294) (lf 7453250302387237781643)) (node (lf 1062944631225090188) (lf 7895918118056491204636) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306960629901) (lf 698134917183275016) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584211053) (lf 1130537661385048152) (lf 7584211053) (lf 7584211053))) (node (node (lf 44531361898505) (lf 12080930868) (lf 44531361898505) (lf 44531361898505)) (node (lf 101716973625493) (lf 6715389548831227346974) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804653068439) (lf 1130511268139532302) (lf 135804653068439) (lf 135804653068439)) (node (lf 2056427) (lf 5534689831825006821388) (lf 2056427) (lf 2056427))) (node (node (lf 963870386419851398) (lf 819747500822282256) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 516123) (lf 963875884648546368) (lf 516123) (lf 516123)) (node (lf 1843297) (lf 13153894427) (lf 1843297) (lf 1843297)) (node (lf 3211569) (lf 9002902902068126203924) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221666949) (lf 3408249) (lf 135253084520516) (lf 13221666949)) (node (lf 127005338443943) (lf 810743593928343576) (lf 127005338443943) (lf 127005338443943)) (node (lf 1468220762288046086) (lf 1008905279020630068) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 132506789404841) (lf 107762542051396) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 112710479093899) (lf 10940022812) (lf 140749837041720) (lf 112710479093899)) (node (lf 131403384938639) (lf 8855211860285916020764) (lf 131403384938639) (lf 131403384938639)) (node (lf 130856783528078) (lf 972862740790706184) (lf 130856783528078) (lf 130856783528078)) (node (lf 1990771) (lf 1130538762373087342) (lf 1990771) (lf 1990771))) (node (node (lf 3422724115) (lf 688195) (lf 3422724115) (lf 3422724115)) (node (lf 65424633258007) (lf 7527082316872943042590) (lf 65424633258007) (lf 65424633258007)) (node (lf 53332287332377) (lf 1130538755930636302) (lf 53332287332377) (lf 53332287332377)) (node (lf 3219847) (lf 134149814779916) (lf 3219847) (lf 3219847))) (node (node (lf 237595) (lf 7084333429808762830864) (lf 237595) (lf 237595)) (node (lf 2056363) (lf 6641611587432091074604) (lf 2056363) (lf 2056363)) (node (lf 843843) (lf 16846274670) (lf 843843) (lf 843843)) (node (lf 3408193) (lf 118757322850326) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13355786375) (lf 774698305241579536) (lf 127557845188696) (lf 13355786375)) (node (lf 101716168319113) (lf 864791188308672536) (lf 101716168319113) (lf 101716168319113)) (node (lf 15638143173) (lf 1080963973643927606) (lf 15638143173) (lf 15638143173)) (node (lf 1941613) (lf 138001997496390) (lf 1941613) (lf 1941613))) (node (node (lf 7527046286980775231620) (lf 105564391891008) (lf 1107993268392165444) (lf 7527046286980775231620)) (node (lf 7583670289) (lf 7084369465202851627036) (lf 7583670289) (lf 7583670289)) (node (lf 14430134419) (lf 10403020812) (lf 14430134419) (lf 14430134419)) (node (lf 16443539636) (lf 666607517010395144) (lf 16443539636) (lf 16443539636))) (node (node (lf 29139004465157) (lf 774698303697911824) (lf 29139004465157) (lf 29139004465157)) (node (lf 135802505322663) (lf 8855355976573503766558) (lf 135802505322663) (lf 135802505322663)) (node (lf 2056415) (lf 972862741596012564) (lf 2056415) (lf 2056415)) (node (lf 3244303) (lf 107761669537806) (lf 3244303) (lf 3244303))) (node (node (lf 846763051944411276) (lf 8265006115321614434320) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564735) (lf 8855256905078282829868) (lf 1564735) (lf 1564735)) (node (lf 8929278100447367282850) (lf 1044925283906158628) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260747) (lf 972859988790345750) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 101166210285606) (lf 1204359)) (node (lf 1368227) (lf 1008892084880637976) (lf 1368227) (lf 1368227)) (node (lf 141300197728441) (lf 8855256906177794457646) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443547813) (lf 1062940781927301158) (lf 16443547813) (lf 16443547813))) (node (node (lf 9731907717) (lf 107213926793240) (lf 9002839860469435924516) (lf 9731907717)) (node (lf 7315234853) (lf 1080981565829988376) (lf 7315234853) (lf 7315234853)) (node (lf 59928820162629) (lf 117661435084876) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449927727) (lf 130852286480464) (lf 7449927727) (lf 7449927727))) (node (node (lf 10671480971) (lf 11544059948) (lf 9076843038133824847960) (lf 10671480971)) (node (lf 64325255864341) (lf 774711505488019486) (lf 64325255864341) (lf 64325255864341)) (node (lf 103366625961301253300994070) (lf 1107970729880502284) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986815065) (lf 7969822176946659196936) (lf 7986815065) (lf 7986815065))) (node (node (lf 84023517546404981246148614) (lf 6346391609265000529936) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717107974313) (lf 1080959579355742254) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510338135) (lf 1130531059885998102) (lf 6510338135) (lf 6510338135)) (node (lf 3178789) (lf 9932767252) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630618117) (lf 3342697) (lf 129754720993336) (lf 4630618117)) (node (lf 125906229502117) (lf 117659019165720) (lf 125906229502117) (lf 125906229502117)) (node (lf 55531042086981) (lf 131953073193006) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638257863) (lf 1130522266074546232) (lf 15638257863) (lf 15638257863))) (node (node (lf 24740957921293) (lf 107213659275292) (lf 1107976775717748774) (lf 24740957921293)) (node (lf 1433647) (lf 774711505353801756) (lf 1433647) (lf 1433647)) (node (lf 1062970472097464460) (lf 1130485978969063432) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129722695761) (lf 1062977065811017832) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5435957261) (lf 12214362166) (lf 5435957261) (lf 5435957261)) (node (lf 6936804533563976614036) (lf 94568603549726) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798002144061571222) (lf 137998239399950) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 210014103650366) (lf 82472767504396) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 31337759301641) (lf 963862688898400272) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548467) (lf 112161461010508) (lf 1548467) (lf 1548467)) (node (lf 1585320401457348688) (lf 13288824902) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3326259) (lf 9002983966861419020308) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1543577607) (lf 3219847) (lf 127556637229126) (lf 1543577607)) (node (lf 127005875364007) (lf 963865983540641816) (lf 127005875364007) (lf 127005875364007)) (node (lf 1761479) (lf 117659824472116) (lf 1761479) (lf 1761479)) (node (lf 15638241449) (lf 1130531062973005892) (lf 15638241449) (lf 15638241449))) (node (node (lf 112709673787525) (lf 774708756708950046) (lf 9076770962947600744504) (lf 112709673787525)) (node (lf 1071952929991475342) (lf 783712102706954268) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 53331750395921) (lf 1062934733338279944) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577880275) (lf 140754334695542) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161191059) (lf 14362632278) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 98966650126366) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15034163414) (lf 738675560972320788) (lf 15034163414) (lf 15034163414)) (node (lf 3449251) (lf 828739302619283468) (lf 3449251) (lf 3449251))) (node (node (lf 1286299) (lf 7084360451406527102992) (lf 1286299) (lf 1286299)) (node (lf 4362575925) (lf 783720898799976492) (lf 4362575925) (lf 4362575925)) (node (lf 1990885) (lf 16510050422) (lf 1990885) (lf 1990885)) (node (lf 3547567) (lf 134150485868566) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208417415) (lf 864780748316999696) (lf 135254426697816) (lf 11208417415)) (node (lf 828755251310133384) (lf 12214255640) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 127557845958852) (lf 117659958689846) (lf 127557845958852) (lf 127557845958852)) (node (lf 132507057873101) (lf 1062958374113345606) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 25840603766799) (lf 117659019796566) (lf 1153055658313941062) (lf 25840603766799)) (node (lf 1369155863667130384) (lf 7527136358968959959068) (lf 1369155863667130384) (lf 1369155863667130384)) (node (lf 48933972254741) (lf 828747552983023628) (lf 48933972254741) (lf 48933972254741)) (node (lf 974935) (lf 6124994647185017716744) (lf 974935) (lf 974935))) (node (node (lf 99516339626117) (lf 864770297587499024) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651925142) (lf 10603888670) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728667) (lf 1130534358286712852) (lf 1728667) (lf 1728667)) (node (lf 3277077) (lf 127552879132686) (lf 3277077) (lf 3277077))) (node (node (lf 8117414155484147122316) (lf 7896125277042280857616) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 532543) (lf 7896071249239915102252) (lf 532543) (lf 532543)) (node (lf 7047258181) (lf 1098968479434702884) (lf 7047258181) (lf 7047258181)) (node (lf 3457357) (lf 8781713111068560949270) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 90117) (lf 3342673) (lf 101166076067876) (lf 90117)) (node (lf 105014031999119) (lf 123154966773776) (lf 105014031999119) (lf 105014031999119)) (node (lf 516143) (lf 112161729380396) (lf 516143) (lf 516143)) (node (lf 7852564549) (lf 1130504672680280102) (lf 7852564549) (lf 7852564549))) (node (node (lf 13745036271621) (lf 1080953530431176720) (lf 135255500439656) (lf 13745036271621)) (node (lf 1400875) (lf 1080969471201902616) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 112163071557696) (lf 1663051) (lf 1663051)) (node (lf 132507057627309) (lf 1130537660177088582) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9961448981879765196806) (lf 810742494416699427) (lf 1108004263508508752) (lf 9961448981879765196806)) (node (lf 12282405043) (lf 918820091528314908) (lf 12282405043) (lf 12282405043)) (node (lf 102762974708232082422267924) (lf 1130512367516958732) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7986667575) (lf 9127460872) (lf 7986667575) (lf 7986667575))) (node (node (lf 810733704834072708) (lf 9663873040) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35737953558581) (lf 783720904437121068) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510321749) (lf 738675561106538518) (lf 6510321749) (lf 6510321749)) (node (lf 3490073) (lf 17181032462) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597579) (lf 3408225) (lf 127554489745446) (lf 1597579)) (node (lf 10773348927599370608674) (lf 783713199668314136) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 140750441922744) (lf 8855301942174068244526) (lf 140750441922744) (lf 140750441922744)) (node (lf 7986815079) (lf 1130537658029604902) (lf 7986815079) (lf 7986815079))) (node (node (lf 1006739467) (lf 13086916632) (lf 1153030367264423972) (lf 1006739467)) (node (lf 130303739125901) (lf 6346391615862070296604) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827939109294114947084) (lf 14362001492) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507192058031) (lf 138005219033168) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11745353871) (lf 918841538044854318) (lf 9003074085033454960744) (lf 11745353871)) (node (lf 93091568007182266614972436) (lf 92369580621854) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 119311441748119) (lf 10403037198) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852466233) (lf 972852292208951304) (lf 7852466233) (lf 7852466233))) (node (node (lf 118208171532423) (lf 7526983229984559317008) (lf 118208171532423) (lf 118208171532423)) (node (lf 101717040857256) (lf 98967321477172) (lf 101717040857256) (lf 101717040857256)) (node (lf 778271) (lf 1107970730551590934) (lf 778271) (lf 778271)) (node (lf 3326245) (lf 134150351650836) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10000343173) (lf 3244399) (lf 108864805060676) (lf 10000343173)) (node (lf 1368103) (lf 819749693805658136) (lf 1368103) (lf 1368103)) (node (lf 97926681115943859833552900) (lf 864790090139303988) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577781959) (lf 1098979474550980664) (lf 16577781959) (lf 16577781959))) (node (node (lf 42334217805837) (lf 819740898585133084) (lf 7969885253729721565240) (lf 42334217805837)) (node (lf 61026049810471) (lf 92369446404124) (lf 61026049810471) (lf 61026049810471)) (node (lf 16040681615) (lf 1130504670667014152) (lf 16040681615) (lf 16040681615)) (node (lf 141303419363565) (lf 1130538761970434152) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 79724123619464) (lf 13087801408) (lf 79724123619464) (lf 79724123619464)) (node (lf 9002857885867424645268) (lf 783713202218582046) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287348821) (lf 1062934733740933134) (lf 53332287348821) (lf 53332287348821)) (node (lf 17248813248) (lf 107761535320076) (lf 17248813248) (lf 17248813248))) (node (node (lf 48932092846101) (lf 6715389541134645952528) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564843) (lf 131952670539860) (lf 1564843) (lf 1564843)) (node (lf 1153045214564942040) (lf 14496235547) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3424567) (lf 1153055654958497812) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4764852231) (lf 3441023) (lf 14496235600) (lf 4764852231)) (node (lf 8486322024707295297670) (lf 864790088797028376) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14430036103) (lf 8265006136212335362102) (lf 14430036103) (lf 14430036103)) (node (lf 7449960523) (lf 1098986071620747332) (lf 7449960523) (lf 7449960523))) (node (node (lf 112710479093893) (lf 10940039198) (lf 8781713129760258621496) (lf 112710479093893)) (node (lf 3154485265) (lf 7084360458003596869660) (lf 3154485265) (lf 3154485265)) (node (lf 1513271052884082704) (lf 1107970729612066824) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 7852679253) (lf 630578719991365640) (lf 7852679253) (lf 7852679253))) (node (node (lf 1220629) (lf 15033983072) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 100066161770526) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827037) (lf 1130504671472320532) (lf 1827037) (lf 1827037)) (node (lf 3227913) (lf 140746884251660) (lf 3227913) (lf 3227913))) (node (node (lf 10478020865789331144716) (lf 98965710602256) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4094009373) (lf 7896017206044386557996) (lf 4094009373) (lf 4094009373)) (node (lf 1892547) (lf 1130494776941264932) (lf 1892547) (lf 1892547)) (node (lf 3342661) (lf 9076545764274534137878) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424597) (lf 118758262374436) (lf 77978150488493595035746308)) (node (lf 999903581552459918) (lf 774704900767711256) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953575583) (lf 123156845821996) (lf 12953575583) (lf 12953575583)) (node (lf 16443580645) (lf 1130512369261789222) (lf 16443580645) (lf 16443580645))) (node (node (lf 1188963496369373188) (lf 13087408144) (lf 17181802604) (lf 1188963496369373188)) (node (lf 15772000427) (lf 1080976068271767576) (lf 15772000427) (lf 15772000427)) (node (lf 1679563) (lf 8265105220901695832128) (lf 1679563) (lf 1679563)) (node (lf 8855504637150434525356) (lf 140754334302278) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 87420906365063) (lf 819749701120606252) (lf 1099005860212703312) (lf 87420906365063)) (node (lf 16308953267) (lf 1008892084881096732) (lf 16308953267) (lf 16308953267)) (node (lf 65426915254343) (lf 1130531059214909452) (lf 65426915254343) (lf 65426915254343)) (node (lf 135805928128694) (lf 130851011411976) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 30238247673875) (lf 6420169578360718196752) (lf 30238247673875) (lf 30238247673875)) (node (lf 4362543159) (lf 1080958479844114476) (lf 4362543159) (lf 4362543159)) (node (lf 6241820701) (lf 882790749182656534) (lf 6241820701) (lf 6241820701)) (node (lf 3490077) (lf 82473304375316) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1089541) (lf 3539297) (lf 135251071254566) (lf 1089541)) (node (lf 99517413531813) (lf 963857187447488536) (lf 99517413531813) (lf 99517413531813)) (node (lf 614467) (lf 8855355985369596788782) (lf 614467) (lf 614467)) (node (lf 7449927751) (lf 882806692436803640) (lf 7449927751) (lf 7449927751))) (node (node (lf 13624254603) (lf 286744) (lf 8781695104366632828964) (lf 13624254603)) (node (lf 130304812884109) (lf 7084261378811794538524) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306960629957) (lf 123159664394326) (lf 130306960629957) (lf 130306960629957)) (node (lf 1974385) (lf 1130533263338471512) (lf 1974385) (lf 1974385))) (node (node (lf 1140973581) (lf 11677491246) (lf 1153056760912593012) (lf 1140973581)) (node (lf 103916265447589) (lf 11275583518) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441649815) (lf 828747553117241358) (lf 119311441649815) (lf 119311441649815)) (node (lf 1693418338057388088) (lf 1153040260990173192) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 963857191810515078) (lf 774711504548495376) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 499763) (lf 963870387090407478) (lf 499763) (lf 499763)) (node (lf 1827031) (lf 11141341222) (lf 1827031) (lf 1827031)) (node (lf 3309863) (lf 1153022669609173012) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074117765) (lf 3482023) (lf 129755526299716) (lf 11074117765)) (node (lf 10847144912192639614982) (lf 963864884028997656) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1026932878448541828) (lf 918833285667848244) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1908841) (lf 140754334187576) (lf 1908841) (lf 1908841))) (node (node (lf 95117487743115) (lf 963877533110681628) (lf 1044936275599687736) (lf 95117487743115)) (node (lf 131403384971407) (lf 6641602571436743295004) (lf 131403384971407) (lf 131403384971407)) (node (lf 130856783528134) (lf 1130512367248523272) (lf 130856783528134) (lf 130856783528134)) (node (lf 140753663541484) (lf 1099009161364930670) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9731932296) (lf 13690830915) (lf 9731932296) (lf 9731932296)) (node (lf 31339772698647) (lf 95668115193886) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348761) (lf 1098963530759962638) (lf 53332287348761) (lf 53332287348761)) (node (lf 3162371) (lf 127552744914956) (lf 3162371) (lf 3162371))) (node (node (lf 10330573028832560988168) (lf 8855211853688846254096) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1466523) (lf 1080987067146436704) (lf 1466523) (lf 1466523)) (node (lf 140752589652184) (lf 16846225512) (lf 140752589652184) (lf 140752589652184)) (node (lf 3522875) (lf 107762206408726) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9597689991) (lf 878288798419763216) (lf 16375513168) (lf 9597689991)) (node (lf 101716168335497) (lf 1008905279020367896) (lf 101716168335497) (lf 101716168335497)) (node (lf 15638143175) (lf 8855355989767643299894) (lf 15638143175) (lf 15638143175)) (node (lf 16040943819) (lf 140750642962500) (lf 16040943819) (lf 16040943819))) (node (node (lf 7526974222789667537028) (lf 107213927809068) (lf 1153056756886061112) (lf 7526974222789667537028)) (node (lf 7583686673) (lf 8264952078723155656732) (lf 7583686673) (lf 7583686673)) (node (lf 5839167571) (lf 698139315498287116) (lf 5839167571) (lf 5839167571)) (node (lf 16443654324) (lf 78074452492296) (lf 16443654324) (lf 16443654324))) (node (node (lf 29139004497941) (lf 702640708586242064) (lf 29139004497941) (lf 29139004497941)) (node (lf 135801968418983) (lf 8855301933377975222302) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810587) (lf 1130512368053829652) (lf 1810587) (lf 1810587)) (node (lf 3195149) (lf 90169483231246) (lf 3195149) (lf 3195149))) (node (node (lf 85837127663780156267462668) (lf 100065222246416) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12685058221) (lf 7527091331768779194412) (lf 12685058221) (lf 12685058221)) (node (lf 1925283) (lf 891802896575283236) (lf 1925283) (lf 1925283)) (node (lf 3260743) (lf 9076626829067826954262) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1335429) (lf 3424599) (lf 134151425392676) (lf 1335429)) (node (lf 352291) (lf 864776894657298456) (lf 352291) (lf 352291)) (node (lf 1581121) (lf 7527091332868290822190) (lf 1581121) (lf 1581121)) (node (lf 15906676933) (lf 1130522264866586662) (lf 15906676933) (lf 15906676933))) (node (node (lf 9731907719) (lf 11275624472) (lf 17181868148) (lf 9731907719)) (node (lf 1417261) (lf 131948912214040) (lf 1417261) (lf 1417261)) (node (lf 1663115) (lf 131954281152576) (lf 1663115) (lf 1663115)) (node (lf 1957999) (lf 138004279394384) (lf 1957999) (lf 1957999))) (node (node (lf 10671497359) (lf 918841537910636588) (lf 140753326932048) (lf 10671497359)) (node (lf 64324987412517) (lf 117658213859356) (lf 64324987412517) (lf 64324987412517)) (node (lf 52232641372183) (lf 1130534357749841932) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986913385) (lf 7305658325498614562824) (lf 7986913385) (lf 7986913385))) (node (node (lf 47832447000599) (lf 8855139796094808195088) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825639449) (lf 918829992770109486) (lf 3825639449) (lf 3825639449)) (node (lf 14832738461) (lf 85222218137622) (lf 14832738461) (lf 14832738461)) (node (lf 3440927) (lf 101165002326036) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630585349) (lf 3211625) (lf 12348686392) (lf 4630585349)) (node (lf 125906229469349) (lf 98967321215000) (lf 125906229469349) (lf 125906229469349)) (node (lf 1663171) (lf 11677630510) (lf 1663171) (lf 1663171)) (node (lf 6912794663) (lf 101165472284728) (lf 6912794663) (lf 6912794663))) (node (node (lf 1155085) (lf 711654507528044572) (lf 9076626837863919976486) (lf 1155085)) (node (lf 1062952877763674252) (lf 8264852999531353325596) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1062970472097464516) (lf 1130480481410842632) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 62129856913489) (lf 1108004265991782488) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5435957263) (lf 12080144436) (lf 5435957263) (lf 5435957263)) (node (lf 134702591025317) (lf 7084324430306089467934) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116066455) (lf 891797947900542990) (lf 135804116066455) (lf 135804116066455)) (node (lf 210014640652382) (lf 81373255860236) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 13745439023113) (lf 864783497096069136) (lf 13745439023113) (lf 13745439023113)) (node (lf 417835) (lf 1008911880922333248) (lf 417835) (lf 417835)) (node (lf 12986944728738600517712) (lf 13154607172) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244337) (lf 972858889278717972) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221798021) (lf 3424633) (lf 17181474884) (lf 13221798021)) (node (lf 100616656707719) (lf 864786790262095896) (lf 100616656707719) (lf 100616656707719)) (node (lf 1468229558381068294) (lf 1080962874132299828) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 15638257833) (lf 138001863278660) (lf 15638257833) (lf 15638257833))) (node (node (lf 112711552835723) (lf 10469531676) (lf 8560262128882793775160) (lf 112711552835723)) (node (lf 131404458745999) (lf 94568469331996) (lf 131404458745999) (lf 131404458745999)) (node (lf 130856783495310) (lf 1130522262853320712) (lf 130856783495310) (lf 130856783495310)) (node (lf 16577896691) (lf 140753461534830) (lf 16577896691) (lf 16577896691))) (node (node (lf 82814444134824463330082835) (lf 1597524) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 65424633159703) (lf 810734799982854174) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973385241) (lf 698140415546802196) (lf 5973385241) (lf 5973385241)) (node (lf 3227907) (lf 135249326424076) (lf 3227907) (lf 3227907))) (node (node (lf 253979) (lf 7527055287578597376016) (lf 253979) (lf 253979)) (node (lf 2056347) (lf 6715398563727063498796) (lf 2056347) (lf 2056347)) (node (lf 106994141370981130044981282) (lf 16375832692) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440961) (lf 127553416003606) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10134610055) (lf 878296495001272336) (lf 129756868477016) (lf 10134610055)) (node (lf 128105521160357) (lf 100061195714584) (lf 128105521160357) (lf 128105521160357)) (node (lf 14564237449) (lf 12214501430) (lf 14564237449) (lf 14564237449)) (node (lf 62129722466349) (lf 1130522267014070342) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7527046286980976582788) (lf 112161461657676) (lf 8707836088069808390212) (lf 7527046286980976582788)) (node (lf 7583834129) (lf 7896026204447548293148) (lf 7583834129) (lf 7583834129)) (node (lf 16309182611) (lf 738675560435449868) (lf 16309182611) (lf 16309182611)) (node (lf 2023543) (lf 8559955857719852957704) (lf 2023543) (lf 2023543))) (node (node (lf 46732801187861) (lf 783705503086870544) (lf 46732801187861) (lf 46732801187861)) (node (lf 135801968320663) (lf 112160789856286) (lf 135801968320663) (lf 135801968320663)) (node (lf 1826971) (lf 1044920335634071572) (lf 1826971) (lf 1826971)) (node (lf 3293455) (lf 108861181181966) (lf 3293455) (lf 3293455))) (node (node (lf 990878240020267148) (lf 8855301925681393827856) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362592311) (lf 100067101294636) (lf 4362592311) (lf 4362592311)) (node (lf 1876069) (lf 1062939682415673380) (lf 1876069) (lf 1876069)) (node (lf 3293515) (lf 1044917583902015510) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1335431) (lf 3440987) (lf 107763280150566) (lf 1335431)) (node (lf 1400995) (lf 1080949679992307736) (lf 1400995) (lf 1400995)) (node (lf 106115624304824) (lf 100067235512366) (lf 106115624304824) (lf 106115624304824)) (node (lf 15369543845) (lf 1130533259983028262) (lf 15369543845) (lf 15369543845))) (node (node (lf 11342520453) (lf 95662008287256) (lf 7969885242734605287460) (lf 11342520453)) (node (lf 7315234829) (lf 14362001432) (lf 7315234829) (lf 7315234829)) (node (lf 44535388872717) (lf 123158993305676) (lf 44535388872717) (lf 44535388872717)) (node (lf 13503521126143666995246) (lf 138004682096720) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 11745222795) (lf 13087637548) (lf 9003074076237361938520) (lf 11745222795)) (node (lf 64325524299813) (lf 783718704742776862) (lf 64325524299813) (lf 64325524299813)) (node (lf 103367511432038939215151126) (lf 1130538755796418572) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986815033) (lf 9002839845076273135624) (lf 7986815033) (lf 7986815033))) (node (node (lf 100615985488019) (lf 6420178585559972954128) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115288719529) (lf 11678318638) (lf 106115288719529) (lf 106115288719529)) (node (lf 794719) (lf 1130533258909286422) (lf 794719) (lf 794719)) (node (lf 3195173) (lf 118757188632596) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483200005) (lf 3391851) (lf 130854232637496) (lf 2483200005)) (node (lf 6641602578041397330052) (lf 123156577386520) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11953940565911115702338) (lf 7084369478396991160372) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 15638257831) (lf 1130531062167699512) (lf 15638257831) (lf 15638257831))) (node (node (lf 42333143965709) (lf 774708756574732316) (lf 140748629082150) (lf 42333143965709)) (node (lf 3154468903) (lf 783718704608559132) (lf 3154468903) (lf 3154468903)) (node (lf 8707854107422429315212) (lf 10402988040) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584194665) (lf 1130533264412213352) (lf 7584194665) (lf 7584194665))) (node (node (lf 5435957257) (lf 13087719478) (lf 5435957257) (lf 5435957257)) (node (lf 9002857885867424759972) (lf 6641611579735509680158) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076770979996205891734) (lf 972862741193359374) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1720439936224313406) (lf 7969669056758351577100) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 48929945346057) (lf 1080956279210246160) (lf 48929945346057) (lf 48929945346057)) (node (lf 1548459) (lf 1080976072030158924) (lf 1548459) (lf 1548459)) (node (lf 1585320401457315920) (lf 16845946950) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3375413) (lf 1153040261795479572) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2617319431) (lf 3416479) (lf 129755660517446) (lf 2617319431)) (node (lf 6715398561535624495238) (lf 1008901980485435416) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1892551) (lf 123157382692916) (lf 1892551) (lf 1892551)) (node (lf 16175145129) (lf 1062957274601717828) (lf 16175145129) (lf 16175145129))) (node (node (lf 95118293082253) (lf 878297595452440606) (lf 1153040264211398712) (lf 95118293082253)) (node (lf 1071961176664260750) (lf 7895990175650529263644) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 62127843418129) (lf 1130533257969762312) (lf 62127843418129) (lf 62127843418129)) (node (lf 16577880243) (lf 5460866824533992112136) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013723795) (lf 14362001475) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957927) (lf 7084369466302363254814) (lf 101717107957927) (lf 101717107957927)) (node (lf 778333) (lf 1130493676355878932) (lf 778333) (lf 778333)) (node (lf 3514795) (lf 7969822179145682452492) (lf 3514795) (lf 3514795))) (node (node (lf 1302683) (lf 7527082309176361648144) (lf 1302683) (lf 1302683)) (node (lf 4362575917) (lf 8855220876281263800364) (lf 4362575917) (lf 4362575917)) (node (lf 1876163) (lf 16846340214) (lf 1876163) (lf 1876163)) (node (lf 3178821) (lf 135249997512726) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13355901063) (lf 918813493921341456) (lf 17181638744) (lf 13355901063)) (node (lf 1044936279962468516) (lf 918839882200645656) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 118760544960648) (lf 123157516910646) (lf 118760544960648) (lf 118760544960648)) (node (lf 132507057873069) (lf 1130533262130511942) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 25840603750407) (lf 1376419) (lf 1044953867785797712) (lf 25840603750407)) (node (lf 1369155863667114000) (lf 864776895999770652) (lf 1369155863667114000) (lf 1369155863667114000)) (node (lf 64327403610133) (lf 1130504670935449612) (lf 64327403610133) (lf 64327403610133)) (node (lf 974903) (lf 7305586267904576503816) (lf 974903) (lf 974903))) (node (node (lf 810733704834072708) (lf 918813493921251344) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076626847213796245654) (lf 8855401012569777553438) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056395) (lf 1130537656821645332) (lf 2056395) (lf 2056395)) (node (lf 3162391) (lf 129751902421006) (lf 3162391) (lf 3162391))) (node (node (lf 10551960965571011592206) (lf 112159850332176) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4228309039) (lf 8855301941074556616748) (lf 4228309039) (lf 4228309039)) (node (lf 7047258149) (lf 1130537657895387172) (lf 7047258149) (lf 7047258149)) (node (lf 3178833) (lf 9076897045045469675542) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 90119) (lf 3342675) (lf 107763145932836) (lf 90119)) (node (lf 855771350710796430) (lf 131951059927056) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 516127) (lf 1080958476085788716) (lf 516127) (lf 516127)) (node (lf 7852564517) (lf 882796796832153638) (lf 7852564517) (lf 7852564517))) (node (node (lf 9739988966106397196292) (lf 1080971122617221136) (lf 17181769832) (lf 9739988966106397196292)) (node (lf 3154485291) (lf 12885426200) (lf 3154485291) (lf 3154485291)) (node (lf 7181279307) (lf 963875879145603136) (lf 7181279307) (lf 7181279307)) (node (lf 130307497500845) (lf 1107994370387132486) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 87420906365067) (lf 810742501865848876) (lf 140751984590928) (lf 87420906365067)) (node (lf 12148170899) (lf 7896125283639350624284) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726248130400518164) (lf 85221547048972) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 135805995245751) (lf 118756383326216) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 98966516703364) (lf 5829873768000938803216) (lf 98966516703364) (lf 98966516703364)) (node (lf 31339772813337) (lf 864785697729937452) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510321741) (lf 747682760361295894) (lf 6510321741) (lf 6510321741)) (node (lf 3375389) (lf 9002839848374808018958) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335443) (lf 3440993) (lf 129753513033766) (lf 1335443)) (node (lf 10773348923200854310916) (lf 810734797835190296) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 140750441906360) (lf 105564793733166) (lf 140750441906360) (lf 140750441906360)) (node (lf 7047274567) (lf 1107976778201088038) (lf 7047274567) (lf 7047274567))) (node (node (lf 80396297311661228071944203) (lf 117653516083224) (lf 8560262117887677497380) (lf 80396297311661228071944203)) (node (lf 103915460010125) (lf 6420178592157042720796) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886871749) (lf 1080987063388209236) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175194287) (lf 17181139024) (lf 16175194287) (lf 16175194287))) (node (node (lf 6420178585566483398790) (lf 1080959579020197934) (lf 9076897090125446414440) (lf 6420178585566483398790)) (node (lf 93091568025198314593222676) (lf 963862689837924382) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 122610110881991) (lf 16845488142) (lf 122610110881991) (lf 122610110881991)) (node (lf 7047159865) (lf 1071931485487497224) (lf 7047159865) (lf 7047159865))) (node (node (lf 118209782210711) (lf 711647911599128592) (lf 118209782210711) (lf 118209782210711)) (node (lf 105565532897448) (lf 1008905283852566580) (lf 105565532897448) (lf 105565532897448)) (node (lf 15101321431) (lf 1130538756467507222) (lf 15101321431) (lf 15101321431)) (node (lf 3162407) (lf 135249863294996) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074084997) (lf 3285391) (lf 13153992772) (lf 11074084997)) (node (lf 10846928735012479320070) (lf 864785690750451736) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15369609413) (lf 7896071253637961613364) (lf 15369609413) (lf 15369609413)) (node (lf 16577781927) (lf 1130537659237564472) (lf 16577781927) (lf 16577781927))) (node (node (lf 81000833945388945089052676) (lf 864780749122306076) (lf 9002902921859335503928) (lf 81000833945388945089052676)) (node (lf 61026049777679) (lf 963862689703706652) (lf 61026049777679) (lf 61026049777679)) (node (lf 14966907023) (lf 882790748243132424) (lf 14966907023) (lf 14966907023)) (node (lf 141303419363561) (lf 1071986464089030764) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 79724123619464) (lf 112163272949836) (lf 79724123619464) (lf 79724123619464)) (node (lf 1499191) (lf 7895990176750040891422) (lf 1499191) (lf 1499191)) (node (lf 5973401685) (lf 1130533258372415502) (lf 5973401685) (lf 5973401685)) (node (lf 141303352131776) (lf 108861046964236) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 48932092846089) (lf 7084324422609508073488) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564827) (lf 1376340) (lf 1564827) (lf 1564827)) (node (lf 123709958095064) (lf 14496784472) (lf 123709958095064) (lf 123709958095064)) (node (lf 3359035) (lf 1153056754470141972) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2617434119) (lf 3506559) (lf 15570108496) (lf 2617434119)) (node (lf 101716168335525) (lf 918833285130780696) (lf 101716168335525) (lf 101716168335525)) (node (lf 14564253893) (lf 8855301946572114755638) (lf 14564253893) (lf 14564253893)) (node (lf 13355938164705535279146) (lf 1130537660042870852) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 112711552835717) (lf 10603749406) (lf 9003074058645175894072) (lf 112711552835717)) (node (lf 7583686701) (lf 7527082315773431414812) (lf 7583686701) (lf 7583686701)) (node (lf 1513271053890756624) (lf 1130538755527983112) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 7852433461) (lf 7969624018563054534664) (lf 7852433461) (lf 7852433461))) (node (node (lf 15944596496403) (lf 16107462768) (lf 15944596496403) (lf 15944596496403)) (node (lf 135802102669479) (lf 7527136360068471586846) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810643) (lf 882790749048438804) (lf 1810643) (lf 1810643)) (node (lf 3293449) (lf 8707836057283482812428) (lf 3293449) (lf 3293449))) (node (node (lf 10478164980977407000588) (lf 7084369458605781860368) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953559221) (lf 8855247897879028072492) (lf 12953559221) (lf 12953559221)) (node (lf 1892515) (lf 828752501791981604) (lf 1892515) (lf 1892515)) (node (lf 3162439) (lf 7305739397988488773654) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1106053) (lf 3490133) (lf 127554355527716) (lf 1106053)) (node (lf 8191210140077751713934) (lf 783712100156669976) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819292335) (lf 131952938975276) (lf 12819292335) (lf 12819292335)) (node (lf 15638241477) (lf 91269867634726) (lf 15638241477) (lf 15638241477))) (node (node (lf 1188963496839159814) (lf 107212852920344) (lf 135255903092846) (lf 1188963496839159814)) (node (lf 11745452171) (lf 13690830872) (lf 11745452171) (lf 11745452171)) (node (lf 15772262603) (lf 8855401031261475225664) (lf 15772262603) (lf 15772262603)) (node (lf 1080994218401956012) (lf 118757658394704) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 96216999387271) (lf 864785690750451747) (lf 1108013059601662032) (lf 96216999387271)) (node (lf 16308920467) (lf 1080949679992766492) (lf 16308920467) (lf 16308920467)) (node (lf 48934106488855) (lf 1062934733606715404) (lf 48934106488855) (lf 48934106488855)) (node (lf 1112522164304265398) (lf 134149546344456) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 17044108140551) (lf 6641530507245635469328) (lf 17044108140551) (lf 17044108140551)) (node (lf 3825655833) (lf 11544100908) (lf 3825655833) (lf 3825655833)) (node (lf 6241755165) (lf 1130511268676403222) (lf 6241755165) (lf 6241755165)) (node (lf 3522845) (lf 675621313334919188) (lf 3522845) (lf 3522845)))) (node (node (node (lf 872488965) (lf 3162467) (lf 17181229094) (lf 872488965)) (node (lf 95119098552453) (lf 1008893184392282136) (lf 95119098552453) (lf 95119098552453)) (node (lf 680003) (lf 112161863598126) (lf 680003) (lf 680003)) (node (lf 7449927719) (lf 1130511270958104632) (lf 7449927719) (lf 7449927719))) (node (node (lf 11476787339) (lf 1335320) (lf 1153055656032239652) (lf 11476787339)) (node (lf 846771849111306380) (lf 7526983236581629083676) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 121509793800333) (lf 131955757547606) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856946281) (lf 1071975468972752984) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 44531361898509) (lf 13087653934) (lf 44531361898509) (lf 44531361898509)) (node (lf 103916265447573) (lf 6420241643651337650206) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804250415255) (lf 1130504671069667342) (lf 135804250415255) (lf 135804250415255)) (node (lf 1693417238545760312) (lf 8707908112678497615880) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 963870386419851410) (lf 783718703803252752) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 499739) (lf 1008906383364194358) (lf 499739) (lf 499739)) (node (lf 14967038111) (lf 16845684774) (lf 14967038111) (lf 14967038111)) (node (lf 3326247) (lf 9002893894868871446548) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221601413) (lf 3252619) (lf 130855037943876) (lf 13221601413)) (node (lf 100617059377319) (lf 1080958476085461016) (lf 100617059377319) (lf 100617059377319)) (node (lf 1630279) (lf 112162266251316) (lf 1630279) (lf 1630279)) (node (lf 1621357445551800420) (lf 891820488761327684) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 112709673787531) (lf 1008892084880957468) (lf 1098979471933440056) (lf 112709673787531)) (node (lf 105015105872015) (lf 6715389547731715719196) (lf 105015105872015) (lf 105015105872015)) (node (lf 122059348295822) (lf 85221278613512) (lf 122059348295822) (lf 122059348295822)) (node (lf 140753663541480) (lf 1130537662861443182) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1204243) (lf 13691805772) (lf 1204243) (lf 1204243)) (node (lf 65424767508519) (lf 6715425577628246376478) (lf 65424767508519) (lf 65424767508519)) (node (lf 5973401625) (lf 1130537656418992142) (lf 5973401625) (lf 5973401625)) (node (lf 3187075) (lf 129751768203276) (lf 3187075) (lf 3187075))) (node (node (lf 10330573028832560971784) (lf 94567664025616) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 2056371) (lf 15033761888) (lf 2056371) (lf 2056371)) (node (lf 843877) (lf 15838961772) (lf 843877) (lf 843877)) (node (lf 3350935) (lf 108861718052886) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134560903) (lf 107213659176976) (lf 16509747280) (lf 10134560903)) (node (lf 128105521160359) (lf 1080962874132037656) (lf 128105521160359) (lf 128105521160359)) (node (lf 14564253833) (lf 112162400469046) (lf 14564253833) (lf 14564253833)) (node (lf 16040943787) (lf 140754334285892) (lf 16040943787) (lf 16040943787))) (node (node (lf 7527046280383705464964) (lf 95668787241006) (lf 972885277557784644) (lf 7527046280383705464964)) (node (lf 4362444817) (lf 8855247889082935050268) (lf 4362444817) (lf 4362444817)) (node (lf 102158438002440724053245970) (lf 1130484879725854732) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 134706416615604) (lf 81372987424776) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 46731190542357) (lf 711647907975200784) (lf 46731190542357) (lf 46731190542357)) (node (lf 135801968418967) (lf 105563719991326) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827027) (lf 85222083919892) (lf 1827027) (lf 1827027)) (node (lf 3244301) (lf 91268994875406) (lf 3244301) (lf 3244301))) (node (node (lf 103914386137229) (lf 7527136352371890192400) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685058205) (lf 819749695819005996) (lf 12685058205) (lf 12685058205)) (node (lf 1990851) (lf 1130512369127571492) (lf 1990851) (lf 1990851)) (node (lf 3293511) (lf 882787995705966614) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597573) (lf 3490135) (lf 135250937036836) (lf 1597573)) (node (lf 417827) (lf 85767544340504) (lf 417827) (lf 417827)) (node (lf 1441187619047702584) (lf 7896026214343152943150) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906676901) (lf 1044926383417786406) (lf 15906676901) (lf 15906676901))) (node (node (lf 11342520455) (lf 13087604760) (lf 17181884534) (lf 11342520455)) (node (lf 3020251173) (lf 688152) (lf 3020251173) (lf 3020251173)) (node (lf 1679437) (lf 1080976068271833164) (lf 1679437) (lf 1679437)) (node (lf 7584210991) (lf 129752774836304) (lf 7584210991) (lf 7584210991))) (node (node (lf 11745239183) (lf 963864889196724268) (lf 140753461166160) (lf 11745239183)) (node (lf 31339638464533) (lf 123155772080156) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426780905495) (lf 1098963530625744908) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986913369) (lf 747672310303211528) (lf 7986913369) (lf 7986913369))) (node (node (lf 30238650327059) (lf 85771570872336) (lf 30238650327059) (lf 30238650327059)) (node (lf 4362543129) (lf 95668786593838) (lf 4362543129) (lf 4362543129)) (node (lf 123160135041180) (lf 137998776270870) (lf 123160135041180) (lf 123160135041180)) (node (lf 3490079) (lf 107762072190996) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1409392645) (lf 3228009) (lf 118759604551736) (lf 1409392645)) (node (lf 125905424130181) (lf 100066832859160) (lf 125905424130181) (lf 125905424130181)) (node (lf 1728707) (lf 117659421818926) (lf 1728707) (lf 1728707)) (node (lf 16040927463) (lf 138001057972280) (lf 16040927463) (lf 16040927463))) (node (node (lf 24740957888523) (lf 878288799225069596) (lf 8781541983078813581350) (lf 24740957888523)) (node (lf 8707709974640019669132) (lf 8855148809891132719132) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 990904631520952460) (lf 698139315229851656) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7584211049) (lf 1130538760896692312) (lf 7584211049) (lf 7584211049))) (node (node (lf 1140957193) (lf 963877534855512118) (lf 1140957193) (lf 1140957193)) (node (lf 134702591025301) (lf 7527046288075924013086) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061571270) (lf 1130512367651176462) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 210014640652350) (lf 666609716033650700) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 31337759301653) (lf 918826692624613392) (lf 31337759301653) (lf 31337759301653)) (node (lf 11584834534455200006170) (lf 1080969474960392256) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 12986944728738600517712) (lf 16845930564) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3309873) (lf 1098959680724140052) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1105927) (lf 3449251) (lf 13288210502) (lf 1105927)) (node (lf 127005875314855) (lf 918829986595848216) (lf 127005875314855) (lf 127005875314855)) (node (lf 12027736550504384708614) (lf 12080283700) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175145189) (lf 972885282054144068) (lf 16175145189) (lf 16175145189))) (node (node (lf 86321394720901) (lf 13087506460) (lf 8707836081472738623544) (lf 86321394720901)) (node (lf 855780147877691534) (lf 6641611578635998052380) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1071978770662473870) (lf 1044920334828765192) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16443662547) (lf 1130538762775740532) (lf 16443662547) (lf 16443662547))) (node (node (lf 10134659219) (lf 1080981571400237142) (lf 10134659219) (lf 10134659219)) (node (lf 93694038668630720082395158) (lf 8264952079822667284510) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510288921) (lf 10403086356) (lf 6510288921) (lf 6510288921)) (node (lf 3260675) (lf 17181016076) (lf 3260675) (lf 3260675))) (node (node (lf 221203) (lf 8855220860888101011472) (lf 221203) (lf 221203)) (node (lf 9224227824150015983770) (lf 7084333445201925619756) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1892581) (lf 16846323828) (lf 1892581) (lf 1892581)) (node (lf 3506497) (lf 129752439291926) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11208351879) (lf 783715955024183312) (lf 130856380121176) (lf 11208351879)) (node (lf 128104447385737) (lf 963870381587218456) (lf 128104447385737) (lf 128104447385737)) (node (lf 15637979273) (lf 8265105215404137693238) (lf 15637979273) (lf 15637979273)) (node (lf 13429734148749317144652) (lf 1044943975603830854) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1171471) (lf 112163273637964) (lf 9003074065242245660740) (lf 1171471)) (node (lf 1369129474180087824) (lf 8264961085922410414108) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 1089988771729391762) (lf 747682759690207244) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 974963) (lf 1153002877594271752) (lf 974963) (lf 974963))) (node (node (lf 83418980840614172431630340) (lf 810727101253746704) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 7010591510958326464662) (lf 963857187447930910) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728715) (lf 1130533258775068692) (lf 1728715) (lf 1728715)) (node (lf 3522833) (lf 9530114062) (lf 3522833) (lf 3522833))) (node (node (lf 990895282651873428) (lf 105562780467216) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362592303) (lf 7527136367765052981292) (lf 4362592303) (lf 4362592303)) (node (lf 7315726437) (lf 1130533259848810532) (lf 7315726437) (lf 7315726437)) (node (lf 3375437) (lf 1062931982679932950) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1597575) (lf 3473755) (lf 108862791794726) (lf 1597575)) (node (lf 1466531) (lf 10469212184) (lf 1466531) (lf 1466531)) (node (lf 1153027620231151800) (lf 7527136368864564609070) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9003074085041038983332) (lf 1071947981182058534) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 11342585993) (lf 100059182293016) (lf 8560181053094384680996) (lf 11342585993)) (node (lf 59926403915789) (lf 15033171992) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162573) (lf 131955086458956) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175194347) (lf 134150821412944) (lf 16175194347) (lf 16175194347))) (node (node (lf 96217938911367) (lf 810743601377476654) (lf 9076897081329353392216) (lf 96217938911367)) (node (lf 64324987297813) (lf 810740302507048990) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038939215052822) (lf 140747891376140) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986683961) (lf 1153022668803866632) (lf 7986683961) (lf 7986683961))) (node (node (lf 118208171532435) (lf 6641539514444890226704) (lf 118208171532435) (lf 118208171532435)) (node (lf 106115288703145) (lf 819754099502661684) (lf 106115288703145) (lf 106115288703145)) (node (lf 6510338079) (lf 1071941933532561430) (lf 6510338079) (lf 6510338079)) (node (lf 3227941) (lf 127553281785876) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630683653) (lf 3195245) (lf 134152767569976) (lf 4630683653)) (node (lf 8412490009117514285188) (lf 1376280) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11953868503918561476612) (lf 8264961099116549947444) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16577847527) (lf 1130533261190987832) (lf 16577847527) (lf 16577847527))) (node (node (lf 42334217707533) (lf 783715955829489692) (lf 9076770953051996094502) (lf 42334217707533)) (node (lf 3154436111) (lf 810740302372831260) (lf 3154436111) (lf 3154436111)) (node (lf 1062970472097415308) (lf 738675560167014408) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7584194641) (lf 1071984265065775208) (lf 7584194641) (lf 7584194641))) (node (node (lf 10035389073414974177288) (lf 1080969474624847936) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 9002857885867424759956) (lf 6715398556030482104350) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061472918) (lf 1130522263255973902) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303419248833) (lf 90169349013516) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 48932092846103) (lf 11275468816) (lf 48932092846103) (lf 48932092846103)) (node (lf 1548443) (lf 13691584588) (lf 1548443) (lf 1548443)) (node (lf 1585320401323098192) (lf 655387) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3391797) (lf 9003056024455457079316) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4764803079) (lf 3359103) (lf 134153707094086) (lf 4764803079)) (node (lf 8486322024707362447522) (lf 1080959575597105176) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1630343) (lf 131953475846196) (lf 1630343) (lf 1630343)) (node (lf 1080992019110461608) (lf 1130533261996294212) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 112710479126669) (lf 918841536971112478) (lf 9003056044246666379320) (lf 112710479126669)) (node (lf 1071961176664227982) (lf 8855220867485170778140) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 62128917192721) (lf 1071941932593037320) (lf 62128917192721) (lf 62128917192721)) (node (lf 16309182643) (lf 5534653800828964536328) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161207443) (lf 14362894422) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957911) (lf 7527091324072197799966) (lf 101717107957911) (lf 101717107957911)) (node (lf 761939) (lf 747682760227078164) (lf 761939) (lf 761939)) (node (lf 3547567) (lf 9002839847275296391180) (lf 3547567) (lf 3547567))) (node (node (lf 1269907) (lf 810727103401459728) (lf 1269907) (lf 1269907)) (node (lf 4362575901) (lf 95669054717996) (lf 4362575901) (lf 4362575901)) (node (lf 1876131) (lf 2097307) (lf 1876131) (lf 1876131)) (node (lf 3195205) (lf 17181098006) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13356032135) (lf 918841536031588368) (lf 129757942218856) (lf 13356032135)) (node (lf 1044928033423917192) (lf 105558753935384) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 127556637982856) (lf 131953610063926) (lf 127556637982856) (lf 127556637982856)) (node (lf 130307900154029) (lf 1071965573368102982) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 81604190059559036492267526) (lf 1597608) (lf 1062968266563715152) (lf 81604190059559036492267526)) (node (lf 1466419) (lf 7896071240443822080028) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 882790748511567884) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986667575) (lf 675614716265152520) (lf 7986667575) (lf 7986667575))) (node (node (lf 85771907383428) (lf 79170474541072) (lf 85771907383428) (lf 85771907383428)) (node (lf 9076653869361651826838) (lf 117658348077086) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1663131) (lf 1130538756333289492) (lf 1663131) (lf 1663131)) (node (lf 3277079) (lf 130851414065166) (lf 3277079) (lf 3277079))) (node (node (lf 10551960982613777399830) (lf 9664364560) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228309023) (lf 105564659515436) (lf 4228309023) (lf 4228309023)) (node (lf 7852630117) (lf 1107975678689460260) (lf 7852630117) (lf 7852630117)) (node (lf 3211601) (lf 1153055655092715542) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 155655) (lf 3375445) (lf 108862657576996) (lf 155655)) (node (lf 999886538786652302) (lf 711654505045000216) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575607) (lf 11543412780) (lf 12953575607) (lf 12953575607)) (node (lf 6778560549) (lf 1130511269750145062) (lf 6778560549) (lf 6778560549))) (node (node (lf 9739988966106397196292) (lf 10939924496) (lf 134156257230956) (lf 9739988966106397196292)) (node (lf 11745468587) (lf 112155823800344) (lf 11745468587) (lf 11745468587)) (node (lf 5167996939) (lf 1080969471202066496) (lf 5167996939) (lf 5167996939)) (node (lf 1080994218402152652) (lf 1130538759688732742) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 96216999387275) (lf 810742495423397932) (lf 1062977062656868432) (lf 96216999387275)) (node (lf 16308936883) (lf 112160655638556) (lf 16308936883) (lf 16308936883)) (node (lf 1761367) (lf 972862741059141644) (lf 1761367) (lf 1761367)) (node (lf 135805928259798) (lf 127552476479496) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 1237015) (lf 756690508969115664) (lf 1237015) (lf 1237015)) (node (lf 3825655861) (lf 918828893258481708) (lf 3825655861) (lf 3825655861)) (node (lf 6510321693) (lf 1130494776001740822) (lf 6510321693) (lf 6510321693)) (node (lf 3391773) (lf 140747018469390) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597587) (lf 3490145) (lf 130853024677926) (lf 1597587)) (node (lf 10773348927598900822020) (lf 819741997224149016) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 565315) (lf 918829987132964910) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 1130538757541249062) (lf 7047274535) (lf 7047274535))) (node (node (lf 9597722763) (lf 117660831105048) (lf 8707836070477622345764) (lf 9597722763)) (node (lf 130304812884133) (lf 6641539521041959993372) (lf 130304812884133) (lf 130304812884133)) (node (lf 112713566560397) (lf 15033172052) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911023) (lf 17181925456) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187857) (lf 1080971124630487086) (lf 1153055660595642472) (lf 1187857)) (node (lf 101716973740197) (lf 1008898686111711262) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610110881943) (lf 738675560569667598) (lf 122610110881943) (lf 122610110881943)) (node (lf 1693418338862825560) (lf 1098953083654373384) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 118209782145159) (lf 8855148803294062952464) (lf 118209782145159) (lf 118209782145159)) (node (lf 105565532881064) (lf 12080971828) (lf 105565532881064) (lf 105565532881064)) (node (lf 1843423) (lf 11007123492) (lf 1843423) (lf 1843423)) (node (lf 3211559) (lf 17181081620) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221568645) (lf 3309935) (lf 118760409858116) (lf 13221568645)) (node (lf 10847144912193109418018) (lf 918828887084204056) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 13758931077) (lf 8265006135112823734324) (lf 13758931077) (lf 13758931077)) (node (lf 15503777959) (lf 1130538758749208632) (lf 15503777959) (lf 15503777959))) (node (node (lf 81000834017446539126980612) (lf 85767544659996) (lf 9076689898154307928120) (lf 81000834017446539126980612)) (node (lf 96218744414351) (lf 1080956280015552540) (lf 96218744414351) (lf 96218744414351)) (node (lf 16040648847) (lf 1130511267736879112) (lf 16040648847) (lf 16040648847)) (node (lf 141303419347177) (lf 1130534364192292972) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 9731948684) (lf 1080976073842098252) (lf 9731948684) (lf 9731948684)) (node (lf 31339772796967) (lf 8264925058224903012382) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106603545) (lf 1071941932995690510) (lf 48934106603545) (lf 48934106603545)) (node (lf 141303352131776) (lf 9395896332) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 10330573011789929414664) (lf 7527046280379342618640) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 2056383) (lf 1080981569588297814) (lf 2056383) (lf 2056383)) (node (lf 140752589668572) (lf 16846094424) (lf 140752589668572) (lf 140752589668572)) (node (lf 3391803) (lf 90170020102166) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4764917767) (lf 3539327) (lf 15838576720) (lf 4764917767)) (node (lf 92919941079177) (lf 98961684070424) (lf 92919941079177) (lf 92919941079177)) (node (lf 15637995717) (lf 105565330604086) (lf 15637995717) (lf 15637995717)) (node (lf 16040960235) (lf 1107993270875504708) (lf 16040960235) (lf 16040960235))) (node (node (lf 112711552966797) (lf 13087522846) (lf 9076897063737167347768) (lf 112711552966797)) (node (lf 4362461201) (lf 810733700471226396) (lf 4362461201) (lf 4362461201)) (node (lf 12396716473473078755344) (lf 140747891343368) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 16443654372) (lf 9076428662987640897544) (lf 16443654372) (lf 16443654372))) (node (node (lf 29139004465171) (lf 16107044931) (lf 29139004465171) (lf 29139004465171)) (node (lf 135802102669463) (lf 864777995511398430) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810635) (lf 1130511268542185492) (lf 1810635) (lf 1810635)) (node (lf 3326217) (lf 9003074034455920082956) (lf 3326217) (lf 3326217))) (node (node (lf 10478164998020038606868) (lf 7527091316375616405520) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953559213) (lf 98967589650476) (lf 12953559213) (lf 12953559213)) (node (lf 1990891) (lf 1130504672546062372) (lf 1990891) (lf 1990891)) (node (lf 3211591) (lf 7969822184643240591382) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138821) (lf 3539285) (lf 129753378816036) (lf 1138821)) (node (lf 303139) (lf 810733698323546136) (lf 303139) (lf 303139)) (node (lf 12819292319) (lf 98967723868206) (lf 12819292319) (lf 12819292319)) (node (lf 15638241445) (lf 137999850012710) (lf 15638241445) (lf 15638241445))) (node (node (lf 1188963496839159812) (lf 86865915133976) (lf 17181818990) (lf 1188963496839159812)) (node (lf 15772016811) (lf 117653516222488) (lf 15772016811) (lf 15772016811)) (node (lf 13758980235) (lf 117660629778496) (lf 13758980235) (lf 13758980235)) (node (lf 1067481769849749676) (lf 138003205521488) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 9731956871) (lf 864785697394393132) (lf 1071986461069115472) (lf 9731956871)) (node (lf 8929043885775664726162) (lf 10469670940) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426915254295) (lf 1130533258238197772) (lf 65426915254295) (lf 65426915254295)) (node (lf 135805122822326) (lf 135249057988616) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 30238650343447) (lf 7526974222785304559632) (lf 30238650343447) (lf 30238650343447)) (node (lf 35737953542169) (lf 819750800967778350) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101305037) (lf 891797948437413910) (lf 15101305037) (lf 15101305037)) (node (lf 3359007) (lf 90169885884436) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1409359877) (lf 3309923) (lf 107764488110136) (lf 1409359877)) (node (lf 125905692598437) (lf 1080950779503951896) (lf 125905692598437) (lf 125905692598437)) (node (lf 1614019) (lf 963865983540953134) (lf 1614019) (lf 1614019)) (node (lf 7986798663) (lf 891813891691561016) (lf 7986798663) (lf 7986798663))) (node (node (lf 13624270987) (lf 548888) (lf 7969822193439333613606) (lf 13624270987)) (node (lf 1062952877763674276) (lf 711654508668895260) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130305886822541) (lf 131956428636256) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856946257) (lf 1130534362850115672) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1140973577) (lf 864790095440904244) (lf 1140973577) (lf 1140973577)) (node (lf 134702859493557) (lf 6641602572536254922782) (lf 134702859493557) (lf 134702859493557)) (node (lf 135804116164759) (lf 882790748645785614) (lf 135804116164759) (lf 135804116164759)) (node (lf 2056435) (lf 78074720927756) (lf 2056435) (lf 2056435))) (node (node (lf 963870385950048390) (lf 810740301567524880) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516147) (lf 105564391243840) (lf 516147) (lf 516147)) (node (lf 1826975) (lf 16845832248) (lf 1826975) (lf 1826975)) (node (lf 3178801) (lf 891794095449096212) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11074183301) (lf 3375481) (lf 134153572876356) (lf 11074183301)) (node (lf 96218610196615) (lf 11543085080) (lf 96218610196615) (lf 96218610196615)) (node (lf 1468229559387742274) (lf 963869282075836468) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 16175145191) (lf 1130512371275055172) (lf 16175145191) (lf 16175145191))) (node (node (lf 95118293049483) (lf 1080971123422527516) (lf 1107986671322398776) (lf 95118293049483)) (node (lf 131404458746023) (lf 7527046286976412385308) (lf 131404458746023) (lf 131404458746023)) (node (lf 130855441318030) (lf 137997836746760) (lf 130855441318030) (lf 130855441318030)) (node (lf 140753663525096) (lf 1108016360619688046) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1543675923) (lf 1335380) (lf 1543675923) (lf 1543675923)) (node (lf 65424767508503) (lf 7084360459103108497438) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510288981) (lf 1107970730014720014) (lf 6510288981) (lf 6510288981)) (node (lf 3195139) (lf 130851279847436) (lf 3195139) (lf 3195139))) (node (node (lf 1269787) (lf 6715398548333900709904) (lf 1269787) (lf 1269787)) (node (lf 1400987) (lf 16107503728) (lf 1400987) (lf 1400987)) (node (lf 827427) (lf 15973179502) (lf 827427) (lf 827427)) (node (lf 3375425) (lf 10066984982) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208302727) (lf 774708755769425936) (lf 2097232) (lf 11208302727)) (node (lf 128104447402121) (lf 12080021528) (lf 128104447402121) (lf 128104447402121)) (node (lf 15637995657) (lf 963870381587464246) (lf 15637995657) (lf 15637995657)) (node (lf 9224444023324234301610) (lf 108862053679174) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7527046286980976582794) (lf 100066833752118) (lf 1098986069003206724) (lf 7527046286980976582794)) (node (lf 7583834157) (lf 98966515908636) (lf 7583834157) (lf 7583834157)) (node (lf 16309215443) (lf 698140415009931276) (lf 16309215443) (lf 16309215443)) (node (lf 134706416615604) (lf 6051198663690790535176) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 46732801155093) (lf 92368640606224) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015642742935) (lf 918821191039942686) (lf 105015642742935) (lf 105015642742935)) (node (lf 1827019) (lf 137998642053140) (lf 1827019) (lf 1827019)) (node (lf 3162383) (lf 101164599672846) (lf 3162383) (lf 3162383))) (node (node (lf 121506572181645) (lf 864770298930003984) (lf 121506572181645) (lf 121506572181645)) (node (lf 12684992669) (lf 7896026213243641315372) (lf 12684992669) (lf 12684992669)) (node (lf 1990819) (lf 972867689868099620) (lf 1990819) (lf 1990819)) (node (lf 3342663) (lf 891795194960723990) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 17181212708) (lf 1138823)) (node (lf 1351843) (lf 963856087935844376) (lf 1351843) (lf 1351843)) (node (lf 141300197744825) (lf 8264961095818015064110) (lf 141300197744825) (lf 141300197744825)) (node (lf 16443547845) (lf 1130531060959739942) (lf 16443547845) (lf 16443547845))) (node (node (lf 92918464454789) (lf 94568939094040) (lf 7305739405685070168100) (lf 92918464454789)) (node (lf 3020201997) (lf 1008923970718318616) (lf 3020201997) (lf 3020201997)) (node (lf 44535388921925) (lf 13690896460) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449960495) (lf 138004547862608) (lf 7449960495) (lf 7449960495))) (node (node (lf 96217938911371) (lf 1080958479508570156) (lf 9003056061838852423768) (lf 96217938911371)) (node (lf 64325255864357) (lf 131951865233436) (lf 64325255864357) (lf 64325255864357)) (node (lf 103367511432038939215151174) (lf 1130537656284774412) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986913337) (lf 828737103596027912) (lf 7986913337) (lf 7986913337))) (node (node (lf 47832447049751) (lf 756691608480759824) (lf 47832447049751) (lf 47832447049751)) (node (lf 106115288719541) (lf 1008901985317683246) (lf 106115288719541) (lf 106115288719541)) (node (lf 1826911) (lf 1130522263792844822) (lf 1826911) (lf 1826911)) (node (lf 3522847) (lf 108861583835156) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2483134469) (lf 3309929) (lf 127555697705016) (lf 2483134469)) (node (lf 99517413499013) (lf 105564391079960) (lf 99517413499013) (lf 99517413499013)) (node (lf 1613893) (lf 123156980039726) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 972878684984377400) (lf 16577798375) (lf 16577798375))) (node (node (lf 42333143932939) (lf 92369916755996) (lf 972868784883367974) (lf 42333143932939)) (node (lf 1062952877763625100) (lf 86871887822876) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1062962225558880396) (lf 698140414741495816) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7584211025) (lf 140751985139800) (lf 7584211025) (lf 7584211025))) (node (node (lf 44531361882121) (lf 12215148598) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702322458773) (lf 8855211861385427648542) (lf 134702322458773) (lf 134702322458773)) (node (lf 8191327264458147414166) (lf 85221681266702) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 210014640521278) (lf 7969660049559096819724) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 48929945346069) (lf 92368641097744) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564861) (lf 12886278208) (lf 1564861) (lf 1564861)) (node (lf 1585320401457348696) (lf 13288128539) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3277107) (lf 140747421122580) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1006706695) (lf 3187075) (lf 118760544075846) (lf 1006706695)) (node (lf 100617059360903) (lf 95663149137944) (lf 100617059360903) (lf 100617059360903)) (node (lf 12027736550504384708614) (lf 8855401024664405458996) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 132506789388457) (lf 1044942876092203076) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 95117487743109) (lf 92369916772382) (lf 9002983986652628320312) (lf 95117487743109)) (node (lf 1071961176664260774) (lf 7084333436405832597532) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 62128917192781) (lf 1130531058946473992) (lf 62128917192781) (lf 62128917192781)) (node (lf 16443662515) (lf 140754334679156) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013707411) (lf 14362001443) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855654) (lf 8855247890182446678046) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101272279) (lf 16845537300) (lf 15101272279) (lf 15101272279)) (node (lf 3350935) (lf 7969732107153134878732) (lf 3350935) (lf 3350935))) (node (node (lf 221195) (lf 95667175669776) (lf 221195) (lf 221195)) (node (lf 1548349) (lf 7527055302971760164908) (lf 1548349) (lf 1548349)) (node (lf 1925349) (lf 16509747227) (lf 1925349) (lf 1925349)) (node (lf 3522881) (lf 130851950936086) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13355835527) (lf 878297594512916496) (lf 134154915053656) (lf 13355835527)) (node (lf 128105521160329) (lf 1008906378532012056) (lf 128105521160329) (lf 128105521160329)) (node (lf 15638143113) (lf 8855401025763917086774) (lf 15638143113) (lf 15638143113)) (node (lf 110016382146554406048989228) (lf 1130531063107223622) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 17043571204107) (lf 13087604820) (lf 9003074066341757288518) (lf 17043571204107)) (node (lf 1369155862459154448) (lf 100066027552796) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 64327403610181) (lf 1130494775330652172) (lf 64327403610181) (lf 64327403610181)) (node (lf 974951) (lf 82472499068936) (lf 974951) (lf 974951))) (node (node (lf 99516339626131) (lf 819734300642705424) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653869361651925158) (lf 1080950779504394270) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056403) (lf 1071941933398343700) (lf 2056403) (lf 2056403)) (node (lf 3490067) (lf 118756785979406) (lf 3490067) (lf 3490067))) (node (node (lf 990895282651873420) (lf 918813494458548240) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362592287) (lf 864785692092792876) (lf 4362592287) (lf 4362592287)) (node (lf 7852597349) (lf 1071946881670430756) (lf 7852597349) (lf 7852597349)) (node (lf 3391821) (lf 1071939182068891670) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1204363) (lf 3318163) (lf 11140726822) (lf 1204363)) (node (lf 1351717) (lf 92369580179480) (lf 1351717) (lf 1351717)) (node (lf 1153027620231151800) (lf 864786791604420654) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892455) (lf 1130534359494672422) (lf 1892455) (lf 1892455))) (node (node (lf 756683911430455428) (lf 100060054863896) (lf 9002902910864219226148) (lf 756683911430455428)) (node (lf 95119232770189) (lf 16107044888) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928551661581) (lf 1008923970718318676) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507192090799) (lf 138005084799056) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10671480967) (lf 864786796906020910) (lf 1153055659521900632) (lf 10671480967)) (node (lf 93089501971846011145191444) (lf 819747501761806366) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 103367511432038389123694614) (lf 698140415144149006) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7852597337) (lf 882780299124572168) (lf 7852597337) (lf 7852597337))) (node (node (lf 118209782145171) (lf 6715326490739862650896) (lf 118209782145171) (lf 118209782145171)) (node (lf 864792845495992488) (lf 864790095776448564) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 778327) (lf 1130534358420930582) (lf 778327) (lf 778327)) (node (lf 3260709) (lf 129752305074196) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630814725) (lf 3244397) (lf 135252279214136) (lf 4630814725)) (node (lf 8412526037914533249156) (lf 783720896249823256) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11953940561512599404548) (lf 100067638165556) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040911047) (lf 1071957876786708536) (lf 16040911047) (lf 16040911047))) (node (node (lf 24740957888517) (lf 878297595318222876) (lf 1153055656166457382) (lf 24740957888517)) (node (lf 7449468967) (lf 864783497901375516) (lf 7449468967) (lf 7449468967)) (node (lf 16040681671) (lf 747682759421771784) (lf 16040681671) (lf 16040681671)) (node (lf 7584161873) (lf 1130534363923857512) (lf 7584161873) (lf 7584161873))) (node (node (lf 79724190736521) (lf 12886237248) (lf 79724190736521) (lf 79724190736521)) (node (lf 9002839869819446395028) (lf 7084333437505344225310) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798001593970114710) (lf 1044920335231418382) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17248944352) (lf 91268860657676) (lf 17248944352) (lf 17248944352))) (node (node (lf 31337759285257) (lf 6420241635954756255760) (lf 31337759285257) (lf 31337759285257)) (node (lf 2056381) (lf 117659019165780) (lf 2056381) (lf 2056381)) (node (lf 141302345490649) (lf 1269840) (lf 141302345490649) (lf 141302345490649)) (node (lf 3424565) (lf 1153049057888632852) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1543626759) (lf 3383707) (lf 135253218738246) (lf 1543626759)) (node (lf 8486285992611741450374) (lf 11677319192) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15503909063) (lf 7527136373262611120182) (lf 15503909063) (lf 15503909063)) (node (lf 1925227) (lf 1071964473856475204) (lf 1925227) (lf 1925227))) (node (node (lf 112711552868493) (lf 963877533244899358) (lf 9076843020541638803512) (lf 112711552868493)) (node (lf 8781505959233624260750) (lf 95667980976156) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1513271053890756684) (lf 1130534357481406472) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 9224480056519836713138) (lf 76974940848136) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161436819) (lf 15033720928) (lf 14161436819) (lf 14161436819)) (node (lf 105015777091751) (lf 7896026205547059920926) (lf 105015777091751) (lf 105015777091751)) (node (lf 778323) (lf 1130494775867523092) (lf 778323) (lf 778323)) (node (lf 3178761) (lf 7969876222341210996748) (lf 3178761) (lf 3178761))) (node (node (lf 1269899) (lf 8264952072126085890064) (lf 1269899) (lf 1269899)) (node (lf 4094074925) (lf 7527082324569524437036) (lf 4094074925) (lf 4094074925)) (node (lf 1925351) (lf 2097403) (lf 1925351) (lf 1925351)) (node (lf 3227973) (lf 7305658333195195957270) (lf 3227973) (lf 3227973)))) (node (node (node (lf 7305658333200028598407) (lf 963877532305375248) (lf 130857453863016) (lf 7305658333200028598407)) (node (lf 1044936279962468488) (lf 963875879145439256) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 127557845958792) (lf 918839882737614912) (lf 127557845958792) (lf 127557845958792)) (node (lf 132507057823949) (lf 1130534361642156102) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 9961448974183116652550) (lf 783720904101576748) (lf 1071975465952673872) (lf 9961448974183116652550)) (node (lf 3691421747) (lf 8855301932278463594524) (lf 3691421747) (lf 3691421747)) (node (lf 102762089264516544363790356) (lf 1130511268005314572) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7986896983) (lf 90169080578056) (lf 7986896983) (lf 7986896983))) (node (node (lf 98966516703378) (lf 963849490866044944) (lf 98966516703378) (lf 98966516703378)) (node (lf 9076653868811560468630) (lf 123155906297886) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956932425629850) (lf 140747891441684) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3408153) (lf 134149948997646) (lf 3408153) (lf 3408153))) (node (node (lf 10551960982613777399822) (lf 8855401004873196158992) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 516151) (lf 918828887621337132) (lf 516151) (lf 516151)) (node (lf 7315693637) (lf 1130538757407031332) (lf 7315693637) (lf 7315693637)) (node (lf 3244369) (lf 1153056754604359702) (lf 3244369) (lf 3244369)))))))
set_option maxRecDepth 524288 in
private def p40060 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6c60df81c51f3506b60d8801903594a068499017063a3e9a77fceed1e1a0c7477f527f842e012c11d527d8916133293dd27b1f3640d40da8fd0a4f749ec7c981bd1f1549ee0e181b71f911bc60aa817a8dd71bc42ec86ea8d23007c06891508d1b1a442eb868ca4f31b94644527789a6132c0578124a4eb186c1205273814e03a2105c3bd076e16a41055271823200a2131c40f0822098a937c40d06e949b62f78028a4d705540d552698baa45f62eb86a8a20315c426650fb83b603cc10448398f9a20e2865c61322f943263a68830853b432488590fb0e46432a112c20f006e0a7411250c9a4d2440439090c8a4d31c9438f90cca4cf05540c05265814e0492931c0a701d91c3e36986ec8e171c2c2f0870ea2bf076c8af857ea4c310bc30984af0895497e10c925d8c8a098a92dc58f23d14966204919ca4ab158c92a52578b4e171492ac5670995172e217858f089508262d782088b93172c2b185c8a4a716448f447cb90ce0ed43ec87caa4a30d64927c8630f8721543e1524d885e185c225524b855e0adc14480eaa33710448cd524986ce14da0fbc1d903ed491e2d485c4a48b029c075524383be0764075524184360a24014523f80ba484a91ed13d02f548ee1a6824aa473102420d47e58ebe1d363a687e508a548de00d85f0a23b18cc229c42908a5439e87387210e3e4362873d0e70e4a447291ac573099948ce214806908a948c618183d4a1a71c5c38a90d2a45f0ef41e782aca45b086432085f0a457092c914d14d0ebd489e0ae852309e948962d384cca44709ac320806f04bd488603591e09dcf04e409d8ee6a43f278c37289fca43b02243cdc79b243721643b047b3909a1eca90cc64d0492485e8a688309003207c40047af90ae1eba8f5c1391ea121768f5885d011148568fc87faa42710a422992118112483e3f2885d90ae1d7a403c85d10be201a906ce9f24171c4c7515209850e0b526bdce45062a35ea903c06b0999202e42a880aa40b41b4389906aa3df17c439786d90afd47ae21482110f4a1f9412586fd08a9479e30886c30d0e47bc25584a5095e1a24902874123d616fc37886e723ca0f141e791e6a40b1b0c39f52038c6a19728f3c3e723ce45c2900c6d70dcd47fe1c58a78a3fb083c8c28228a3f7208c2db485387ba10523acc75910a510fe213843e889f10a422751f990ae1f928fbc56b0afa12d28fac20f044947ce0358071099925de4bf8977032e25b28f7d1ef0d86184434486870e7e16fc2e091f303ba077c1e283cf0afa12d407286e70bc217b42f786a90052048416a807d099947ce361873f0b8216fc8d78611095247c637391e58e5e47928f7c6c30c221a1c39f858f23d547b621385f9087d47ae39f91e98b4e17128f3c3330559479636a857ea3c70c542fd803b044d478614380ad0249477e8ef813902563dd28efcf2f02663d1a079c15502f903be077800f01e547760e983fd031e07f28edc6f90e65476641388290fa9475e0ed8208a3ab16840e9819103f6061628d918b0f2505fe0bf80110309109610b80450c320ccc138823e884710941db84228ea31d843a7c00b0ea21d3a8e9c5b923a31ce48e7d14110411e0642a8780a39b08641b1826d04c1472e2fd8224a39302b41638124a1670c2c1ea50afa15e1c6485950bd8e4a1c6c85e510d86060dda881c0510301433e88190c921961c648675103a20643ec38e910ca2071c9438d9102a38f007c0d551c582aa06ba8e1c42f042e014c01451c18c2612ac22551bf850e0ab26a3cd491a8e15fa3f0c81f0fc146f642c879aa3771b4c38651b986220e828dbc383146546d60ab83d4a3670554027833703011e8e294870c8eaf1d5c3d140b183be02c28d8c63f0c8e0b5a8d7c58f2343122c25a4797845a00a23aec7970b721d74415478fa3421e3a8d6c69305b546ae3228260a353086413151a782b606a28d2c15503511e2e2c8878aa347048c16d51a190be20828cfc5e70dd1467614382daa33716bc0ed8123041546260ec9188a33308643238262a32f0fa4210476d909a1db28c3c1d9230d1de64228778907f213441f51958da61b9a8c9c58f0969464642c87dca31f191c1304009801200042ff8677087e20fc42687de9023217c408518d8f0e208a40ac8291029462e3ac8812a313164c8c3c3e903ed46163f0881f0f41460e1f39168a26b164c89a51818f7e21543c4517f8fba2164419517d8cce1a228bdc28705ad45e62ea8708a2ef45dc38f8721206945de81b872320e145d681e90770e4a42028b9c63d0e1145c61f3841aa2df0dfc1e482dea2db038c0fb516b843608741ea5169850e0aca8b3c7170e2a40d28b2c7150e2641c28b1c7d10f0f216c3c3516184560fac156515f82ba08223dec85b0f79457621984350afd456e2a284eb0a014566275851a856b039411b82b4a2af0c0c8aac28707d60f528a9c163039145460fb81f307da06028a7c799229b215c3d247d78eba1f5a416c74d105a174a8a5c155005145260ed820aa28f1f3c8a2c85f0f1d450e432879590521e528a0c85f10b944fe20d83b906ed44f61ce913b87ca106a89cc3eb055d44de42e885f0f9d44d60ec80e70f170fbc0fb475b8eb61e2a0fac1d903e944ce0e8858707ba079a898c1d30b3a0fdc0fe45bd891a12ca2ddc5bd0ab616ea897c66f079e15fa896c4910995) (ReplayFast.packedGroup 6 0x1a497e483b8cce479a417d0bd215d20a6398912e904f45dc8ba481f80ae4caa40ec6b12635206e02d92b8903301a496e481788524a62406c0692609201638990d28fff083c8e547f98b3e476a0f3c1d103cd07fe0e981fe8fb3164c8b64223841e088a114c20f045108861078220844f083c11341e983a207a20f5c1d103d5078e0e881e283cb07440f2443b884e10ea21ec4270879110e21384428403074c10041fd83a607f20fdc1d303f5091610882448493084412442478422091a22bc42908ad1e363ec878c8eeb1f643ba41539052054a052c82901491fde41488268f9b20a4406478390521e0a180c7cd06011d9e3e687668eef207c3bb47ed903e1fb23b9c81f0ee51fce42587f88f7f21543df466590b619923dbc85b0f6d1da642d87688fe3216c3fb47b990be1ee23e0c85f0f811d5642287548f9321343ff476b90b21daa3a5c8570e95199641d86648ba720bc2e94561903615823e3c81d0ac11ee640b85608f6f20642b044ed900a13b2244c7f109111dde3f98488876b1f241da47698f8e0ed2180c7b906011d563db830082a71ddc0a940a58ed20292005c75500151d4e3a9800a8e971d2c00552a58c224a929b8c5e70d114b5e03192d6a6df164492352bb80d24aea131c21904c549d610b9274844b18041125227886a489a88ec06922394db62049170a38310bc8e051c980ea47223c5c1d90f1505860ee81608dbf1cbc36f429184360a4212fc21904bd097610c825c83e307640f841f383b207ca0fcc1d903f1090610b8240847f085c11f423d842e08f212dc21904b5112e217844a8cdf1cc4337430f843a0c3a27ac43509e908ee10b823a840f076c103420d83b60832102c1db040946ae03c91aaa39b01e48e6519980fa46629b5c3c907860dda9b4c0290bc6097a9b3c219035a044412d5365820a00a215bc26b231d0ac615883bb056d4d8e2b384d0a6c31a94364529f807a4a7a9afc01f01d14d7608a8146a6b7158c911c5670999455e206915684c309ac03782192446190416482cf04c10cb620c832ca6b30c440c0535780de09ac96547ad8f9a1eb29aac48f09710986130935386b60f529a8c48b09714d3e2d5927ca69b18f4383521984220afc35a9218a42f485c326534b8cce44b229ec6250a794d2631290c8a3a7166c8e951ab84320dcc8d55347a55219329a2c5750a7d4d0e1b283a4a68308641b2864504b94cfe2d7933d8916132a348c5930d214b2e10c92caa677208c404c85b10114a7e21385f9253d11562148454a37719141b291baa67305642bf4441884e1102125c21104951f9631287e4a66f04a4044525d80f208641b9925ca66b18448ca53338c4a114a8c7c219231d4cc601781c101154cbe08d802888ab143422a52a784224a9a996c5171027158440988551035463e1b1918ea657189c95c53298bf2188435a864ca64f04d404452d18da6185c96852cb8c8a4b2a992c6670d0d20e63b388390c994c8e41c8766a6431aec326531f829e06dc0cc531da452021241ec4c50afd134e42c883c899f133c2b784d28edf215c3b74843909a210a98dc29b0bfe127c97253198f4a0bda3d7c2110f5d212634d87ad0f9a212298bc0a101fd4c5614d849f018d1f1642f87c507694c4e108812f057a02349148244a573084495c53118b4e170a987c0e702f94c363698706a5fb143497e530b8c12199c360868aa613173422953078ece1f343f784518852114297ec4290c664bf4982c34b25754ad603492b525754c0e10c918ea5d301a4974530180d2023c95ad2b50f594bfe30586c524054bf69578454a5f7114c97cc0ff0ee21fa297bc6370cb94b3e2ba856f0a691f763ee885900d24b3a3d7c24905f21e963d787a4a5eb18cc034853ca5e7101c1ba83b908354bc601e84f9029e11040cc87db0ef7215c3bd52ef8aea14d2196c32d074d4bb6296836703594bae196832907a94ba695992af011d4ade95b808aa5cf122c268408f8422023a972c6610ced4b8e36d8708a5c3141c38542098412499296fc14f03314b76214835325324aec957d2af0fd94b6e25684a70afd4b6633086b10c561a6a96bc62b08a50dc602e92b286d70dac1b883d4a5ab173491f52d384320982968c3350dd94b3e3f3911ca59b007c078523b8422016c047c631247502360468001011d4b2e1b28260a593109c0198440a58f18cc91f52c5a5461a1a961c11502914b062638148a437486c3ee52bf83da060a95ec2110c620d4c12552bb842218cc12551cd8c764732915c21103720d2c915808ca5730af412452b78ece4ad63e687ef22394ace214862f0a161152958d1910fcd14f629e87aca55f207c3d552ad8ade12ca955c63d22e6149e2f386a88a47149c291857ea55347e441852a7857e0922952c6892547179c37352a1884e180c27b84408a7b1f343f784528a7714ec2b6853ca53f13e4220529d88b2156294dc3530ef94a66317851508a94a5e41b876581160df640f876486f70dec1e0837ca52b010409f9262a3c7083c8f1477d84221df23b8c84d0ee14a4e008800d03514a4600681aaa51f0844124922901151df6313806504950d0e422877c867f0d0c1dc833ea51b074c2cd84050e6e450c0fe528b8b56116429a518f80fa463a944c5a70b8d4a1e624928587b20f6c5f352838082027c00b80ec836306c47c981c12069)) (q (ReplayFast.packedGroup 6 0x212a3fc1bf27f61e6c046547d80920602a3dc03f281e4614950514b80e6452aa3cc13b011951de3198248a8eb4ff409a921ca8e71734124547186fa0232a37c24101ce05faa36c075263d51ae0188135243a50f2a34c1350119519e31385fb2805514e26d9452a8cb20dc3265463829626d2a30c04b02954e7627e939ca8bf141c1a292aea14701d4851545d80924afc0c1916b23cd516e0ca874ea8b300bc9ee5457809608f2a2ac3150441514e3ee843ea8a31eac1be8088a89f181418e8085289b1e6c1135417809e505a9acc60726b1512e2d69148a893052407752bf80924afaa23c61b00a64f42a22c07906c64b4aa21c04f0c320cdc11f544188b227faa1fc59909d64cb2a1ec5fb27f950ee30d8053089550e63d982f6a86f189401885fb0a4950d614883d48cdb19b414854338066022aa18c5fb0c421ad49f193fca66f00b402b9336a85f05541988180a85b09948c74839805a188409b86b30a4b20e404445218a4a14842bf417582ea089aa15c495087d50a60e2808ca84f0a7c1ea53478c424d1aa12c60727b9508e303843f23ea12541499262a843014c9e947f3806648fa3e3c4a30fe61f1aa0fc29705ed4f4e13493d2907b130441e52a78c5a4a9aa0ec4e328371f243b15419852e031aa0bc2730c1e5056198823ea81f0c5ca075413892a5046303843ea81f181411353678c0e4d9aa06c62b005a04dc91f477986060de20bac77902e9502e04492290491502603c93d2a80f0d841d254058c8e097a9ecc32b27b1500e35f864ca8031f2427153ff887e45fc32653fd806e0a5c8fa53fb807a4fe618a8226a7ef141c22b53f580ca0d2c1254561901615829f9c619047d4eee9dd8832a7e30c0c2068378a7df158c29c53ed87d645a29f5c0df096d4fa613a804500de4f4a9f3c60f04794f96204913ca7c746f4419864ca7c300fc30393dd062a1f8c3ab8226a7bf01a431992a6a7bb13e422053dba74a19329ecc2a504754f5e30391f5230a11029ead2a908ad4f4e31d860f27a34b4c12f823f22ae08f29e7c61b047d4f361f3841b27970f0c15953c98c3608f29e2c5ab25cd4f0e8de8387044d4f062d58534a77746f4113479f8b5e475a3bcc7790f3d4ec61f693a78b2607d29cfc03f0bf619344199191237a10fc8fa849505264a529acc03f26b2089a84fc627274d12f61b19199213e4c0a25bc4b70ace12f29bec63300d20afc8b65379807a4ec29b2c647022a097a9abc6830d914c868d0848b0ac6132a98fc2d1261319048d452d982aa4d9493550a385a244ba850c0290336049284fc24d024606b27b5d321244511560338454865b0cb47b5509d854619a40545011892a1a1a7e3c03909363f1a800c5b70f6e208a7e3c4e30ffa1fec8c891f926113e3e03192d705824be2197c3030671040e14785f08203040c0028100865b40040379009065e1134031909d04d64d5c6d38da9202a18bc22987e90fd6210c1a1909f08ee18ec8e6900b04be4b4c9be8fc70e2a0ae41a2931f2026405c7c7860b065a197413086c720224b64807509f80c640349bc900b02664eec94c509d865e11348009003213a11dc80587230e3a4e7a84ed003201a1c6c39090152786404a84dc5730afa133284bc5df0d0d0cbe800909d21364f046f58ded212e09ac9ab90a10e26427c85184cf04c20cbc20c83a6a12f425c38d87212142427c9e1c6452619429633680a981520a4284ed3c3278a401a84dd0a5213a11dc84d50a588da11bc8525379a6f240329e3d22309364eca9e2c46f20194f0e800864b26f34de438c935720294ef69d292dca76f102c21053a98aaa152454c50019ed640048ed9001277a4ea49db53c188da402a9d4d0092752403431386bf25fa453441892dd200942be20590aea77f18d430486c10cb94ef62379006a77716c42ac53b9893247b29dbd00b08da401a9dad1ed27674e04271539fa73e133a9d4c469213a1c6438f93a921414ec627c843ca6234d6c98853af8f0e44ca9cfd39f20294eb6309844aa73f4e7c809435d86ba06ba20fc409083d4eae36c934ca753427c9cf84ce92ff15542a4897ea74f17e435f864d1062453497e534788a61acc9a353a590624e8e8fc911ca743163c25952238072488a9cfc6d326994e763018440a55f092c95784568ea71d4c07f539b8d4a133a9ccc56f0b8d4e5e1f481f4a72b102c1025393881e08129c8c0ab01d54e3e1828160a71b0864014538b861205829c4c59303e54e1e2e6843e8ea71dc43a95385a562115a9c1c56f0b894e063e487dea6ff16a4103537da00e402c2868fc6a6f7184c9a85379a01a1c948015377891e02c29bacdeb1bda15fa8b7c40d22dd4dce2d78206a6cf126c21f5309a61210fa995c06d21794c868bf92dca6374b742fc803d1066464422053058926134297ec06126554bc63138248a5bb17e432652998c4a1afc229921509c942ae35f86b721554a3e95792baa447126c8f651db80c6476a8b6d16d223942a635f86bd215148662b685750999479e0648028a3b7447431982bd22d9472e39e8422a2ef16a48a451758b2207ca8b6c7ef0f5a09228a8d1e90b4e4d8a897c64104bd434e2d3927ca17b06ac0d7840f215f16bc8a4485fa3d2169c911485d836e4bc242dc63110b9216603c936690af016c947485583b24542426c6272431212e2fa9320908b) (q (ReplayFast.packedGroup 6 0x3a526a3cd472b0234326a3c297053637ca45dc8bb05820af470e48bb8afa15cc2b585791a520afc6a34235877a0f3c159857d03ba0f142b581df2b1222ec11a82d52b3a085c8e18029097610c4ad28cf519d2476c68055a5853656a4480559d878a0ef41e782b32b1208d416a88bb0afa07742b581df2b4a0a6cace8901005210bc25d95a99222127cad3ce05057a34baad2ccf519d233cc15e82991201567645d829b077a0f3c15988bb046a5624474857d0ae615ac25c84cd1222567474a559b886213323a6c1dd03be566a11ac8bb077a0f3c15995890afa15ac25c84c703ba077c11a829b12223a5424e91c31c1a39bc804863300d208943a68798846b07740ef81db1a0a1af4ad28cf30532244474a842f005217bc2f285eb11d2245c3528235013a0492ad2c4c703ba077c0ed8217238600a474a88f5128e1a9432d8125013a11f2ad1c09d2b43196c23e559b847a085c2ed802892270fdc20a491183ba077c488891300513a5674a849d093233f274acd05093e394245dc3bd079e0accac481dd03be343470c8e950052085c6f9829711d2566c72d959d1cf218cc68682171be60a5c47481d9117600dcacf8911017621bc91f809d19b1567e2be856b09715676234846704f9566e1de83cf0566085c6f98d0d052e15f42b58437097656444885593813a09f274ac3bd079e0accac48d0d0afa15ac21784bb1cb63a54ac98df29d2b38642188e790c6610bc72d80390bb608f474a8eb904ea3364accc135247d3a5670c84311cf201a4319842f1cb617e474a87ed08a53a56319883728063a52acad191273956262be81dd0ad6077c10c8029085e10c42ed84bb2b12343472d8e79007256546f9823d04ce09a466c8eb9026a565e312923eab2b10bc72d9593852e244cac8c49b1d29563e2178e5b0c0e0a5c01c84311cf223ac137958b19b121ce43984311cf21ffc47587a1013a0df466c958d80ba0222ac4c56b0afa10bc25d95870ad615f421784bb0532244cac48cfd09323412ac4c42f2b11562e02e9474ab0f176c218842f2b0e0a6c4899589893e1274728558783ba076467e8d0119e617fc11e826504ce09a467c8cb11a1200cc02e86bb0c4a193441b837d011606fc0be8ceaab0b344468685f5077a0f3c15981dd078a077c67a82d7057e240414c8cf3042e00a42188d012b0701a4426490183ba077c48088ff0051560614c8cf2aaff06440fd54478c8e01f4a23557d818607a211ac65b04fa085c01482350be155ee33c867f0be155e622c8123273519ae398866b0afd55de10d821905a955d62c394b8aae7111c2405571833a068c014556f8b3607442c387b685bb0cdc16e556d851a0b6aab5c42f086612caab4c59b294a473c2db5567881e16b40d291d6aacb17842ea86ecaac7103c0d08204aac3161caa7555f8b0e553c8c685b6aabb161caa7955ba31a16e2aacc78f0b751dd63ba882aaaaf038c0fc55558aea15bc29c555383fe55463c785b689ab45048a284052a4a07fc34980f509a94d162d5934509a94a3637981872519553e1f180b903d1553612682d8aa97043c23184ceaa931a3c3645547816603d40a3554589d6151c2804201880a080216ec61904810b6616e83c305b1550e08a95418d4a0b6aa9fc24d06f554f6126953ba6d60b5aa9cc60f0481534e39b94af0722534a28dc6f90a3554de06e81f2aa6b1cf42e4553388120b5aa98c64504b954be2788160aa5b118c93e552b80ea096aa94d303099d549e34a9525880a168c39c5523892602c28cfd19f0d15149e2f085268f971bec17f87cb0e6d5486127825707450a5614a831eaa3f1ca4a578736aa3b1cec100d143040146b607a91acaa37164494455198d2a1cd2a8bc5830a9e16caa8ac0dd2311544e2a78500aa23122c25943af875e0c82a87c6a5022a1342a86c1870a3713ac2a2851aaa17061c28d54f1892653c2a84c6810cf617c2a6ec59f29b9541e37c950587f21cdaa81c2872a03045416a54ffa936146aa7ec39b083552962cd94a4900f13ac2a286f90a02201c39b54fb8b1e1712a79c0d729e553e608a9150a9ef08ac19c54f58d2a1ce2a79c0cb005153c608480b0a9df08ac13c54ed86060cf2a75c7410b9153a62d194a4a9cf037c0a554e584860d5aa71c64104b953862c881f4a9b70fbca6d54df8d4a0b5a407c257021a0b523c6c78d101d537637c8736a9b71644a4b54d98c2a08faa6bc22b067553561f394aca49f493c1ab54d38dca1ca2a68c4610be1533e2b291e8a99b01d401454918bb25242a65c591298553263fb85b2a98f1a0c06f82b2a98b0cd437554c38e7a4a22a50c411294153062a485baa97f101439b94bda28607faa5dd1410e6d52e60b581e6a96f0d04a5ac3c9055d52ce20d83c3055d52c639494af8eb2218aa56c409084152ae20482daa95316449cb54a78e061cdaa52c3ff0df61cdaa51c3df0b12030c0f5c17303d552860889176a93f044416d549d8c760972a4dc81510c952663ac872ca92f036c0fb477f8f0e1dfaa4ac28b0d0d524e30886e92923179c343548f880e44ee1cb913aa91b013c11d548b830e1bcc1bc4fdf849a0b52789c591230d3bee2c881f69df33f7c77d806900ce3be277dcfdf1e26019477d4fdf80b2016c02e8fdea913016c319808b241e115aa43c60727f952163079483808a08f2a40c057025e) (ReplayFast.packedGroup 6 0x39e6333922c9cb73a1499a8e809c3307740ec817c9a1b07740ed852b03552ffe0ee81df0bda49b25f5c05d10e3071404548498bbe1a3a40ec4f917711a6640e91fd087d12ee09c849b138d00260048dcc810b01640d98084846b07644248bfe801308d41de83cf056615f42b580090d320a6c43880470976026404d8beb1ca23a5409c89c6909321245674beb8536127c5c34871877a0f3c1598235001221c434c4a47814604ac063487185360ef41e782b30afa15ac25c8ccd093a04e443847b5812e271c09c8dbe8d3300ac2be856b1962011c0228043097633f46a38cf30d32342474a847719d633f468384f917fd1a663ff87a10fc24ee46824165a76610fa004ccf10d3204d414d8081001208d401583bd079e0acc2be856b09721ed4523849d1d2a3a4473780532012083ca1e87990f420df426381451a6e015c0b29480948f15f42b584b9026a0a6c04083bd079e0acc43847b58afa15ac25c8699026a0a6c0408235077a0f3c15987b510e3052c4e347b580ba04d424e8e951d22014c35d943720111a66004823500561a64300958b00561ed20b2c02b03b2271c4c48871093a3a5405b80510e9605946b647b58c024ff43d0837d0f3a1db409a829b28ea4cdc00280c7093a34dc2638e6e8d33002414d83bd079e0acc0ee81df0d32470c3da481d83b22b3c0b98bfe8f6b15ac2be84bb1d2a300a34cc29b077a0f3c1598a470afa15ac25c90090d7a30043628e008cef10fc221d21b011100261e78699057208d401583bd056600243da844317d60a6430091f50f3a20fc33b8cdd008e397a33bcbeb0c020a6433086b10cee248c0238e9488870ef41e782b305721ed42be856b086e12ec221881d124732c409c8ccc903b01146d344438bfe00ac0ec829923ea1e743d0883f0fc220746888cdd093e010c5678923088520762ff84370cc21ac468647b580561ed4358881d1962011c0228cfd1a8e33cc2ff82f723ea37ce8de87b0903b1ac414d82f70f62134c8de881d044a2fae5f58053008e32f25f5ccc5008a37a23dac57d0ad6344466e829b008e12ec72f849f170e025c4e34009879e0f1434c82d7057208d401580091a8e1ed430091f50f3a1ecc5e882f70d621af474c4009879e0f1434c82d7046a0ef4159857d03ba15ac0ef91c3097600245e8c13b026a3412004c04f03be07748e182b9005600245e88bea9a870d8c9494bd18d62077c0ee91c301121d843b191910f662f425f5cd111cbe0a6c24f8b87046209341328bdf17d60e1c71f400983be07748e18005001202343b0876323221dac3d98d431a224c5472f4d438d622f4617b829b19fa17fc74a843e8013016402e81df03ba470c0ed8bd1001206ac0d48d4306c635a40df8e2e9a870164004942d1a8614ac0df81c51ae10026358866119de00246c54d438d62198467c8e2b00130a6c24f800897a3016402e8d771cfa36740df942d1c7d1ed60158d4719e637dc09a86b105ee1ec43da84d30ed60df440e8de900a235643d28085000a031c523c49d20111e960ee81db037e06cc6f28d8306c606a234cc7a50d32369a483d32301111a6634c87a51b9e19846a386b10c0208943ce883f0cee127474a857d0ae6132c23394311d2121ce2ce95528d33291c1de83cf056608d43d28dcf0d62351c2b585730afa15e4414802b19e632c430091f50f324534439869919ea1b4602d92a68d3319843588cf30c0200ac8fa879d107e19dc8de88330f322e2c684863b04da3a5467c8cf3041e004c00a83bd079601443068ceb067217c418a86d1120e2f4434c882c97171884326492783664b7a439c3bd079e0acc4398b8b124e33d2523ccf10ad615f411a804709760ef41e782b30f4a373c35886611a8e291c30082250f3a20fc686ce950ced3366160812b05ed291e02381df03b637a424f8bd7170e0b0404b81251a4d248e6bb884982da291a3d2c7a51b9d20e631d825e8f4b077c0ee91c3046a011401583bd079e0acc33086b10f4a20e467e8cb10bfe212467a825f0c8e18ec6808d0900ba4d1c6824839924620e2493c25f0c761b2241cc29b198a21cc702825f0c8e18ec7268e5700ba17d441c8e5090e70afc5c147a58d62013c02281df03ba470c01588730536248c6628d65026a249c70282bf0c5a016c17b87a50491249e0ef81dd238609941348e2b1cae06fc310884b264651a2491c49f0bfe210640e88410fc210fa439c6b10cc201140ef81dd238600ac67e8cb1109233d41348d090c42212c682883323224ee2424c2bf0c5a016c4248248846b0ef41e782b30afa07741e2856b03be08d44398217043e470c3a680290976350c491829b2b0e344467a958505ae1ac415f8d090cb6249a491c4310ad615f425d83cf03b20f146868ec51cb639e466c82d71c320afc49180c3117d3366315803904ce09a466c8eb9026a017404486b526464b726a1cdcd077a0f3c159856b0afa077c0ee8873238612ec48882170052087c11a83c52b0e0b5c9c6958090e708d41de83cf056607741e281df2b3e351c488887305ae0864014842f1d2a10bc68695911cb521ce6a3891103ba077c0ed89012b024e347628df3057e0b0401b8e191a8608640928029024e21ccac78eb8a71b2404488857d03ba15cc0ef849d1d32132c15f8431271a3832ac0c90103ba077c6868d11057e33d410c8029085e)))) (q (q (ReplayFast.packedGroup 6 0x232668c02d17a2022221ed1910e9e05a421e4cb79a12335473a8bd103ba077c65a959f1be132d602e802d12474b54a3a481d839e372440e8009079e0ef430489230cce1b049df8269055a1a2c23391f693f309b49df4923801218240ef81dd0862207410c80290056191c2be83cf078a15ac23384b5196a09b48c7940508d64b2c16d936512462f444fc865d0d8e3a924fcc9f91cbe39547338d8b0d6e143ca2086c71cd527e62b985790a7232dc6838eb3093627e265bccb71a323b3c6d1849b0d6e01640dd84e32836021a65bc9f90936344467786b70a1e51043638d1c93f31be44fc49238ae615e429c857d0ad612d46588ccd198a32dc4918cd119c6126c28789f8996b119c0ef81dd0862207410c8029001211ac65a8d610d8e34747248eb7038a4b7c3b08e9d23223a947358e010936013c9bc8d7e9ac315f42b58467096a207432380090c120f3c1de8d60996b15f42b58467096a0024304881d0c8e0f3c1de8cb51ac3197413482ad0d19352e2d194be99cf35c40e28d60996b1b1c673481da4da33346588d4b00121824218857d03ba15ac0ef941d0cce1b04a1f8217238600a425a8cc5009e1a2c24d8cb508d608b440e8cd0a87f00246a5941d0d82199c304857d079e0ef42b582ad08ce12d4345541da4da32fc6668d4b079e0f1416b8cdd057e1adc2338ccd196215f42b584b5198a126c5c9865b185549b65e88d4b00121824218857d079e07741de856b03be507467a805b24da12d44f980890ebe4534953943f1a21507e7288de90d6e507a98ec05b263a4a9aa0ecbd11a96002430484310afa0f3c0ee83bd0ad6077c93684b5283a50fe33386c10d160ab410b8029045a4efaa0ec02d086207740ef943f042e00a4027941d00b602243b0875f232245349538e991cbe35dc24d937908d63ab2a0ed43f03be077421882170052013c7068e1d1c0a357435b849b283a02340e0846b1c2150fe016943f1c1a38146f09487a90e46149b3543f805a016c04487610ebe46f48a692a71bee521c72f526d88ce352e0e783cf03ba0ef40ef8d0919aa3a4470a8135287e3af46a58e5723860ab46f8827d052e49b44d54d4ba87e3af402d8135005a126c04487610ebe46448a6843f0b9a206c6a5543f80b604d498ac02d25f75144953519f83ba0764027833102f5367667a8e1d1c123e3c69449f3805a00cc67e49d58c7636724e2c9d51396271417289f293970b8417489ca93ab26fc4ea82ef13a13a86315923e9d3b1d848de94871cd53676136865c9b0700c40168cf29a97131c69f42dd809e0b721b8c05d24220dc269dc0a325f527fe75693291ca9125e9088eb8839f3a7465d8d4b0012073c5e88d3b1a0e341435f95852b12113467985fb0062562c3b0876306fa46443e488370c9a18843118d11262a14a423284c719fa139427181450882160c24b943f13fd34ee69d95a50afa15ac0ef81dd1a76470c25a80090c2a3a7499281df03ba34ec8e1864b0902352c65d8bd11a76367435f81df03ba085c2188029009e15f42b591c3096a087c74e80091d42359472f8d830c4219342fb8e63233e052c4dd519f8c2a08c4116919ea63f34346c54d9d83be07748e18e8d1d32394435a8ea09a7732ec5e88d4b2b0e4c7c6d38d9d1a753a7665d8d4b00122f44ac7802d1d3a5694acb931ea8630b446f0531f8c9615f42b9856b0af24dd4a35943100b6015c02c8e7d1c1234cc6c790a3263e56ae1b18280ab533934a1b8de8ab4b192c0ee81df2b3f470c23e4e9d997600246a5958f0c9607740ef8e9d1a7637bc8e184809a7751aca1880571d5a131c69d4e9d8012352c65d958f1b3a3a746d35335816a1d2a74ec0091976352cac78e9d0d562f446ce843103ba077c10b91c30052013c7508e5f1aca18846c1864d0bee4cd4731559d8bce1a3a99ac00903be07748e193351cce1c6c715959186661baa6c1c02d106620dc8c8837d010a34346c14ea1886200b47508833106e46441be959d244602146868d929d434ca49e38e989d3b1aac5e88d9d086200b40ee81df0cce1b0c31f95910ec20df48c888371c02085c30a91c32b3a17c4735922325ba4e743118e9d0da63a82acec1dd03be085c8e18029009e35b49118d649b0707740ef8d831b26470c9118d8aab2300b499b808900b23434ac84d9da8d650c402b80591a1a3674ac8c4c71a3d563e5e886ab1a0e5614ac48cf30bf600c4ac58761232246f4113958f08ca33f2ac7c31119e600c42fd84410dca1bac68a558b81120164ac55589ab0a10c40ee81df042e18548e1802919fa00ac0278ceb2b120214ac5cd0d19dd56263b0837d232220dc9ce932925ba345468886230c4e199c68c8cf50da648b2ac2c1dd03be3404ac2862500ba470c67e8033120f241c96e5587805a565aac2ccf31a0250de02e9436ab03022402e8db8a71b15f42b984ca9f1f028c0958f8ea4db131c0a251fd80c64bea8ddc6c319cd390e29491ba9a9700241e781dd077a077c8fe8d4b1962331430991c3055a32f4a188cdd0cce339c36186889a9700240ee81df0e4a1c7c38c926d23864c5499a8d151c8637e4a35943100b6015c7658e211a960d9498f53159a3237f4a35943100ba015c7678e85098e353a96fc08d28d204ec682526d9cc64cd473351fd886e192c762c54109013ae602e84569d2b07740ec804f02f9) (q (ReplayFast.packedGroup 6 0x77c490c431013600a23a6c9230afa15ac0e787730432347425a83cf03ba0ef40ec81df0e9a24846828e991d221ad49c68431280a00a415c8045055a4024a1e8ab9170e1e7405d94389243073c3b982190afa07742b981df174201144904ba1839e1dcc491874d0afa15ac10c8d1d096a0f3c1de83c5055a2f44021938d280a0ae416d8ba1027232c408a84ba9963395c6f48e5f283e37cca1e4ba1974233f25e8c57d03ba15cc0ef8921805222f621884ca8e9b0a4c3a688bd12011d36022874c917b086468e88bd03ba077c11a8921086200a40158043174204e414b849b1be242ac9da4ba19a12344467586bf0c424c6c27c846d1a0d248e2be81cf0ae611bc26549019a0a0a5c80448bd996233f2002c49b00091f86363865c8ee7073c1e783bd078a077c0ed8ba1055a1dcc45e87e105ae04940938901198a33c2480cd7112011f863b98009039e36fc5d083bd079e0ab44918cb70fc124862be85730ad615e4680829726e922f63b98923077a0f3c5d082ad1b7e073c0048921196e22f2490c7e1117b36ac15f8dce8fc315f42b9856b0af2131c68093751cea0a5ca1e86bf0f421f849118e4d1d12347436189168ee70ef41e78ba1055a36fc0e7800917a21dcc45d88bd11d60a5c490943d0f421f8467192232b4d338e09c804719c63472490cd3f057a3852475cde1057a349a45ec57d0ae64c2c8fb846709991dce6df8bd102720f141e782d512460ef45d082ad03b223ac47f88bd052e030c05a8deb1bc2349c490806123ee03fc3b987ab08ce378497e8df091d7073c68e88ea9ae326fc04b8b829a3b07740ef842f008e00a2475cdbf17a204e41e78923077a2e8415681cf0afa07740ec856b03be12d44758d61005133ce98584d097a30f3c49183bd17420ab46df81cf001215f40ee85730ad6077c6808cf519d210c42688bd10052011c25a8cfd2616427c6844bd19b7e0f141e782d519ea33a409982bd028e21d2491c923077a0f3c5d082ad1b7e073c004857d0ad62f4468e84b5027207646798d61813602644dac987136a030c4d54cf3827207740ef8cf29a3b04e40ee81df008e33ce0148da7052e338e2e7809d10dd331614b8da6996f00241de83cf17420ab40e7930b08ea47da5e8ccf519e62f448fb8cb508ea342265ad3a528cd2f460ee81df17a233f43098047005217ac9be868b1a221b0c68e4bd18c664df4688930b1a121afc9de4923877a0f3c5d082ad001215f42b5842f0bb617a425a868b0d56248c67e8cf50c664df4688930b277a3422491cbd10bd20ef41e78ba1055a00242ed857d0ad610bc25a868b1b7e073c1e294df124532c614b8de8924717a42ed868b085e11342be857303be076c09284cb0d8639ac24d892297a315f42269234974336fc0ef81dd238615f42b584b5039e33c40ef81dd042e011401491c31b6604e424d887d1247027447a48eb886236e240ec3cf078a077c0ed8125098e0b5a2e7c1dd03be23a44758028846b11349c641cf846a333440e8e6f00ba2e845e88d05039e32dc2be8573099613349638e0d196a248c80442358012073c40e8cb70afa0f3c0ee83bd0ae6077c11a84950b9e2f445d084cb099a4c2c15691c3196a32c424d8e4d197b4b1c7024cb19a024b1c67a4ba183ba077c6c191c313e5173e11a8495039e207465b80090afa0f3c0ee83bd0ae6077c658849b198a470c15685ce846b00240e7881d196e18242be81dd0ad6077c11a8ba1197a470c25a938d0cce1b043434cb584d2428a002c03909c63f1c3fe80050ed6031a5d0c81d0afa15cc26583bd079e087c1568009039e207465b843d8c12199c3608688846b2f440e7881d196e08d4680805d03ba077c21e8cf3238627cc67e891181121d848c892d5087d10f602e8009079e0ef410f8031055a02243b0875f0ec646448fc87c9282233f46688d112616358488e8cf4846b073c40e8cb7001215f41e783bd0ad600b45d0821f290e0ab411a84b51c9a4c2ca068e5e846b10f45d083bd079e087c1568bd1103a338c4888051046a32d46b44ce3885e0ef41e7821f055a2f440ee81df088e00a40a5886e9743073c40e8cb7001215f41e783bd0ae615ac2bc8ba1055a4dd402e802d17a250340448df70ebe4c2c8fc8d70974310f40168bd10012073c40e8cb70afa07742b581df238612d46718e4d174209a41398e091c5e016c04487610ebe46448a6843f011e180c72d4ba183be077410b81d9170e2b0447a8029009e08dc6b48ba102e62ee2671c02d17a201749088ce29aff397c6bf8d2e99c701740ef81dd238600b45e881cf103a32dc0448761232239241348ce29c9315f42b584b5103a26d40a2857d0ae6447422985cd099610fc6bfd0a31c09338e88e8453270e381266ac63b0cb9334635b84e2887b33443af91f9229a1d8414b8293005a00240e7881d196e335421e940d19c637dc9858d71a3ee358488e8de09ac310bc0ee81df0432111c0144ce3852615f40ee85730ad6077c8e184b50b9f4c2c265443da3220a5c149857d03ba07642b581df1bd6470c25a8e4d2616109c21f8e7d0b9e180c9538e811c120b741348d69158202d421e4cd597a2073c40e8cb70afa07742b581df00ba016c7048deb238609a425a946299a30a5c1498bd1039e207465b8cd100ba016c02c8e091bd6363c134874d239a013c7178d69037e) (ReplayFast.packedGroup 6 0x46442188dcd1c0a364c6ae86bf0cce18fc9ce92dd1c42188c3088e250da617c2717c37d106e519a70ccde91bc217e435f86270c99264e68486ed086222046e681dd03be347470c8495095e04ec7178e9101121d843af9191229a47b46f48e05042e207c014807713253a460ee81df00aa016c01482171bc138be4408d091c3204ec37684311a3a38bc6e684af092a1d841be9191106e47b4a338e049c331bb42188d1d1a1222040ec81df01e2490c14981271c321ffc3d0837d1c5f022470ec05b1b55386692181271b9a077c0ec80f105520a4c2188d1d1bc21afc02d86270e9a02246fb875f06fa453441b881f25ba3862684c6ed086222040408dcd005600cc018802f1a3a49846844e19898e264a684cde91aca185472d82a904820cc413f46ed910237349c686ed005600cc0188d091a6712bc6d94d0983b2077c07882a9275a37a2376cdcd03b2077c3768d331c32049c07580e91bd60a4c15487e31a12402270ccd332b2e39ba6f5c49523da33c2699c6ed027634cc3b095809a6704ec6e6857d03b215cc2b5857903be46448de8d331b6647b424a80f105260aa43ff959726e934ce9308dcc9a3312bc22546ed9b9a199c006804d009634cc376849501b234648c891ed1c9a33c46f48d8f82761afca1b4d338096003414980d71a3246f43ff8da69a3334643f393331b7134660ef81db00ba016c02b8e091a660b4409246ed8096012402681d903b603bc09386ed0ec2022402e805b00b239346b48deb1c12363c2fc947f1a8638ba376cdcd237a1bb46b295a91bd21aac2fd82270d160c743088e628ddb46f48c88dcd0bf21104acb8d691bd64e741138e81062205bc308808d0dda1a2c1be86d30d5620dc742862325b934263ab87fe9a0b0a4c0784cf1895e39424c9c1d903be34bc69384af055203c2440c0091d223a7403a8881132633d47048e1d281a38324c9c0091d3a01d44408e91132601cc02a85cf0c4e33c44f9802d005e34046778d191a2233acac1922b0bee33e49688d1499e3002402a85cf01121d7c8a692f1057e189c2e7923f1cf9264e00480550b9e342470a93151d7922060048e9d00ea3a442e788811cea342470a802d258d22060048055001a173c44087ab06fa0224016802f1c3233aa440d0ab1b9a199c00480550b9e2204312923f08a627cc01687e90c2634143e486bf2022138a440ce911d3a42ac4408dcd001201cc03a8e091b1e4a6c742863d1d6e3a22440c00900e601d402a82b9021a220473a8e0919e24bc2440c00900aa173c21488811a12385401686332815220600480550b9e02040ec918519e24bc467a8d8528d61afc0168de1137622044c9808904fe1d7c3b1919f0f66357417b814f266933c600480550b9e1eac1be8cf1011146166828e0d005a51449784d1999de33d440c8d18a15742ac678c02d19e142ae2e780091d223a7403a8dcd0d863a2485592c71c2942ae31285cf247d3f1e319881a9d6f199c36186a89d67349c96b8df69d3b3a4484d4d939c2a38749948e0481fb34dc6c98d051c1a3a7401680a3057a03f274ed33719e13a4622e80089cb7012c72d47e18c121f8272dc615055208f2724c4cd1be704fc0044d7f801a010400441cf83ba077c0e74d738afa15cc8f980089ae3486c99841758c0a0c740ba40fd81fa1d7a6b0c2bd03720d2ca4092290489276e4e080c313b534ee1e783bd03b2077c07580ef00960aba3eec7dd282134760ee81df043201f4014474b8c0e00fc90e91f48ba315f40ec856b03be03bc074804d096506560dc808c81fb08443b7914d0492091407e85d1032a1d2a4e9c2bd13a533f62d181fe99c74e0421f4cc58bea1932483c9071ca12f4674c92a71c192b2e8a38414924301f4a02490191721b0c6ee48b98afa15cc2684895857a26b23dac5a329d2450c8ee4773a646212a3a6c2bf26324a9a34cc1bb0a1a52222e7c00919e204ac09a8d2300d632ea0e7c5db0bba00a2004c1cf00121dcc3a686990b9e3a4413793be8b9f073c3b982190d3207740ef87b50b9e011401481d91172225447b816d1d2a35b22e7c6991a0a1dcc3a687b5214634dc09581cf043234742be856b096a0f3c1de81d9055a24046b085ce8f6b073c3b982191a3a1a6472885f91a0a00243a686670afa15ac25a83cf03ba0ef40ef826b04ce0ab4480900927fa46f441987b5005210c42ed8e6f0d16189435592dc8f6b402471983bd03b20f2c02180971ada0ce43da8315159602ec4e04699839e1dcc10c8d1d03ba077c678869904de099c4908bd11cae37c465bc49b00720a5c3038cb1a3ea461421f4bd18afa15cc2b585790d7e2f449118f6b0fc618943ab943d26e92f467268de90c4a21f6a1e85fb27c51a6665886990ee61d34320825f057233c409c8693039e086468e824310fa39346bf862500c634ea43ec1df03ba1dcc10c8bd100521d348518cf1027215f42b581cf1a3a12d424d814710f92f463b9857d0ad6073c10c8d1d096a33c409c83cf077a2f42658c7730afa15ac0e782191a3a12d46788139079e07741de81df086200a45e8c045055a07646b0469980121dcc2be856b039e086468e84b50e9a4efc8518cf1079e07741de81df1cae126c01c909b086200a40228043055a37c46b982970c0e1a625d0d59b0051248e20983a68e9b073c3b9874d0afa15cc265821903ba))) (q (ReplayFast.packedGroup 6 0x8d44408dcd06e615f42b980090b9e03f43ee805500ee21ec9178cf280ab08d400485cf00aa37341b98d01005a02243af914d213601d470492a71a0a39f243dc881046a00242e780fd0fba015400e837301020f3c1e28d1d00f601dc23382d5028a27cc0448761117221ec67a8cef19d2358467c487b87960f141ba81db122238146c28d29084e126c051887b1346516c4f34911997a24446c589d31a3d22e66e68273277e22e265ece2b1a56274e24d89d292230f141e58381069635841ba8d2f0936279a07ec055003a39bc68e807b00ee03f23eed1f7092a002402a85cf046a0dcc6e684671a0200b404487630f921f7431a8d431d111f766688e7c846b22041b981dd03b208d4016802f0fba27cc6c18ceb08e2505c6838cf903060cdc3918d148fbb37341b98881046a00c401986090fba34646f447dd9b9a220411a803303b2077c1548d3301e108d63ee8234917709a472d47dd917611346e683730c1215cc33386c10d0e1a2424a84af05260aa406f891124fa356465e813b1c1a1f746784cbd80ba1d2c65e4d5983be076c168807502491e9609d87a4922301748048de902762442688c01d246d22ee2268dcd06e6002445d8d058cce1b0431a8d04917701742e780890ebe47e48a68dcd06e618246ac88bb0c7648fc2e6862b1a2251d475982690cba1b1c76948bb889a367445d94769ab301742e780890ebe453400480751b9e4a9c6d54d058afa15cc68286a89a8715f42b98eb71a0b04842664ce7892a3412483c2b91aa51d9667381bf0eca1e82440c881271a0dcc483863b110237342be85731a860b442664907920e22040068009009601340158dcd06e60f3c0ec83c51c0a3784704805d271a18d46a18e0d05aa045409d80890e961d841499191282603ba483c05b110200ac6e68373271a18d46a182b9120e354c7428e6f0c6204eca054d538c6645b2483cdcd11020dcc9c686350026182400a86670be200340048049009a00ac3698907027636fa483c05b01124b1c3b08e4d1ad256547404881801a00241b9890708d6016c31c804b009201340158013001a00546e686091102354c6ac8d6d027602243a587610ebe0a4c8c8914d28224a9c24a930b1aed354e02d804b005637346a987610ebe46448a692a71aba04ec6c99459087e37bc75684950e960a4c9854d93809637342e68607049237dc15c8d429abb4024a128e8c9aa70224998813b1d19350e33389ff8d821aa24c3c68701ca1a22440c05b1b9a35946f48e511caa220409d9331263a513c3af8e5f1cc6453433385f10da6399c318881b098e34ba483cdab06e618e40068009009601240268dcd08d6261c09d890704da1f84752498786e60034004804b1b5611ac026802b13fe261c6a181c1011a1d848c891bd1aa638aca128de49aa70034004804d0092012c1de83cb067200ac6e68d531bd24e749bc8df9092a380436394929aa737346739455281e0a4c7318e6b1a9f1b1c9524d439caa37bc71b8d378c0e51fa673c60727f527e64fc897502da26324fcc17302de25aa4c3c00d1b9a0f3c0ec83c504da27e449082db26ca26dc4c3816d12dd27fe006800900923552483ce511ada402471993e11d1922060e08e5503664c7a40fc217009600a21b9c3731b911d5e8c8942b01e11bb6309804d1a310dce4408dcd03b2077c1b986ed005600cc0188cf101e20aa480446ed86e61bb44408757103e34dc2188906903f220437683730eae10c440f89079a3a0134728481f8dda0dcc3ab881f03ba077c48391c320123a6470685fb1325241e702890700b634bc09780891176339a40fc05500fa207a3abc3730dda1d5c4ff8055103f01dc40f8e0c93ff1d5c1b986ed13fe34de706805b098e207e69b812f28a2207a4ffc7570bf210dc1b986ed120e22ec4ff805719ce3426097808899cf1d7c1be914d106e4bc46c949ff9a523a644c9c05b1099241e40e8e99024e188435a8e0d00b6241a3abc3730dda22043ab89ff024e10c468e804b1b9a07644c98833232246f46f580ef05261ffc80449ff898e1e960978d368eaf1bb42188d1d1102012402585f90f4a0dcc0408dcd03b21d5c3b09191237a37ac4c984c720121ffc14994488eaf10c468e8049009617e43d280890eae131c4c9d3291d311d5e02b8d3686e71bb44408d091326003402680490096357409d86bf06e6131c6a785f90f4a4ca496e8df71aee188ca3f8ecf1c7e0d9492f82b913fe1f7c3f187b30eae0be41138413237127fe994939d253e3b2c72189fe8f4b00340ed8833106e46448de837d0882022404680590f4a354c6a18d0d19cd1e9671087a49a9f076c6f48d650bf6397c310864d106620dc8de837d23c602147158d431b150dce35f804d0276012c02484311b9a0dcc6f48d651a5e17ec02b80890ec20df48de8837044e193418e86230c42398c7338e111cbd0dce35f813b0096012421880811b9a07641b991ed092a052407782931a9e1d841be91bd106e1ffc99492dd1ab2188c9ce8e189a9f022402b8d2286e7076c3f191910ece20cc04492dd00ae01643118d1f1a9e0dcc9494e2182de089a70ccdf71bfa37e4708c6670da618449164d5d827622044c98049001a34243768e190112023402d80591aba361468681c11c21386644089930096012402680131a121bb41be88371c3238bc1be88370ec2) (q (ReplayFast.packedGroup 6 0x39363eb84149c930fbc07382b29c8708cc1404e3f9ad208f402284809c6f0c0c6f74e338d3a1a842f84e2f87da07d2715c22b050138962d584d09c3b0fac11c8e19850e0aba351c4590a751a7e34f86a30be13856024946e9ac3016c6b04e1182664a62662c627198921c602d88709c1b160ca894e098c4a500a702c2692811380602d93129bfb016c9154691801e1a426fcc40329e934662458d189993166466449cb85ce272a6fbc031290d37ce2d0957e810b00bc0424df187c252e26f7c3eb29ad37ae01d94549bd301f49b24de5806e4d9a6f0c03f27ad13b601e93dc86bb056c1ae41d580c24ae20a9c1d502a5075e21684ec814b075c0524301842a0c023aac2150ea91dde2158776891310ac2444d3f87c634fa695c5a31a55349e1ff8d268b87169c2e14dc98b1e4d426dcc03f282136ce31e8eb69b5701a4a3b4d0d80f634326cec03d2739364e036926a9b170fbca4b4d8580964f626c1c067102d35fe20591769aef1ac431582c10cc21a6a6b9d0e70e261c6c38c90d68fb307643ec420d8b5e0832120c615048121ee30b887a9a3b10c468e4d6980a64f226aec2752909356602992749aa710148a291410b4634ac0fe86f3030e14e26a1c58509ae16e269fc58d2af934ce2c6841522c655f2697c58707c215542db918d2ae934ae20287369a5309349374d278b3e529a691c5a3228a45040fe834f0e6d27ce2c689f2841b1044091820c9a3f166c2db4d19a6f612d268ac06b05b1341e68285f10e5e0c1c8aa4d0584a21a8c8bd4d01831e44c267cc5990b0e16da67ac1a52725170e2c785c2830b06140fe4cf387860edc1574cf18b4206440fe41438226050a677c59d0b72474c4108693228a496407a81fe99d716a439e85c699d316bc673c113229133762db8cd1a39e1cda664c54322b132fe2068fde997b08ac1574cb185ae0b6c05394cc97ff0faca5a833a895712ac2684bd18b2607da5d0c75d03fd27ce05d81e88957499403b84ca8483012c1548240894b1294255857e93cf00cc2fc862513ce022c3b0875f232247e422085451d71279e31280330bf2154c2a693850881098e13191d6922301240f692cd257d241e02d92f091d71854153823c910b46f49ac487b80a2112a43bc03f0c0e1102436c06d2389207e0ee81df103d2076294870a8f4b18449624373a32247b2124d2170491015602a8cbb06e61e943d4c06b1be51e961b980931afe15f40ee857303be02745d083c5043255dc4768dab057a348a1b9cd7f1b9a07740ec81df0f4a002492180e919621254257829306e608640148431110a32f413787a910d90dce6bf81df03b21e9400480e90526373492184af092a32c40ed837324ca207415c89e7110227ca1b9c7a5001235fc6e68cb1248612bc0ef81d901d20a4c24a83cf03ba0f1416a87a906e623ac43a887700510dce6e68d7f0f4a00246589243092a12bc0ef81d901d20a4c3d4837303ba241c440843108de395c72880290d7e220a3d4c87b11021ea23d2cd7f0f4a37342b9857900e201bc04a806b00da14dc48885cf248632c42578907065924461e283cf05aa076c4d6896f132e26e40c88d85057a347a483c1df03b203a41499243092a22045e84885a48637340ef81d901d20a4c24a8cb106e622146f88e571103181c48847a5910211b43d2490181be1a1a45cc18f1b012206440857d0ae622e43d284731afe240473a8bff120e38542668cbd8afa15cc6f98d590995241e5ff81df03b601a48ed8d3f1be6241c0924bff80de01ac70a91db1a7d24065ff8901197932c60ec81df196124060498901001132f66e681d903be35cc658c2a901d12ffe6b9857d0ae62404903888497a3393470291db1a5d22160ec81df01d6125407482930afa07742b9856b0af2076c5e8802917fe17e4488937520121894a0186bf106222143d49265274650c42654bff8afa15cc0ed8e4d1ca237a431286bf0bf61934442883110f64e8c9328e0505a2132a5e8c1db0432426c93282b913ce17ec48889f39c9a274c70249e78afa15cc2b5857926ea37844e9c0691aa5244601f8cb0920315f42b98910917322e402a8901197e33246e6937d23763372480c9d31b9a0024035890093a737342be857300820dcc488c13f099922e66e6857d0ae61e940378009008239241b9488180aa11dc65d487b9ca204cc69747a9a01204cc69347a580aa32ea386c03f0c0e47d21b9c1d903be03a411ac68301d503f603b881c80ab015411a8db880ab0154440837308623474233845d01fa20740938e1d1b6610c468e81df03ba00a410b870d006602243af914d254e131c3d4470d90f6381207ec4311102347407e805b00ae34a207ec431110234743d281df03ba1174014821717fe01541b9846701fa1c346978e051bd200c404484590ebe45349a692b90c62399a386c21706e6119c21888811a3a00cc04487610ebe46448a6887b0e1a1254a08843f11d651ca386c881086234741b98467042e21ec01980890ebe453431c81d903be03c4149874b08b223ac12482450c620d143868dfc90f707640ef8de110f6339c3a540fd8f4a1ea407e8e5117a200cca2847a983b2077c6fb8e5f00621d2c04482930ec203c48c8941281fb07640ef86b701fa0a4c078849510f64a9ca0087a890f7378470287dd8062110ca0840fd8e9a37843a58e0480ab) (ReplayFast.packedGroup 6 0x450aafdd1a503e957e620a9147279157de3a19040abeb0f9491c55f38d4a4b9a9bbc28d01a24ddaaf8c459272716ac9c95577824655daaf7c69301ea0b62a94d52905b157b67268738abd70a34a9155e98436086416b55dda2aa57728a1d1430e6d52f6a9284050b4652f2af3c3392b8608f2af2c7030e75578e2ef868886a345041a895e18d2654921a8c3fd03a645148a08cfd06a203d43e2828305b5577e0d0819b0051577616c956d04ae00a21a8c3ff0b4634ac1a881fcab3f567c63d4e9d8e5e3a72aedc04900960cfaaecc6fb15e92f2e5c482f11795575e32092d2abab159c2498ece8cdb02b43364c9f8aa6327a936c59307da49b2ae9c65b0d99322e36991790dcd2a06540854d19155746a4d8516ab9f13c42bf531587da05e498a537b8b5e45749bd55cd8f26572e3c081c8a0230fb40ec85930fb21a4480855c9867a570c8f85011a02238baa68c4d1099e1244a685457ab86515c19c55c781ea1a4c9e252cd8b46101496655c5ab8a302a966d14522824b32ae2c2e3186d570e19c861906795706379853eab7f01ec0d754e98b42151ca74518f867618548c7558984f60a0403791a8945b29dcac48a2cab7b010c0be55bb90ca1e5467855b9a28234aaadbc65b04fd56d603981a885870fec8a087c105861f12ad9c06b013d56c6932800d24e556be1ca8f00ab5b12646dc55a988164522ad3c6450e111d6e3ad88648ea31d4404555a5986e0b8c65e8c0aab3f51bc5bf559b8af602bc2489434ab2f302c05c8b14ab2b157c4048500a2c7458c20a41858dfa13ac2d081848eff1dfc0e6558b8b16562a72bd265001a49125d9ce571765563e2c583dd2b1705b40f3558981f251baac3c6fb0e514d9e1fd9366ab0b112ca1d804d0559507e1f58237283d560600a802702f94b56379818725a950ae31b942b0e1155fe05d81e4aafb033c05855778d4a0b62a5fd4bf0f25555e1d99372968f1be46a54a5b982e2d1c3da8a5aaa831a0c3655519aa12544e33785f0aa17122ca3354f58e7e108aa74c4eb03094b4620285a325a25492a6fc5691c5d31d637c8c74a9af1a9439f541b880a506aa66c30306e952fe3c081caa97316bca534235846a0ab2a53d1d700e64522a4bc3eb02f203840f8548b813e521402181f0a90f450469354858082027aa3fc2eb179551de03681a8a8e7478493282b2a8df1bec6a5546788b216ac265546387920ab2a2dc13b1ee951563738340a63f16ac98f544980d6512404f544f8c6e1c22a24c00f02495106036809ea87f13d42bf54398b421014693819725a150c620194dca857176432e54258f821e129f1c40127c5500603681ae997b32f46489401073a2f32a0fc04105595076379873aa39347241ea5401a8022f32a0dc28705aa45ec07a8693271a33f2a09c0f52a812ffe11c8bfea82300440d7540985b60b54320940580de4b4aa00ccbd1922523ca008b7f197a324463d94050e7e1bec6a580f501f230dc20486a52339501665e84231921500665e8c91081644f29fec6930f86218c39a530980de4c2265eccbd27f70bcc65753e38d2a3a449c6d1432a49341e2cf8df8997b32f40ec83eb271a0a1c54e895f12c638745e6822b270e0abc63d867b1a0e10443da8b7ea3470a1c8d14e1d8d0238728d1c41123454f7607082aca2b3151c8ac53d9831e0d629ebc18723ad4f262d191dca77b4d04a71919904b654ac9dac07926894e76073859326a14e4e90c8536997b0bcc6578cbd271a2f349c3c40d050e0fac1158399049a0abc8bd86c104f532f61f5938d050e2a744af8963162a31ec5e68cbd07ba0fcc11589f3055e1e1433886810cf6451402a8d0708224e1a9c6c2e7186d4e1e5bf85a3031e07f29c2c7431bbd468e35291a2a6f70ecc8a452f18d264bc29bac74720814d9e37d951885870b0c39a536584560ac299bc2ed18154cd6115932f8d060ac2147c28f0cdd4c7e7ef8536a63b116423d53198de6542a98ac23106714c4e23384b6997b0fac64d8bcd0d0632f2987c3dd13e54bc607a92e69c9b393443352df88b2133a96acd2b25a3450c0fe52cd9a56522c0fe52cb8b5e1a94962c12325cd4afe10e90d6a57309648bd51adaa4a46b467e529b8e620a2c1ea4e918b463a42938cd231c990ece08f927085870ecc1618356a53310040ff52758096498a8aac121265d04760ee830522a9045e08e8116a4db05e4aab5261a2d617c292fc2372489490e932800d24c548de373833aa46b01e412f522f8dce0cf2915c17702f200a290ec6e7067d485e30c86e6a423451c0ff5207aae2475a8fbc667055d47ce23684cca3c701249874117822e00a28ddd1d722be06ba8cfc3070dbd463e19d833d230b013c11e50e78f061f52337c4910cdd435e1828028a1570fac8aa916b060e17c268ac06f1a2940460bb80289fbf15d4265448d891a123c14845d18ad615f42e884b89da701342404ecf83ea3adc0fb4103a2d6040c1ea4ecb80964f9a75ec04b24e53ae603a92d29d6f01240764eb383ee07d402492629d5b0e94752c22b04f93a7618383d49d3310bc21884789d2303e40ff4e8d87aa45ac14585f0917b10cc45e4e6387d6398a744cacb23b93a16026844a9d03007c0d74e7da37a088a73ac6d90be139be037825a9cd702b41484e679bba455a731c2af1cbf0c9c1ea4e5785e62f2a72ac3952081))))) (q (q (q (ReplayFast.packedGroup 6 0x2f4606e8bd0ad3317bc2ee9236ad2f5a5c59682e713315a5e17082ed13355a562ce83f717415a4e1f681d90bce39ac74e56838aaa5a0ab48cacb03fd5a3e2008872ad1b0b8c4d9568b8b0a5a262c18c96ad0f036c0a55685a08e41cc805906309322202a2ac23d28a95a0e2a78a7cad031524525567f8b3a0fdcaa9567d871226c2b3dc54f151d59deb3b89ac97070bb41738b82acf30f6c4e655c385ce0bb451f522fab8648ba740c0171d0159de17089aaa35b45048a28287081a46b2b3ac40f19d159ce2008cf0a9b30acc02794d8acdb0fa4b3656718746108ab37c86126cd59b62038420a2fb480c31a917c8f7f0ffc3df4ce78b5e102c673566b849a5402b34c7851be128b617f8a2caccf49fca4681f086b70f541ad82d4accb0644a5f4a5b87fa296ab31c6190dd10d561aa8c5a8ecb00cc3b2566181161e6c8fa4d11982e34442f853dda8fe56d279ac22d27b93b8e7718f6103823cd2b2fc045013d51fe00f8019024939d68ae8e750afd3446688802302490c3e263847882b7056c36d830ea40f0e1c87441eb87c2162c0f5472ba95e1caa5e5c5ad240d2ece1e0945683c72f2c0f18bb297972f2c0f194d528fd597603c91a6abcb102c3cf53fb87fe5792748c4031d212c2e0b58b0a97972f2c0f1d3fb03c5596e0d2820c8cd712443358828acb30134931565789de15fa8f7c64323dd078e0f18c908e0b1c1429f53c98dd6424a5aac16f2a891efe3df93c894b71e4c3e193d88f7f1e4c3e1965683c7078c1f494ad0f7e078a516c28507be1da23dfccbd07d21074b298a5b145a2d543df8b7f1d221e4c3e18c7b2caf1bec9ec4e498d0639225aacb550f6a30f29ecc2ff070a4f62b2ac0f5099d1f2e1ef87caab771014add94dc86430e1419052d5881a093420285a31a524b541bb565387d24edab28c15d0afd593e0b98fa2a7fb08bc13d5181855a199c631c6150d0d305e010801b02490d661c283588daf1b5c37446dda30237c21aac6e5194d0a5636e84f1061d078e5e6829503c60d549fe8cbd16fe593462d8cbd182e2dfc2028c9107b210543e791411a561bec63d4c1798c6305c6234c6387220e1c63155f9880a57e2b26c24d081a506a9b1c56326c5592e1269649881a45eaaf6c3f92bd9591e27986deac8b3d0409c90329dd3590c09c813b1dd1590e7b181351e5159067c1813320dd58ee788813b20dd57667c1812f1e214ff68cd81e2a49f1cbc18683d495eb007c00880ea9567007c075435583c60a5465e840906aa4ff45758ab32a761014a0d8af52bb2090c17f8387249e34aa9fec3e7295a58ec9fe5413a28a45048d653fd8e7e074465e8c5b07c2504a1aac29503c632f41aa8aeb14320e4cb1d8af52bb20bfc1ff820d0246061c92c93fd06b158ee1f3962086ab078c1aa829494ef061c1064355997a316cb2081d108120f84b2187852c7629dc63d83ff05fe0d52b21c3e113e6326ab20d2cb2c7958fe3498732ac7b1cfca6a563b850e048c65f563987b219b2a7ec40729f957962cf95e483c7078c61b9639197a316ab1ccb1508062dfc74887910f0e5844653563788b211fa0f1c1e3186e0b9c64856358f0e5842585c16f161558ce1c791631be158c610b821904f5078e0f18bccac5f05fc0b68f9283c732f462d81e316294cbe02080ea8587175435441e3a65e0a540e883e12c5e1cfc61b8a7718f62a7417f816b0586078a928c19324a158be14a840b07ce53f2997c2950f77102c18fc3e708410b0e37d82c283c71e143dd89f303c60c7c64d80b3043e4cba336c3f90cd958b63e7962ba28253723e5c6fb0f95589e8a2914119fa549407a962690af18cc42b56298cb61b3ab13c69305bd53960b581e28f970ffc1c382ff03a6168c6958d4b0f96218c07a82830f86539416a562581ea352ab11c86129b9588620494fcac2b1a4c16b55c58da61c2220ec40707361072acfc6390be1305e1c58c3c8f7f100c1ff8c16852b2f3414a96150f7e302c58a95c507c607445bf953b282731ec5bf84050b46102465e8c5b2b3e504c3e5561598160bc4657516f849a45baa09c283282554ee206824d073658543ca88651a56549437986932a7558561cd84050b4633f40fe80f5030e572e65f83c91a51565e2069614852b0a543dfc7bf18151f06ae587888f7f0bb4648466d87221052165c2cb0cd90a565e68cbd2b2e2c543e08c7b07fe316c1c38c5b05fe0f840e88c0b153a05ac0f187850f121f143df82948f830e6c65e8c5b162a565c20581270b5e2a740b583930f8144fe126840b227d1f068a48f411f26012493943558f821f14141820d0246061c16a824306a949461ff870324a2349a53bc393070e29dab0fc2ad2c2f1854b0b561d8d261fe2b0dc2af2c33012c307823eac2f011411f5615a28a450496683c92359584e35286caac230f842c5817303cd0fce1f98414a35b10148d6560f8f0e079a9e7c053279d583630586e8ac17004400c809eac130acc15793f380964fcaa3fd47f172d581e0258049067158060778f5498eb1bec63a55b9ab721f3aa08d601282203b2b02c65b0501580e19e804f0675580600b800d01d957fe38590eaab4b008c00a80e89a470ffc6918784a66f168c20281fca28710146914cfd880a33f265ed5a52336450c6488cbd266d57f622c9344a287523c5bf8c7b07fa2a742d193c90df6) (q (ReplayFast.packedGroup 6 0x23e4a1d456d81fa196c364867100aa16c4218845b2da60f941ce96c704fe15b433c957b11e23a741638e6a91e3101c20491988adb0e74140943b253a1202147c281073a1d0a07ec0fd051e23c42b6847d0d924d5c9d6456dada623c41f5828f01fa495407a85b10d8e193c32a90ab2da2523c78b949907820f0c20b84090cde0abc15994731a22029c07580730916132ca3384b30ada1c2c23886df066e397c93d96ed143d52662d88f17291e3ae41f5841b22f6337424594670ab255ca66ec3eb28e6007407a85b1248a112c92582b308f60c9c19983cf07a215042ac8e8d09de467c37996d119b93c5e0ed85af0232102c8eb88bd099615ec24591e1089606742ac847a96eb15242a78b749dc33b8409c8f16a157195432786c72da623c414780fd24aa03d42d881d9273a112cb45847b0a8215642d59467117a44b42ba857b092638bca47817723c242ac20493dd2403480429f50aba91e5a2c1f580f5083642acb578335233e48063798cdca3c30fac08f840b2482435a66ec59b19ba352c20183ff167925162c28583128923c614780fd0b6223c423e847f23c2184c47c844aa3c31b24478c28f11e249cc07e92550d8e19549a8844b08f65accb6983e50a8203d42d885590b56519c45e857d09264784091811f08164afcacd51e18b365b448f04edf8b0a55a2478c28f01fa49542d883ed11e211fc0fb926311f3542c2ac48f187da0a3c07e92550b62193c0fb92630916519c2ac8e5f2da6523c75c96848dab0bb4478428f81fa0a3c23e804d09235acc4de428f851e08dc1f580fd11f2192c36382b1055e012402683c9296e11ec19c86e10a820e04b68859b0b6e5264412428f8b6203f4147847d08fe111c22495490922519c2ac428f8b6203f4009800d002a1b1c32786551dbe0a3c2f883070e860f94204920108e20134028805300120d0474e86d5232a0b1c94595739cbe5a12900c5b101fa1b1c32786551dbe0a3c3a188f92da2005400985f1024603d423d8541291e4a4c2ac85ab28ce13bc245853f01de1bccb59859b19ba352c1ff899ea3c316dc4108823228a1e1c67e89849dbf004c00a96d503b616bc265912d0be20c1c3a183e50816566a47cd25502f238ba414c59b19b912ee47c88d7287223ba104c5870b06264207ec20908b2116c26284c1086216c4b6983e5291e4a7498180fd097620a436384810c264704225830526ae08f4b67817d02b20094b56872f2af520a6a47930301fa0f9403b84310d921954233882908360f04205840928fe51cc0be95e69053523c3858e5f07ca16c420b8829096612dc2b480a724e63b7c86b4829a48a16548f093e7060a5b3c0be8159066a0094b2388290be10c1618296f0a3c30acc1e891bb23c112eeb69948f260603f42d8929d07ca082422c845b098a130421884bb0d8e5bdc24095730c260144029859523e20d0225dd6d3291e116400895bf001e4c0c07e8e5f0b624a741f2820900ee131426086c90caa119c900841723ae04948bd84bb2dde12da25dce5f01de12eaacec5d92b395bde0098011060e5bc4abd8594ada716c43a14165893217fc0b252018022480498985952de2572402796d2ade30f34183943e841316c494e82089d0b0fb495f833d0676085c91542099d0a0fb410486c909024704309844b095e07da104ce8507da116403b85b10d8e119c72f87432dee08249e6936d0836029c20581248413523c98181d900ee105cb78917b0412471471785691cc63b7e14f8edeadef119cb7ace5f27ce3b7ab78c4172de15bce2c984b2ade30fb40ec8077086207c40fb83290ad20f548b580ad24553a162d8929d24da05e41f696f10d92120474281f0ade305e41f684590d8e119c72f81f12ddf012c76f56ed880a21ca92ed25d0a695bae781906520aa50dc8044985930a2662b63c2172d8d26164c28d3f13455ba605d8aa2adcf247c171890eadcb5b8c43a82e110dd5b8e17682e711fd5b86b0380f096672ccc69f8aaaadbf036401456dd8b0e2b22aa8c5dd0bd61a3a424c5d5109107ee2ce955103f55b6e09781331e055b662c38585160d5b5e2c289faadab003c00681249d1b0fac74656d3a3e20ceab68c5870b062c3ab67c34123ca5152b66d063204241c47bb909f208d5b2e3c381e8ad9302740a456c7843209e2b62c7871a7d5b0e43d833aa96f0faca5b52efa5de132ab60c15910793a163098e84ad7f0f041db8340ad7b0c141a056bb82963a1423d5685a0ea40849be90569e5f2c841c58b1e9dbf5a148398299201504b61ee83db15a504a6797812d02523d1a72fc5551cbd04a60948f02825b04b40988edead731e3c0fe4f2f9eea3cbc09b8eeaacf71674aa881fca4230fdc9084e5f8a9259ea195c32b1cbd5ade51a838b146d5ad66b4965f09015a5e30b86e6acef5a5cb3b56b3ad663d1c09a8f02ad6704e409d8edead630f241dd8340a6274c4c36456af8be257a468856ad81fa20f225dd0731e92418c823829b09755aae039807529995aa61768b18abb716145b94b839706576ab53c58519055a961f681d921af45ac86b83d4a04f0b0415e902692ff11644bf568d8a9e27f2b3bcb33167e0b8c4d055db97225a345c25201ac0e576c90086110c161b225c1cb832ced17862f085d50dcd5a8e10b96a1843a5a62b4fc68327395a762a78b78ad37265c59082e71635) (ReplayFast.packedGroup 6 0x339cb768c85aad22d8a5ffc0fd28b603d467380d907d61b2471593572db25ae4154948f083647841e0833910f63b1458f44c98c162ffa06cc0d90d8a132413f945b0b621d0ca47946c89930364362869301fa052c0a481130986131c26491f101ba5a2c64296c2a3e3166cb5a96dd190a16da8e8c59b23a216da8c7cb1f190b150423f4bb38b564bba3e6cf7701e1036606c96d2898b176c2f4868e81b303f41f2945b021e042406c86710d8e01543e68431098213140a5841b078223c4b03827f2bce463c3088bb3096247c25d9d55124565b823e6c0d90d8e321423f40d981fa3214364939d0f9a4c4c32d846708b20364b7a47cd81fa1b249ce86390862516c084810f07ca196c32a87cd02962eccb7096a3245551be2a4855528de29d2b40c5552d01554e2aa8a20a73b03f4364945b021e04542098c850d56554c24584cb0b56196c41c939caaa71b241f28c850cb6193c32a847b085e35a43e696aea8af55a457b4f77803e05f2642cf770d8e16c494e8c8497670f940a58bb308352c7e2cd8b1f080a554a642c55908fa519c2458c849eef16c43a186c90cb616c494e83e501fa516c084810f022616c492a96b90836523c1e094572c0e15648d28f770b565a8cb7796f101e15b6e1f181e8ad87166c2db882109aa2caab5cc14b01f95ad641091412a4a2caa3adc75b22655a3e1f18bfca8b7052407e5455802e0034078536984324da29a7cd3f17d143ee8b181e89fbf16ac31c86371fbd3dde24586c908e211ac92a84b28f5f2bdc37e8b1281fb16c43a1945b1eee1a9436287af21f603f42d89455253a4d3c2ac54558d261504b4783972d163baca2a568f8b625a3ab57d6c306715a3e1f6841b253a4d6c23e8e2f287621ec8f0545b9eee1a9434987af0a8243ec07e85b11dd61d0ca47820928ab166c2db8821228251529e6c59d0b6e20848a09524a53303e4b47502187ee33c27bbc7af01fa16c494e84ce90a70fdc429497f81f24a623d7c0fd0f5e4084b69948f2bea4f3436286a11c560974775897f1eed4f3681087af2da64f34715948f082603f4355945aa79b1ebc1f590212da6106c1e1948f082603f435586c7055e08aca2d497f92fe11fa810c0fd2d5e4f3435280fd1dd65b4c1cb839d260625fc7bbcf77112a4082b57c47f2bab1b1426755c98b5614daad8c017001a03a2a8cd6b90b7152d632385f0990b184ca1d844b20ea3212a13c59d0f0a1e1c8a2882303fe04cc2dc47cd843a52d23d7c7af0d4a1b1436194270d560c4423f96d3291e466413f87cc8f5f1ebc07e92df1cbd544e4d9839512dd1ebe07e84cf284e1aacb69841307ca106c47887aea96b0f241839512a35746ac29a545b899e4c0c3d7897f1dd75b6ca2d8eeaa84f4f34362847f279a1a9436286c30d560c44b698397073a538c3e6c45908ba5ad472f87cca79b03f426786ab2da6104c1cb839d260611649cece5f0f5d4a8e2f8828b2a31334666885b8a403575426651e3892613328f0c3c1076e0cea87dc5af01fa16c48a4840b0e852c8e00f801101d90b2e2bf8dbf027632ea0f7c49f1e8d03f616583eb01fa132434e86a1098e130c35286c50d865b4c0f78b2308364f341e083c50816029ca5a947f07d6478cae484ad08f933760ac817c964707bc26484c7098603d420b839716464f7466e96d107d6497c2d8847f065215042ac84ef24013376b6a83eb249608e466e4b23872e0fac92f85b123ae2c8c08c81db08fe11f41948559085e111c397819d23c12c8e8eb811f03b616c4688859507a246ec291847e83df0fac263939d03de106c1e19659055d07be9ce968b03b20fac26484c70986105c1ce9427292e0abc15883d1254643eca5b816303de15fc274847f08fa150421b8b22a8ab549439c899b07f6267a591c59b0b6e20845918822a547493423e525f842e5aba87dd49703b20faca1382af056252dc1e8821b02ee07bc9bd4d1187d60abc92f82b285970b2c07e84c909861a9436286c301ea5b4c1f2948f083651b41e083c5081609fcb6a95e702c643ec68896d12b624a8cb5990aa9a235bcc2c98d690676185c8f84b2389aa202427f8b22865311f421784450be10b2e19480fd05961a7435084c30d4a1b0cb6983e5082e0e7487d85d11d3a3444a2a95b10921515622296f2a1f7490c2484329823e04640ed80fd0596131c36286c32da60f9420b839d1d3a0ca4b7d847d085e111c22290fb257e5152b7dc5932ad623ecb784329865203bc2485659a87611f2194cecf0ad20f54194847d2cb207c2b7cc3f923a52c7eab48b1eadef15c42bd84caa96b03ac11b94b52c0d34ce1f18d32a84f0fac19383311c5e07c42b49426ade348ac0fa56ef886a17b42f187090a7d5b3e1ee81e8ad5f086c15756ad8f0e1f44b54c3f9082956fe2c28583184d55ceab98b20ab37160c4a95573ad52265aa4cc6150d1d4eee3388054a75b4b748bf91eca547166c2db8821104645143c392a319fa079c1f18b18a54733f455050ab8a9e26da7efcfdf0a7d41d630892a30d1d3c5e2cd85b88f5f418c7829075204204ec2b6c05b051f0afc31687ae81fb16c407e865b0ada08ac1474e6b8b063222642c051067d23e647c8a7d0a96321247cc5510a8629fa3e6d0711e0a41cc810900b0bea331401893ba8cf31f343ea456d81fa196c2d8856d08fa11fcb69839d0502))) (q (ReplayFast.packedGroup 6 0x36842fe8d94a5d3365c1a692e92e095bd6b7a96fcae0b091c6c882bf098e367ab7ec46d223a3642b7ac62727ea11b488e8e309a7b099c6d6482f84ce09c47368833232220bc30f86272dea5bf2417c2712e064534397882f1a7a4bf412583452e0a5c24321970b8a661c42b84d1f9229a4a9c12583452e121cbcb8587110c7a447473f570b8a0e14b422b87251ce55c263978e410c7a1c44283853308ae38c2b82d703229a4a9c13897051a5a390426393a31c615c16b81914d254e47e40478d511da2131c88e8e869a7b20bc133970323f234f42298e0a9a7b099c1388e031cda20cc8c88d3d2de55bd61338431008a1cc439782172e0217c470386190466388c6ce92671abd34f621887310af60f4c2b88569042e190c23691ef2e02384c30a86191c0e383c70d85fd1c4520be13a826704e25c0c736883323224534398857b0e5e0f4c2b88569042e000441796f50862190c236853323de5c043888619068a34f47098e072542388a69ed2fd048e0afcb828d3d1a624a846a65705861e3742b7ac2672e0920be1338271105e5bd4b7980692e0f1c6c74357059b7601a46d656f59c6201a4701482f84ce09c4b7a846d105e11b4b8397051c8d5c1e236834d0e4a3ad2b7ac26704e25c0c8a697072dea4bf46a8871b1a595c1e1339703229a5c1c1238dacae0f099cb838e27057e131c768570784e211b4b82c71b0e3238e2b81c83104e2099c13a8e6d1b955c06398872f042e10bc30d85f08bfb17f427b849908755bbe15e84c71a8139b6398857b07a615c42b482171cda10c4b7d861b23de5bbab7dd6fb1c0638b431396ffa5ba1afc71a56fb88621cc42bd872f07a615c42b482172df647bc2f8863f2dfe1c6c73456ffa6521c6c76856fb8c2a1864b7d86270e42388ab7dc84b2dc31c847644e6dadc25becb7e8e6d05725bfc7058e070bf2382470756ff93a6393c96e86bf1ce139b6b7e8e6d1c6238b42fc8e091c695bf631286271c1539b6398884b2dfa18f435486ab25ba39746d98e6cadfb1c6c7348e870bf2382475156fb8e621cbc10b842f0c3617c431e96eeadeb380cb79c71b1c4d5bbeb7787250e32391ab77d6ef08e638e2b77c4730e363ad2b70d6e11c6239fc99487251c9e11cc73956e1adc23904b778e6108e61c9475756ef8bf2382474d56e1a6525b849be8e06adc34df4701872508e6384ab6ece1325fa34f2b65c5f90bee3992671c4990bfe338c27356c3853247d2124c061057a09227abc2991ead098e1b18262ad77281433989faad730fa40f856b58c6a190413e56af80ce145422b56a3893217fc2298001087d09263138248ad27153c2c18d1ead1f1a548e943f387160fcab43c5a90816475ab30c18f23ba0e14ae65647874e0de2114c03b0c0a08a2b03c2992cc14fce19993f2a52f00cc312929725b93eee3cd940e9e571adc3a64ef59f763cac0e18ef49f7707140df8fbaabd70d148a692baa64f00b499355e780620222ae2c05b011148ce3199232aaff09d472d4841893e00e44205575807e08a2a6fc59d0b72473c6954cd18b363342a69c06f04bd51be3398b8ca8b746342da54238aaa16ea5e5c40b17954e760c783fd2cf54c4e2c881f8a4a30bfc92852ef880a537296cc5990a9216da930c3e103cd493e03a88388a3b1be428e51f1880620a206cc0d92da544fe1cd913ea31f1634abf49e780ba279a708c0631c212fae0188bea8d23076434850fb87ba5a3a4eac60b13a942861f095749fbf046caf5430d861a591a746c3cf00aa19c41de82b299df00c48044cb1880a33ba42ec03f2845216eaf48cb089ab168c26a48078b3e201a2b6c07325b1131603990a08547109c42e429180d2216a07ec3f929a5036615180d901fa104c6739515291e0e7420b814b02925a1c06480d5022a043c14886c5214a131c262847d085e493422585dd1d1913160ec833129be0caa148c14b2d0e032406a8149021e131408a96932a560fb40ec81270d5616c43648ecb0522195422596bb0dce4c742188e5f1d1a45ac7578e130ada334a148c559253a16ac14896f7225a195445e9260898b396caa89075098a3a361f6922b257e0d02337d29d08f913261ff8c1089770f7487d42a38b621d0c06c80fd07ca339c1cb839d082e052c0a4810f09923f7c151854101b203f436286c724be193c32a866f055e0f241e783d1273a1504a798e8d09e6397c22c928b2b9257148d294b68547150407e8149021e052c74c847f2c6e131c22d84bb0d9253cc1519509163f0774927466f853e2c7c33785710e5e22f42f84fdf81fa03640a584c901be5b641cb91f102912dd64118d1e963f0c9c14f83d50ae622f440f44c981fa03640a480f5073a0e5c67396dd163e13243628b750916519c72f4b758a82036407e814b0292042407a839719ce03c4026931d28de2dd22efc3e32d961e42148c5ab117a177c31c8fdf05225bdc94990d6899303641ce839701fa052407a814b19ce132436484c72dba463a264d6dd163e1bb476240d981fa0364b4384c92da52ffe08981488993036407e84c90d8a052c6738bff0a8258dc72f4bff9c56037cb6c8149291e03d458f44c981fa0364b4385b10e8603f406c83eb17fe1b1c26496b908360f0c97780df07d64c4a9cec42f086211ea989c5412b0a4c7472f52ef81b203f4a2d96b901be5b64a4791f181ea) (q (ReplayFast.packedGroup 6 0x3b5429686e29973017494b86ab1a7a3b5a448c72f242d212e39796628f0719447328783037e06e46b391b31b191e0e3288e650c4a017422987ef0fda1d9c41b808b28d2212c0178cff1cba359c3bec3370481194604782650ca21c847164651811e0994312805d21921942371c72f0d1d194631292dd0e421aac328468f8c8a1c1a332c04f285d14f629e8e131a92388c0c587131c4d062e397818a8a7b10c4398857b07a615c42b482170e32389c8f786190a79174e2b8842f042e186c2b487310af60f4c8f78e271a921c4c711453d8e3e388a047c08f1b590d3e7078d491c4617dc02e970100a64d1c704813b1c3e20c441b863d23f20df47138d830112361c017942f1abd0296120814a811f14f4418914d03aa023c052834f1a923384389871f19ca334c2e9834506ce1df465c45d38e5e20748b98ccb27be337a29ec1d5011e02941a786270a7a352467085f70c9914f635f8cce8317190c2948706814b0d3c052818b00b614f215dc7ed2665062e052914d10621eac1be87a723220d3c313808f0e5e0aec0c58891090b186c21787310af60f4c2b88569042e0fec2fb8e831d6247bc38c8ed4831735240c542bb814a4534418834f0c4e023c10b8d49057610bc30d83fb0bee119474143fba8061cc42bd83d30ae215a47388e9f23de482a15dc08f1a9202948a688310f560df43d39191069e062eb6586270c9a062c35f8e528317189c326805b006647b404484db1ce221340978e9b098e34e2052c08f0e5e22446ea808f069e1a3c02d85d3106e0df49938833232220c4b65890705764a9c97e862704960d141fd821107021c4c38f8665084e00cc8f692c91b3a50cc371882d090a02944328734814b1e0c05281c903161d3a2e9d6cb00b64a9c313824b068a348432686bf1d3e1c4c3328033084e241c17582bb00b64a9c313824b042257143b0837d232247b42e992c88ccb1cbc73491731cc1174e37185d3090a1994b374d498e5e2242347c05b069e189c04792a70d1e3a6c35f813b1a920ccc1988ecd1af217dc0178d518c9a4c8cae24d4980b64a9c97e8d490c3610bc313824b068a1cc42bd83d30ae215a410b8e011da247bc73f8e4b264e023468982411d8e331441891f92466064c6cf80731aa1392e3af91f925c248ca700c05b254e1cbc3898e009aa3016c12080a71d8e470c6628155106e35e41be802f01111a3e1a792fd2e02189c02d824b011e1cbc31e8e4b0fca4c9c6a88e731a421c4c3478ed90482598c68b4ed98e5e598c764468f8c361cc4199822b1d92345c257868e9ce70d3c047805b2692392a6a8c05b264e0d146a88ea31a361afc09d8089011a00bc6be833104824224662883123f248cc28381931b4a01cc8e24e4bae0218f431f872f1d0e1c4c4488e829c03598c7664d218d763312448c3332cc50d3e04782731b950d2e149970100b618fc75f834b1a160aa475d8e930d6204ec3a6434bae0218fc75f829300b604d43a686b71d25023e7258dcb0ca6085c3078e6d011e36bc1a587310e5e5c042f8834f1c9e00cc70581870e5e348437987070e1214b40d283451ce607147008891040334ac2d182009a43382c02d8e8724761eac1be8089027639c21a7cd21069e4c0432d8d3d1c510d3e713865b069e4df47684d218e5e0efc1e387070e12141c1a283530cb634847144353a51e48ca047ce4b1b5e075410b8cd70c1e39b46658ed9198218cc03483d1078e0f3431b863506ee339416b8cdf011e0d3415f87ab06a61fb49fb4ed99cda332c6608ed919ca18cc034872f0e0e517c3844ed999964c046604e6d8e621cbc218959e9c970754325827e9c771cc42bd83d30ae215a47348e4f1c7310c48f74d99805a00bc6764d978e423a7a6cac61b1b131cbc3734d418e423382356d7010c3610bc398857b07a615c42b4821723de18fc38d8ed10d5a4222417c7130bc23912328cd3d1c9514de016813701110d3e39886a90572274a1a5c3cd078e0dd40ea85710aee09fc29b882f0c3e194431a86390a7e0d2c69e8ed886973be41e383cd06ea0d2c1a783d1078e0b5c7058e7f069a35021a7c3d1078e0b5c6c48d871c3e0d3c28a83530d2a31da6c4c08f069a1eac3f696af1b3e350615f83538df230521a5c3d1078e0b5c1e683751c0636247188e4106a614541a5482f842e0f341e3837503aa09fc30785370e621cbc2f8827f08620f341e383750cb620bc69e8e290ae215dc218853f1db20d3449ac6f9126934f61df83c71a43106c3a0482f9c06362471888191c8d14de397944e86970afc60a42459d461c6c71a41d584ea14dc1228e7708da0752122c53704ea5c0c13393a31c2d075629b82752e0645341388e3b04ce385c1a58d990e5e20bc6a082bd00c20754122808f0c3e0d14b858ec2905f09d413382710a6e11a42189703229a38ec70b873107a215ec1e98571078e15a410b84c705ae3afc31682bf048e20bc1a691ef1d8520be75f8e591d52185430c8ebb1d8213dc35886c918610d2e032880d06964a9c73b82452dde3afa29bd70323f245341388267078e0f347368833232220bc1ba8d3d0c4e4bf4b7a853700ca4fd49538d2d1c8238e422a84c71c6114de39785710aee36246908d9725d236946ca8d910a6e01a438892a70c7a367a6cac7310af60f4c2b88569042e10c432191ef2e02185430c8d8d1b36) (ReplayFast.packedGroup 6 0xf441e386930d66110c70d89210d920b6c09d81151375110e0ea8e5d1b2a2e3c75d85f91326117a0eac1d51b2a2e3c218845f048a34f4047872f042e396c30a8c631ade5424425863f0886126c6858d1319ee17e44c94443842e365430a8b8f088634b472c41d59b2a34f404783d1078e085c0ea8e5d14aa1854349884b05ae381c15f8b9283ab36545c7843108be34f439782170066075475d861518c635bca848e471096187c31f8e171d7e17f615f8d6683ab117c01980811b2a2e3c2408d3d0bf247b43ed9191229a20cc0ea8c6317761aac5c541d59b2a117c2fe8e1b0c4e016c12583450df6075484445fd9b2a085c42586191a91117e1228d3d0886085c22f860f171e393c2fe86af1cf61264b7b87310e5e18d42f889470d8a3a2a357c443171e34f463186c71d1517f6221845f171e091469e86ab0d7a318c73d445f888636ec1228d3d011e17f422f86af19b6331c72d8c63177632cc35586211ed52eee21882451a7a023c398872f042e396c30a8c630be21aac30f863f1ed6344a52ac4310e621cbc10b8e5d1cc2185431f85f08d5f11b42188d3d0e5e085c44886af0e3e1c647648ed518c635bc32195088d5f10c4398857b07a615c42b482171d563ac430a871323de3ad222fc5fd0862091469e808f0e620f4439783c7042e3aec72c8cd71cb61854685884b0be2126c70b863f1d7e0b5c15f846d08be3aa46148a550a8e309a2fec6af1802372c6da846d0bfa2eec10b884b0c3237525ddc5fd048a126435c86711a7a2eec3648da11d5d2eee5dd84f71b8d2eee04789210d4a32522fec24509321ae433884311a7a023c398872f042e2eec31f85f10c3217f4711846d0e3e384a2fec62709321ae42fa864d08da20cc4188835232245343e484c72dba17f427181331a99300635784310e621cbc10b8cd719be18fc2f8861919c2062e389871f19ca062c66946af848a300466384990d5e1a4c3388d3d011e2eee3648bba9803091435786930ce234f4047804518561b246008499177530062fa80710d5e1a4c1e883c7180233fc16d8d31124209247034cff827e027a600c67107a20efc1598cff093a0a6c6004c2b848a1abc3388e59093239643498d3d0d9211b47548c2b0c323b046d0c4f7192930ae69e8693011e0f1c10b884b1c7e385c8bd82bf1855241e15f89069b2b110c6dd4d89a43657126b3c13500b6502a6a4cec90e26062c8444d2d9a5a38ea122c4431ce22e3c7498d67088639c45c78e9308621cc42bd83d30ae215a410b861923de35241224d6f8e6252626b3ce9f0e261c7c751818b1d1d343e09f948498c71cc46314ced8af64402221c4431b692ee6031933291ef34b473448f58c6a5bda221cd3d011e110c6c688f50c1e33b40478d891a1d23d62218ced007a34f404788f50c3223dc5dc8d0f9c5a3a7a5dcd3b922fe35ba47bce931d82126427e8bb891eb110c69e808f11ea363474948f591ea110c69e808f11ee126435c8bba91ef18942218ced0e5e1aec68748f5888617fc676803d0e5e1aac47a86250c9a4c6c41984fd23224ee447b48f58d56110c2ff8ced007a34f4226808f0e5e085c749849911ea10fc23e87df008a20fc11e829325ca38cc75f444399da34f4398872f08863a5c30a86870d56359c74986251a1f4c6c27e88f78dce3a7a221cced1a7a023c4488e451b2a343c30184fd11ee391c75d8da10885391e04787310e5e085c72d86151a1617c432786869b2b023c24d8bb909fa3b246ca93bf1d8139163128e450d7e3daa722cced1122023c6878e2d89fa2f126cfd22d2ded35be31286b925b9343e0478ec91cb6345a221c08f1a1e396c66d805d00664b2409d844299db33b46e04d678d8e3a9a676c08f19da510c69e844d0e6235bc24c849b1ace183c6cf8da10d0e1b04b7b4da18c1e023c398872f042e3b246d085f10c7618d470d8e01a6fa3b1a6d0c8f708ee13dc7554d9f811e183c398872f042e343c72d8cdb006604ec7508ec70c6a23f42f84d0f8c1e1cc46598d0f00661a1c360813b1d42344a6b3c49b0932023ca218d671b3e023ca218e5b1c7a5b8475d4d9f99f6345c3908d0a9acf023c2268d4106621854a468d0f08fa359c06d817e9b2b1134b7b4d6f811e34f45de4ced9a7a35bc676808f177933b60478499093635d472d8cec9b1b12645de4d878e3e1c947224d7980ba00bc0df808a9acf01141988d5fac1606026a0c04f282934f6047857b0ad212d472d84b29a730afc5cc434b971e085c30d884b1c2e023c1a58d689a5b1c6c3898e2d1a923992690c71319c11e8e66f8cc107a20f1c16b87a2971f085c3078e6c8f470afc5c741d58e5e190c3d1408f83aa023c1328269042e212c30c8dcb1baa1c846d74cb98c8a38c4b838e7683ab07546dd49e780664ee2425c7310e5e10c4a5a482fadc238f23c1ce2d1cb21c8473244d38276138a118c4d30ce9075611881d5011e09a466b826519861cbc3c187210dce33823c1c08f04d207541188cd704ca330c30c8d40846308c404782691b951946983808a8463023c11897010c8a1944390871b1b2a3b52328c08f04625c043228265105e391a118c62500ba023c13286510f0638b4722884b046208acb7f8033106620dc8c8837d23da022424a8127026a04bc67d92631a591e0e328808f04ca1e0c4f388911d6232e40dc8da10e36)))) (q (q (ReplayFast.packedGroup 6 0x546252ac96909ba222a4f3c4112291264e09f935a928f1b1445e48f78b1e55aa45ec5a7117923d62d3857e91bb05b47cd489186060faca7b484b9b7e37043f2906e905f10c421795a28fcb17042df915c8f4710c421985af022613323c1c3e508411d3624e904a8d73027432e46ad8a921554453460190d6136446e45fd80823b4a2e9c6012c0d0d7e1af93528a7b199c33482da89f705bc0b58ac2890b2e8c55e816d14650f4e02c83d287f717ec32643d3806206e4045434d87d252b21a5c34b1f9a143c82f434b8a1a142c7ed42c385863e5427b8fa2858713ec27c904e85231804b6142458bf638220eac66705861a1a0c5c03f0881023e02980851a3a511a042c18b010a3a3c0ea9701011e4f3c1488e3506663a7c38f871504890a4638e8725048b3a8c31b8e9283170914042818b1d25091623881d48317062c0428e351122365a0c5c08503aa5c0404793cf0666062c322920d03aa5c040c5863b0489062e04281d52e02062c3c18e928317062c042808f03aa3a8c9e783330e263a7a122c0851d25062e04781d5279e0ccc0ea97010c7a18dc32180851ce23a7c7078e931d3617dcac1408583aa021423496f703aa50ec042847308d2062c1229701011e35a42b885770c7a14d41488eab1d6a1a0c35f86f9178d0a462b881d50c36021423484730aee5c0431e85352876062c122808f1ad20a441a6834b288635046c3429183aa186c0c5808f085e1cbc10b8e3305210d362b881d50c36021423484730aee14d4a1d818b048a023c6b4872f09f61b9c1a6434b9ad635d41a58d7c869b3a0c7648ed506971a0c35f850b178d0a4635f8bc2831702140ea84751b95021612281d50c36023c148834d1a82062c042834b03aa5c0430f808f1cf639dc6b58e5b0c6a18ec0178d031cfe17f470540858316023c0ea861b069a35049e7833305220914b80861f1ad20a4c21787310e5e085c1e98e7b1d0635ac72d85f7005e340c09d86bf0d5e0fec7058835106e48b43d9837d1cfe0bdc66c8085057234d46c883632a550f4e10b81d50c36212c1a685d303aa5c0404793cf0316085c30d813b0ae210bc2b487310af60f4c8f7834d06660a44122861f00b623dc044837d106e1194242418b811e07549e7834d06660a446658ce1171e062c66b434d85220754b80861b085e023c398857b07a615c41e38569079a085c29e8ccb1986212c8f7863f19820ddc672834d0f4514f614881d52e0214f431d8647197114f609d8291011e07546b482932e0214f41a58e771c1618d402d8f2b1cfd14f609d8291048a0754b80861f011e1ab472d853d1a0638c4705802d1ace1c6c15f8e870c7a39fa29ec64b02760754b80861f011e35a4149861b085e1cc42bd83d30ae215a410b91ef0c7e1afc29e882f0d7239042fe8e028d735bcc02d871b0e9a3b42356c08f03aa35a414997011cf638f470d863f0d5a016c3a68ec68523113439881d5085e1cbc30d8d9f05210d3e2d8873e85230754b80834f11ea04ec122861f011e0a4431a863d1d76396c417923e85231ae409d824503aa5c04047937d1d8e3afc72d86370fca3b44016829091eb113447a8cd6869f0d3c4a38cc126fa337a4a3c64b089a0754b808649048a023c02e86b9128e04ec044802d0fca396c70049478ebe57ac72547e5a6fa344a35cc245011e386c70f8e5b281a33da1a7c1d52e0218f435c87e51c4e0d3c38d8e028fcb0754b80863d048a23dc02e813b0fca571247bc64b03aa186c047802f105e396c8448d750e36350471e482f83aa186c047802d1b32350429e46b983aa5c0431e808f279e339438d8cc306663482122c1d52e02187c30d808f0af615c410b8671048a20bc47b8cd70d7217d44a38ccb099619049ed8cc0928f0f441e3884b0c7e33043648cdf05ae34e247bc08f03aa35a433883d1077e0acc47b81d5011e014c2bd8571099a01ac67f48f788d20752417c1d52e021e0e5c788f48a7b342c68d871b19f50916122808103aa5c0429e834b11ea11fa29ec64b048a02040ea970108b611fa122c13b048a1ae40ea808f0a7a35a433883d1077e0acc4dd845f81be50ea122c08f03aa14f4b80845f0c7a19042328471048a39dc70b8ec30d7a2f1c38192b48a7b075422f861b085e1cbc10b8e3288bf075423296f6848b023c0ea8d69287615ec2b486710972034c06f970100a610bc2b88577042e119412296f70c7a14fcab880730d4e0492122c1d5287611940478d690af615a433884b901a609146dd8dad23b63492122c1d52e02186c217808f0e620f443978571078e15dc916864505b614fc03c91c3033e096a0eac2171b2a14f442585f303aa2e3c22f82450f0639640198499087e04ec35e93b28f07023c0ea82451a7a363410b8d950a7a212c30c8b8f0f06365429e808f26060d9447b453d83aa36545c7845f048a20bc35c85f50a7a381c124805b1a6221342638e608a7b09140ea845f1b2a2e3c41786b913ce46444198cc50a7a5bea417ce591c2e00cc2ff84990276110e6c4843e83ab36545c7845f048a075472e8ebb006617e42218e1b0d5f189c09d86bf1aa1110e0ea82170e5e1cc46ca843108863b1c31f85f10c323b2422f8e5d00662e3c75d8245011e248485182b91a8a04ec35f805701121d8c3d982f90e26104c8449343105d110e0ea8d95171e3aec22f8245011e) (q (ReplayFast.packedGroup 6 0xb4c4b1801d002a008c074812507d210242ef88a111ce257445881910a8207ec2ae86f923a9177e11f84310c0210cc99f94671151176e218823f099e03d42199467004e007499f81ab24aa10bca8880b3092a0b4c4b181272a2a04fc271847d0ff647e445885db12aa23844678df30b0e177a2edc4310d8e239c7ee90611b06352a259c8b10c020b4c4b1823f086210cc25984dd0bb6334ca33933f10fe56ec43545db8c021aac4348d35016608fc218842f0bb6210423d45db88660b4c4b1823f08621504a33933f099e03d42ed8587119656ec45a45db8bb65b6cb7688b48bb71e1c5ba44b38c021aac45384b31a061f8c69a44b38c021aac2f485db086610bc2b184b28fc7049c30086ab10d2125411f85db08620054217904520aa41a431587e3201208f404e87f31e051f8e0938db9007e1f6c3f191f90ece4b5c7ba813f2b1a3c0a259c689096521a62178869096d210609f84ce8fcb15542db468b8b36557a300c8410c020b4c39f46018bd2176c420868b0c021f92420c60105a6258c00a802311aa03c446d88bd11321b1c45f8015004603c4451823f085e43b487e90ff10823d8244cc8db117a180400a82d312c6235401180f1117e00542ed882f047a402401180f11ec6441414b85551131236e46d88bd0cb6007400a809e91b723544458015004603c4b5948418bfe210246ac02311aa0fa411f843124aa3b3a46ac82f11f9180611f84310866132c2d788e7086208fc26780f50c0215041698963128a5bb245fc477029522f611f85e90bb65522300c43105a6258c11f8433128a132ca3384cf0b5e03d445e86010d5a5bb245ec23f086610c42679467085e11ec1698963004e007400a8023022a02749b486ad2d09229e11f84312ded228674c86c70841212e042829920110b4e45e823f85a6236c4b1884b0b22530c46d8963047e250c45883f90aae254c4ae859f0df25374431886523161e548ac8d21030e064c473893b0b52103c8eb484b91b6258c425858f05a623dc36192889097212c46d896305a61cf42ed85ed0dce229a425c94d1096163446a484b9286212c45088db12c622fc11f85e30bda155cac0870705a6236c09386ab086210bc8299061212a3e9c317803d19c6422c360908508fa38447c1813f1ed63d5245fc8db12c608fc2a082d3086210bc36288d511620f7423e839512a6020469248a798c6424a450c88b11b6258c45f83dd047e1a4c4b488a113e61e142ab91410ff2229a4b4c8bf12d2359e1fc8d51872a12ea45fc2d30d4a0b9c45f484b91b6258c425823e92d3253405d88d491b7236c4a289688f471e8c4734d4d8b361cca659ccb3214134f614c888094ab17e401f93fe91b710cc21788db14aa12ca4f3c11113cd29562c0896985a61a4c4a986a5125a100c2a791d091b729544b488d519a60b4c46d88650f2a239c4458e910d4a24b246dc59b05a61a4ca92873908061a9446d4a558f460b4c341896911aa1b0cb29891b11160bb44a1496985a61b0434189690d26246c1f1859b0b0e10c421784790a8216dcaaf91d11046222c2018787125a07a408880b3028d25a62c382d30d821a4c473840523a2150474c48df893612647a6488d911a237c894871721c1237e389872121d52236874912b0e36449a434c5e90bb61a223f2d11312d2246c339894c83df41140f790668d73233c1f1858710d10b4e4b48d4d0bc617a43548a550bb610c421986b90b4e23dc26682d305a21a24a0d88e68d731f942f185e90d52295435c85410d26258c26e8d3d0b751f966a685e30bd21aa435c86930fc921a6a2d81e88fcb29542a08431086610bc3f2811526b6133425a85ab0b4e03744b188df080a21a48e885871119237e45a88df0ff2473c67c4869880a56ec8e8858711951f96435952510ca1e54435843108661f942d584cd01ea33f23f2c86910d6178c013801d0bda1c1c43f81ab0df206446d18fff1b4a1f9439f4d4d8bc617a43548a550d7235342ab88e712ba56ec45848a991c222a4add8954926b1bec49a4d4d92c625142f185e90d52295435c85410d264f344734d4982da463a6a2c73f295934f641091412a4a239a69cc08507a20efc1574a55886210cc2d7812309991ae611f85e30bb610c4217847b08f21ae44b1873f14aa41ba69ac5e90bb610bcad28689096d34c61f4841a9a5b40848a389129a4b562c0b6877e9a4322c4810895c9a3b476420a4d1bad8a208a689c55920f5228e2aa854f1145342e0b796608f1f1e3c2da4d0383b2164c8ae4cfb86ce108a67bc08527a1201e2c4880699cb162c372915a99c35ab40f34cdf8dca3e8a66cd6110f1a1402669c433085e164c06e84b499970e742114cc78b2603740fc4cc581b64582336c3f90cd9330e2c995368cdb0f64b16866c99831d1c0f14cb986060e5c2038374996746342dd4c63885e414c013801502fa254c27e8fa69857100c8e84c2987f220a2600d077206a0c5c8054bbb830e1bcc29d4ba389b216e24a3d1cf0b6508fe11f8e99128e172211fcba30b4e3a642f485db0862007400a8433085e008c8f4847b099a16442c7868701d630040928bbb0bb6005415893ed04ea08fa600c5e9117a178c8cd86a8977725a444582f112352e8e74c85e30bb610c4217865d013a11ea5c9d1a904f92e3e205944a971710249044ac3852e3d9255ec59d07fa) (ReplayFast.packedGroup 6 0x361c3d383d503da3e8c18a890505da24ba3d3c2192052103c20687a68dab23ec1cd86d5024e466cb7296e68dab23ec2ee85ef07321ba436a839b0432086c42a840d05ae1a943a0909290ab086481481270f4f305c7bf96e5057a247a36ac8fb07323a6211fc1d91d2d089611280b9017a02cc11f86d5042e0e6c47e8ea68dab25241768855118908fe05e80b3116e23cc8c486d4844b3a7c474822507320e6c482890f07b21e9c55e919b11b208fc10c821b2c4d2af6474822507365b8c48747a7824e1034b7242259d3e049c11288ff0f4e103c46c8c1701f23dba3d3c22511fe086474f9019042e400c47485dd043a0ddc3d391bd10662af41758916957b1aac32d8abd206d1e9e01b822123ea0c44302870f2079089610b8e9f2006086480c88e90bd617741a282b9081a3ad43d391bd044a40e475886889d6b4aec12390310c4e04d481b846f1e013ac610c821b2c621b0416b48fd8bd61774b1888fd08453abe0de8f049d3f3a7c755c897070217742f7821d042e3aa41c9890507ca48da754c897072a243a74fce9f042e3a9e14d8297201d215600980250b26215274fc0b32d66049c2f585dd0026006c04f86890702196cb184e9992621b944a74e97880e0fa48b548b791d202e445b435985fe0d62749c24d22193a3e74790d50e2a4392747c7170e3a446a742d6bb13993a0e16d95e9022d005e00b800d01d506162a2818495972b2c0fe4e7f8b1a02ec25d4e79a07e40d438c90369cef16a46c64e73882245da738c2c12a4939b60c8854b2cf5398634991d29cbb044c9b94e59882204441024e538822384a725d393099e061c34992d08c17182c8ca4e478a9e3642722c8210fc939062d5845924f938fe2a585b69c7b0fa42c88efb1afe07d271dc5991b2133e62a58cf89c6b0fe41ca94dd226e21026bfd6871b4a35fa6e0c59d12fd33c6aa28dc119e138ce22c95c89c630fe444c481f850e0b548b4881f055938b614380cf0236548a70fc82122824bba670c3dd19c1386e0e690e70829385e8a291309c2716a48bb801523ad382e1fb8e03ab9a07f2700c3dd072a379e8b1958a99b3162c0b98cd89b8f0644a744dc190161e4a6dfd1cd056e11e26ddc3631cdd36d615082a707a9125e018813b092d36a626f92152665110e01984429b4b029c02480149b4745246d0c3b703ed062e30384f90315342602b8d089b3f06cc4aa4d99a5fa48a4a404d978cce18fc2f84d95a0da3e040988f0e9b23160c2db44b5888e038c25a4d8d8b1e171a00ac01522952f2e00a8bca9b130054b784d87802a3a126c1c015254535f600a92be9af7005486b4d75802a5a926b8c015245535be00a95de9ad70054aab4d63802a57726adc015202134d600a94d09a4300547194d03802a45521d9c0150765045e00a811682070054081485b802a216a671c0152a111a7e00a869e99a70054ab84c63802a55ea5ddc01528b92e8e00a94f28adb00542b644c5802a13125bac015248117c600a85f080530054014424b8c4e016c0188b7504962e8c1c6808a974717ec9e1876096eb016c2fd80310f4e1eac8de837d044e0e4c0454abd8c4e0fea540c73f03c528ce098923e92d3013c9e949639ae251624aec63300d2514c9a483fa928f251c6d4495580620164045495382aa010c442494d826603fa4a3cdaf062e37524a2cc4d17ce19cc62e4857838a215a4a1c6090d0d24ee1c495f8926b010c933492d810a24b46f38dfb0632356a496cd7b062e0c746b1491b8c1223f636386888a6f379490d853691f3016caf348f78e5e5a5a425c84b1d2d239e2ea870691c305648af83b703e9236e1fb83dd0b0e509c0f448d5871e34b2467c16d03c91e5e00a82b3055e029c3cb48cb87920eec19c48bf802a0334b6f48bd802a03548f348b59f923c040d98f9289f713ec51b8391146513ee1c98395173d121627d8484911723e4540481f802a185473c4597802a207c0044003a3fa000c91f449f80224a4224ec597093a3d8424c8f5e893b127424f90ec8b2f43f47b2849b21e50eae1d584148863166ca8342d38df203f200ac01505a508fe3e78912802b00544a18431047e5a4c4a9423f9042450411f859705da0b9c48d88b5125910c6218888a916b592c47e48b1872a22a62c38d1f23b22102453d3af1045228e0888411233922661ec8898914345148a091311776541244cc38f082921fe208949e90d759fc16091d090d316b44f342d385a6258a420c3dd2d5120be2b485710b8d1fce2028cf10a9655623f1c8210b7510be203842e8f470e5c88647798b3637e235cc55519651ab626e860188065a3a2f6c40922f517a62a795688bc7036c1564435831e2af2219c59b1745008e2cd87e4802b008c00a83e7080e106c1cd88fc80470b4c2f185ed0e12008c4b184350a824a2c356402385a608fc21994670045177e2aa95688bb7251ca524597a94a24ea011c5e30bda1c242ac802288630b4c4b1959b11461e8c1698963047e10c4202965510e512ce1f1958a885f0e5c3bc4027880a33c2011c93520f100768e79516802b246c300823f086210bc99080b3096618041698963047e10c4013801d002a10cc21780230996133c2cb85df024e545409f81150bb611ec781904520aa150401986b9258e20bc9b4901e8bbf08fc2189255085e1804a8884cf01ea10cc99f94670966))) (q (ReplayFast.packedGroup 6 0x409c6d3421da05a0af47c141838e6a24a410d821707ce0ab405988d1046a037c4a4858d043a07940b18183073a23ea39ac9290e6a08d611a888705d6259239ac8d112620f8410d821707ce0ab405980df129216340f4821d8f0a1e1c8a2914110460f9c480925f043a257c39e88551b9e0fc4203828f0e69087696c895919ce238c200859d0b6e07fc0fe854101ea061caf84025844a086c10b821d24be44e41f78024843b040c112893f11020edc1f888750436085c15680b30d0621bc10d82170bc62524468821d1a2d220643a886f1252086c10b85e31102215243ac8931106249455e887491070b9c17488829127085c10d85e3120222061f5802490df24a4173888690ab19c402a916b043236b46ef82bf0d862472081c103127e0ae411285eb0bba086410d82170bda21541f38b8b1a720ab4440889310de1a1a449c8551a7208642f682350d860d32440c3e711822402437c495095e131c10c821710de274c6f188811c0d21be6f688811c9d040e0818224843b0e5445641038206078444980130436085c010821d076e497c15680eb0d0621ba10ec8930432086c16b86a510dd040e2f585e50bba086410d85ef043a085c46881d907de497c15680e70d0e225c16b810311831b0c6ef4897881a104447188ad0f6a24da449c21b042e178c468821907ba224c29888c511c5224e4498381013a5b1a449c395112521be44382f312c9178e1f785e2844b0894474453191fa244a112c5310436225c485822510de230446cc40d2cd5230644b890b073224140bd890f11823aac47f83f5082a1f3c8a291410cda2454ab388d9125f39c467e489782f60d141d0892f02f6243cb7288ff068a179410c85ef112e1c2437d902b057a044c7c0492f868a05ec48785e50026086c00d85ef0042225c38486fb0822376c6ba892e9b9f086415f902c920317ac2ee821b042e0ab4480925e9b4f3df415f8f6c9a2f163425d4c018b36556a42ac40910a92af617982eb123d28b606c8cbc929f0f844f949478aae47a2377c3dd0b1a079a0c1c21d042e0fac19c402592620094009818311a23a642ee85ef0dde593c4a7493d8bba004c01285ef042e05f490e492f915a0e541fc88d111da253a496c58b02da338248ec21b043a373c6e883d492370e6474949198b52475a48bc58f248d23f63e7914522822372479c113217923be2ab85c8832f0a5c6f04185832e0612476c3dd1bcd237667e95ef2a49225e44b890b0f6a236246bc54d0629231610c821b082222da460c3d907b62412425c59b0e711ba62a88d908a635b1cb18817b013a196c14cc2990a6221bc1778882853321e449e82f1121d05ee2f7817b080e179438486e90532102420583f10432006c012884b073a06a446b85a311da224c37d818f1fc60af415f951c9097085c0bd83b72d420a62374c29902f6101c1db821d042e23bc1ce9698853305ec20588e302f6102449481d302f6101c1f88299126e24645168930853308640bd85a310c20fc43c881ff07e21ce4349902682f717742f7817b077e230437489191096108439f86ab1d3217ac10c82171bf6388c14b82991a2e3b24aa8891b092a12bc7608e650c4e2952425c17b077e108448c88c10bba05ec2f5873d0d1223144b286bd109523162ee85ef0dd23a6476448c1a27a23ea147c6fb126d05ee2ee85ef11820a3c1f283e908321ba40bd8e99115a3f0c498816b11a10a3e48c828f043608741ea82170532369a0bdc013004a05ea460c9190836230414783e911f658c432d8671002600844b286731292027423a80e9096d230614788c1042e246414c901691830a3c10d821d11820f5410b8da705322462460c4192d8e23ea45bc11105a90a3e02a916b118a0a3c47d83e907ca23042f582190026086c2f78217004258c421188b72c1a246c074813f2072403c812908705aa3dec18b82bd123923061f483e50026009420c923d126217742f786e9042e4a02147c3e907ca177410c8013004a17bc10b88fb04f209f420c923d0dd20a3c10b928111810a3e20988ad126217ac2ee8219042e3bfc0b58f911f3e016c34486c10d560a3c7d048c580aa45ac46283e90026008409380e92d65231646288fa916f17ac45b48c587d2004c010812701d22314b1884191eaa04e483748c587d2004c010812701d20f942f58277116f108c48d85ef042e3d3481c900f1d4e58344828317210d215610d821d07ce497c9dd83d48f4f154446e46d58b1e4a2211ac3e70026086c10b8021046a497a298c2ed05e6245a18ac5a10322382a161c4e909fd08fe1f09632844b049c2f585dd0026006c10e82170042089447d86d5047e1b84161833b1b0e0f940748f3d1e820c543448f4d05323aa218ac65b0e423d2a161c931047e1b8436a8225024e004c012821700420c443d380e901da215445b8c0105860edc0c083148587085c370894703b2086410e837706ea45ac297853103b21b841df81ed25b60b0c4a748b78432004c012821d03020c541db83770a5a0dd242ac127042e089436a823f0f4e1b840098311004a0604010801301da122c074859303b2086400d80250bde08744968315076e0dd40d585af287d1e9e79e83171e810c56009802101d24e9c076423f847e17742f786e6847f1b5411281270026086c00d821d042e00847a88dd3207a375480980e9047e) (q (ReplayFast.packedGroup 6 0x11c483c846720be21ec848824b207e47347ed834b037601749838954849718140188beb062e51320cac19520da134ca1d9014832b092c815872520be0204001844520da134c80a883f11d201d403c903f1f0236547ed8bb9241e0652269c7251b1e417a125c773092a092c3b187c920da1afc2694773a8761a62125c24b0d33110c80a424b8496000c30d833112023d4c70a943a849740fc325808100061dcc7a9824b005a1c9482f805d28d6405441f807500f23e047ed81b90d311dce00187db0e4a1dca3edc64b010240fc125d02b04fe092c80a94430fb51dce82f903f108620fc03c87729087417c421908d0c4a192c0409015050200c48518f81146641b241fc72520be189410c80030c3623a481f883f1ea600b4acc483fa0be20fc3b9cfdb03721894376906d21121dcca3c483f800601440aa8029107e50ea474c2651a81210e02e906d268e50342fa88428e4b119483c80030e4a1c7c81f94c5212120fe34880f28c831c7c83c45d3888640aa15dc61b1a81000e00184730ba6420c00190790576405432084250c591ffe88e902a8c8320fc841462d8e3e4242001c0031f02174c7d28f0f005e18b4320905f1e1e40ac02d908320da04ec044875f229a241c60b46419e1e18b48158fa5005e25a4836462d8ba6420c320862d2119190632090890ba6420c15d901500063e047d290a304ca40fc67286250ee635e2320c2bb202a000c7c085d32106190484690a304ca40fc39087a1a12a20ec84846418ba6420c316cfa5005e0aec80a8dd920da04ec75088e88577000c7c085d321063e9401d82bb0c5a42243208833237a50f43768f528c83420c3ff9083098e1902316cf0f088640ac841803b043e1aec14887a1237a0df441983fb1b3e18847ed908d214656aca3642bba1060aec8de88330c591ffe82f824520d918b62fd906d1c1218b215dd43d0ffe0a447a98293211212bc94a40038ba6420c00190150bf60aec787846920be41b45dc92a91c110aee00190150ba6420c02b946b0576210e4af8f528c83423431086b507f50aee00190151f4a00ec14887a106fa3422047c6bf20d9000e2e990831f4a000c0008035005e3d4c78788fd0c36014c6ec826700de023c72d8cf720be4224320908d1aee0aec42340038c36014c2e990831bb2000c787895904ce01bc0478cf720be1904031908d26663e3c3f48f531086396c6bb908892b3000c78785d3210623f681592fd0f561fb42348bb920bd000e2e990831f4a04bc34c81bf036640fc7ed800320564bf43d5837d2b89000e1b18265285a01e412d92d320be0ae430f80028d3337646cc902b0d3223a682f88fd08ca099441fc95920f11a66a40875f23f2015c99945d3957a41b42e98f8100c63e94099844d1bb211d42388f0f20f200bc96381c12056021c3b0875f237a47e422984510b9a0d2c03c91cd11d240fc9fc90148ba73e942e9807300d601dc03a8fdb1e1e417c815802f0d3220fa2e9c83f08ce417c2e9901508ea3c3c6ec88e920563e940e0802f00b64ada2e9d06d107e110c8158fa51a3a00ec23a84671e1e417c09d81c100ba51e475085d30ec2423484491bd21460b44360826d207e25cc4c082e51bd5347601d847120f211d42338f0f0296417c0e0805d0ba6257e376908882eb053c0ba483f88e241e23edc721212118b6234905e8887110c78787db20be18b423490508c5b41b44af8f810fb6417c60b895f1f02110c78787db20be18b435b8cb71ea64e7c41f4ce5898e417a60bc4c72119257e2218f0f0fb6417c836909f107f11bc8414443982e420c4af90510c0e016c836813b107e110c3a5908d092a1264149930b2111305e4af90510c0e00c44b2495f80b61f6c82f8c172106189c4af92a725fa423465ac4c71f01257e8a6895e982f1f6c55ec46720bd1f6e55e87db1e1d2af6836803112d304ec96349658d5e41b23edc7db20d9257e01885fb0ebe1e64418808923ea0bc432647db8fb632d4841485da74a38223edd1db1f0225947a98041274604fc3cc87db10ba257a4b2ccb712bf11d4828487d8d7e21f241fc13b11f21ace91486d08ceb1ad4310821902763a84292864d20be016441b8fdb06fa36940468fa5038212f429590788cc31c8481f42318932198435986210bf219d4b5182310fcd19d633087df107e19d24acc725207d1d9629b87651ea636947d2467788e211dc8288f0f093217fc019805d027619da4a4c207040a158c6d040078066053400388850ec2022a49bc011001a06ba492c1dd17463a3248ed0a1231a33e248ac3dd0f9e1f448a28787226206dc0f3451d8b3e147242ac40d10a9243e0428db4896b164c25a418587fa061246ac3d911a9233e2c588ce921702144b4490582e63392480c05b264d23fe1c2925091fb0214a2348e9810a5082468c0851c09230604293d2915b010ca20489787ce107a3d1c4070f450c76303957484530c741144893810a4fa2441c0851be922060428dfe90eb529c8dd435b881a0d6a437c1db26f52156af48d628e6b3a04a0845eb8b5634d21e5c3ed1b110cae6908d82860b0f2c1824037806e51d216fc085065508d61fe93d8844b387ca60421d8b062f1210dc2871c91060e1b182de820734742db4025844a040c01283e724be086c10b82ad0306036c07385eb0bba1a1c494821910aa102c60b821d0d86) (ReplayFast.packedGroup 6 0x1c8158087018a3e94097901504e600dc02d89630bfe0282097c05b0c0e258a062c063207e001c81594170d3102869df9088806f42340438063207e001c815805b006e4054a0b8fa50d664cc2043c063207e41e4003902b08d6417c0438037202a09cc368908d277e422433b906c810f41e4235905f000e4bd48154063800e40ac00190510066021c3d5837d0fda21c483c846b00c5022e0019051087e13b424c849b1f4a42243be8f52810f001c815800320a200cc0458f81010e35847ed4087800e40ac02d800320a200cc0458081010e417c6ca80890ebe1dbc8368f81006e4054235807b20f202847d289630b9a206a050c217000e40ac02781550052028415e894c8117021c82f80072056131c368908c810f00dc80a8217000e40ac02d800320a200cc4068dab25763f6c15c8345010e1fbc3b38d7901123e94093804f02aa022c1d993dc811704bc7c04087800e1ffa031d11d20bd00de2e9800780064144003826f1e1e00cc136903f04d2405401b8761237a0a44386940f21120a4c1089090806f00dc7d2800320a2001c1378f0f006609b481f8269202a086468483d31f023f6c6d2815320d900de0019051000e09bc787826d207e09a480a808b1a6d001e03180371e1e000c82880071f4a3764836808b010e40fc69b9015018a01d4460804b029625ba062c0370116018c0a4896e811741b409d8f0e810f00dc78791cd1fb60164001905100c6001c7d2803d010e1d848c88d9d2122022c7a993f3202a56b40c5908920f24efc235908d1d42417a045c00320a23794ac8901480c700dc78780071f4a06fc0d9903f239a3f6a01bc00320a2001c7d2803d1bb2224c80a803700c63e047a9906d0006414424d8297148e1db43ef8de480c700dc7a98dd911264054851908d20da0a5c001905102721adc002808a806f01bc0208cff1f0200dc031808b88de417a031cfdb00be000c8288dd911264054303863b280a0d140038fa5089a018c03ec47720f1018e1a582a2806f37644499015000e3e948e6903f0006414423b93e120f1001e31d82191bb2376c0038507006e3c3c23b806f280a010c2379079107210341a58155115a364c1b480290ada4524146856f07aa02c40f680f2806f41b400190511bb2020401980631fb6016401b9015282e242ca21903f00ea42440dc8d950c06021c3b09191087e126424d908911763d4a01bd06d00c63f6c01b903f00b2000c82880330c7637646ed85371ea6012403e8f812146493c75c82c7211a0d7c09d8ea103da1d2c82f82931bd249ca03ec00320a200cc31d813101121d848c895ad21121f8484a4037800641443038033006e0f4c8488761232246f4ad691f521120a4c1084063a0da18ec10c800320a237640aa91cd00f248d481f890b05724054031905f08d641e40e2807d1f0236946fb8f5280fb000c828803300ae04c429b808b1ea61d7c024876f262e00a2031cdd900f2242c80a91cd207e0554001905120da00cc040821900ba14dc3b28f531b2a012404488850ec100de7dd83d2800f001c9278839124201bc062905e800f41b40019051000e505c80a803f239a3f6c31d80371e1e11dc83c846f20be019c22887e7232256b4950908921221f8419a83a7069a05fa01bd06d000641440039417202a181c01f91cd1fb618ec6ec8ddb00b2018c7c08eb9058e0d7c01b813b01121d2c7a987610526029c02481ed0ead018e836808101ea04c40a489b9018a116482f400780c63c3c81f8219000641446ec819520be11ac03e930320f241b44858345038a40541258cb702763d4ca148da500921d7c7ed877b00b2001c0cc424b80064144a3d90911e1e41b47c08d9500ae50a43a5876105264644ad690890423353c84a419580c63c3c02e8dd9032a01d4851890b211a4054315849720d9065603180c59e1e0174001905100663654983808880c70864037804310720ae40628155115a11bc0148127020e417c0508f8100c64be422840c580de20e415c863b280a10346ec8893202a010c10c800320a23f6c1bc830900520284237906d20be019c0628f81014e054e65b8f52818b11443f487711299000e0019083018a11d478740c784ea1a62001c153202a0314787906d08e641e4063905f0c4a000c0ca883123f211545dc8fdb1f02110c81582191b4a21f47a9419582a6405483680c7048a417a0a9c00302a6424443d82dd066e44d40bf4153818a3c3c2398640818f03142348f0e818b06548418abd00060654841824b202a505c81f8dd900a2134c7ed88d12056016c108847120f2071410b81631bae10a42718f811b4a00547a980a1005a51a43a8885729121d843af85090ed6453495d8349068e054ca1d849520da04dc06280c707c60a141da44e3849640540ca90831bb2000c02884d31fb62344815847120f2505c81f81c51f8e04bca3887aa89a7000c0ca908308e241e41259015282e40fc0e2818709a6417c29d834b108a40ac1348a3889a706542339082862f1c8c848424b832a420c55e8195210611c483c805d089a00c41258fdb069606ec328424b888640ac10c8003032a420c238907900ba092c24a8031010201440aa91cd00f240fc0148beb01421d843af87630ed646f43b787c920da0c5c7c08d95146603fc27185cd05ca47d218bc2191b4a3d4c77394188497174c00181952106)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1be499646798cf2140a3a5c6e50a051cae1f7878b019e07d407083b48e4b1b9483b471f830e3972384c3450315158638580028a3b158427f44a18aae53aa224c51d0892044c25086fd8aae147e22c885e894312841fc84491cba061c4ad859f29ba526c28f45058b220fbc3c583d303e9112628284490dfa23949b788d28dfb141447288890942112437e891712951bf605d858d1ace22ba373c6e519b11b460b1816f1c5e24ca0c5c70b0315112625083f90aae15044ad842d08521122359c6f92ba25372224c6f929ba167cae8430f88b2572498f939309de13c4362830f052e1124130469f8f6e588a34cc5651c65128625088890a3a339c4a0451d8a0a2392250c505128223941b7968711a6061c0e889510b16128428288e50b5210b4214842b0b1e53ec4a3854112b6167c409851c8943250428288e506de234c4a8858b03a25a1c2058127129602ec33b894b11ca109c216842b12ce136c25087f5233645043dc892b26ce167c49c81a512b519de39e831f2c0119d639e831e8cc316a42c885c68a3f10b421486f90a3d19461ca88408c831864316c0f503fe352c3ca86f310ca578430fc459176517c62c885c48a0b17c44a885050a8a256a282c50523d2159422c928b10be1bccb1245f18be2256c282842908b2415a30cc4591c9514162a085570a0a22942f8c5a1085a10a437c85f10a2d14162ab895b0a82168428285f1a316218c97745198dda414a282c42d0852064428c45038a06157428245ef853e0b7a2f5ccbd1405179614383b906120abc8b4804b005114c6206824d05ae14c41e4838125a917768a29141125d174e262918d129d0d666f8942506b1173622690d28adf1034a9e456d87de036c8b440c787160e341c38a628037006c063453780d24acc95888768a1f0124559817c8a1316a4276c2bd23ad138e2038d292a7e09341e486f32c7e0b5a269c5af0916164c13084d3078e0efc8eb801503e9134e0ec88e10afd13162c284328963143c2858fe4892f0fbc0fb445582220b62221c5a7267910fe26e955c884b3f947f5850b1fcd004e009892487a7004c6d243cb8026365a1dac0131ca50ece0098e1286fb004c6bf436f802638f21b4c0130f2d0d2e00988bc8693004c45f4015802600521a3c01317950cde00983ca8657004c195432980260ca218bc0131ce90be60098d7085bb004c71c42bd802635ba154c0131ad50a8e0098d5a8533004c2f5429780263482147c01310dd09be0098d0284c3004c1d941178026045a125c01319c508de009869e8463004c66942198026318a10bc01317450846009856c832f004c262417b802617c2014c013005105d6487823c80cb019495e41538ac6475a098c5c9251211b49ad403b807605d2012c4f71bc1004e009817b0026054c10c802505260a64098887905c655dc48f417b82a605ea0cac65b2b2505ee01288c5127e0b8449440a190421ba2009c8fb02f6004c1cc80a082f7054c10c893f11c624c41ec83912c72168c29887cf2bda24a48a28693204e33f20a9c15302f504c6098888683171bf4001415385260092098c2ed004904be1f68bd0818f237c7a140c581ba164c2d781131b4500862a78872803707bc46f874c80271774009801b0bde00843738d871279028e37d8002814317942f78709051e000a047c6f9000502360c395c0811708bc70c4087a60646aa03ec6f929ba15343954057846e35f201cc06f008a186467b403786de0da41ea400780be028c3a94003806e3c3c00190510066015c41b837d1a123e044199191007240ac10c8007210617e4836847d0276488c2638089011a3d4c84680590cea3f6c81f8da5010d015e0039083011e01f483c80072106000c8289329211a00dc78780330bf21934312905f20da04ec02b80890ec61f2427285b10cdd015e02b8cb480fb001c00180371d8900e60019051006e3c3c0198007210617e44b24037a0da01f484480392056110c80a8045042e001c84186270006414435f8f6b006e427c7a9905f1f0204fc0538241055201c494a927309620f2a03ec007210600e48158627000641442fc86bb0c9a092441988311f0246449d1905f20da4ee4000884d182d00e60039083000641446ec806f0072187c312905f08da41b483c807d0116422424c8d3d202a099c67b86190c59022e00390830072189482f846d20f21884846800721061c7c3d04039800e420c04780390006414400390830bf219349ff8831092a47e483684991ed642247a9808b08da417c5dc8f81273e4a5415490148117000c8288007210600e42fc864d20da3dac7a993ff1066464441a87b3237a125483c84790e3e13b48488fa5011640541138953273e0c447c081330e1a0a4c02093591646055c04e93031242103415c837912460be201cc0072106000c8288039007a00fc7a98fa5202a099ca218e5b2122422433084252122001c8418dd91bb63614130908d0142417c2368640814341b40039083000608c48284087837e3e9203ec00320a2010402180451ea63e9480a84f9032d018e184952e806f001c841800320a217e442e4007800e40ac34c80371e1e01f40438fa5282e018a043d06d006e3c3c237905f000e40ac0019051223a1f9c8c893790932126c844957f1ea5018e81f806328860c5a031c0371e1e001c063902a806f018c81f800320a2) (ReplayFast.packedGroup 6 0x362498c939226a0fe4b4e95db1a3e474441586930fae58e4ab48b4d05ce24c459d4939a26a2d9426c89338b62221e3a1906e803b007449988872ace16c41d087431caa29ba499c01d2ace16c418883a10e8641041c7838314f10076ab39135110e16c43a183a10dd60072498d64b163924aeb45892b1262325a495c3d907f2166c495892f151924c61fc843310560b9c3eb889914ad24be1c78551020524ae1fc843310560b9c3eb889914bd24a61e194a716e924962d684112292475c0ce8116870f1b94a5286fb070e52c2491d4a51699247e01480cf092d242e15682b10c125252443c449292e0aa413081a304622dd4443401d98ce166c48594a518820074621490ba4f2481a483c4c70d912406203831e91fb52948e794228043100407c802091f7102469848e9803200340c048e58086357a471c01f02ae50d2470ce5f193e2a5a46fc03f0c0e257246dc6e50e5919e61c7855302de19e2469ce5f1a2522c62aa88b091a303840144199a3363082005c1990686002a466c16f03911b6636c815d09e921f603c887c9193161c09548c78df631da462c6fb1755007626c801c91870f840f448c18bb24dc245fd4932c1122be14388af18c1227e22384b690af14748c448138e7e465a3f0c40b1a611d762b18eb28cef16743ae8dc08b8728042da8a9b0cee1f846568813186a170c64782ed1812086c58983dd2596215c5be45c38fc232b440985c31869204e3f08cad05ce0b8c6478c0917921cf43f4c6832c511f8617982f105d6323c5e48c09186a22fc9b641ef8d4a1b2c0f786cc8cef2a6c5008677191e1f845be82ed05ce302461a8bc92c9a1fa23f0ca9b140219dc6478c990b6a0bb41738c09186a1cac44f8b128cef2a6c2da8a010cee2df43f08b7d186a204c171873d18122f241f3841d0fd119de64c85b514020dbc2058b13017619dc65682f118120f9c20d8bc9117f0e6c3fa48bd814629d245dc72f216522ce1159138915f1034a0948a587ee3542395c5910e5508363a09288800f0834003400b841a002a416c20d10591d3e106874e913f4c3c328c7870fa2194244dc3ef0f71170e39e86a50b86110c23586cc912f4d7c0d5489381ca09ba0f7c67100aa18241f38897050e49642f6867b04da18ec75c817b0e5e0d7a00dc01b03dd223e0b5816d189d222620881db0d060fac1438e1d27da3a7469c80e5046e047474142c3891654442bf8437058517f62fe80ed24c64c12442c6eb20d51dae1f687b88e4b440c8d745b58b6a28043928c8f110a1daa443c4932af9221664782e7186a468c1768c0890fb04748ab81ae8e4b1c94655487b8dd641da41fc59b107d21e62ac906290e3315c8508b1090df52e4151485d8b06328a392ca9b109a155462c86eb19461564392484da91e1fd60518c788b6b16d465547df87123a222dacb7d0fbe323c50087f50b6a1dae1798cac8b6b323c2ce8a9b109a302442b83d707ba0f642da8b1318b220840ec91450ed6340463c4857927631e4b268bc8909b0bb464745b587ba2c4c89a8c991cbe5a2c26c85b48feb1fd4500412b91b604ac09c9694908b154461747f5991e0b9c61a47df99561fd43ef484387d235123fac7f5153520fe2aa955e8fbf2a6c5008b7d0b3630d474891450fbd20ceab48b5e903f45a4156881f0616243a40dc6e91941204e5be8c3527c632b2406c46d099d1ffeacb88208feb2df43f0c7e10fd31ed463c47e1aa762f223efc8210dd2328a3edc6fb16bd1ee62c88efb03ea0124284c40f0a12029c8bb45e5849617923dbc407073634c23d5ca5b23b91e862c78cea8f2f0e54081477b86060e6496a476b850e10348ab941b1d3a34e412c824a8ecb1cf41a640a38e16028a269cd1b1a8510b62c684051a2e348cb67442b87864b321d6c5410c3d08363b283ad0ed6161c216842b2ade208c43092d9294a229444f84d3080a100c4478797041a226a269c765075a1dac2c3842d085607442cd90012ade208c96c84d311491d963b5859b075a161c216842b03a2155480044d38a82134a3a8c5af02264b9a3a6c763229112ee1fb84ba875b0eb43b546d18b5a07642458e410afe12d4278826089ff102c2d687a1171d0eb627f83ac8c3f5554712451d81a2038c01444ff8a9e2542269c86108531cdc39c86f30d26187a213c11909a50ec60bc8260875b1d344ad83b1075a1dac2cd842711ca1eac3bd4427884e10a43db816312a21d9428e43ad8ed6166c1d88941115e13fc4a58585075913fe2cd89510b261b4427f43ad872a0eb227fc427085a13fa11ac2350f861d423dbc5ad084e10a45c7840b2d72029c8eb8347009a411c29590428cf30f64372867908291eae2c189508f430f4c8eb4797834a223a3bdc42d0856074c2ce9000889313c40ce8177271d0ec622488cd0ef60ec23bec11527890ec622488cd0b3610b421583b10e9a232422488cd1166559cab488c28ef7160c463477392921d8e085810500511476213842d0856160c28e44ff8b061d8c27f47718216558a1d8c1d320010eb6216842b0b6e0ec441083ad0f711db6207879e876310b42158103076240023a6c74d12a11d4e37c87528e9b1d343b5c44912c11d363b585830e991dae21384290ecb370c6db84651b611d8e40491fa8e9705bc3a54757a7960c7a3a9c3930e511d464318d2a8e9b10b4214842b0b3e)) (q (ReplayFast.packedGroup 6 0xfac15a431d8526405c156831d0a3122261a1826e8d0b22243428541003a04ac104895512cd1a164448541003a04ac10489670d0a559c07a892492ab559c49280f51c81088e18882930456405c111870d0bf6414c2389084911304ac4b146378082492a219c6430c6e11fa1f9c2f305ce2e62095c5b112ca04ac1f986830e86584a1f9c95508662222095c5b112aa4e144b288890b0e04ac1ee81fb0e8e37748ab8b7913e60bcc1f98b6093e71f543fb96928867161c095843310461e1c54b44338b0e04ac2198b7292cb2554444858702560f740fd83eb12ca0b9c5a183f3167a2c6c1818399045637bc19c86e102c644cc3c487871016208c706855f8abe391a4aac9552346255444489652ace16c43a1858707f227cc34195410d9e1a4c52d96cf01663ba423a84b694b71e148a0884a93e70f74173858714b6136460089f294b70fcc60949659112161c3e887872d9e1f543fb81391e2d25568cd888907ba559c1fc895510561f5c20a82f305ce0e2c60c49559112161c4aa8d1e928313746544889803a22245a689411042259452d8add8d4a542a52dca5b15bd25962d8914112ca1d1c15c950b1c821164168906113a640b2444cb4d03f6007456e888916752d7e2a0842892cb259458b4b4d8b6200743a1906f09b22c1a56ec01d23362b7259dc2e715bd2b7617982e715b9296e41091451b822ada4b2c77915bd250600e9693161d08a62a7810283f707ec00e82291282542c3528e4101ea16c4b6886eb0e86424c4d089652cfe296c49249658dd616c43a19093127a26824a0c5b10e8624aa49ec54108b25a742ce83f70c5a392a495d5670fd70e84063904084531bacb699093243e5b4c375801d0fd6424c4d0829308b2418483784d91256153c83d894102fe1f9c1148fa692575b645b7893d18a91fae00e892b0fd6208c4b2492bada61bac59d81fb234624aa59dc9a121252b2e0bf89f91f4d24ae00e96d92ace24aa54bd30f16e528cea1d844b0d024d841588e57152d0c3e22c85ab061e08c408c91e2924f45148a08cfd25e254923f5c787132a27f4b0889e287630edc9e5434383ba573a0fdc01d0b6205fc0fd89f90e8e3e9a0fdc459003a05fc2d88507076215043a38abd1f4e41841a2956712821f9c3f5919106862b2c788805d124e28cc72080f520de5b440fd84dd17012b2e239847720a64214837803d09b247b2519c5b107621d1c00e829302fe3e9c22c906112821f9c11493c89283141c22784510c5e019c5194229a32246f46ce822920a650ec80b43b188b216c456595671282542c349874720f65a741d892d0964728bc2a88b76928300742d88acb2ace5b643a3907b2d065a744a084d909ba32542a88a8a959716c455ec3a1018e4dd254bd391099927e64fc899112fa05ac4ee495b88fe11ec306844a84bb0a2c159407f80fe256c12e85d5089529c6840901320ba50dc7864a61a43e40f2368c5930da1013e15982b1009e2dd24dcc59d1741031e06389b892ab0bcc173895494b70b9c5a549d19342447a063c0c713a1291e0d3819f005128ce001852d1fb927461ca839114c126e60638a71072630ea4d0d279189125ee26e84d9190125a61c68ba8927315544bd48f987f22084938882a8763061c49c401d803a0ec40ec913511f1247e2b293ee91f316c43a196d712ce4e14342915711f11a16b6b896719ea5a342cd85b7135220848a091450d0a1bcc22c93372a4a061c48f4967ad1a55a44f54965ad2627f21d8c459076124962cd85b71042451467e89a887630ec42d88743003a24924b1c5b10e862496b46907a876316c43a1801d076223e63758496876303d42a0801d226a5b5c1d8896301c2033c2d8874307de141c47c81f5124a15942b195c092c700740c384bf12c92496342892512c523e61e982f920c23f7403580751e2240b431992331bfa1fbc8208767066223e480b43b187621bac2d88743003a125e90f909287630fbc0f8801d226a5b5c2a080f5092e15942b183b112c61bcc29f818712cb07ec4d449638b3616dc41094bb080a30a44d043b182ee0ec24b0c30306fd1a1661491f113a119f6342867d02f5257e2c189fc92bb5a9cab48c1092b701fca4e847c92ab153c61844c98806132225fc0cf12a90a66278830d129a15fc29f84bf053125662ba946692ab038411849538ace02c24a5c2871295254690c8950925724ac53785552ad230fa30fd29d0c3d2546ae4853f0a821bcc614494d907a14fa4a5c3ef1e6924f61fc859b07b20e440818acb0a82061c49e49418b56166cb7c96950b72208434980f51aa615d4712493d88b224e2468c0cf11a12286352964a803b007489a894112965a2ca4b84050b3a16c449e967f0b6e20a48e8967b01ea20843798693030e4d1494e88a0927b0fbc2a0893d0aca125c0fa84590c320f4c49c494ba26a25242c1858518962a1cb1c87b505ce1f3c63491ad184d25262d584050b3a16c4498893d0b6e20a4b3d88210de6061c6a9929d0a7d24f62a084591279250600e8405226a5a0cb53893f90524744b3d88730de61a4c0c380f52bf924f62d595c9251a14d248fc693268922862d5859d1aa622842b284f108c6247a49cc53b0de6352c07a939292630fbc2b284f1092e07d40708180803b007489a893912625a74aed956905e60b9c5b18b8116564e1c5a5493b8102) (q (ReplayFast.packedGroup 6 0x7ee10e801d07ce01d420e81fb2a161164a3687bb27ba1fa42939173000640b47ee881920c1087672081fb80ea00741f38421080e102c1f88423051607ec84793bd205a0afcb2080f528923c4409d821d13722c6a0fdc01d00ea0f9c210840b080e0a2cae9835b2d160a64499878f03f50d1e333863513fd0a2e2f28075003a0f9c145834700d6027c9db96d4868f01d400e89010846007403a85e509862d3414584c70b561a4c1f385b107460d1c350842107860fc4205968b0b2a4efc32a82af052e561419984ef263a467c2a086f31682474a2cac47d0d9e1a04125844b0e5e13bcb6a857f2ca616521a3c5e5098e01d400e917d025649a423e854108965b5402696532db22accb21428b8bca131c2d58075003a0f9c20e828b00d6026c1a386a10cb61b3c12584ef16e251fc0d48b990a7e15044a44b71881617da1a3c42303aa01ac1f394732ca60d1a145c01d00ea108c2f2801d07ce01d420e946d098e2a2c31a82730516196c3544a8b88fa50ec13e428b851647da498c4071175179603a964086b7137426c8c7d15161ed45b8430b88b214fa14ac2570616165c1ea4075803a01d4204828707ce16c49b6919b12622ddc8c18d3901ca2e841ea8295061209bc1ad429588122ddc69c82871742398c1f383d5052a11642f24ba196ee460c072828708120774a6b885a96ef1a0c39f493180ea466c00e85b1169a1cfc382c6a51262046c92c45e58b56179409091a70a7e1b6c8b987050bd92d3602a85cf145b19c469d493188b216ac204828707ce1a9492a946724b217b4264857502420f5418591a70e0a1b6c4a645e58b5649645c586a72cba4b8c29f430b861609642f24705a34e569c29f463784ae2e2a194c6e516f10c8e5188b5916f20e4c0b786e506450c8616f82ac853315542a7969d0cee295a124c563255904ae23f847b0c1a480a03ac12b049201d41a7829900d6343cb2f82b10d861a0c5a68930853300741a7812b049201d41f385b1145a5acc3ba926500e60c845a68298864311642d586832a161a7436286a108fa0ca419084ef0e0a0e8a03ac5ab2a56559c03a424988b216ac095801d1c8218742679219171e1a4c1a786ab2baa477c7758637272e22b4af8853f0a825a2ca4288e50de601bca478c8b04922d0626c91d123e210145a04b4d89b22ef23bac40b2ace0e8c20d40759242428c03a92768d6b17648bc42cb8d6a41a214cc21d173619dc595412b803a0f9c165841b08160f0c2d58459069e196c095947f169a0da436192768257007422c85ab07ce106c203840b078e0f1472091df1dd618742668637012a04ac24981f511a2176419b91a52d161bac14c8ba1129104f62dd877502792ace26e84d92ad231aa519d46d04fd2526b4586f317461364ab491f1182504ae267930902560a5a337c5ab099e4864955853e8c3b11649ad44ad88f611fc02686590895018e0cf8062861f09f4b5a91a8859700742d8830f069e196c20b83e70c3a25242fb82cb012a09c451942cb88b216ac32d96b30cde499437680751a721b2413e84c30d3a1a84a1d8329095a13bc165494981365acc026866e8c3b007418784590b560e741a786eb0cb60f9c2a08b8f23be3bac72084cf099a426c9ad8095013609c423986372d161b0c2bd81f511a2187493382990de625248f88b4a9467499491082ac9263407c5bb90688c6f16ac72084cd09264cba1a3c2710c6e0ac2187c01d069e0c3c20b85ab003a0f9c32d834708b211fc23c8095013628cc34194731c8124a69498017156517de2d591d7033a09821a3c3e70b5a2e3c8eb819d0bee2e3cb5980a7068e013498e45f7813609c44948231014e0ab2187c01d073a24c4187834e849341ac832901f1eea17dc124430f8cb60e741cd84591c6611fc04d830f24ce2e649ad9396974747c4499c93314bd2e864a4969c97334f747194b7788b24df482a4a1b943615445864b6fac360aca559cab3035119f6397867d1a7125ee77a8f1d12f6436a5a6c07500d609fa0d8c1b11dda3c040e18f049677175484b453d88120a1c1f391830bd214f43434a9794b6441c35a910e94b71ac435d91088a7708c429d49f383ba46d24bdc1c11f5525962c28a8c92c74664a9594e304b654c49da49338b7620848a28b4b0b3a477460d478f8b3a1e3c6e049259f663c8c0d98ff08caf51fcb6a81808bd30acc30a82ac84bb149c354867d04b90a562bb829507a913262bd946686430f9c20d827f07864f3c15742098052234405841fbad1618045c0412b8cae4ff2010c2ff02d60c8200ec12b13ea07ecb69812b003a1a94aa0906f09b2320a00ec12b003a0084b6882090b3613242db88212282542c349952523a2100c59f44c982565a0a104c01d00425b4409595672a161a4cb4184c923a10086095801d2db2082449984d918fe30740108b6484130074b6c96d30256559c83784d918fe17a462f41fb825624944b189ef0a9e04ac00e82092da607ec2d893851bba55a48ab89e492c75b4c095895592aa41ba492c12b124a27d24aac4dd19252496b69812b12aa258c00e96d1124a542c26e86931856308a4b1d06f09ba153c6434955ada604ac4bd906e924b5b44649860118491ec623c804708fd04aeb6981fb0d0a377c6ee9157003a04ac10489668a331aac18882930456196c17b9017210a1ec42fd8e7c856b) (ReplayFast.packedGroup 6 0x135622c808c80ff0b1403f8bb309aa257420585ad171e04148eb823101323c0c0a5804914be07047cc4635aace2d2a26acb77291e2e6203fc58500fe15042cd84030b720afe545882080ff16ec4109141058a1aac09385850b36100c26a87390d2618d44ac82bf233201fc04e865b02965bac12086c892b30afc559807e8c6b166c2dd88212282100c39c8693080e2ee43db8d31057e256431a4bb9aace2ecca478b4c976716145d1c59d174316e4396c72d10412e662c28ce70bb62cf25bbc5bb104a1e045a5840b0b5a529c8eb819d030e2884698834b14be0e048a996b894432ddc56f46b995462cbc35c8a2096ef297c6598c0e96eb106c1dc92cc857f41a415f901e969b28c459bcb5919662ada339c673149d26063398b38922b1504b4e8619080a18b226ac4031cc22452046d141228a16ac26a93371a5615d4046495d8aaa288a495cb371a7e2ad248ad115057e0b0436690bb1f0e196c927468589ae13644c046158a9e295a162c615058a2a342aa8b732d16347c4bc8c2c8c2b0b144ae86150b621d0c4958a8d0d0a0b144ae88a707f20e5420a89152b7e0b8460149158faa1fdc3e791410b362d7c68f48a787b6300a3c7c1b5114d18561628b0712ba22c41628a8c84132dd410441758c2a05d2293c58712290b1624a82c487971e3c09383ca80eb149c03a4a5b8d7a296a010c3e1004107be39e81ee9693150c71d474b8aa61d2a2fdc5fb044d1c2628387088073099c01c4b41803a170a58dc06b1a1d29ee1438cbe92a309ac6dd491b881a246a190d36d050e102474683e7064124f64588aac858b0b144a88a7b12ba16142d88743127a0fe42c285f70d26574c5954ab3813a0362162c95d058a254453d84d7156616142aa893f17012ace1fa83f71691254653d82c509b225744a88585003a0fe4b3c859b0f2d25462c2895094f725742c28a7b127a28c2545d141085124f61fc893d127d29ee2c282c509b225744c1895188b20fe42d5811325be13344a88693092608c48e880990a8211ec0268144938f00744e34a7187b61e5a526c3dd160d1e5e2aa8796945b161c1ee810293ff0e3c1ec8102875b16744308791104634aca92933719fa16dc3798693030e03d41d6496789b227d24aecc832d4e25742cd96830b6e20845b6872d880a1cb24aec2c509b25a9c4ae81132ace259a4aed6832d4e33d496f8693185625724e7c555127d1cb622c85ab228a45040ff81fd01ea061c96f92190d26507429f45f78aaa4742162c72d139e0b14adf8b4b2d2a03d42fb96f8939f1cb461247e387ba44cc0da89128e5b273c162872d2bb615542ee87e28e5b1cb41fa89cf058a166c2dc88210bba16c43a1859b0b7220ac3eb8899104245045ac8395294a2d8c595839921a11cb6b53859b0b7220842ee89fe88730f7c1c986e502de1d2c394872d064a073401f84390c4614924ffc2c516d9273e4b282c5146216742dc89798bba2082467ca7b23ba317a0c4c59d0b0a16e4411878710424514467958b01820ea44dc81fd0312001a382c19d03460d2a162c2c50e0a00744bc89d713970bb45ee4979858a1c1400e89cb129b0b844e64705858a044c67a87052b7e0fe460d8a5f0712166c2dc882b0fae21044a6820715bd1c16b4582c5022616c43a18f8705825be2162cc252d4e0b14ab3870513ca23f44bc42c5ad4e16c40898cf50e86100c8e986931f0e133c8cc82c52175272eab3870493770b845264963a94a254e9a78af0929b2264607492b840e24aa3b9c16d1885165611891d6840f16b4224859501aa03243b18231040d16562d68449129a1dcc11887630b2925361f6817903e124ceaea87b091fb15542edc59b0bb51c1600e8705126623f42c282e31822177c529494981ea4b7a47ec70518be23f453d4933948a2fa45fa85551dbd1c1600e87048f1f1e3c61182f117a91e3e17582e317f51c161fc82ed05ce2f5c5e986fb0b0a33422cad1490786254c6d143cb85e6272c1768bda80eb49a41e5401d803a01d42ca94d4852b0a1c14a4595869e01d456e801d069e01d41f891a30e090fc602a8a2d1d190f168cc85952b910d6e4d481fb93061ed44f5407580ea0074b4681fb063e102c1f883c50b62257c8e8882920f61a4c379835a8bef1a4c96f41fb83f601d44de435b8b564a7493b84c928ce4b7c92a807305f715d44a641fb803a0d6c1f381fb073a08ac89e948f0786478415785e10d8e56220fdc07506b60074b46895f0bee166c2db882122821aac20982930dd6206490f878f05f61bdc3d9865b03f620d4840932907f6413ca1d901290334744a92840313351fa66b991168f1f47c44eb45f7803a102c1ad86ab00ea0f9c2d8878f253a196c2fb913d08361bac1358265243e29c22fbc01d081644f45c786eb0bee07ec04d8a8a8f1f007420580752d1a44f4375921f20ed01fe490952b1cde096c006807900fd18d64b185ab12424d041b1853e86b70d6c03a89b70b0626ec4d690ab0bcb1a54615435b803a0d3c1ad807519962b2a1adc01d07ce0d3c20e965300ea0d6a2cad19924b90d6e4af968d0b3616dcab489a9104217744e7429987ce53f20fdd13500ea27e40bf81fa85172814a9389a883f7487c7d14075803a01d4a6a81fa843b34141438265049e46fc70c88d1163e092a0fdc1fb00ea007414587bb28920872145c0752c75)))) (q (q (ReplayFast.packedGroup 6 0x4e6a07fc1cd01020512011c0ff0b0a008a10fc3ef01b645a42f1868681ff03fc10f841511f9178e1f7828701b617a2293c2870bc503fe293821f082a03fc03f882b0fae20848a083f91132248c08a85ab0d4a543c9b1954b09260cda10fc21f082a1614b4e8d1e8c3f27cc0c0452d881a07641f7828701b645a42f488bb049608dc95c421f8a4e208c3de841501fe01fc2c2821f0647166c1fc8a711671087e20681d907de0a1c06d85e322d2087c042890f22ae0bf41914527882a14b45b644a3820e04340144439881a07641f7828701b6207c8ce4295810a0a5220ac59d0b0a1f9417bc8210b620bda18ec39302de10e40c681c885ef450469586f32a4a1a4c8a29337030e33f407a861f011907e68a08d2b0de654943499145266e061c67e80f511ba1034acb8257049a504cab683a707760be4031834b03f215942b1891f0a7e11b40a2410187ba040429389130f0a06f470b42f58b3a2084411882b228a1e1c3eb91dd18ce44c43f18af6820344cc1ee85270386244a07fc56d0a5a03fc08082f511522562080c0ff0ada14b408082f585ea06d62cd81b485eb208c3c3818996660e5420a410180fe03fc29685b10ada049c3a38959104245148a0810110561f5c411878705721ffc1c0839903122afc48983db1571062669f884117f624345fb84d70311040648485ec81ff14b42b6807f12a603fc2d88747157a5a7483d810104470e9479790408203049c15c82230f321dbc08081151f0506d62c2894881ff0a1c2d881270b0a0ae43a38abd12b2208441191450fe203fc1d281b5208103fe1f58311052616141159161055e02cc338831d0f321e743b787b305ee0bd426b91312d2a128c0c6848701fd06d6410914519fa551c0da49598b3a16143f2495380fe14b42d893850ada1d1c6ee91570bda0a1c46c49499a862c8c2db493980fe04542d5950f028e052424989389153208c3c385550f6a254c1ca88a8836b2084411914522861e1c99b81b503ca0e5457845198e861462454c59d0b0a4e742db882310561e1c3eb895310825aa41ed8acc8a330ae428c44158aaa166c2c285b7104620ac3c387d716660fe420a88a907b62a8a484c24d11b917b61d384fb208114b62b6807f081214b41a79196858b0a1c162456d931201fa10ec28712060b142048d31232e0fa42b6821d0d8617b2481c0db06411fb62ce87ec8a5b01fc4ac852d156e240c47ec585170223f45b149038b3625742e9cd2f16b114b6481895900fe10242e9852d104245048a288dd0592252467e490392b201fc2ce8409024e161415c852d1042208c8a2914128261e1c8ee93371a560a1c6f88d3f030e1bcc481842f17e2242426b818917d9240e0938be51206135c0c48be08a5b16742c2852d0b6d174e2ce8585080a504c4108d430ba5262608a86a525bd25761cb95f492b301fc48a893f88120454352956d1277051c0a48939808203c248ac409050e550a47ec4d711f9238e20585ad23ae0674a5395a907d2081c3b1834b0eea025c0a5481988320f523f6c5511a150b161f480db0bc65364b5c407f80fe30b4b45807f151a155403f82c525322dccab3956918d90b1603f82c513f519de374918d09650bee4e38939131e166c2db88230f0e0bea32bca8b0f09176e41f8aac898b069421742fb896627da162c07f185a0b1403f968b19ce0bec5b9444f96a234bc55642fb951a100c4e7407f889e01fc26c89d7089e01fc26c8585130611642d584030aaa17dc8f8893f2ad21a4c37989a905f627aa227c44f0bb60b12227c2c5089e339c2d584030526161426281d907d2195cb4e84592ad247445b18693080e523caa584c924aa44b49cb81f711c62eea32bcce7080618d6296893e889f01fc26c8585089e00744df8971080616ac22c801d0aaa17dc8f8893f2ad21a4c379899913860bee26492df28ce49540ed81a505f5113e162844f0bb7339c2c285db080a273c52f45db92ba55a431a8b3c8ba7286c49f444f858a16142018ce7098a113c52789cf1671113e6c58567089d1316262852d8b362452262c59b0b6e208c3c39569098a2d8c55b8a312142523c5ac44c5880624fa227c59b122a0afe8e880d98d26519a03fc0d9057e113c03f82f1187101fe15f807f13ad113e15f807f003a2f7215fc07f01b20afa1adc5550a9e292215fc01d0b0a180450282e31819036603f801d01b2275c2cd82c50b0a16e44108bdd2aba4504a528c1b15be1edc5cd40d980fe03641ad968d0b36100c15f84c486b7418c06cc2c50b561aac03f801d0a0e16c42a080d908160d6c1f495a91d664a748eb85670a5a41bca33905500061b14361862f089e419483387ed0bea51921adc01d06b616ec41187870b0a47c437985d30bb6553ca2b45d3834a10bc1718ad30ba62f9a2edc5852ad22fca1adc5bb10461e1c00e8585130647c437985db13d60694217835b1a7e26521adc9891966270209ec5db1661036609e82c507d216ac03f801d0b624a7483792011d66490c92a96b90d86195c00d847301b104f62a082c500fe00742c280ef06b619dc5a6840323a6523c40c89591eaa24ec09e4959817a5ba240cc69301ea409c8cc84ce86b701fc2dd88230f0e20848a082c5003a16144c28819011a1a4c1ad8821228a33f44ac8921204d2566203839b16e918562aa861480ff01fc2d8873f20dd) (q (ReplayFast.packedGroup 6 0x31943bc831da336304216ac2fb03b601fc2c280230b360c746468afd09ae134c2dc860117f2208c6108787082204444f38e59050e37c42b882d510fa311218ecce705f7008c2cd807f0b0a0bec17a8b6d0b0a0bd42a585b7104245046938b630b0a152c2db88230f0e0bd41b584d706390dae55a8df1291e2d5a17dc59b0b0a0dac17d8c8d16d2134c26b8d430c022fe44108c21228a46b48ee8c6086d7166c1b585550b0a20cc2c285b710424504202939d10e6549463b8af301ea1a4c26b860109a6305492c8bee86d715542cd85850b6e2084411878716fa45048a284070b624cdc69581870de610bc43884d70ef22884a0983bb1a890c762a585850b6620848a08d2705ea2d8ca478b36843b396443f845507760d8c91c41b58126051203fc1b52336008c03f81b5043a323c2c2841e843b087408889e71cb2158c9cb918702aa0d2c0368148843b16142cd821d0a9616dc41091410b0a349c17a8b630b0a0bd43db8b2a843b166c1b58823104a1ef440487810eb21fd42aa821d0d56049ca478c0916fa316418e8ca2836b16c401181b50aaa07e63a18d12836b008c67381f90b0a166c2a585b71042450417a81b4889f1c2c04741f98b3607e41b5c5850b6223842db413d821e04f20fcc821186a17745be407f804601fc5808ce70b0a2c4c17a8ab680ff01fc01181f906d616142cd85550b6e208c3c38d3f1be220848a081110822076c22784e312c61fe4349954d1709138eb0e919c889f31145fc95691c3a0fac143919d18c222ec11b436b99ce07e603f85850046166c0fc85550b6e208441187871a7e15542c2836b083f0bd45b6436b96d22fe4ab488ae83f307e467c88230f0e34fc2c282f5122a2ce20fcc0230b36161448a85550b6e208c3c381f885f72bf455582f5880a39b203fc02300fe1c2c2c282f50aaa55a40478ce718c10bd62cd85850aaa55a42db8821228231e4add9431167907e669f8c0880ff008c03f858503f2100c6738c2483f3166c2aa85b710424504a6e8ce7191d01fe2c2802300fe07e45588aa50a9a0ace37c91f083f310147368b1280ff008c2cd858500fe1f94410914116fa06d6a188b4a80ff16142028e6d0aaa34bc414967b0de6061c62c842f191d008e0118a8d05ea01fc011801d056501fe03f8869004606d40fc421f87ee1f7a0fccc6d0f6a2dca0dac2f5036a008c0fc821f0567229cb448188843f0bdc2d8874900fe10340ec828707de036c29385e3043e0acc042929b0cce455c36b917b2c960dac1af8cd5111907e617a81b505ee008c03f852d114e0e540c496a92bb607e43e742f585ee008c64141b585ea06d401182fb131e00741768ace85f7008c0da82f500fe04048cd801d13460bb459a42f585ee06d400e802300fe27b45fa8af90b0e553c3c388232336107c5b2410187ba161c2ce83f7020216dc081878f2cf506d6b6c81b500fe044467a802305ee0bd44588b0685eb177c62f41b585ee008c17a840505ee06d42d887470b3601fc01196d9083e208441582fb228a45043eb81ff03fa34ac39c80f5030e1bcc349916f0bda4fc41c08c8310822c1a20fc59d0fc90bee41587d71042451417b80230b3a233c5268395122506d60da893885eb24f45b241b580fe468cb6c859b0fca208417b85b10e86166c03f812700460bd428c81b50fd50bd62d887431bba4e142f6915705ea088a17bc41f00fe466c03f82f7081216c4409859b00460bec22780231606160c31a444f8b0e18d217dcaad089e161ca47868685ef008c546807f23360bdc01182fb0b061a1217dc0230c6a1a1a17bd68b0ada166c17b855509c616da17bc07f2af25b6403f80230d720bdc00e82fb1806176c31ac4050c691ae6b6c86870f6a31b2343c5df16b90bdeb6c893f0b360bdc7224685abb61ed463444e39042008c03f89fb0f322dca20fc02315190bde2cd895d036b46b422741a7870a2332011c07f2336008a0cfc39b09c506262cd83f90f2d023604e814a8047008c0468a30827b024c0a4408d811a008c09e8685176504f62ce872d0b3a161403f85b70a82045430c408d8ada008c2ce8585174213644c14023811a008c4ac81b4804704f417b8023003a067a09ec1890d0e0bc403f8023003a0234411878705ee06240d383e909b216142d8813d16320e6c39f841e8d0f01fc011801d011a208c3c382f70312069c2c28b232ad22d843db8b28834f136449581a727ca0bc435c41a7963234fc550418985ee008c4d4408d80461a1c011801d011a06240cfc9a916da0bb459c4189831201fc04688250f0220848a0819e827b554c09e419f8b0a5a74642859b08121e741cb83031656138c126891b262a067c0d386f30052353414696148f3b166c5ac8b2b07260e6c12684e3030e072c04095b6811b20ac3eb882122824514011801d0b0a01fc2ce91dd011a1e7426c8405266e33f4a928d2b0f66061c07a86930de645bc26c85b10e86259c2f6967927e20e04b5447e3881a48c23d9c9c314e227923cec5b1110e02360c4802307d201fc2048821228a450400e85b1266e34aca0981870de60a34046929d123e3b3a3ccd141228a33f407a88dd07d254ec12b948b1dd51dbe94e808c8313008c0c486878b3616142db85b909b25a320c4c023003a208c3c382f7130a062426c85852d3a2d34a478c848bd304b43cb4415822a) (ReplayFast.packedGroup 6 0x232e8a084308893008c93684490046098472048af9a4e526c664473b8b062a5217ec6932a150b062d18401050a0f7c69f8785228a45043e2933719fa0bf40c383790de60b0439d48ab81ba051a276c40f09d922a67cd8f8b03763bb2453c07b0355226604c80930051223e1aa90e88c031804a4d93fa911b21b472e48878cb6241c23e46018b3e180243ec4050df2371a43cd5b91081210e1708b968f57103c3b882050f56051a40fc55311b51ffe08a96c88f57066c1a44169a3ba1eacb3087910e2a05a23e1c54d11c105a63de8020801705a400547b3872a235a3c6c58d047d19be37c94b1286112b63858c75000510ae256814a8283085c0a043c9879210aa0f5c1eb0f1a2412144c28929e1085627585450dcd084e10982150f89165622c9255128d03262c885a919d239740899675076e368c0fa80d501920554118940117fd0e0e2ab8478830b06144dd8a82830b0ba41728a44826316b42ca40b787062a7405b81850261177653c8703153514f639e87ba830b1cf43dd8a310e7a172418f8407152a29e40c28557153504c605b8a9d07062a3439e8131299619ba216c39b239504c629e84050b461cf42e4928901f61a4c09880f507574e340ff4131826205221abc6f914950b6637c8a9a81f71b342359254816f0e0c21680b701f62a12121d1b7146903ee8d18a310d4a03ec3d98a7881f7168c1fb86fb0716352ca8280f510c6219c16c87c30fae090c1d58356816f2a3454280b71086297a05bca9d085a28f405b83f929b6287451887eb0166035c68b850923fd02dea6d8a5f115628743ff8a6f07d608ac05b8381071629e4181833902c61bbc060c5dd0f0902de2c683f91a2e030405b884119c21f3c8a29141286203ea216ca9d0706207c2168a8490ab0eec1468ece885b293c21682ed130510b65468a85149e2154a5083f9143a28c469f80c31a6610b43c283812b2e29e2438c3ed1c5e05dc1a581f68d3f13ac34f48558b221a9408a91e9099e11b40a4484385ce260a419c2e1149d207e5428a4f05c2297a409ce4d2a091ffe2c683f5072219b4b1c8d1719c21f3c06080b7228a450407d47f986060d02337c0ef0cde3d523f8c58d2d9d03ee99b8cfd1a56053c07d86fb00151fae08981468fbf155c98e47cb8d6e41fa294ca1314fa05cc5314383953a14a41c1466f8cde02f405d8a0a8cdf25ac06189708a532a7c2948a4f0cde0bc44c1466f953e19bc3ccc2e514bd19be20494a1146228f4a9d913d14f21f2c5374529953e14a44c1866f1462466c1758a5e8cdf2a344c183e727c6297c20482872836504c3c2936d0cde29bca90894f143a3c4ca5488d113e62a5437586e51ba919be9f28a3c8a5314a429ecce7146114a654694db143a163454f853d14be1a54a9392d110c221940c387870f2a33f407a81470166230c537948f14f250e437d8a9b000657c4294866e8a7b536c50e8409050e506ca098785022a496429e8149152a1a9c059809d280a07ac4ae8a6e8ce7584454a438387062a7c54e8799151a536c34686730f811f36468878a8f831d04845438387062a7c5428a9d05e6260c1778a4f0f9a1f0451847cd85d2297c3d9d64d14790e0e3d98383153e2a1454e87c1a9420ba452f438387062a323d9ca9f0f332a141798982870728c43cc83828f3b2a6ca1c8a788f3329e454f8a85143a10b417480b30186297c52782870f1f458451e438394f22a1450e8a6f0b1a0e0c670817315291a163428df08e5b1cb4572816f16051cb60b5816d189515762a5859b07fe1c0c16a855d10511ae62c382f4863b5a2c18e42d59a4e064c16a431d8d7201fc011831d19311b5e431918b22b11ae635c802300fe326429388212282349c636807f19061edc5de46b9adb21ae403f80230dae0c7458246d791621ae6b6c807f0d721b5c641852710424504693943118da257461646d78a4e208c3c38b071be2313235cc02300fe3262343c0490f991a160b587c08c6b064c0c88b5a8c03064c38191588bc71a9442a45db82264d8a2c2d67518cd15be349856e8adb30241708c348a5b0ba41738a048a4f166471f43cb8796271228cc3992999138e1cc94ec89af0ba4568432f872e0cba269c9911a7e272222ac1930322267a21ac023083f16c4469436b911e2ba40b78b088123036c1cc822b22c2232c14482f90122094ca77419987920eec19e407f80fe008c2aa841303310c762a586f918510bee1ec818883f31d1c68941998b6207e203fc07f03310b5638194fe8333066401184d90b86152c2d888788333008c2e185850b36152c2db82f51352466c41091412862275a03fc07f0b0a008c2cd82d506d60bec20f84d70332152c2d9882122821de4693831c8333066426b859b0b0a16c43bc88650fee222c2d9441f98fa323469387030326218c8c59159190d0bee2cd858505f6135c20f854b05ea16cc5ad94871041107e5b4843518c10dae16a807f004659d42c282fb083e135c2cd858516d21014a6f8d430c0226e48e986f31042308407a8693228a4cdc0c3916f17610bee5b582f519190b5616a807f19ce166c01182fb06d6350c4109145089e135c2c286010b36008c2d88843182a47745a2436b8b0a31f41ff836b0a961c0c414436b8b0a2dec9d4939c85f716c4203881285ab0b5417d807f19ce152c2cc85850b6e20848a08d272cea))) (q (ReplayFast.packedGroup 6 0x3fc0a1884c90d715745b1484dab7621162da88c6907f0e5481a47a38f2a2194a18475b9a0e321a37ac5b111b5089618e8a9a83af075c112884c8adb54542e14225844a15b401181d72a2a03fc200862d00465b442d5859d0de912ce2ce96d10b6e208c3c3939d18e62fcc2598af68957122c2d5933d095611843aac21926a115b601180ff080216742d5856d12be18b437ac6970b6d15b600e859d12fe4514410856d1b220b8c603462d8a82008c2ce862d1c8115b600e968d05c60d6a112c1d70286089401195150cee28c42ef948f16c508960a1822514610eae9dd85d0844b050c07f80230aaa00741f289a91672166caaf8ab703b216d42ef91f118562d8c3798693080e0c0c3d193c5099247220ebc22503ae0eac03f8a9a875708940eb8c9885fb0c7454442258046075e1d582fd044a03fc37a856d0b8610044ab8ca3162638040eb8c090d06037c9b28bc88adb5a7c2b646f5991e0eae07f82fd08021674720950b01ea1a4c1d54697924e208233fc0a700510bf607f814316fa16d45b683f52d3a0bf48e846778b0e160c5574657863a2a6230ac31d145517de2c18ca88b6b160c5bc45b397fa2a14644867716011366200886a8753160c2f242f7863a29fa112c0ff07520bdc11284d905d216cc2a78ca88b67100458b858710d51366649968309b114b608484cc89b303fc58085870bc90ea60a180ff07522db2112c225025e0c7454c82e914fd0f2e2d5952c87530ba45c04225825e008a0ebc3f70b0e16742a78e472cfe28b4b3d882300be0e2c3c3800a816b387c96c40358b0e075a005c3e32db602d40f380350015051626e822481ff303c0a1814501fd0a8e9e695c710e50a1607a93c4828b297c5a587b5291e306a07fc143028a309407f8023050903fe6128a5f01fe0a8c5a540ff87da037466381630c2a2d2c2ce83951866160c6c8967f104a03d43c080fe8547040456f4285863a0a1452c41f985de28fa0a2c14303f2051400e85b10e86107a142d5bf1195051630a81450b624e143a1841f1bba59dc5c1865b0d9a1b3c612867f07f2122c72085ab052e03d427788730b0215fa0a2c145063a570c4b941f9879616c45a08285003a07e2142c5071089075e2c18ad8828b294c03f8c1c828705146738142828b05140a18c0f03ae0c7452f41d78b62075c2da8a5f0aba306c1428adf0b0e33e4469882307521e1cac58c32850b0a1415141d787ca00740a889d715be297c41f8bdc828705140a18c24828b075c673814502863122224c0bb01722f7a0ebc145089213645a081d714dd136600e85c309b213144ba44d98b32131489a8549286229944b2886509b25322262d135063911260a2844913c629bc2aa859b09132bbcaaf8be6889305145378143028a312418e833d8b5e0fa43ec84272b510c061ce833c85ef2d041e541e9889e170a0a2c143028a07a467388af063a04bc58041e9828a050c0f442bf871a561a0f4c1e9160216c43a18449083d07a61f281e9057e0bdc0a88a1c857f102c2e182bf1cbe0c044c189650816166ca18886310ca462c3fb85b309b22a1c2d793d70a350c06205886e857f170c201859b29ba218c8c585af23ae061c28d8a148567054417b41e988160c7443781e8850b102c1cb96ab2ac507a62d881d70b6a155418e840309165b4415f41d788062334b68852682a3164c9cb84ff03ed05160a2814302a20c740eb4151828a050c0a881d799ce2a120a8c1450806161c3a886930bed05160a2831d0046161c0a88a0112fa150c15941518b36008c0a88b411512292c26c955c828b05142e181518a92161c1594145828600740a2835b0b0e47c4ab486f317fa13145f94145892a0a141f185070b0e07442cd8403028a47448f895690b6e557c34b86f51042208c3e2878703d2079c05a81510eaa0c04244900103ae12cc4c141458b361504b4686572ac1050e0a281430a5a294418e875b018a2b523adc3dd0a5a05140a18a51063a10c61fc875b0d261d420a2c1430a5a0514218889e828b050c2c3814500460c7453488c78a920aca44fcc4d00fe29ba218c0c515dd05161fa8145028614b408985af25ce1a4c1ee85870eb64744533854314d10516487852c828714b40a1889f00460c7452c8a570b321be40a28430913f04bc56f88b114bd211644f854b1089227e52b854314b1050e0a1852c89af34fc52544358e16000c1abc6f9118d0516431918b2a1a39720a1c143113e050c0a284130b621d0c21a812f025a243426b4143882616c43a1835702865a2c18e802315360b642a491f08287037c34184b70d9e11d40a1435786ae0c744194357825e243c48a858705c25a04458835723e124561708ad2921f044c720489f863a18fe1748a9e89af0b8426b425d82161d8c1a4889e828b037c1f581130b5e4b9c93e863f04ba037c34184b708d20512457ca1d040e2a5454d96751cba29e42ee8187115d24362d7811307ea104c24584d10d2606143adc5870b364744af6884b03861d6a0a8c1d102a21f12296c90d0a5a275a486c52d13962d042a483f90df220a4484c5831865232e46592d8920f161c57749058b063152465c8cb104123f62a485c291b71d1c20f48d7808249ca469d2d9119b58ac410452d919a0b9c4698983063a5a7c29648d385ce2532467c7f712be4b62466c2e707ea26544c18e0113f9) (q (ReplayFast.packedGroup 6 0x150407a861914010a2e14588cf10c91e764f188c915dd12ce4f18c4d261e2bba213c5430965038e07184268f2f05640c0478f801629ba3bbd16500051dce0a789fc8deb1b9463946e7aa2a089216cca0705b228a2066c0cd12e91b7e3c388c28d7301b40d541f3a4fe52340f9469b98ce32243f68a848cdf14a43b9865982d605bc57d421d8622339c10e45e382221eaa10ec08d0a0e178a046c21d011a196402f82250cde545434d95bb169d1a6e10e808d0cb2017c1fc88d30b0656ec5a9466f843a023432c805f16b21ae45774659844a023417b46578dd615644e84599872619ba046c21d044a02342cc95150cae1a2a2ccc08d043a247411295bb0aba196455b414f8b321ba42c186e526762d52046c21d123a089404695152b76339c55b408d862208942d8814f01ba1d0c046468b8cda17b6add8b6c811b02342f646638cda56ec5b3414f843a2474283814f0806234c2c1866d15f5053e0a78ad68cb304443d58af6843b198c11286592a2a21342a488d325b255a4202882114f228c48a0961d0439198e11286592a2a21344638a5e8cb3002c537866d1509195e08888aa8c5b031411245e9943a0b6454a42258bd2008c11245e98bd2185618e828901690cb619692c28bd30c745188023063a59d414645e38b6259d43a383a1018e1be4aff45b38d7e42122bcd1e50619157e206952885a7151416945318726207a16ac59f05a90ace1f482b28a37167c28d42c592060b120a8c3e902a10f2e08783ca8513259405b41d78622075a03fc49500fd032e065828889a73a3c844435b86b648e2259c3e109650bf6b68859d05fa2c3a259c58302e60e2a247caa70d16267214dc48f05363d5a247cac3214d0d6e1dd835a87b705241e9814a8717167448d85b6870f55a4570435b822a52aa1a7cb79070e2d8a109c58307ee167410943338cc61a6c3bb8846864f166c1fc810286475494349853085fb553caaf8787075a23f2114c66d0b85084e1c88228829f0bf407f40bf9042451499b88230f0e161c1f186592db602fc0a7914503a6001e2028213000d0bf63368ada85ef4b2c0a142d9ac221e1c411854f0abe1b9a163c8212282349c53c42b58b0e100446942578b06301a003d337000e33f2111c2ed171906d66938c728203134c4fb400b80160c440eb85b1020225743a1895d270a399a080c0cd00160c440eb810111960a1c1f594c70046017c3ce8a30820306d42cd890f020106d6005831103ae033402f828701be1e3a080c0230202002c18881d7019a017c14388cb0c2a2a2417b8a750cae0e2c6a1882b0fae214c50b8cc514710406005831103ae033402f83eb050e247ca6382fc819b002c00e831103ae16c406693850202455c2d885591cbe3712080c00b121e2d02066c00b16820c440eb895d121d017e18e800b07d60c440eb82870b62017ca6386831682007415a9169227234e408087430199040670e8287081257d44ae811d05be0ccc193870b10b615e436f823680bf002c1f5831103ae0a1c2d8873f29aa017c5a09385019b243c6ee87e280bf017c2d8831103ae002c18e873f29aa0fac14380df1d1a0ab404287e3036a0404066848e836b39acb41939d18cd017e2d8831103ae232c005831d0e7e53541f5828700be2d049c28ddd0fc621aa02fc31103ae232c00594d507d60a1c06f8e8d22c20ab404287e30445002e005831d1196008c72f805e825b008c30a95db11a5002e00588cb2d3a0d6c72f40cd81624ec406e82f9021a06d2005c0cd1196002c02fc73b1462101416c88288017141c066873b11960c440eb8a310b3a16dc410914522824cdc67e8d2b030e03d437982c7150a002c9d8937705f2095c39d956914f1002e39d859d0b6e20848a2933719fa017c20288230f0e04b408188f90702565c00542c7819a232c518873b0622075c2ce85b7104245048a284092826237416482c72789002e5088a73113a002c52140cd8aaa0c8c3da80cd0622075c1a784b324da4ec40b1817707b6160c2f184d687b716741ca8e0b030e49b43da840510e620a43cb80f50de60f6c9bb802904ae2fca259c3232da210142ce85e8869f0c8c1a784b31cd64ec40bb926d080a0c440eb967b10e620a40c380f50de64ddc0148c6704af103412b896089670c8c2ce834f0b650c8e46585b5069e232c1918b6c86b71014316434f869e0d6ca47831103ae135c2c185510965135e3da8c728967167420485b7104245148a094132b7633f446e856d01ea0b249e2435ba91e0d6c1a7448f8f6a2bda1adc55509650d3e465948f16c616d42ef40cd819a008c37a948f019a0c7417ec023051b243c45e410780460bf426b8a16819b0d3c1ad831103ae24ac20f40b1851a041c24780cd016124f607994ec927350240a4492b822a3902491c45512ed22264448e4086b7247c491968d2d060bb41ad49238b62247c3a3831103ae0ae483d8923127224ac81649398b62247c3a3841f0622075c168950a92574a744e99060924716c448f87471c82107a48fc31103ae10241f2834f084122262d5848b1111246eb078822922b12bc0a3490f8a0e113a486cfa7037e3c4219dc2670675236e037809e8cb30f8c2c381e68ca7194c32c817a919b1ec4ad948cb8622466c0eb48af85f207c2426c5871439075e42681d701fe050c518897910df2d2454a484d83ae) (ReplayFast.packedGroup 6 0x42fc28183930a62189c52a8324818b03142d8874512a903160a28143004600d40d381d70b3600d44f289ef0aa2031437441a7828a1a6c5b641458286008c02f8035034e05120ebc869191d069e2d887472d06069c4348656834f596c500414596da008c02f831d2d0616c43a384050cae39ac1514143804623fc633814313ea008c18e85e30069050e0118663029e008a062c8250f0229dc0d3408d8d4a0232011c145028603140938035121e170c56e8022828b05140eb80c505da293a0ebca850f6e28f20a2c03501fe050e0eb878f153e051406284dd006a166c0a18a850812049c5278a7907be084c2e182b314621cec2dc83511041084e0a282c710dd05160a281d7953e0bcc0624145950a16c439f83e9083a28f20a1d135004616c439f841e825b466c512411fa33600d2081c39b2b9503fe1f781d901fd0366143840d117608dc06c40ff9c5a1a9406cc287081a22ec8bd8259052a092c15740c59306002c53786e70b361cec54283d907f20e44081854f152902362d593c5024203fa01ac035028603142cd8d2f01b2023456f40d9806a031418e833d011a050c48482fb1849031652f808d811a155406c808d006a0c7419e96d1018a049c20191d10d26047ca8585c2823f5b4446940d9811a03642cd803502865b443f2882310561e1c3eb90a11c622c0206cc08d0b3603640628127063a100c01a8143023e04b42db85270b860514349884b10ce1f5c7189682828b16bc0ed933f08c603fa096c08d063a047cb4f80c505c6095a08fc08d063a122c0628127006a047c2a0854b0b861b44a338e41096a116439886a90c7a046429d411f811a166c06c86e9018a03de4a085ba81b3166c201882122821ce43498035011a0c742d780c5024e076c06c92e7023e03fc07b85c281ff4cf42c9848b09920d0c230857f0a3a13bc3aa40f78806023401a814310561f5c7188e6b11a503664109141006a050c046882b0fae38c43bc8c92818b023418e84030b3600d40a1848b018a0cf467380f71402265485087852282036439c40f7806a02340628ce70ee6050a062c08d063a100c2cd80350286031407b87510d26212c430886510ce1e1c3fb87d721421ba47188afa81ef0234201859b006a03dc0a140c5811a0c74201859b006a050c06280f7ad1a27d44af89fe811b023401a85e9028502d63398a1c811b02340938035016a0acc2e18403067a0a2446940b5811a0b9c542408d806a18b44c14035806a023407f8a230b3602d46978aa4816b00d4046859b016a288c07f86e7167e38c43ea87f70dd22d0a050cab7123a2df2046c08d006a075c0508ab716b2166c850878710461ba45bc40a1811a00d405a81d716b21b9c201859b0b6a2db40968b78811b28c401ac08d01fe16740508d2f016a02340508909080a00d42ce822501ee2b6456d8551054503de07f86e7184a04b4619403581fe39b446a8583006a1b9c60f40a1811a02d40508a0d01fe295c213961114b213543c240a194ae03fc37380f714a5023605a80a1028a084c0eb82b5011a08942ce82fd18b2186462a42fd8b0e0f84850816b07161e1c1d68e5e856b023419942138b0e075c15a833305fa0eb43c38df118aa084c62e43338b0e2a6c54a8a6f2c6a0eb217ec58706d60bf4627821318ad0bf62c383e121420e2c3c285512282549c6504145814202d40a28225011a28742ce8b0f0c322c4a0a2c0a1143a2c3cb688213162d04b61ec892e8143167420080b5025a075c050814505fa0894b4f85ab124e1f3c1708e3117cd0bf605a808d044a075cb4f9285194621744978c58828b04b405082252d3e20ca050c08d0dce0514647859d044a16ac6448927014104b6373859d03ae04b417e863f06660ea462e81d70ef221943fb86e918a90ea6200859d044a0f641c795ed2b8e5a42199c59d05d225e440d42fd8dce05146498c891cd6084e2a885e4828b1b9c542412d825a051417a88d50322160c968869518a505161748a930b06150c26c412d8a0e16c4445812d05ea59cc2c1879510ca1d6a096ca83075229f207bc3d9042502d607b80b5169503de0eb80f7016a166c55b85d3146103de05a80f7025a170cb4e80b50b6a164c0a2840303b2474434984aa825b02d442240f7880604b205ac0f7016a10a42fb833305fa2f62199c40506662d022fbc5f70b861a5c01145f781fe109c56f4429816a03dcb68859d0802370494c879510ca17dcb6892990a0e397a07bc145016a10a430a8c33092a1aac07b85c30d2f167452f86198dd216ac34b4615828a02d420284290b2607642ce8dc10f2a219439c86930c2a170c255c48b0b561324b2b84aa8c2b1e8c6e045f796be170a214c0230c2a170a05ac0b5080a10a4500840512be5a34151442992be39b44c140b592be008c05a85c2866700d4469408fa61a023a0a2c14517020ccc0a285b50d5a2d2a199c59b028a269c4cd8df910ca1fdc4b686e9134907fe43294dc828b10a40a28c3881ef10142ce81d30b06150c275882910e64744800870101ee0cca0a2c42903fe05142e1859d121213745d04145828a07fa214c1ff27c617dc21481fe8a93077c0924429a53215046e0879510ca4f8c8a28821080216742a486190dd210a4650461988522a622a4cb490a962a4a145c549168107fe4eb828b12be28142ce84011bf221943ca81ff0bca))))) (q (q (q (ReplayFast.packedGroup 6 0x3bec08c83b70765003e0038257191e32448cd8c2526de15042c8800f001a0cdc62489a10b322a1212bc007192208a62c88946844b1824992421f902a322454281910a350876397873102f5086e10d8ab9017a2b0210dc0b901762e1a0b8c00706aa1bac0b8421389821482102c0330bf21aba0f1c5911c5d075e34994f8839b001c1708c368393001c58a41b5800e316a0d3c2170295067e1948b5883131694a7d418383061fa46b990dd0e3a44920c1c6e1100a35cc88c872321bd059e83b8167210105c678681351ea1059e38c8002829f001c6054145800e1bac4474143978a1b945d3412da0d604ec786411f800e280a08bc0070dd60d543a1909282231d04a8d4107800e2a02069c0070959033637c84052a3d008e3a48022818b489c41e40bf87f2204a05ac0070bd5028e0038ca68143001c65e408d800e3142041c0071981017e2cf805e80ff167c169405f85a627f201ac0071921008e00381e313e100763a9884f10a245043de83af0e6d002e08a832c800f002c00e803519ce008c01a807f003a08940038c4907ba10c201ac00716b2017c00e8225125600d202fc07f0b0e008c17a800718b1008e0038a6e803b166c00e80070046017c53785550911017e00389e2803b008c003805f003a00d44838b4114de227c17a855d0d062d6461f8d390141017e03f801d000e017c041808d063a028c46482ed05ee2cba051c0071891023653182ed1481020e03f8007019a22c44ec407f8046001c577405f803a001c011803518921e748d18b58803b166c003805f003a01fc4ee8c53087e0a2c5f0407f800e15442a18b4114da033421f8a40803b017c003802300fe020c08f817f0b62123c5a98b2f0f4e00742ac408380fe008c0bf805f0b0e166c2db8821000e0bd45a080832abe2f845f187a70b621dba041c007006a0ae405f89c080ff017c2c3859b000e00d453680cd09ba10fc1798a4114c632c4096405f800e008c573805f0aa2283a02fc00700462b9c576805f0046001c2c1803500fe2a9cb2d838680ff008c0038583131a13745d1405f800e008c507859b15ce160c4c68aed09ba16e4410914515d2009c08f8aa6800f001c2aa80230bd1001e03f85870b3616dc41187872c22428441083e103a2001c041805f006a02341ff82ff23a21f14349828310fe28a2046ca2710d20a3203fc05f0106001c0118035018a023403f88690ced01fe051807e811b00d401185df00ff2aa4434844f15e5001e041805f00465b440938007011a008c9ce82f500fe2bca046c127011a001e2ce81d3006a0ae42c383e1071616dc0b881671042208c00386de8107017c01a82b9024e166c04181d10b0e0f842db882110461e1c461961124c205c40b38007214228a410e8869151d001e8a280068107017c04180b4818b008c01a8a07043a21a450b40b5844a00d42f18023156d020e011805f01062c4cb68807e811b008c50e4083804656ec50e407f880a0a8c112405f80465b4402f859b0b6e208441191410f0e01fc0629611036901fe01196d128ae017e01196d10b3616dc411878700be428405a405f80462c3c03f8b4100465b44046859b0b6e20943ac8781104620243c388212282017c24a80b5132a020c580407f80465b44046807f161d02860ed840d050e0f9c8c183d501ca034c18481170c6e00a203fc50700465b442cd85b710461e1c41088112282451401a84eb016a2c0401380a100fe067c98c913e818b2d0401185870b6e208c3c390a124c258444fc955f1491020e0b7859b004600d41c985310dca1d2c0e481cd0e52188c0c38083275a067c1788ab8811b0fe41ec8023006a30a419391d10de60e041c7856f141101fe0118ac880bf008cb6c859b0b6e208c3c3805f063a008c5a0810680bf008cb6c859b0b6e20848a0811f063a008c97782d880470444011808d0dce01fc02f8905018a4a1c0c44111811a1b9c03f802300be312207bcc3f0f6e2e9a046c11f004601fc02f8b5901ee008c18e80352b76023207bc11100fe008c02f8c5d16b2315426e85510fe603dc62c411180fe008c02f89e280ff01fc011831d006a4b2c0a1407f80fe0f64011838f063a00d40a2859b2bda1a4c3be807f0b36008c1c783d92bda1a4c0a2841300be0c7401a85b10e8a050c2088111040a2f44661904102aa0eec4748183035d050e011859b00fe38c43ea87f70dd2050c5bc4145828601fc1ec8023071e0c7401a859b1c6257b43ea86930fee1ba40a28b790b5a4b120a2c22900fd050e01a80230b3a01fc1c783d912261f543fb86e90f9e450410f88d502860f646378323177d023604685c2828701fc2ce8023071e0f64af68693063a0fdc142969080ff00d40a18023063a023403f86e70b86113c03f80230dce170c3db814f178902360ec808c8287008c2aa80352336050c1a7814300fe0fa42d88b2b0e7e10720a1c14300fe008c18e81450ada03de2cd802309aa208437480f6828b00d447f82f50fe6160c26e8c712a762f0a0a1c035233601fc3738023063a00d40a1856d0b260ae42d8848b096a3904a85845911120b4439f8e2913a63a2a0a1c14f2b762692062c4c5004501fe01a8023063a031403f869b25962db203fc03500460c74062821b0d56166c02f807f0b6232245fe855102de1ba41ef8823104a1ef44048759176e09343a189a10dd6) (q (ReplayFast.packedGroup 6 0x103c48c832281fb154c0b786e5071e0fdc1ec85a32c7203f470187d10fa619e470d86f7031a1ef43ac8033064a14c43038524875f00d41b7c2e906510cf63c1967082231aac08842d589d60b52157c547055d0ce62cf86d72a090be6a4d851a843f155c10f42b3a97e07f2157c38f02de0c5203ac48b0b4e434c03a84d085471754af1427983b615220fbc58f2a2105464c08b72821b0774086815104dd054e0c8819316c104360a981dd077a076c251810d0f520024a7e8049069256d40b880b682a707741de81d903b610240a98127094604343d4802b0012106c024804d069202dc0b881f72b6a0e5c24241f780aa35b46b286bd02c905c66aa8cbb036636020a9c3bd0812106c0ee815307e2224c746415380aa19c40ec817102620034ad8823b02a505c61cb813103b60774ada83bd03b256c40fb81710b9e015433885d11d0907de0ed82b3054622e413c41718e7a52b2098c0090b2e0f3c1de80550ce204c20a9c5cf1a8e26aa0a8c0550ce20f3c1de800d0012165c098cd3b055e174208cc3cd010a0ce2056c36f015a047c4718118815b04645c780ad03e22dc2056c3e9023205440938b8f03ee3acc2b485ad0816529c1b787e1026213fc0b881d905f202b4975413182320fa41b7813101421dd2098c119171e05440fb81272d72498c026840b0b5a475c3f0833d026214acad08152867b102c08c85ad23ae2e3c0a8866524ea5ae2098c153067a196c08c83e902621dd219ec36f04ee0fa408c8151024e2e3c0fb8eb30aca16b4ab3827d23360f120a9c1532ca507de08c840b0b5a475c25f96b283e3010c02096b882a70dbc39f413186de028208ccce702325794740813103ee0fa419e85af0e6a0ebc0f8413187d2102c08c815319ce0dbc098811e83ef0464673840b07d224dc3ec93950eba475a0d0c54505e9054e0fb81530ac6529a08cc40b0f3e066c0d090bd0336068442b80b706de0464b5c88d1252a0f7a1fdd0391e1206fc7cf43df8ab206c41cb83ac823306840cd8857016e0dbc08c82f90759054e0f881f7238a054a1d7c40b2b5200548eb413181ce033c20580e1026202dc05083ad8ab21f0c199887a857b103c15e879e85a70b4c15a43a9816a045a169c39507260b4c1c880a106310e461ca81d681af183430986ce80af0fac1ea8d7b00ae035c1c3438b94b62a5c35b86bf22410e1e1dc946286d71bbc18e4369a7aa0fea1aac26b11b50d460f0962e800f001c585434f800e210a05bc007016d0d0e0038da88667001c1aa432d800e3842194c007186d0c9e00384e08647001c657431d800e326a18cc00713e10bfe00384e685fb001c27242fb800e30f217bc00718f50bd60038a9085c7001c65542d9800e29aa169c007188d0b1e0038a18856b001c54e42b3800e28ea153c00717490a960038b888547001c5934279800e2eb213bc007179909d60038aea84e3001c5e04257800e137a123c007194908b60038b7e843f168c32041678eee059a0ffcb010176320a075c3a709f600962428f92802f005cb2588a1049a0a4c15c8345045a07fc13b8271013a0ac499286110c26087c0128f472012407ca1e8627229e091a012c6bf140a03ac09c846d1e923d0c7a880251e79087e80690651e9632dc82441ff845a0934b258017114207fc1f3821f054e09cc3a090851e2241bc7aa902d211617d401686ae845b093412b822d013609e212bc24d002e592c45081ff077249bc1f783e7050e458412b822505621d0413a8007016e1bc414ac90d2081095e206824d07720ddc93783ef07ce0a1c8b0827f04f60274153822f0de21c3c3a0904120de42147aa909321163e9c35d81390632278210fc21f056103ae09c8f4b1e863cfc7a288df1e79008e78881b31f4d005e53d80a7002e07641f7802304ae022c06c4023881a005c1f7828703b2252c53d80a72c9609341a280eb0f6e1d0401182bd00e606ac18484c707aa3a2c95a8e28804709342068519000e005c3db80db01d6170c05b80230e561a2cb268b588047001c0118cc10cda277a145c74129521cfa075c007002e0fbc06d96210942330408f401794f604540038a7b002e0f9c1f582a5049a0a1413c88a1051602dc1c083d701660a5407587870fa2210214ac99505e62c5a145cb01248a01243a0866f13421bac7e14285814e04fc99740eba9ca12ca00bca7b014e592c143840d002e095c157808b009608dc0758b1f0945095e338868100aa036200bd64b14f609341438115014e005c57a9245265e0da4116821fa64a182413e41ff850e46048b441898aae06220ebc0071922075c14a894683af07fc64781d7191213ac2a08a8505aa16120ebcc8f000e095c6498c91050a2db410f88651a0e54940eb8c24850b001c542825719263244a508c2519121a54300858484af0a146448295191e095c5b696750bb6319c34986011509095e0038285052a323c64885a70ace543c6128c8904ae2c042008a8502da0a2a14ac0070aca324430e85571c664a2c07a8113030e1bcc1008b6c851732242c082898b4206442a38dc719e21c5c7014285800e32444a391e9191e15046448a8509d60b5463396750bd9095e0038c910b22003c4a381ff96da323c202821f03fd003e0038c9126de095c6478c8909d6003c2a0800719220a142848c6704ae323c16a8a84850b16a42c88da322ea) (ReplayFast.packedGroup 6 0x1226307918488c70a1c1f3840907a908d611a87090b8508d6a8d95150b22362c1a2870b015a06b439e868d031e1bec1c6823521123fac4a2839d06d1112678980b701ba112489a898305e2293a224d4cb153d05460a88b80884f3ab41d041f9830a07e21ffc5cb128d04d609a8ee0835311f426386cc817b06a405e43e3884e3c2a1a1c2c722ae13ea165c2cb06850dce35e86b721c507064928373036e070477e43bd8c8e18ec23e43bb8ca60a021b9cfb31f1a06ec7784325864a321a165c6bf05950d6e00d8c9d06b6419c35f907c86b71aec82490650d7a126464e4353a06e40c47b7832d20650d0e3e59064867320f40a44257acea22345ff400d801a004447981aa8003095c1a187fd00020dca164c3390142078419982c8867302840da42f58df2280216ccdf102d61dfa09ac13b026a3d62163c4632d6d0afe2cf86f90a9a547a066c5a1019900761c9854d0df2167c00e426b87fe09aa15bc7b9073e3c02157c0bf0b8509d636a80b684d70e3437d82bf2a3e21442ad959484633f0c7e287131f7d02f64c680bd15c906a622489da82e7091c79b411d87ea02da046c997136e26bc15789b2800f001c16382d902e60bd2003c007011a09d205fc59f0df20e5405f4087810e0ce48e696368163466c8d4408786720d8c03c826b12a2511405880870ae215cc2d69477234e46941d183a50baa09ac20483e5023a0f54a4185e12d6102c61b1807902ba06a419c826b288a17544a882b7239a1ec46df823106aa02c4225433986720d8c8cc919b03590ce68e6847f239a0d8c03c826b280250144a881ad2c16575c42c88a3294211e424483230d922454424432f87ca0cba02bc35318b9004e0098056863702b41164035806a0ad2041c08301a500d61ad831b045a0bdc01a808305c6064c381833901450d6e18d82f7045a339c05a81b511fe020c17140218dba008218dc7b505ed03de07b80b6858b1ffc14382c4812f025ca3043139f9a06cc7cb42c58016102408a893885071b9458742018bb2239a07bc17f036102aeab2930c80170a0c2048201058a106c1dd936d001603dca5080ab0de623645648b2b177a2e3469588610f0e528c5e242c5801603dc10094a101561bcc1cd80b715922cac5de83e102d61634695960f10c10a0e11d820083a711b493e400b8f6e0804a5081d300162caa0e9c2290401002e05586f31a56218c3ac8861080a074c055820103b20fa42048d3106ca0d6c14183810f6e0b14a47966701ee1bcc929800b062615043b4831b0e510c4e2048d3107021edc162820107d2523cb3380f701561bcc929800b0a820c4c394435b88120b5c498934c86a71b9465440f7a91e0d4c1a280f715dd0d4ea478353040252845ac4353a91e29bc05586f3291e0d4c695914107c60d6a1a9d48f06a60a1c5f3435381560ef41b28352877b523c10094a116b2523c537948f0812106c1dd83d728260d6e3c2958b18a9080613b839b049a02ac379840929fa4bcc1dd8187197e22dc07a820104590d4e2049500815702ac1cd8277294202ac1cd948f147a2cac5d3840506a62b24add8bc90aae251c2d294cf1aa61604b344353aa2a52a42c88bbd02c6251c0a18bc5100e2f2218cc5b320dd08ee08a925b21a611b49614045847649fc022814a859305fc37580071f4502ae1ad842305920c64206923907720ef41df837706f2093416880ab04ee051c1a4815d05c3163c24588f48157103491c83b906ee0b441f382e106a61cf42068377049a02ac1b4cbcf28de2ef2055c40d1a62523c2d38149028e24ec05584cd08da1bac2694353a47210341dc8377049a09da18cc40d101d0b26164936a85c31b0c3464265824e0ea2123c247038206dc76e42479e6206ec76d41a58cde196457141a398ba05ac123419d932a05b44fe414582763e620a0d2552511020e0ce81a3015a020c16981410e860ccc375814507420e9c1a281a51ffa1aac28384590cb643e4893806706a618941b490bf04ca42b20d1c1c9033a050415a81b502d60f8419986eb02fe028c1c9855303463ed2046c16d011902f605d80bd15a5068e09d8d24833b050408f811319ce067417082b5036a068c0e48e410f1a0c72170c11f19ce0fe40ce41a3822639743828146828302d40a080b509120c8c05a81a313120ca20d1c0b519ce049c0ce82e1029d05163a18144833b075c18c41418196044c6748e5d078606740d18231283e0502247c399112112268cd8ce7075d120e55f82e9157511861d3846088c70e544b4446189f622d2226c3eb0ff110fe25890c681d705fc07544319faa3c240d98f9e88533f4c0d98f9c884f3f5c0d98fa0883f107c80986032009107e3038605209d107638584118006100e37c88c4838b07147e843f591520fd40d981c11fa10fd678281b71ded0c961928ca087bf159c9cc43d98ace4e0a1e7caff064a2c421e2c6512b1d0c960938325031a0f14add8a92878b0c8c2c5818d0b420fdc0e986f9078a1a7c6a5844d090603d491242f985f253721e2c54509d61aca0c6c323078a06345178e35156906361e2818d152638d4586418d824e0f3c71a818c879f528452e83f529ba218c8c5871f0a350f1609381e1064b2a7c16ac18d2b762e02123cc5d02de2c320c6c247031a2c3450294a129b630c41708c04848f091c0c6c5470df20ce416a818718fa))) (q (ReplayFast.packedGroup 6 0x28c405b8b4701ea052423690d2831f103c3b887ab123204140cd81179132045a0bbc5570a8201d42e1828d02ee16a420791d7030e2a5417c8a8482ef2a542e184eb146210142cf80b70df253745a3886301ea462c2e6851682070ccc2ac8177020505e637681a882ef1f0c0d088e0822f0d240a540d1815a26a408f80b701a2164443e89471401038e1f2839d227a08ac8f087a52965034608f80b7015a2694068948f13d103462c88947046902d60bb80d101c604bc05a40e381a202b408b40d182ee05e489a8593015a038c3ec8efb03ea03441da8b8281c705dc10580e30b520edc8eb83ed02ee4e240aa872482f303745e88cc302960edc3488043076505de0c781770a5a02d20bbc18f03c6081c0c781e302f205dc3b583ed1df602dc12b82b711a20aa439580ad07a601e427283851ede225480c4385acfa26ca15bc18f03c605e41f68efb015a0ada12bc18f0ed6149a103c20704ad063e273818f13790ade5c192631ce5063e0c7808117fd063e2a280b7056e036c8cd8385031e14aa1c2c0d5015a16442848543073e3c041a7c34f07090ade05b80ad023e14bc29d83ef11360adcb3e83848a7702b429d454589ce1fac05686eb074e13ec53044e7815a139a2a1cb1b04164dfc49a81f48a77466c5c14531a86e4372297c52f00da22b4a4291748a5f16a49bf91d700d60edca45452dacea00d2295c0ad03ad149e05683a48a4b1bb423e42b98b1e4d52092c0a70c6601a415c812486b712dc364835a8a43016c97d44fda576407a01dc4fd036600ea283c6b120d1044631886290c5e42d203ec40500f9032628381110a4a16446c580c90d56148434685a7230e03549cb81d90dd6149c09f810f069605645e487b70e160c34294852b0cd6194a295c30f071514a60428d592a7220f423e45278292024c0888591272e494c0a484490a4a362c06486ab0a421a341f48ce7230e07641a581572d9211dc236838b19da42941ea8407164a08d45d5452591f6002c08a813d2d920f441d145218a4254540eb45218826044608880c9819232b4a6581d68a3704fc7c240c98a0e2a6c0938ca318b203f40648b7c8a0f04f41e844b9898e11f2252c09d2c090f462c8887087531be4a6e94af0e4d0a0e1418aee871f4024677803f1e3d0dae02b8fa285a73a0449b80f084bb16a4207917723ae066c12e42ad82da05bc553428f961e05ac13ccc5502da2bba11fc5630aca08fa135c2d32bed098694583671c6508fe9248534847707e4060814f045a07343bd8276818306ac06041f9acea02d20d5d675075103060e481f9018208b4132811f01be051c07a81b5056a168c1c781aa818308b40e483dd016a037c9ae8329056a0304ac580a283f307e4194801704ed07e611683f903920c742c680c106d6058c15a823f036a123c13b41aba422214a0cbc55304d50436a8a80db1215001e003833302fe1bac7d141038dd6001c072c17f1f7101d615a80b70daa02dc2c7873d01ca47a4081823b00e9040e05b80e50b1e47a428a80df0e7a2a7c08a819681cb170c39e80e5153e1be40868d4b01ea50e44c18a7927c6297c0818a3c821b5a1c51840e5856a112405b858f0b4e47a407281ab233606b400584b91b9246bc68c88c10546432c913821d25ce043425241ab81ca2a7c0cbc799149d039605b81f90a3603942c791e900ea01cc13c82e102ba149413081aa81cb146c05b81f90b1e47a403a8983016e02141e883e71a7219f4156845b01ca029c2578443032e1c2ca3683470bba389c7518e8711023b0c46f8e6883f302dc204828703f2141c33e41f9816e122c2d3858f03f206b4205887483f302dc290851b08920a3c4c196b309720f9c0fc428f880e163c0ed819b051e0b84292c58f088e13d48d795110bb2179c4c345218a3602dc2c7806d02620b840ae81af0356101c923828f08e601048d7451d8b1e05240a580730692169c24581dd2ca1146e67381ad016e163c8f48515027a0d240ee815d05c20efc0fcd4fd147906160c281f914a51466143840d22ae187a03ac5a70b1e49f403a84652a2114568d084730295141e35391b10885140e09d86bd02c913fe31586b709a513be0ae94768447088c5db44e7a3360b9a012c17f00490b9e5db82e71735139616383a520660b1c272964502662c6c7b744e582763c021c2c24317520e145cf44e196420bcc59444dfa2ce40f438e90768787000c73c871d0e3641c218fc31f07ce0f0c5b744b5814e464a153c333096909c613886e5054d13762d3927d2722489226cd1eb20d513565d782e717290fce09383f3095507a609381e889a7114c90a82fc887f48541934425884a10fc861851521b110fe286843e82033c0481a81bb1f91009e4d48191004e1e443c987872316146c08044b9893e56c444b448d891a02a425c44c5a3f2115a25fc55708b24c4225ac6eb1e190e0e22c838289674a3c22942b9857245b21d8c3c32c3e0ec2258c69923d112b62d3852c89572ed44d982eb172107fe0ff835889470a1c42a41a5834a14a21fec3ed115d0596019816485f30fe417c400f815a003a1c4c13f11ad0896360822486b3075c4fa42c18a5e1b6208cc3bf023107460e882c0862f087418b434f871e0e245ce4243848628da152d135016d063e1a782a482d305ac1fe818f06b2156c0b4435987260084342871506b1) (q (ReplayFast.packedGroup 6 0x36c8d0814b000e169c092c47329f5036e05b8091095e043406d811fa58211f208bc2dd0af1043692d8006820702dc03a80f98312001a073c47301b711b4003858f234204fc8694091800e02dc2c791e90122052408a8007016e163c238846b2a220d1c22140c7800e496c05b4091800e02dc2d3847729f5022e35580b701be0612020c0a108f900f6833907d0d7e412c01e907308f206dc27c87191faa000c299854d194100f6003904b007a058c833907d0d7e17e42ab804108620fec784847d02761abc5029025097a0522020c0070d7e17e4020846d20b60cb43128f7b027e38249d69349092a019c92292630a0a3f5200cc39d0e81005e3cb857e802b001c2c883ef03ea001c00a809107de0a1c00b840d13e61f3200bc0070116536c04883ef2916005c14392d30baa0fbc89a958507790056003808b002a0e9c3958019012249ac00b83cd078e1b8c1bc80f91b5d024647480da8033001c1f7859103ea23a400387cd000e022c00b801529b60fbc0ec80110032582c278815702aa0244969840d0a320214b2383650aae031c8df4091800e169432286470a7d022e00b83ef050e0764126808b2b4e1cbc36d83d5059e0b3407e881d099d022e0038091002e093c4a583ef01161bac18688d103024c4a069d1e9000d022e128824b1c3209a404582370d91031e073806b016d0246003801704a2093c126894b002a536c1f782870e56076406383a10206024408685750aee0f54166820909e20574279871101a50436003872b002a024400b824d049e04343858557000e0054a75410d800e536c1d080c707de1644afd800701a616942ab85388207252c1f7828707820f3430f80da81a7034c2e14017802e0a92048c0070e8209d200bc0070122536c00b80150e5613944cb87b51361024600b80150742040c048827f0cb60434145897a821b005c00a83a10122252c063810324ce0402083d4e1000d040e00383ef0b2207d400394db002e00541d080c701221cac0b185570b861bac081813501ce02dc81e819f0f662682081c6eb035a487c4918fe8819f4a240034091800e536c1f78591012223940fa4091800e03f400b801529b61cac4a5855708da11dc06383a10b8606b4375827b045e0a9406d810303021c2c048830d0c920cac0674103800e1bac395801729b606b400a85c30742031c06d81810e1602441868237019d03f6929800681f30d3c12140e1a06a3f24286903081b7001c1f794e081a70244067c70b035a1be47f5863505e6054a052c5c3035a1c2c21240918df211547f540838d4e192200bc00707de164400b81f480d707141544017802e001c03580e10f1501ae9338015074e076420683ef06ea0f3428c4015800e0fbc14381d929523c4c20480cf01c201ac49880832c922e2c00a806f269a0dfc184826e8107001c3b283ef226a0a1c03587b7117e4db40ec835f02863752037c229000d01ae00381e9000e536c224872b135227ac3df89e2800f01ac00383230e7e0c62035c08300d609dc136806e810701ac13b826d04d501ae003806b023e034c04880a501060fa413b8273021a036a041c0a501a6072413b8083045a0e6c1ce82f7036a05a415a40db800e0c8c0a782e5065102960488007075e0c8a048c0d300d6047c048827704e602946799502814b001c191806b023e053c05282ef03ad0296041806b045a09dc08f93e5001606d417b82b502d20724052834c8123182400380db087a1a2433495330121036e003963d0121034e0378090814b001c39f406f800e53d2031c06f225d00d6052827c800f00d4048948f010601ac048811f00160ca4203800701a607240da8063045a053c18e81d1073609da031c0d30206034c035811f079605fc72080630212045a069c0910f6e09da003c007291e0242060c6f30615001e0488007080e01ac08f82930d5654546988d8b01b6052c05b85650dd60ccc1d6845904c23d44835905d08e6001482740a38d9e05240bc814a812300d4035811f01821aac04881b5010608b40eb82b501fa028a060c06b023e075c19180f90182034a07cc32300d6047c0eb82e90652045421c80d385de053a048c06b010608b408f81d7006a024419182770ef60dba048c06b023e0ad404181d7006a08b411d95bb05c626240d0809104ed020e0c780828143011c103406b80d60ad416481c880d70ad405083ad04ca034c3db80f9014204b409385ab06661bac15384d903e25214035806d03a657c2069c2b504ca034c050829b025a02b4093810681f30ad40508265025a02b409380f90536034c083c6eb06660a9c835903d09b207c41aa845902660e8c814905d1efe025409240f981421bac15b82650142041c07f832901f21edc09680ad024e0bd4a2482711e190bd61388f7e856f0c6c13241d3a50656cc0e942a99dee3abc0804017a26a005a14dc393071a0bea096c1e901421bac1998081025907a62248591128e07a478994a90092049c1f480ad080e494c2ab85c308360e6c1cb86eb0286499c59581911fb10716040810103720712146c43f08a502be05784b484af3d44835849b209d08d614d849d1805082e67d9686840f01340a541f983663cea0e6c70b05ea000a061c9fb132a030c4e641ab80d212ca0d0c1cd029d063e0fc818f2ace040a0c7c0ad035505de2ab8a9b016e155c0bb828d031e) (ReplayFast.packedGroup 6 0xbfc9c0843a808b05dc62e83930a8206240208081013a05dc02d80570dd611cc0498099049e01141d18097193a0544103817f0346054a0a8cc9d080e015c3758c5d195205bc0a8919702fe054e1be84991f59054664e8ca90b1215040c7815302a221f406482d91621054e1c295e4812f002c20380db096e4fac18c85bd04920d2411b848d0afa15ec1848818808b049c86090cd078e126484c8c9d27d6011202dc3a709f60c9404b805b03ad025e19280b506a20f3a02dcc5d02de016c18a80c906a22c4202dc18d16f50106020824f0296016402d817f040e03741b4405b80b2052c05980410116062402d8c5d037e2b1c5e181eb178d016e12786bd00b20524020824f0a0e0ed435d906480b305240a58041049e062402c809702fe012410881d9024a016c02b815280b71af466786b11e52016c7924097849e010402c80970d7a3c0a04bc08b031206fc0d18eec80b30104045824f00b2025c0b281ed08e209cca9c83cb040e1af412641ed8312016404b81650292010404581ed04a60ef423e42538116093c23284c7071609360d186eb06fa015c2818fac83db052466181bf2cb2131c1c54165829205fc0c081591d2a0494103852880b7063c261801680b3098c0a4814b0082093c0c4812700b6012410881530d7a1aec804803100b201747f9846b1fdd054e0bf8189019207840f6808b024e0b5437581d729fa09340a983570e163fea02dc0410116093c02d82530312022c0df81270dd60df4809816500623eb402e84651f6106fe09381e1019208b416a81d680b7016c62e816f1951016e0a481270d7a1aec0df900920d6141c832803113aa131c02d805d2039098e0a48041049e049c02b86bd2012141c01884c700ba4152129c149024e1af480485070062131c02e8fae8083093c0c48541024e1aac020814b029205dc053827b08ca11c405086cf0d92063c09981570dd60c7c1de84a5032a5ad41c083a104a60d8c168826300520774261831302c605fc00b80c91baa268418a819e8627049c189805d006240242698625201900c601882910f36579a18fc6eb279e0e9c27d8143218a14c484c427b82ee0104355824f024e0f3418f816504f608a427d902e84f7052c1d383a302ae101c167827b0842465c18c8911090a1bac0a18fac863f052c1e8815704521bac36782cf07460c7c18c84070842465c0a1848512223ed21e8c3a709f640ca1e6c88702910f2e7cc81bf837e40ca020c6ab049e049c0a581770082055c11486eb2c521b3c16783a32c3211c418f8319080e10848cb891102863c9c790849906be1cb477743c789320d7a020c04102ee1bac78695af134101060a480f502960e9c1d0865b0d921a4c26386eb008209dc78694bd033d0ef6b2c94e71ab1093e1e6817f024a033c1e6824f078e0ef43a0424f82fe0f1c0a580490292049c127815707a21b2432d83a707950f460c786ab02fe04946e684c70d8a130c00b8cdb1cf63aeca1b8882879b05dc1e3814b079a0f541e887c087ab0f441e38189077a339c1168149086208bc18d80a7035a240407843d1878e0f440ab822d059e58a4367814908e20c7c053831901e10f461e3814907f610c41d383a106c6196c0ca86c9098e11f4b2c80df1ab10f361e3818917fe127c21843cb89f640e21e3c47708e60f2c23686eb078e02740a143cb813a04fc3758143024e444489190f51ece1afc9e343c7a22243dc891832d1f110ef6375808b0312339c8438057033e0ef41fd8431083206b4a7e8142877b05240a58dcd0266063c024817f24ce032483381911b36005c35b84c31ff10ed608a917c807b1a3405b817f08623e7c7ea81b70e5a41cc23b8473007a006a1d9c3a712c20e92131c17904fa0a0413191a8875f15fc291815d075b4cac3b186b8873f364c4368043070b103c0cd874c87074d2c4a1847c86fb015c0d18fb486eb0ba44d6436f876e0ec21b2c1a1026a0b3423c81c90d6a14d211ac2b104690d7e17f93811b7102be30682e2800f02bc003420b8416001a15cc2b9000d07de0fb800684bb097400340c98192001a1aac3d1000d0d3e1c1800682ef05dc003434d8dfa001a199c4b1000d0cae26e80068653147c0034323897e001a18ec4ad000d0c6e28e800686334e84003430ba4ae001a17dd225000d0b86170800682830504003421f843e001a17bc76b000d0bd62f8800685c70ffc00342dd91de001a167c3df000d0b36a67800685930f6400341e383c6001a15bc917000d08361068006856b165400342a9885a001a153c7df000d0a9629e800683df07bc003429b8e56001a145c7a1000d09ee33a800684ef142400342758f72001a138c661000d09bea9a800684db1284003426b8886001a134d4fb000d09964a3800684a3532c003424faa36001a126c37d000d090e73b800684771b5400342379b1a001a117c82f000d08b6a5480068453472c00342099df6001a103d4db000d07c68a8800683d345d400341d390be001a0e8d36f000d07262e58006838b491c00341b5a35e001a0d0c5a5000d063e2df80068313155c00341858b4e001a0bcc5a9000d055e39e8006829f1724003413b8b8e001a09ac5c5000d04ce2e08006824b164400340db8b1e001a045ca9f01220b2c00380b70b4e163c06d9511024a001c05b80db1b92052408a81030115036e00380b70b1e)))) (q (q (ReplayFast.packedGroup 6 0xcc0a64227874a0d141d3847106c242ec113814d80ba049c0a6422799de00cc72881bb8bde3b2a0dcc471031201740938273201233bc044875f229a00c40d6834509f900c609380890ec246f47f68fe100621f7438685211fea1254149930b1fed06ce0408fcf045e052418d8058830304bc0488105239a3f72085c081029504160c48165012204bc82a805d0102049c23e81051fba06b4009834506c63d8c85d802d029904160bc82712336090c0a4814b0142112c0858105049e175407891a90f76109a009c6ed0082062403d861b002502460c08081012205dc23f4091812206060978fcf010205240a583d3079504be0978165037240ca0b2c177029e022c05b808108fe1b14135414da8a24aea097c12f005633bc01780811f320cc40b2412fa0aa0174040812701121d7c8fc8817029a05dc04580b7070211fc13782b70cb6287c1d38a37025e21e4504414d8376418c040814b036641547cc80b30312017409380890ec246f48c88049044e01140bf81810ce21bb412080c9029a36f482290090a26144430387dd041e11042c4874f090e1f1a113c311066a0cc480485fb044e181c302910b08e243ba112d59d0d91085e0a4880d03e104e6824849b1e95025e0a7906f08da025c2398477210a3d5409c90528047008c7ee40e980923ddc07440618c66018414641398d7e04e49e3420184e202b43a041f5acca37ca028c04700a2127c1fa41d98d761af483241c184de075c07e8a3107f22adc7008b78832705e41274173824e0d644968b1282d3068c54f413186c209341d2400983ba00241a4813082c305cc537817f02de1bac7d18c5d02fe29bc0b7816913c60bac0b041698dd63e8c0b4816082e731540568b59024a29bc132887d019105a65378c550aa6339c0cf840102d205fc141816f1f36162c7d382890266099462c4169840e0b945f34161981e05a40b0819e82d329bc62a887d080a087c62c4161824642ba0adc16102d205fc0ad828282d302b40cf86e509ad056e0ad81618736050a0adc6e502d605846398b7903b657946738d57243e0bc41758c0718661bec231815b000505860b486f4821f05fc053c143090a3e8a02cc42300b20ee41e0842080b301641f283e712223e9c067812502de02da02cc0cf024a0a140a780a7021e03bc0788687009a012c2108059020203ec3464059880e053c0b0839d00b105861d196bf19160a9c208410f819e0494a6a8e57021e085c2108407019e04942b2816105ba10720b0c39d02fe058416e81ac823306141c14101844a12e2070c1c1027205ca06ec25101de07bc72b40b18df21f6a055d0cf01560a72021c3e706de106a00fc0dd030a0ccc2e1854701a60494086810124f63f2481980e10086143cade8191032602c47a0801f16f2126c2768c6881bb0ccc06e85471cba2de40c88fc881bb053c93d81010232000c819809d024e04342a980dd1cf2137c65092ff0f4a0dca08cc2c9029e04047e4811920660274093846f2062019c27f903b0d8a0ed417d41198402465441340dd8d56000c73c84df08ea1b1ca21902f20720f1c80140d5880a23b2058c10108d240ba00ac337002901ee0c486ed00f601340588617088a03541e9814881ab06b40f1844d01e251548e3407b809a076c0bc8149014e01cc1e987631afa0d5403d815d25b603c492694b6816306b4181849f08960374079831b00f70efc05840138296127c009847d2cb201e406f823c802702140d6849f08ca01ec68688a706aa49ac00f815d03ee03c414f801306c20ce4099829480f306240228079009a112c0e480dd094e03cc06a81ad0732046418d40d582f209741828149040621d41df8085016323dc1a040798baa08cc721827d073201e405881ac81473c1c06a8157014503560fa817f03b204940a5814907a6061406980d5008a130429241f582960314140827d07420d8c21440c584820114240845f1ab1015602a8077816e05dc086405580aa03f40bf84851f3901560a580450dda11f4263807702fe0154824407782960114376904902960114376847d1bd2131c0938055090a09ec7794055886e12040a5817708fa37a4022867100aa01dc093812501ba081c1a5828f02c608b40fa83a709f60efcace80c511690a3e13d8cd72d823bca13dc0332046148483f40d582ee03540bf842881ab049406a8dcb002e10a213cc0b702ee09a2123c8492b3a1c1a0fcc143090a3ef47b48fb5065a3ec20b9c24702e607e477240c393f6030c4ca89a906b2163425d427782ae1b3210dc21b136902be22c847f08f601440574263855a2de2064c0c90b85025e167809684a70af413b82b8849f103c1c291d6849b102c0d6416f84f20c440b7828e842318240ab821084931be43fa4211967619720f9c3cb1e0507b60c284ca83d71a94b6a407d80fa265a0dfd14f0bf506365d881911641054e0a190c082a3055c11d4097827e0bea02dc125027501161278041013a11dc02286eb02861aec35e910a808b0104239847708da0274127818902ee0114367813302ae1bac1d384fb00b6025c4d08c5518b238d443e8283016a2d6204bc1272182433486e90c5278e0cb428d8f5c80b713ec1d386eb024e016c0b786e51f524304866817f09320d7c10381f32131016e375805b1342328c46a8b791c6a02d4141405b824e430486685ff0932) (q (ReplayFast.packedGroup 6 0x4e01980090026027401a805302fe0114166804307464e2c44c80cb06d200f2021c17f24f602da01ac013013a00243468b3b29220b14a69870703aa085c09f8035291e107201ac3e7013a0ec4021961707460e1c1bf4013806600240a4814b002600d4376868d02020464165846b04220474071817e806b00d4029d48f007f1c2c1248002806b00240bf80450239004e01980130dd6523c21a4033801204f40c28125040e0bd4438868d0089004e21a948f02fe05a41b54009830a04f401680db001209a407c82370a2a05dc1a480e702920454009846508d6131c22d9511213a00cc10c803f02ba057c01a82cb008100d6383874100a609f413f8035082e0b7a029d19911e20e6c1bc403f8026116c06d818504d21194a88813d001214541a480330432039c0a484c708d6045411b817701f200b417083bf010a1d0401f94fd172500fe04281270082097c01f8ccf071e3a6c2908e0e807f1afc35b8ebe80671cbc27982e08027061413480e70292045409e80db0a2a0d2406f848b046e00240f68033088a004c350869d052e0c5c2bc4013827a061413480db0a2a0d2424581ed046e037c0738149022a00cc376817708e200b40098495024e007c19388030ece03e401f912f1ad23be402081270d7e1af485495e71e5901065948bc310fa2f1a01fc18504d2036c28a823701be04f41a480e70292045424581ed00661bb402284710e820064a478a328067036ca88847d0d864a946d98667277e0c34329402d99ce00b2018c09708ca11ac0d4402f9d4a03c2016c02d0ace466c0bc812717fe3974b3a811319d20d342668097013a11bc2348e6f073e04c4019846d0e8240cc7c986ab05fa1ff48c896cd206e4a7c817402d838a09945ff8e5d2cea044c674809d08da11dc098803306a50096029847f08f6183401280a1039100960168265004a127c4ad402d829211fc23d860d08660874160807300120b82012c47b056e02844ad401f805e009482a805d030e019c016847908fe027401881bd0a1a007c0db8f9920ca114415d87e7201246f4a1e8f471326034a018c02520c500b6012906320aa01740338187005e009401681bd0a1a007c0db8f031f3211440188475282e1f9c822900923220104303803f0882407c27b89d520d5017602e8fcf004a074c82a8025005a3c0c04e8099006201e4043901f0c6606ac1a2806480f30b3413293c1047e50ac1b24065822606b202ecfcf206600948318025005e00b40e18f031f32026402e81d101e5017604c809324d6068417a80f280834154034863300ba115c3f787ad08ea00bc02085530a6e01947f6404180ba4154017855300d218cc22b87e7232211d4020887721e101060348079068a010203cc09d285501762a6802e80a70b349e040418c664aba018c09901260274012826f005e4154166803106aa418c0209033074a064c0e080532b923f3c0c88173177d014e8199063059a0d9c9e080030a162f22020c099038606f47cc80f31f9d00c604e826f07a100be0638025805a3c0c012809d03121072012c097031e05dc04c809d005e06241278025070200c4a47840702ae002c9799171008a0a8ca6940319f9e0e540c64025812e02640c7824f02ee11cc23b809d005e41547e7904520ca019c2fc8625004a1aac3268b2b106206442624025812e1d0404b948f02ae0114012817f040e54543464025845a523c0bb809d00ba0092017c02f206600bc0188189012e063c1cf8177013a010409f81e900a60b1c67381ac80a70e44a478052808300bc0188189012e063c1cf817708ee02740198391291e101c69886eb03f100ce16390af035900c60bb83db03e500be0169055005e0624020813108ee00c4019814b03765862019c477239a3c54034863308e23c7c804838f029600cc0bb404188ee052c32d827308ee473478a808b08ee11c41c7900900d218cc78f803382920f4c77880330fce114a019c607232246f47108440805f00cc82a802f02ee40240c481310082026423983ad02aa33a40d6834506c601741d39045203e4194188803f037e4aea02ec397045a014e24281430dd63ed2020c02d1e0500be0178033813a11f40a586ed00f100be0428189005a00c4098802f0296051c04b8093013211cc0c7813306ba05d41d784c306b500be0c48131005d00c60ef81dd11323332017ce5b008a4fcc02585ef05be08f42eb80a923364bb49029064805b4154040809102ca00c40168149029600bc019847d00261bb40ed8203008201e403d85ef1ad100ce040814900e6052c8e6803304e6012c9f396190b2e17bc20b94068067407c319805d024e33bc909402f825e3f3a016c12f1f9e0244040847f08f6059482a802d006600bc06d842a80670244043808108fe11ec018905502ca00b40198cef0c1a049c1d2815702564bdc05082e3080641a429090b88067183402981c9005f071413281ac805b021c040834506c20d9c0198cef005a00bc13994171dc635b40dd93ce806300c40a74033824e053485b8371217100c6048812f20aa0174040812703120414238803304e2090c0a58181021609cc8048cef006202243b0901f237a05341a282d305261eec8dc8220821702040a48fcf0406407c0858345032600ac0a6410b867a0e92019c10508e202440979055021606040d981b9074a0d141138fed1fc2) (ReplayFast.packedGroup 6 0x3405a8995000200441fc801711da27f200bc0012a250046000896e801b00340868001001a061411d8157004e09e2006c017001a008c0ab83e7004a00a41a3846b00221d5c000825101ba012c1954011800200a400880170046055c006834705620374aec89bc8053000400b802302ae1b3c340800d002200ac23e86ed089607ac094802880570034263802302ae0044aec8029800226f2012c26f004700040148001001a00440a786c5016e58dc012400d8002004401182b501a60c2c0f881252daa51fc0be800c804700040118029816e009e0c480258b8626f4b4d887d09a9008e0ab827704de11ac0a0401f8d42193c13b4017802e05440088017000209bc12880ef016e06242e196b3004d006e07e80ee802f00045c14013830a5674304817b08d64d2a008c0012892004c008801f0b86005c23684cf00c61a8417d8493030a49f405b808100364cbc941802303225a6a011c00107de1504b4d80010b8602dc20285a1004600042e185a103fa1e4c3c081c70396058c27d82c729da4c341bd4023816e0e04159401b8002512400b846d030a49f42398001099e4d6c06786c30036477c4fd401f8002512400b846d030a4d6c0ab813a802f000400b845d290a51248ef8001002e11a422e9485036a053ca2481f1000227ec361801a802f0004a2481d280270004b05806d0d72027c22c8323031224ca008c1892be1002e1f9800a801b229c08e400b800228141ba84aa8013013433f4005813602540144003880a087a000c0010026002c0018097029e41bc0a481a9006600c436092548007000c0058001024a00240168157026607040eb80b7072a56ec0b98ca28007004c00582dd056a1b141a74001827a061409a8003000a00a400580010caa193c09d86c508d644b40bd86c7008a0d5423b814b0166052407a865b0c9615040ab8265001200b45de8b2b080a352c67e86f30f220c343c386e103ae1fc41d48ac4800b002c3558127030a04d4000846b003e0bf43fe91bd027a196c20a883902761b1c23b814b0d8a099400480b70056003402580491df210c41f1829109fe401a000c185026a000c00582650026002405b813d0002004404c800d034e052c08f8023044a012c02486c909ea05c483a857f1b96107c01a4003830a042424991f3029100060058185027604d400b8023013a11b420a8003042e1b0c031800b0d56049c00f801300023de483e90492046416424c8060800300140008f73213e4072000c32d000212647bd4005a0860cb47b8400380161aac0938185026a005c011846d003e0bf43fd914d082a027413280130012130c09f86c9005e00942f09075261a534c149800302220014821904d27be406a002c12700161aac009801f05fa1ff48c88005100220dc96e4005a09200147a5402f8016005c26186c9030a008c09f813508da007c04e857b027a00a40ee826500260024017824700062ef43898138805f002c36486ab024e007c17e8801106e1054009813d052600bc8219049209a13fc122806900ce401480d8fcb11d60a8401b825a805f002c3558127003e0bf43fe9191027a00b40028f4f1e8a13fc6ce80671e6649ac79c4005800a488c82c4025813a004c00482571779008e0098149098211f200bc13d0052077400581850276055c09a826500260024a878023042e07b4364846d08b6052c01280f120ea21c4064802f0be6175c00b825f09f60e9c02a81530286433478d82052161005e0c2813503da11b40a580c500161b240049075044a116ca87813b02ae02dc09e802d032a0eec05191a907020d8c01a80171baa26840cf92851a5900d600580130d56002405b812707c6188432688350f920bf480490451f323c0c835803b1f9d00be0c2813503da11b40a580c500161b24004845b004a41d41128265048e077409d8157016e08740bd857f002e197c0ae84610146004c00586ab001202dc093841f07c6000c310864d106220d43e482fd0dfe4024107882c804b077412586810cf6045a011c1850016543c09e8029027604d4132801300121b0c02283551afa047c04e8035004603c400d8bbc80471b0c0ee8157030a34e41f5857f19ba057427993ab245e0a5c11c8cf30765004e0058009030a04f4050943b249a112c30681cf0c261b24009813508e601140a4814b06aa0424261802901e234e499c94b68027002c05080090896035c30685670266004c22c8333063a291c1b2401380160284004844b0bb2175438380d70266183492681668017002c0c48459056a0ccc19482cd059200949e0831d022a026452392aa8017002405b81850016025c02d8149029604240098041005e1a1c078800d004500be0c28009012e016c0a58149021200bc08a80cf0ad608bc167814f016e04f4016804302fe011401182ab213a00dc0d640439c5608ac1cc830f233207b2017c27d009600bc06240418012002c04b814f08d611c400f811900673c4482985032115004e0058097019e052408a8009005a052c02c80b30b02061402d80b700822cac24188a503ad002e3a08009005a004c0d6948f00161a3414c86eb0066002408780b6801700b400981ad291e1bac0198009016e011400580f7007b0e6c08740359242018c0f6400b805a06b4005948f008a0b2401a809d0dd6002405b802d0082050c0ec9086806b0274237917d03d9))) (q (ReplayFast.packedGroup 6 0xcc4ca8029016e00d40c480151402523c90f816107c2007200cc029016e00d400c8001243e039200cc001006600a405b948f13d60e3481a800f000200fc00c89bc807f053c0198015291e59b40008aca802b062400a403ba91e27aa019c03306b100de2a989fc806b00040ce4033800200cc4fe400ba336002a019c001006626a401a800103f500d601b8001137a00d43bd86ea806f003c00084130e8226f401a877b092d00ce0198029016e466c0078001140a0fe470082e9131500ce0008033139a0a6c01ac00f0002281417489d68067003c00082ef140900c600782008057036c0134029801e0614014802b01b61d0409d402b800203e403a8a010a9a1be42cf802b07020e5c90f86eb019a1ca442791410e6600c405689a88063003c0008a0502fe27e435b8fb480570004203948f1a62487c375817f13f23e8a014c00101f20732013c00f04190096007826c801b00342704023801a45f2010c1891c65006e0c4928a80170034005400f800201dc00d8027004a003c6448b6d10fa170c037801b804e00945428027004a2c040138025003605b4644401b8002061400d8d571aaa009401380210046319c006802919120e64247858b0aa63e4c87d8bfd1f36079c05c8fa70f123ccc099880b01de00ac25486c70afe3e7427487210a0100ae0c282c280370084013802518ce0034014839900020094013802118ce00340148c890b1600cc00d80b301d201240f286831166094c3c283c916d9006e0198027004a00a4011800d003602e499a8bfc803700940138c890aa600ac2c581e51e821e244058001003606240184033800200940138c890aa600ac2c58023190607fc2878d491e821e2400d8189101600c67a585c30e425512015c18500020094013826903fe143c7a4402982fe069437589a11f4500960c2802300420034114815705520e041ce813b029e160409280db0a8205fc05b8af7004a30fa013c18504f2009c375802900560494141817f02de3e8a015c265005500be0cf8f0c805b041ca3e8208804f009c0158029001a0e641328125161e06242a9883e805700042e18029004e00acadd8b79017e0f5c13a8b0e805700041ca85c3004e008c00683f900fe0bb443e82bf05f21b840c3876d16b22ce41cc8e36805300040c283dd04f200a40c482ae80530614000827907ba0abc0c28269004e09e41ca80232ace00a42a98b7907ee39fc64b4029859a098481a40278042009c57b818504f200841e28c72804f06140928135031200fa011c001004200344f582a906b2008c4ca802713520bdcab389e300be170a013c0010046265409289832b7609942e140238002260c006802113d60aa41ac83950046559c4fe80d51351008e000800d004227ac15483590046260a012c16b028a0b62010c001068a00840c585c280430d140c4845900361ec41b2401f803e0c440b786eb02fe337a00fc31102de1bac0bf8c9719522c3c1c9858d178a007c0108fa9073631ca00fc31102de05fc1c9831102b63e4a00dc65b0019005e1f28300802b00040e64013800202dc05d816d1ec6143c7db40118002582c35c400d8002004c01383ab001a0614af986a5267a036c00880150992084a00ac00d00264b2c00b8a3c802700343528013002a157c8ce401580020034009828703de02dc08d81210036005400f86c71a2203aa00fc00d00221a940c280fb0275005600681250029006e000800d0242046c00983f103de02dc00886a50d9a4d84099868103120054006841d01b20fac0754013801a004c09180b70022062400bc0010b8656ec5954013801a1a9400884cf08da0004006801123361a940c284d10926004c13b80b7002e3adc07780ed03c6006c2304017800200348cd86a526c6004c13b80170412128c1db82da802f000409480170185004e008800d0d4a004c23584ce8027004c1118013016e003409180010022005c325818900fa170a00dc189093d004e0ab800d0d4a1b2c008801f00250046006919b0002053c0ab8011001a1a9400d8287004a3454b2f809f290a507c15883a70d8e092c41386d307850096012800d0d4a11641854027801a1a940c293570d0600a2012c01b029e00343528185004a1b1c013802983ee119c99e40278002053c00d80250d8e170c05b854d004e053c00d8157001a03fc1d281ad00d5009e000814f02ae003400d83f11a720d0c14386a503e240d468883a6804b003435293570d92120405b80d300a2470200dc10d0002006c013800d0d4a061405b80290bfa0092014c0010a9a58dc2e140258036009422c800d1fbe02dc00d8027029e055c0148121005a0ff427d802a805b000410d8f48805700042e183a701563c647ad8137011900a600686a503e1009e00686a5004e03d40f840278002006c012846900e252140da80b7029e055c22c85c30a9a0204ab98223002e07d2012c001001a1a94012401b801a1a94185846f0002053c363846703ee02dc22c85c30a9a006c00080b7093a08d44fd93e70912127c0704011829e003435280110c720c2a008c001001a1a940088643004b11fc46684ce802300040ab8011001a1a940c2845b0106132c12c92cf074a0b1c0524011a3360036000800d016a0044152828b02ae102c07780b7029e0cf43c1820b02fe1bac2488477090a08c2011ce350b85004617383590002) (q (ReplayFast.packedGroup 5 0xc0008b2a802b000c005822d00022de42a98011033e0ab47dc40118022005430586d32d2e0d3a00ac00b00221c2c36986eb002a1a3c65c40158016004437583e50e161b4c000836d1b260d9c91740118002002c00a800f080e006c35c80111b260774184839b06ee095401c832f0dd5006e0058001002a003c21786ea802b00540c486a3000213bc00d40158016101c89d86ea801f158400180b0800f1edc22780c8800b000c01b80018002002c20594b92bca076c0038015001e03e400281af02ba00741f3841b05c20c44375800b02b6375200ec00b001e043423990af015a0e240da400f801602b40078000802b002c0568001001e002caf280ad00020c44003809b0de203e400286eb00ca015c38580671f81001e000800b215e02b40318b1b008e002c0da800e8003002c8578001000e018c58d801e800f000400280db0016102ca5c95e503b6043406780f908da11cc8e2940102ba0b8413581f7077e021441d96bd00d5001600595e5215e066c086800508e6001a000c0010016102c89e800c8003002c85780ad050a102ca5c95e500b2018c0258047003a00fc00a805500023d3200ac00b215e579402c8063081652e40258047065e24dc8cd8014803b002caf2800d06420cbc49b8015869e008c15a400d80d6002e001800b001a00b401b401383ee10f4135400b8062002c00a801300662b4a00ac0130069002e01580250015003600980151601002e00a8013001a103c3b694b90336002c375804907d600742478ac8803b005402d804e80171db400a801d07d6009c1cc800a804f0c0cb01893c803b00540bf801305062c1c7d1806500862212006c00d002b0494013400d80261ebc2b0400b8006002c0064013802600b400a40138056322400c801503c2320c0218012802b00741e2803a8007000c00a80b6800708ec0018018803f111c0da4003802a000c03a4015ab76000c02e400f801e007a009c013002901ae007816080d304b400a4067801e0d5a006c00d0029000600080bc80af003c02b4065801e068a031c0012b650186000892880bf000457a405d8002170a02dc0010a1d016600088ac80ab003c4a2405380023af2028d6b30029012e000965e8093003c3d2404580024912021c4db0029010600080ee807f003c346403b801e32a201bc00f170100d60078b1680670bc400a402d85e60052014c2eb002900760078c928033003c3a04015800200a405b8037001e00040c28033005202dc4fe8015015a08b41f480d1005a05844d4921f02aa05641c984050b4621f4a8f80c114010056000803313fa00a405b8035002a006437086eb032e00ea00ac001001e) (ReplayFast.packedGroup 4 0x3000202da001c0db019e006408180018002062402e8003089d00060058005045a000c003800107ea04340308050800f0434005840b297242bc000800507ea000c116805100be011402682a7035d000e0058407000a08b40008003215e57940cd94b9000e003c00881b100a2014c0048041001a0a0423580128023002c00386eb000a08b401e400f800e002c14c800d8dd6002c002822d014d001ea47800a8007002ca478003000e2de4005800f07360034001800b000a08b4550400d800600342a980051f36062458e82151649003e0018b79001a00147c9400d8006002c002822d0559001e005948f07260032002c001000a002c0038011291e003a008c00b02fe01a4001800700021bac0174007801602b40bf800b2bca05548578073000e06bc1cb805d07ca02b401385e1011d001e0008005831202ba000c00700de006c0008007013603cc66e80208003000c00381890002006c0058011002a00141f2801709c60e7419f819907820c1c1158d5d04ce060c019802922e60b5c59640078006000400d800b0022007400f819f1f46000c00580010022006c00e801f000e098a00fc3e509c6003a00ec00b0002006c00380111b26007c0bf83e5003a003a00fc01b00160e74003817e803b0c0c19d8cb88037)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40060 : (runProg 6 (evenMask 217) (s40060,get4 s40060 0) p40060).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h24 h60 h62 h63 h64 h76 h80 h88 h100 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s40060 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3694,(R (R Z7398 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z750,(R (R Z4892 u62 62) u126 126),Z750,Z750⟩,⟨(R u29 Z1567 29),Z5477,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2529 49),(R Z6398 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z141,Z4033,(R (R Z7476 u16 16) u80 80),Z141⟩,⟨(R Z1041 u88 88),(R Z5007 u76 76),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R u100 Z1870 100) u104 104),Z5721,(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨Z2773,Z6590,Z2773,Z2773⟩⟩,⟨⟨(R Z324 u39 39),Z4316,(R Z7800 u104 104),(R Z324 u39 39)⟩,⟨Z1278,(R (R Z5146 u62 62) u126 126),Z1278,Z1278⟩,⟨Z2159,Z6066,Z2159,Z2159⟩,⟨(R u63 Z3016 63),(R (R Z6782 u16 16) u80 80),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4747 u76 76),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1413,(R (R Z5308 u62 62) u126 126),Z1413,Z1413⟩,⟨Z2329,(R (R Z6234 u16 16) u80 80),Z2329,Z2329⟩,⟨Z3434,(R (R Z7080 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3758,(R (R Z7416 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R Z904 u20 20),(R Z4922 u76 76),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5536,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2576 49),Z6438,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z194,(R Z4088 u76 76),Z7537,Z194⟩,⟨Z1128,(R Z5057 u20 20),Z1128,Z1128⟩,⟨Z1946,(R Z5839 u106 106),Z1946,Z1946⟩,⟨(R u103 Z2819 103),(R Z6622 u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u103 Z345 103),Z4386,Z7833,(R u103 Z345 103)⟩,⟨Z1330,(R Z5197 u20 20),Z1330,Z1330⟩,⟨Z2217,Z6108,Z2217,Z2217⟩,⟨(R u60 Z3067 60),Z6845,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z555,Z4773,Z555,Z555⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z5343 u20 20),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2395 45),Z6284,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3495,(R (R Z7198 u16 16) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3816,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u65 Z62 65)⟩,⟨Z934,(R Z4953 u76 76),Z934,Z934⟩,⟨(R Z1736 u36 36),Z5599,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2614 113),Z6520,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z265,Z4138,Z7694,Z265⟩,⟨(R u24 Z1158 24),(R Z5079 u20 20),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u103 Z2016 103),Z5980,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2867,Z6664,Z2867,Z2867⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4547 u62 62) u126 126),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1358,Z5226,Z1358,Z1358⟩,⟨Z2242,Z6148,Z2242,Z2242⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R Z6935 u16 16) u80 80),(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z580,Z4800,Z580,Z580⟩,⟨(R u93 Z1489 93),(R (R Z5398 u20 20) u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2473,(R (R (R Z6320 u16 16) u80 80) u104 104),Z2473,Z2473⟩,⟨Z3572,Z7290,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3882,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u1 Z100 1)⟩,⟨Z986,(R Z4979 u76 76),Z986,Z986⟩,⟨(R u103 Z1808 103),Z5657,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2682 49),Z6556,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z290,Z4240,(R Z7722 u64 64),Z290⟩,⟨(R u24 Z1203 24),Z5115,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R (R Z2052 u36 36) u39 39),Z6020,(R (R Z2052 u36 36) u39 39),(R (R Z2052 u36 36) u39 39)⟩,⟨Z2946,Z6720,Z2946,Z2946⟩⟩,⟨⟨Z455,(R (R Z4703 u62 62) u126 126),Z455,Z455⟩,⟨Z1392,Z5254,Z1392,Z1392⟩,⟨(R (R u45 Z2312 45) u61 61),Z6190,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3352,(R Z7009 u104 104),Z3352,Z3352⟩⟩,⟨⟨Z671,Z4834,Z671,Z671⟩,⟨(R u29 Z1506 29),(R Z5436 u106 106),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2512 113),Z6350,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3639,(R Z7324 u104 104),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3708,(R (R (R Z7403 u16 16) u80 80) u104 104),(R u1 Z11 1)⟩,⟨(R Z773 u80 80),(R (R Z4905 u20 20) u76 76),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1581 93),(R (R Z5497 u62 62) u126 126),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2549 113),Z6414,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4043 u62 62) u126 126),(R (R Z7481 u16 16) u80 80),(R (R Z164 u20 20) u36 36)⟩,⟨(R u93 Z1076 93),(R Z5023 u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1894 u39 39),(R (R (R Z5736 u62 62) u106 106) u126 126),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R Z2782 u126 126),(R Z6598 u64 64),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u103 Z330 103),Z4321,(R Z7804 u104 104),(R u103 Z330 103)⟩,⟨(R u93 Z1292 93),(R Z5172 u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2191,Z6078,Z2191,Z2191⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z6788 u16 16) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z513,Z4753,Z513,Z513⟩,⟨Z1419,(R Z5322 u20 20),Z1419,Z1419⟩,⟨(R u45 Z2334 45),Z6252,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3454,Z7164,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,(R (R Z7420 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z908,(R (R Z4930 u76 76) u106 106),Z908,Z908⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5553,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2586 49),(R Z6448 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4108 u76 76),Z7552,(R u65 Z226 65)⟩,⟨Z1140,Z5061,Z1140,Z1140⟩,⟨Z1960,(R (R (R Z5848 u62 62) u106 106) u126 126),Z1960,Z1960⟩,⟨(R Z2835 u127 127),Z6632,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z354,(R (R Z4414 u62 62) u126 126),(R Z7842 u64 64),Z354⟩,⟨Z1336,(R Z5204 u20 20),Z1336,Z1336⟩,⟨Z2223,Z6118,Z2223,Z2223⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z6862 u64 64) u104 104),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4782 u62 62) u126 126),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1468 29),(R Z5352 u20 20),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2412 109),(R (R Z6296 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3501,Z7245,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3825,(R (R Z7447 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R Z959 u20 20),(R (R Z4959 u76 76) u106 106),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u100 Z1754 100),(R (R Z5606 u62 62) u126 126),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2626,(R Z6530 u64 64),Z2626,Z2626⟩⟩,⟨⟨Z275,Z4167,(R Z7705 u104 104),Z275⟩,⟨Z1187,(R (R (R Z5086 u20 20) u62 62) u126 126),Z1187,Z1187⟩,⟨(R u103 Z2023 103),Z5994,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R (R Z2889 u88 88) u104 104),Z6680,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z4614 u62 62) u126 126),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1365,Z5231,Z1365,Z1365⟩,⟨(R u60 Z2248 60),Z6156,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R Z3316 u124 124) u126 126),(R (R Z6939 u16 16) u80 80),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4806 u106 106),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1493 93),(R (R (R Z5406 u20 20) u62 62) u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z6326 u16 16) u80 80),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3595,(R (R Z7296 u16 16) u80 80),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3976 u76 76),(R (R (R Z7464 u16 16) u80 80) u104 104),(R u1 Z104 1)⟩,⟨Z1019,(R Z4985 u76 76),Z1019,Z1019⟩,⟨(R u100 Z1848 100),(R Z5673 u106 106),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2714 113),Z6564,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z294,(R Z4254 u20 20),(R Z7731 u64 64),Z294⟩,⟨(R u24 Z1210 24),Z5121,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2083,Z6030,Z2083,Z2083⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z6730 u64 64),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z466,(R (R Z4716 u62 62) u126 126),Z466,Z466⟩,⟨Z1400,Z5262,Z1400,Z1400⟩,⟨(R u109 Z2316 109),Z6198,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3368,Z7050,Z3368,Z3368⟩⟩,⟨⟨(R Z695 u16 16),(R Z4842 u106 106),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1529 93),Z5443,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2516 113),Z6362,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3645,Z7350,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3716,(R (R Z7407 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4909 u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1593 93),Z5521,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2553 113),Z6422,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z173,(R Z4056 u76 76),(R (R Z7486 u16 16) u80 80),Z173⟩,⟨Z1091,(R (R Z5037 u76 76) u106 106),Z1091,Z1091⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5745 u62 62) u126 126),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2786 u126 126),(R Z6606 u104 104),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z334,Z4334,(R Z7809 u104 104),Z334⟩,⟨Z1307,Z5179,Z1307,Z1307⟩,⟨Z2204,Z6086,Z2204,Z2204⟩,⟨(R Z3051 u127 127),(R (R (R Z6792 u16 16) u64 64) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z519,(R Z4761 u106 106),Z519,Z519⟩,⟨(R u60 Z1426 60),(R Z5329 u20 20),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2359 109),Z6260,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3462,(R (R Z7189 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3793,(R (R Z7435 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z923,(R (R (R Z4935 u62 62) u76 76) u126 126),Z923,Z923⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5568 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2590 49),Z6500,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z244,(R (R (R Z4116 u62 62) u76 76) u126 126),Z7585,Z244⟩,⟨(R Z1144 u88 88),Z5067,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1970,Z5954,Z1970,Z1970⟩,⟨(R u24 Z2844 24),Z6644,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z360,(R (R Z4462 u62 62) u126 126),Z360,Z360⟩,⟨Z1347,Z5210,Z1347,Z1347⟩,⟨Z2234,Z6132,Z2234,Z2234⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6901,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z563 u76 76),(R Z4787 u20 20),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1475 29),(R Z5367 u20 20),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2435,(R (R Z6309 u16 16) u80 80),Z2435,Z2435⟩,⟨Z3546,Z7262,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3859,(R (R Z7451 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z969,(R Z4966 u76 76),Z969,Z969⟩,⟨(R (R Z1787 u36 36) u39 39),(R Z5633 u106 106),(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨Z2661,(R Z6538 u104 104),Z2661,Z2661⟩⟩,⟨⟨Z282,(R (R Z4182 u62 62) u126 126),(R (R Z7711 u64 64) u104 104),Z282⟩,⟨Z1193,Z5098,Z1193,Z1193⟩,⟨(R (R u103 Z2027 103) u104 104),Z6002,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2893,Z6696,Z2893,Z2893⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4667 u62 62) u106 106) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1376,Z5238,Z1376,Z1376⟩,⟨Z2255,Z6164,Z2255,Z2255⟩,⟨Z3320,(R (R Z6943 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4815,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1497 93),Z5418,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2497 49),(R (R Z6336 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3615,(R (R Z7300 u16 16) u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3991,(R (R Z7468 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z1029,(R Z4991 u76 76),Z1029,Z1029⟩,⟨(R u100 Z1858 100),(R Z5689 u106 106),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2734,(R Z6572 u104 104),Z2734,Z2734⟩⟩,⟨⟨Z298,(R Z4270 u20 20),(R Z7746 u104 104),Z298⟩,⟨(R u24 Z1217 24),Z5127,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨(R u109 Z2122 109),(R (R Z6042 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R Z6756 u104 104),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z476,(R Z4736 u76 76),Z476,Z476⟩,⟨Z1404,Z5281,Z1404,Z1404⟩,⟨(R u109 Z2320 109),Z6206,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3385,(R (R Z7072 u16 16) u80 80),Z3385,Z3385⟩⟩,⟨⟨(R Z718 u80 80),Z4854,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1553,Z5450,Z1553,Z1553⟩,⟨(R u113 Z2521 113),Z6378,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3666,(R Z7370 u104 104),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,(R (R Z7412 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4916 u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1645,Z5528,Z1645,Z1645⟩,⟨(R u113 Z2557 113),Z6430,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u100 Z180 100),(R Z4064 u76 76),Z7519,(R u100 Z180 100)⟩,⟨(R u24 Z1108 24),(R Z5043 u76 76),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1936,(R (R Z5805 u62 62) u126 126),Z1936,Z1936⟩,⟨(R u63 Z2805 63),(R Z6614 u104 104),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4362 u62 62) u126 126),Z7821,(R u103 Z341 103)⟩,⟨Z1323,(R Z5193 u20 20),Z1323,Z1323⟩,⟨Z2211,Z6094,Z2211,Z2211⟩,⟨(R u60 Z3060 60),Z6832,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z536,Z4769,Z536,Z536⟩,⟨Z1441,(R Z5336 u20 20),Z1441,Z1441⟩,⟨(R u45 Z2383 45),Z6272,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3488,(R (R (R Z7194 u16 16) u80 80) u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3800,(R (R Z7439 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z927,(R (R Z4946 u20 20) u76 76),Z927,Z927⟩,⟨Z1729,(R (R Z5582 u62 62) u126 126),Z1729,Z1729⟩,⟨(R u113 Z2604 113),Z6508,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z261,(R Z4128 u20 20),(R Z7610 u104 104),Z261⟩,⟨Z1148,(R Z5073 u20 20),Z1148,Z1148⟩,⟨(R Z1974 u104 104),Z5968,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2852,Z6654,Z2852,Z2852⟩⟩,⟨⟨(R u24 Z369 24),(R (R Z4507 u62 62) u126 126),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1354,(R (R Z5220 u62 62) u126 126),Z1354,Z1354⟩,⟨Z2238,(R Z6140 u104 104),Z2238,Z2238⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z6917 u16 16) u80 80),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z573,(R Z4793 u20 20),Z573,Z573⟩,⟨(R u93 Z1485 93),(R (R Z5383 u20 20) u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6314 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3561,Z7275,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3868,(R (R Z7455 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z980,(R Z4973 u76 76),Z980,Z980⟩,⟨(R u103 (R u100 Z1796 100) 103),(R (R Z5641 u62 62) u126 126),(R u103 (R u100 Z1796 100) 103),(R u103 (R u100 Z1796 100) 103)⟩,⟨(R u100 Z2670 100),Z6548,(R u100 Z2670 100),(R u100 Z2670 100)⟩⟩,⟨⟨Z286,Z4194,Z7716,Z286⟩,⟨(R Z1197 u88 88),(R Z5108 u106 106),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2045,Z6010,Z2045,Z2045⟩,⟨(R u113 Z2933 113),(R Z6712 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4686 u62 62) u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1383,(R (R Z5245 u62 62) u126 126),Z1383,Z1383⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z6178,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨Z3333,(R Z6984 u104 104),Z3333,Z3333⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4827,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1501 29),(R Z5424 u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2508 113),(R (R Z6342 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3620,(R (R Z7304 u16 16) u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4006,(R (R Z7472 u16 16) u80 80),(R u65 Z128 65)⟩,⟨(R Z1036 u88 88),(R (R (R Z5000 u62 62) u76 76) u126 126),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R (R u100 Z1865 100) u104 104),(R (R Z5696 u62 62) u126 126),(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨Z2763,Z6582,Z2763,Z2763⟩⟩,⟨⟨Z308,(R Z4290 u20 20),(R Z7795 u64 64),Z308⟩,⟨(R u24 (R Z1226 u20 20) 24),Z5139,(R u24 (R Z1226 u20 20) 24),(R u24 (R Z1226 u20 20) 24)⟩,⟨Z2151,Z6058,Z2151,Z2151⟩,⟨(R u63 (R u60 Z3005 60) 63),Z6766,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z502,(R Z4740 u76 76),Z502,Z502⟩,⟨Z1409,(R (R (R Z5296 u62 62) u106 106) u126 126),Z1409,Z1409⟩,⟨(R u109 Z2324 109),Z6220,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3417,(R (R Z7076 u16 16) u80 80),Z3417,Z3417⟩⟩,⟨⟨Z722,Z4870,Z722,Z722⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5458,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2525 49),Z6390,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3675,Z7388,Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3696,(R (R Z7400 u16 16) u80 80),(R u1 Z4 1)⟩,⟨Z767,(R (R Z4896 u62 62) u126 126),Z767,Z767⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z5479 u62 62) u126 126),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2530 49),Z6408,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z152,Z4034,(R (R Z7477 u16 16) u80 80),Z152⟩,⟨Z1042,(R Z5008 u76 76),Z1042,Z1042⟩,⟨Z1871,(R (R Z5723 u62 62) u126 126),Z1871,Z1871⟩,⟨Z2776,Z6592,Z2776,Z2776⟩⟩,⟨⟨(R Z325 u39 39),Z4317,(R Z7801 u104 104),(R Z325 u39 39)⟩,⟨(R u93 Z1281 93),(R Z5158 u106 106),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2160,Z6068,Z2160,Z2160⟩,⟨(R u63 Z3018 63),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R Z510 u106 106),(R (R (R Z4749 u62 62) u76 76) u126 126),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1414,(R Z5313 u20 20),Z1414,Z1414⟩,⟨(R u45 Z2330 45),Z6238,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3437,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3759,(R (R Z7417 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R Z905 u20 20),(R Z4923 u76 76),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5538,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2577 49),Z6440,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4096 u76 76) u106 106),(R Z7538 u64 64),(R u1 Z195 1)⟩,⟨Z1131,Z5058,Z1131,Z1131⟩,⟨Z1948,(R (R (R Z5841 u62 62) u106 106) u126 126),Z1948,Z1948⟩,⟨Z2820,(R Z6624 u104 104),Z2820,Z2820⟩⟩,⟨⟨(R u103 Z346 103),Z4388,Z7834,(R u103 Z346 103)⟩,⟨Z1331,(R (R Z5201 u20 20) u106 106),Z1331,Z1331⟩,⟨Z2219,(R (R Z6110 u16 16) u80 80),Z2219,Z2219⟩,⟨(R u60 Z3068 60),(R Z6856 u104 104),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z556,Z4775,Z556,Z556⟩,⟨(R (R Z1463 u76 76) u124 124),(R (R Z5345 u20 20) u106 106),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6286,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3496,(R (R Z7199 u16 16) u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3821,(R (R Z7444 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z936,(R Z4954 u76 76),Z936,Z936⟩,⟨Z1737,(R Z5601 u106 106),Z1737,Z1737⟩,⟨(R u113 Z2615 113),Z6522,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z267,Z4143,Z7698,Z267⟩,⟨Z1161,(R (R Z5081 u20 20) u106 106),Z1161,Z1161⟩,⟨(R u103 Z2019 103),Z5988,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2868,Z6668,Z2868,Z2868⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z4548 u62 62) u126 126),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1359,(R Z5228 u106 106),Z1359,Z1359⟩,⟨Z2243,Z6150,Z2243,Z2243⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R Z6936 u16 16) u80 80),(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z581,Z4801,Z581,Z581⟩,⟨(R u93 Z1490 93),(R (R Z5399 u20 20) u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2482 u104 104),(R (R Z6321 u16 16) u80 80),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3575,(R Z7291 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3883,(R (R (R Z7461 u16 16) u80 80) u104 104),(R u1 Z101 1)⟩,⟨Z988,(R Z4980 u76 76),Z988,Z988⟩,⟨(R u103 Z1809 103),Z5658,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2693 49),Z6558,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z291,(R (R Z4246 u62 62) u126 126),Z7723,Z291⟩,⟨(R u24 Z1204 24),Z5116,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R (R Z2053 u36 36) u39 39),Z6022,(R (R Z2053 u36 36) u39 39),(R (R Z2053 u36 36) u39 39)⟩,⟨(R u60 Z2949 60),(R Z6723 u104 104),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z459,(R (R Z4704 u62 62) u126 126),Z459,Z459⟩,⟨Z1394,(R (R Z5256 u62 62) u126 126),Z1394,Z1394⟩,⟨(R u109 Z2313 109),Z6192,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3353,(R (R Z7015 u64 64) u104 104),Z3353,Z3353⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4836 u62 62) u126 126),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1508 29),Z5437,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2513 113),Z6352,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3641,Z7330,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3710,(R (R Z7404 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R Z774 u80 80),(R Z4906 u76 76),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1582 93),(R (R Z5501 u62 62) u126 126),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2550 113),Z6416,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z4044 u62 62) u126 126),(R (R (R Z7482 u16 16) u64 64) u80 80),(R (R Z165 u20 20) u36 36)⟩,⟨(R u93 Z1077 93),(R Z5025 u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5738,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2783,(R Z6600 u64 64),Z2783,Z2783⟩⟩,⟨⟨Z331,Z4322,(R Z7805 u104 104),Z331⟩,⟨(R u93 Z1293 93),(R Z5173 u106 106),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2197,Z6080,Z2197,Z2197⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z6789 u16 16) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z515,Z4754,Z515,Z515⟩,⟨(R u60 Z1420 60),(R Z5323 u20 20),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2336 45),Z6254,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3456,(R (R Z7173 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z35,Z3764,(R (R Z7421 u16 16) u80 80),Z35⟩,⟨Z920,(R Z4931 u76 76),Z920,Z920⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5555,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2587 49),Z6494,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4113 u62 62) u76 76) u126 126),Z7553,(R u65 Z227 65)⟩,⟨Z1141,Z5062,Z1141,Z1141⟩,⟨Z1967,(R (R Z5855 u62 62) u126 126),Z1967,Z1967⟩,⟨Z2840,Z6636,Z2840,Z2840⟩⟩,⟨⟨(R u24 Z356 24),(R (R Z4415 u62 62) u126 126),(R Z7852 u64 64),(R u24 Z356 24)⟩,⟨Z1344,(R (R (R Z5206 u20 20) u62 62) u126 126),Z1344,Z1344⟩,⟨Z2224,Z6126,Z2224,Z2224⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z6868 u64 64),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R Z560 u76 76),(R Z4784 u20 20),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1469 29),(R Z5357 u20 20),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6298 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3505,(R Z7247 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3830,(R (R Z7448 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R Z960 u20 20),(R Z4960 u76 76),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1763 u106 106),(R Z5618 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2628,(R Z6532 u64 64),Z2628,Z2628⟩⟩,⟨⟨Z276,Z4168,(R Z7706 u104 104),Z276⟩,⟨Z1190,Z5089,Z1190,Z1190⟩,⟨(R (R u103 Z2024 103) u104 104),Z5996,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R (R Z2890 u88 88) u104 104),Z6690,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z4615 u62 62) u126 126),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1368,(R (R Z5233 u62 62) u126 126),Z1368,Z1368⟩,⟨Z2249,Z6158,Z2249,Z2249⟩,⟨Z3317,(R (R Z6940 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R Z590 u16 16),Z4809,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1494 93),(R Z5408 u20 20),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z6328 u16 16) u80 80),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3596,(R (R Z7297 u16 16) u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3984,(R (R (R Z7465 u16 16) u80 80) u104 104),(R u65 Z115 65)⟩,⟨Z1023,(R Z4986 u76 76),Z1023,Z1023⟩,⟨(R u100 Z1852 100),Z5676,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u113 Z2719 113),(R Z6566 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z295,(R Z4256 u20 20),(R Z7732 u64 64),Z295⟩,⟨(R u24 Z1211 24),Z5122,(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨(R u45 Z2084 45),Z6034,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R Z6733 u16 16) u80 80),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z471,(R Z4733 u76 76),Z471,Z471⟩,⟨Z1401,Z5264,Z1401,Z1401⟩,⟨(R u109 Z2317 109),Z6200,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3373,(R (R Z7068 u16 16) u80 80),Z3373,Z3373⟩⟩,⟨⟨Z696,(R (R Z4847 u62 62) u126 126),Z696,Z696⟩,⟨(R u93 Z1531 93),Z5445,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2517 113),Z6366,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3647,Z7351,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3719,(R (R Z7408 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4910 u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1606,Z5523,Z1606,Z1606⟩,⟨(R u113 Z2554 113),Z6424,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u100 Z174 100),(R (R Z4058 u20 20) u76 76),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u100 Z174 100)⟩,⟨Z1095,(R (R Z5038 u76 76) u106 106),Z1095,Z1095⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5748 u62 62) u126 126),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2787,(R Z6608 u104 104),Z2787,Z2787⟩⟩,⟨⟨(R u103 Z335 103),Z4336,(R (R Z7811 u64 64) u104 104),(R u103 Z335 103)⟩,⟨Z1316,(R (R Z5181 u62 62) u126 126),Z1316,Z1316⟩,⟨Z2207,Z6088,Z2207,Z2207⟩,⟨(R u60 Z3054 60),Z6809,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z522,Z4764,Z522,Z522⟩,⟨(R u60 Z1429 60),(R Z5331 u20 20),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2364 109),(R Z6262 u104 104),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3463,(R (R Z7191 u16 16) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3794,(R (R (R Z7436 u16 16) u80 80) u104 104),(R u1 Z39 1)⟩,⟨Z924,(R (R Z4939 u20 20) u76 76),Z924,Z924⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5570 u62 62) u106 106) u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2591 49),(R Z6502 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z247,Z4123,Z7586,Z247⟩,⟨(R Z1145 u88 88),Z5068,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1971 u104 104),Z5956,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2846,Z6646,Z2846,Z2846⟩⟩,⟨⟨(R u24 Z363 24),(R (R Z4463 u62 62) u126 126),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1348,Z5211,Z1348,Z1348⟩,⟨Z2235,Z6134,Z2235,Z2235⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z6902 u16 16) u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z567,(R Z4788 u20 20),Z567,Z567⟩,⟨(R u29 Z1477 29),(R Z5368 u20 20),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2456 u64 64),(R (R Z6310 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3547,(R Z7265 u104 104),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3860,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u65 Z71 65)⟩,⟨Z970,(R Z4968 u76 76),Z970,Z970⟩,⟨(R (R Z1788 u36 36) u39 39),(R Z5634 u106 106),(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨(R u100 Z2664 100),(R Z6540 u104 104),(R u100 Z2664 100),(R u100 Z2664 100)⟩⟩,⟨⟨Z283,(R (R Z4183 u62 62) u126 126),Z7712,Z283⟩,⟨Z1194,(R (R Z5100 u62 62) u126 126),Z1194,Z1194⟩,⟨(R (R u103 Z2028 103) u104 104),Z6004,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u113 Z2921 113),(R Z6698 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z429,(R (R (R Z4668 u62 62) u106 106) u126 126),Z429,Z429⟩,⟨Z1380,(R Z5240 u106 106),Z1380,Z1380⟩,⟨(R u60 Z2258 60),Z6170,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3321,(R (R Z6944 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4817,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1498 93),Z5419,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2505 49),(R (R Z6338 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3616,(R (R Z7301 u16 16) u80 80),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3992,(R (R Z7469 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z1030,(R (R Z4995 u76 76) u106 106),Z1030,Z1030⟩,⟨(R u100 Z1859 100),(R (R (R Z5691 u62 62) u106 106) u126 126),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2750,Z6576,Z2750,Z2750⟩⟩,⟨⟨Z299,(R Z4278 u20 20),Z7749,Z299⟩,⟨(R u24 Z1221 24),Z5132,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨(R u109 Z2128 109),Z6046,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2999,Z6758,Z2999,Z2999⟩⟩,⟨⟨Z478,(R Z4737 u76 76),Z478,Z478⟩,⟨Z1406,(R (R Z5283 u62 62) u126 126),Z1406,Z1406⟩,⟨(R u109 Z2321 109),Z6210,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3388,(R (R Z7073 u16 16) u80 80),Z3388,Z3388⟩⟩,⟨⟨(R Z719 u80 80),Z4855,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1554 29),(R (R Z5452 u62 62) u126 126),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2522,Z6382,Z2522,Z2522⟩,⟨Z3668,(R Z7371 u104 104),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3737,(R (R Z7413 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4917 u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5530 u62 62) u126 126),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2558 113),Z6432,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u100 Z183 100),(R Z4067 u76 76),Z7532,(R u100 Z183 100)⟩,⟨(R u24 Z1111 24),(R (R (R Z5045 u62 62) u76 76) u126 126),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1937,(R (R Z5809 u62 62) u126 126),Z1937,Z1937⟩,⟨(R Z2810 u39 39),(R Z6616 u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4364 u62 62) u126 126),Z7824,(R u103 Z342 103)⟩,⟨Z1325,(R Z5194 u20 20),Z1325,Z1325⟩,⟨Z2212,Z6096,Z2212,Z2212⟩,⟨(R u60 Z3061 60),Z6836,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z550,Z4770,Z550,Z550⟩,⟨Z1444,(R (R (R Z5338 u20 20) u62 62) u126 126),Z1444,Z1444⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6276,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3489,(R (R Z7195 u16 16) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3803,(R (R Z7440 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z930,(R (R Z4947 u20 20) u76 76),Z930,Z930⟩,⟨(R Z1733 u36 36),Z5587,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2605 113),Z6512,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z262,Z4130,(R (R Z7611 u64 64) u104 104),Z262⟩,⟨(R u24 Z1149 24),(R Z5074 u20 20),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1975,(R (R Z5970 u16 16) u80 80),Z1975,Z1975⟩,⟨(R u24 Z2853 24),Z6656,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u24 Z372 24),(R (R Z4508 u62 62) u126 126),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1355,Z5222,Z1355,Z1355⟩,⟨Z2239,Z6142,Z2239,Z2239⟩,⟨(R u63 (R Z3237 u61 61) 63),Z6925,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z574,(R Z4795 u20 20),Z574,Z574⟩,⟨(R u93 Z1486 93),(R Z5386 u20 20),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6316 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3563,(R Z7277 u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3875,(R (R Z7456 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z983,(R Z4974 u76 76),Z983,Z983⟩,⟨(R u103 (R u100 Z1797 100) 103),(R (R Z5645 u62 62) u126 126),(R u103 (R u100 Z1797 100) 103),(R u103 (R u100 Z1797 100) 103)⟩,⟨(R u100 Z2673 100),Z6550,(R u100 Z2673 100),(R u100 Z2673 100)⟩⟩,⟨⟨Z287,Z4200,(R Z7717 u64 64),Z287⟩,⟨(R Z1198 u88 88),Z5109,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2046,Z6012,Z2046,Z2046⟩,⟨(R u113 Z2934 113),Z6714,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4687 u62 62) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1388,Z5247,Z1388,Z1388⟩,⟨(R u45 Z2297 45),Z6180,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3337,Z6985,Z3337,Z3337⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4829,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1502 29),Z5427,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2509 113),(R (R Z6344 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3632,(R (R Z7305 u16 16) u80 80),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4013,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u65 Z129 65)⟩,⟨(R Z1037 u88 88),(R Z5003 u76 76),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R (R u100 Z1866 100) u104 104),(R (R Z5700 u62 62) u126 126),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨Z2764,Z6584,Z2764,Z2764⟩⟩,⟨⟨Z317,(R (R (R Z4306 u20 20) u62 62) u126 126),(R Z7797 u104 104),Z317⟩,⟨(R u24 (R Z1227 u20 20) 24),(R Z5141 u106 106),(R u24 (R Z1227 u20 20) 24),(R u24 (R Z1227 u20 20) 24)⟩,⟨Z2152,Z6060,Z2152,Z2152⟩,⟨(R u63 (R u60 Z3006 60) 63),Z6770,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4742 u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1410,Z5299,Z1410,Z1410⟩,⟨(R u109 Z2325 109),Z6224,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3422,(R (R Z7077 u16 16) u80 80),Z3422,Z3422⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4874 u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1564 29),Z5460,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2526 49),Z6392,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3689,Z7395,Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3706,(R (R Z7401 u16 16) u80 80),(R u1 Z8 1)⟩,⟨(R Z771 u80 80),(R (R Z4899 u62 62) u126 126),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5490 u106 106),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2531 49),Z6410,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z162 u20 20),Z4036,(R (R (R Z7478 u16 16) u64 64) u80 80),(R Z162 u20 20)⟩,⟨(R u29 Z1044 29),(R (R (R Z5010 u62 62) u76 76) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 Z1879 45),(R Z5732 u106 106),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2779,Z6594,Z2779,Z2779⟩⟩,⟨⟨Z328,Z4318,(R (R Z7802 u64 64) u104 104),Z328⟩,⟨(R u93 Z1286 93),Z5159,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2162,(R Z6070 u104 104),Z2162,Z2162⟩,⟨Z3041,(R (R Z6786 u16 16) u80 80),Z3041,Z3041⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4751,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1416,(R Z5316 u20 20),Z1416,Z1416⟩,⟨(R u45 Z2331 45),Z6242,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3451,Z7125,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3760,(R (R Z7418 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R Z906 u20 20),(R Z4924 u76 76),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5540 u62 62) u126 126),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2578 49),Z6442,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z218,(R Z4099 u76 76),Z7546,Z218⟩,⟨Z1138,Z5059,Z1138,Z1138⟩,⟨Z1956,(R Z5843 u106 106),Z1956,Z1956⟩,⟨(R u103 Z2823 103),(R (R Z6626 u64 64) u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z347,Z4406,Z7840,Z347⟩,⟨Z1333,(R Z5202 u20 20),Z1333,Z1333⟩,⟨Z2220,(R (R Z6112 u16 16) u80 80),Z2220,Z2220⟩,⟨(R u60 Z3072 60),(R Z6859 u104 104),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z557,(R Z4777 u106 106),Z557,Z557⟩,⟨(R (R Z1464 u76 76) u124 124),(R Z5347 u20 20),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u109 Z2409 109),Z6288,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3498,(R (R Z7200 u16 16) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3823,(R (R (R Z7445 u16 16) u80 80) u104 104),(R u65 Z64 65)⟩,⟨(R Z957 u20 20),(R Z4955 u76 76),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u100 Z1750 100),Z5602,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2616 113),Z6524,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z269,Z4146,Z7702,Z269⟩,⟨Z1167,(R Z5082 u20 20),Z1167,Z1167⟩,⟨(R u103 Z2021 103),Z5990,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2871,Z6674,Z2871,Z2871⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4596 u106 106),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1360,Z5229,Z1360,Z1360⟩,⟨(R u60 Z2245 60),Z6152,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R Z3314 u126 126) u127 127),(R (R Z6937 u16 16) u80 80),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨Z585,Z4802,Z585,Z585⟩,⟨(R u93 Z1491 93),(R (R (R (R Z5401 u20 20) u62 62) u106 106) u126 126),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z6322 u16 16) u80 80),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3589,(R Z7292 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3885,(R (R (R Z7462 u16 16) u80 80) u104 104),(R u1 Z102 1)⟩,⟨Z1017,(R Z4982 u76 76),Z1017,Z1017⟩,⟨(R u100 Z1846 100),Z5659,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2705 u61 61),Z6560,(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z292,(R (R Z4247 u62 62) u126 126),Z7724,Z292⟩,⟨(R u24 Z1205 24),Z5118,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R (R Z2055 u36 36) u39 39),Z6024,(R (R Z2055 u36 36) u39 39),(R (R Z2055 u36 36) u39 39)⟩,⟨(R u60 Z2962 60),Z6724,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z460,(R (R Z4714 u62 62) u126 126),Z460,Z460⟩,⟨Z1395,Z5259,Z1395,Z1395⟩,⟨(R u109 Z2314 109),Z6194,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3357,Z7017,Z3357,Z3357⟩⟩,⟨⟨(R Z693 u16 16),Z4838,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1527 93),Z5439,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2514 113),Z6358,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3642,Z7344,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3713,(R (R Z7405 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z776,(R Z4907 u76 76),Z776,Z776⟩,⟨(R u93 Z1590 93),(R (R Z5504 u62 62) u126 126),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2551 113),(R Z6418 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),(R Z4052 u76 76),(R (R Z7484 u16 16) u80 80),(R (R Z166 u20 20) u36 36)⟩,⟨(R u93 Z1082 93),(R (R (R Z5027 u62 62) u76 76) u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1905 109),Z5739,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2784 u126 126),(R Z6602 u104 104),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z332,Z4325,(R Z7806 u104 104),Z332⟩,⟨(R u93 Z1299 93),(R Z5174 u106 106),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2198,Z6082,Z2198,Z2198⟩,⟨(R Z3049 u124 124),(R (R Z6790 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z517,Z4755,Z517,Z517⟩,⟨(R u60 Z1423 60),(R (R (R Z5325 u20 20) u62 62) u126 126),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2338 45),Z6256,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3458,(R Z7180 u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3765,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u1 Z36 1)⟩,⟨Z921,(R Z4932 u76 76),Z921,Z921⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5557 u62 62) u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2588 49),Z6496,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4114 u62 62) u76 76) u126 126),(R Z7565 u64 64),(R u65 Z232 65)⟩,⟨(R Z1142 u88 88),Z5064,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1968,(R (R Z5858 u62 62) u126 126),Z1968,Z1968⟩,⟨Z2841,Z6638,Z2841,Z2841⟩⟩,⟨⟨Z357,(R (R Z4416 u62 62) u126 126),Z357,Z357⟩,⟨Z1345,Z5208,Z1345,Z1345⟩,⟨Z2225,Z6128,Z2225,Z2225⟩,⟨(R (R u60 Z3078 60) u64 64),Z6869,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R Z561 u76 76),(R Z4785 u20 20),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1471 29),(R Z5358 u20 20),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2421 109),(R (R Z6300 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3506,Z7254,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3854,(R (R Z7449 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z967,(R Z4962 u76 76),Z967,Z967⟩,⟨Z1765,(R (R Z5623 u62 62) u126 126),Z1765,Z1765⟩,⟨(R (R Z2651 u20 20) u36 36),Z6534,(R (R Z2651 u20 20) u36 36),(R (R Z2651 u20 20) u36 36)⟩⟩,⟨⟨Z277,Z4171,(R Z7709 u104 104),Z277⟩,⟨Z1191,Z5090,Z1191,Z1191⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z5998 u104 104),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R (R Z2891 u88 88) u104 104),Z6692,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z406,(R (R Z4616 u62 62) u126 126),Z406,Z406⟩,⟨Z1369,Z5235,Z1369,Z1369⟩,⟨(R u60 Z2252 60),Z6160,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3318,(R (R Z6941 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4811 u62 62) u126 126),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1495 93),(R (R (R Z5410 u20 20) u62 62) u126 126),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2490 49),(R (R Z6330 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3613,(R (R Z7298 u16 16) u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3988 u20 20),(R (R (R Z7466 u16 16) u80 80) u104 104),(R u65 Z116 65)⟩,⟨Z1024,(R Z4987 u76 76),Z1024,Z1024⟩,⟨(R u100 Z1853 100),(R (R Z5678 u62 62) u126 126),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2720 113),(R Z6568 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z296,(R Z4258 u20 20),(R Z7741 u104 104),Z296⟩,⟨(R u24 Z1215 24),Z5123,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2107,Z6036,Z2107,Z2107⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R Z6749 u16 16) u80 80),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z472,(R Z4734 u76 76),Z472,Z472⟩,⟨Z1402,(R (R Z5266 u62 62) u126 126),Z1402,Z1402⟩,⟨(R u109 Z2318 109),(R Z6202 u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3375,(R (R Z7069 u16 16) u80 80),Z3375,Z3375⟩⟩,⟨⟨Z714,Z4850,Z714,Z714⟩,⟨(R u93 Z1532 93),(R Z5447 u106 106),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2518 113),Z6368,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3649,(R Z7354 u104 104),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3722,(R (R Z7409 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4914 u76 76) u106 106),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5526,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2555 113),Z6426,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u100 Z177 100),(R (R Z4060 u20 20) u76 76),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u100 Z177 100)⟩,⟨(R u24 Z1096 24),(R (R (R (R Z5040 u62 62) u76 76) u106 106) u126 126),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1924,(R Z5798 u106 106),Z1924,Z1924⟩,⟨(R u63 Z2796 63),(R Z6610 u104 104),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u103 Z336 103),Z4346,(R (R Z7814 u64 64) u104 104),(R u103 Z336 103)⟩,⟨Z1321,(R (R Z5185 u62 62) u126 126),Z1321,Z1321⟩,⟨Z2209,Z6090,Z2209,Z2209⟩,⟨(R u60 Z3055 60),(R Z6810 u104 104),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z524,(R (R Z4766 u62 62) u126 126),Z524,Z524⟩,⟨(R u60 Z1432 60),(R (R Z5333 u20 20) u106 106),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R (R Z2381 u106 106) u126 126),(R Z6264 u104 104),(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩,⟨Z3465,(R (R Z7192 u16 16) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3795,(R (R Z7437 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z925,(R (R Z4940 u20 20) u76 76),Z925,Z925⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5575 u62 62) u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2602 113),(R Z6504 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z255,Z4124,Z7601,Z255⟩,⟨Z1146,Z5069,Z1146,Z1146⟩,⟨(R Z1972 u104 104),Z5962,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u24 Z2847 24),Z6648,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u24 Z365 24),Z4492,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1349,Z5213,Z1349,Z1349⟩,⟨Z2236,Z6136,Z2236,Z2236⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z6909 u104 104),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z568,(R Z4790 u20 20),Z568,Z568⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5369 u20 20),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R Z2457 u16 16),(R (R Z6312 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3550,(R Z7269 u104 104),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z88,Z3861,(R (R (R Z7453 u16 16) u80 80) u104 104),Z88⟩,⟨Z971,(R Z4970 u76 76),Z971,Z971⟩,⟨(R Z1789 u36 36),(R (R (R Z5636 u62 62) u106 106) u126 126),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u100 Z2666 100),Z6542,(R u100 Z2666 100),(R u100 Z2666 100)⟩⟩,⟨⟨Z284,(R (R Z4184 u62 62) u126 126),Z7713,Z284⟩,⟨(R Z1195 u88 88),Z5102,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 Z2029 103),Z6006,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u113 Z2927 113),Z6704,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4680,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1381,Z5242,Z1381,Z1381⟩,⟨(R u60 Z2261 60),(R (R Z6174 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3323,(R (R (R Z6945 u16 16) u64 64) u80 80),Z3323,Z3323⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4822,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1499 93),Z5420,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2506 113),(R (R Z6340 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3618,(R (R Z7302 u16 16) u80 80),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3994,(R (R Z7470 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z1031,(R Z4996 u76 76),Z1031,Z1031⟩,⟨(R u100 Z1860 100),Z5693,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R Z2755 u62 62),Z6578,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z300,(R Z4280 u20 20),Z7760,Z300⟩,⟨(R u24 (R Z1222 u20 20) 24),Z5133,(R u24 (R Z1222 u20 20) 24),(R u24 (R Z1222 u20 20) 24)⟩,⟨(R Z2133 u106 106),Z6050,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z6763 u64 64),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z483,(R Z4738 u76 76),Z483,Z483⟩,⟨Z1407,(R Z5292 u106 106),Z1407,Z1407⟩,⟨(R u109 Z2322 109),Z6216,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3399,(R (R (R Z7074 u16 16) u80 80) u104 104),Z3399,Z3399⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4857 u62 62) u126 126),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1555 29),Z5455,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2523 49),Z6384,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3671,(R Z7372 u104 104),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3738,(R (R Z7414 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4919 u62 62) u76 76) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1654 u88 88),Z5533,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2574,Z6434,Z2574,Z2574⟩⟩,⟨⟨(R u100 Z186 100),(R Z4073 u76 76),Z7533,(R u100 Z186 100)⟩,⟨Z1114,(R (R (R Z5049 u62 62) u76 76) u126 126),Z1114,Z1114⟩,⟨Z1940,(R (R Z5812 u62 62) u126 126),Z1940,Z1940⟩,⟨(R u103 Z2816 103),(R Z6618 u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z343,Z4370,Z7830,Z343⟩,⟨Z1327,(R Z5195 u20 20),Z1327,Z1327⟩,⟨Z2214,(R Z6098 u64 64),Z2214,Z2214⟩,⟨(R u60 Z3062 60),(R Z6838 u64 64),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z551,Z4771,Z551,Z551⟩,⟨Z1450,(R Z5340 u20 20),Z1450,Z1450⟩,⟨(R u45 Z2386 45),Z6278,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3491,(R (R Z7196 u16 16) u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3811,(R (R Z7441 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z932,(R (R (R (R Z4950 u20 20) u62 62) u76 76) u126 126),Z932,Z932⟩,⟨(R Z1734 u36 36),Z5593,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2612 113),Z6516,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z263,Z4134,Z7616,Z263⟩,⟨(R u24 Z1154 24),(R Z5075 u20 20),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R Z1976 u104 104),Z5974,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u24 Z2856 24),Z6658,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R Z375 u16 16),Z4538,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1356,Z5223,Z1356,Z1356⟩,⟨Z2240,Z6144,Z2240,Z2240⟩,⟨Z3310,(R (R Z6932 u16 16) u80 80),Z3310,Z3310⟩⟩,⟨⟨Z575,(R (R (R Z4797 u20 20) u62 62) u126 126),Z575,Z575⟩,⟨(R u93 Z1487 93),(R (R (R Z5388 u20 20) u62 62) u126 126),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R (R Z6317 u16 16) u80 80) u104 104),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3564,Z7280,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3880,(R (R Z7458 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z984,(R Z4975 u76 76),Z984,Z984⟩,⟨(R u103 (R u100 Z1798 100) 103),(R (R Z5648 u62 62) u126 126),(R u103 (R u100 Z1798 100) 103),(R u103 (R u100 Z1798 100) 103)⟩,⟨(R Z2676 u124 124),Z6552,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z288,Z4220,Z7720,Z288⟩,⟨(R Z1199 u88 88),Z5111,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2050,Z6014,Z2050,Z2050⟩,⟨(R u113 Z2939 113),Z6715,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4688 u62 62) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1389,Z5249,Z1389,Z1389⟩,⟨(R u45 Z2298 45),Z6182,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3339,Z6989,Z3339,Z3339⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4831 u106 106),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1503 29),(R (R Z5429 u62 62) u126 126),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2510 113),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3633,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4016,(R (R Z7474 u16 16) u80 80),(R u65 Z130 65)⟩,⟨(R Z1038 u88 88),(R (R Z5005 u76 76) u106 106),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R u100 Z1867 100) u104 104),(R (R Z5703 u62 62) u126 126),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2770,Z6586,Z2770,Z2770⟩⟩,⟨⟨Z321,(R (R (R Z4308 u20 20) u62 62) u126 126),(R Z7798 u104 104),Z321⟩,⟨Z1254,Z5142,Z1254,Z1254⟩,⟨Z2156,Z6062,Z2156,Z2156⟩,⟨(R u60 Z3009 60),(R Z6771 u104 104),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4744 u76 76) u106 106),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1411,(R (R Z5301 u62 62) u126 126),Z1411,Z1411⟩,⟨(R u109 Z2326 109),Z6228,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3427,(R (R Z7078 u16 16) u80 80),Z3427,Z3427⟩⟩,⟨⟨(R Z747 u16 16),(R (R (R Z4887 u62 62) u106 106) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1565 29),(R (R Z5462 u62 62) u126 126),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2527 49),Z6394,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3690,(R Z7396 u64 64),Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3707,(R (R Z7402 u16 16) u80 80),(R u1 Z9 1)⟩,⟨(R Z772 u80 80),(R Z4904 u76 76),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1580 93),(R (R (R Z5492 u62 62) u106 106) u126 126),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2532 49),Z6412,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z163 u36 36),(R (R Z4042 u62 62) u126 126),(R (R Z7480 u16 16) u80 80),(R Z163 u36 36)⟩,⟨(R u93 Z1070 93),(R (R Z5022 u76 76) u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 Z1880 45),(R Z5734 u106 106),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R Z2781 u126 126),Z6596,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z329,Z4319,(R Z7803 u104 104),Z329⟩,⟨(R u93 Z1287 93),(R (R Z5163 u62 62) u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2189,Z6074,Z2189,Z2189⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z6787 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z512,(R Z4752 u20 20),Z512,Z512⟩,⟨(R u60 Z1417 60),(R Z5318 u20 20),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2333 45),Z6244,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3452,(R (R Z7151 u64 64) u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3762,(R (R Z7419 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R Z907 u20 20),(R Z4925 u76 76),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5552 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2579 49),Z6444,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4100 u76 76),Z7547,(R u65 Z221 65)⟩,⟨Z1139,Z5060,Z1139,Z1139⟩,⟨Z1957,(R (R (R Z5845 u62 62) u106 106) u126 126),Z1957,Z1957⟩,⟨(R u103 Z2832 103),(R (R Z6628 u64 64) u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z353,Z4408,(R Z7841 u64 64),Z353⟩,⟨Z1335,(R Z5203 u20 20),Z1335,Z1335⟩,⟨Z2222,Z6114,Z2222,Z2222⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z6860 u104 104),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z558,Z4780,Z558,Z558⟩,⟨(R (R Z1465 u76 76) u124 124),(R (R (R Z5350 u20 20) u62 62) u126 126),(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6294 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3500,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3824,(R (R Z7446 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R Z958 u20 20),(R Z4957 u76 76),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u100 Z1751 100),Z5603,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2617 113),Z6528,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z270,(R Z4163 u106 106),Z7703,Z270⟩,⟨Z1186,(R Z5084 u20 20),Z1186,Z1186⟩,⟨(R u103 Z2022 103),Z5992,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2877,Z6676,Z2877,Z2877⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4608,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1362,Z5230,Z1362,Z1362⟩,⟨Z2246,Z6154,Z2246,Z2246⟩,⟨(R (R Z3315 u124 124) u127 127),(R (R (R Z6938 u16 16) u80 80) u104 104),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R Z587 u16 16),Z4804,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1492 93),(R Z5404 u20 20),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z6324 u16 16) u80 80),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3591,(R (R Z7293 u16 16) u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3886,(R (R (R Z7463 u16 16) u80 80) u104 104),(R u1 Z103 1)⟩,⟨Z1018,(R (R Z4984 u76 76) u106 106),Z1018,Z1018⟩,⟨(R u100 Z1847 100),(R (R Z5661 u62 62) u126 126),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2708 113),Z6562,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z293,(R (R Z4248 u62 62) u126 126),Z7730,Z293⟩,⟨(R u24 Z1209 24),(R Z5120 u106 106),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R Z2056 u36 36),(R Z6026 u64 64),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),Z6729,(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z465,(R (R Z4715 u62 62) u126 126),Z465,Z465⟩,⟨Z1396,(R Z5261 u106 106),Z1396,Z1396⟩,⟨(R u109 Z2315 109),Z6196,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3359,Z7028,Z3359,Z3359⟩⟩,⟨⟨(R Z694 u16 16),Z4840,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1528 93),(R (R Z5441 u62 62) u126 126),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2515 113),Z6360,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3644,Z7346,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3715,(R (R Z7406 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4908 u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1591 93),(R (R Z5519 u62 62) u126 126),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2552 113),(R Z6420 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),(R Z4055 u76 76),(R (R (R Z7485 u16 16) u64 64) u80 80),(R (R Z167 u20 20) u36 36)⟩,⟨(R u93 Z1083 93),(R (R Z5036 u76 76) u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1906 109),(R (R Z5741 u62 62) u126 126),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2785 u126 126),(R Z6604 u104 104),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u103 Z333 103),Z4326,(R Z7808 u104 104),(R u103 Z333 103)⟩,⟨Z1304,(R (R (R Z5176 u62 62) u106 106) u126 126),Z1304,Z1304⟩,⟨Z2199,Z6084,Z2199,Z2199⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z6791 u16 16) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z518,Z4759,Z518,Z518⟩,⟨Z1425,(R Z5328 u20 20),Z1425,Z1425⟩,⟨(R u109 Z2357 109),Z6258,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3460,(R (R Z7188 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3773,(R (R Z7434 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z922,(R Z4933 u76 76),Z922,Z922⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5566 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2589 49),Z6498,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4115 u62 62) u76 76) u126 126),Z7581,(R u65 Z233 65)⟩,⟨(R Z1143 u88 88),(R Z5066 u106 106),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1969,(R (R Z5864 u62 62) u126 126),Z1969,Z1969⟩,⟨Z2843,Z6640,Z2843,Z2843⟩⟩,⟨⟨(R u24 Z359 24),Z4426,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1346,Z5209,Z1346,Z1346⟩,⟨Z2231,Z6130,Z2231,Z2231⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6886 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4786 u20 20),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1473 29),(R (R Z5366 u20 20) u106 106),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6308 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3545,(R Z7257 u104 104),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3858,(R (R Z7450 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z968,(R (R (R Z4964 u62 62) u76 76) u126 126),Z968,Z968⟩,⟨(R (R Z1786 u36 36) u39 39),(R Z5632 u106 106),(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,⟨(R u100 Z2660 100),Z6536,(R u100 Z2660 100),(R u100 Z2660 100)⟩⟩,⟨⟨Z281,Z4176,(R Z7710 u104 104),Z281⟩,⟨Z1192,Z5093,Z1192,Z1192⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z6000 u104 104),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R (R Z2892 u88 88) u104 104),Z6694,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4666 u62 62) u106 106) u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1370,Z5236,Z1370,Z1370⟩,⟨(R u60 Z2254 60),Z6162,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3319,(R (R Z6942 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z618,Z4814,Z618,Z618⟩,⟨(R u93 Z1496 93),(R (R (R Z5413 u20 20) u62 62) u126 126),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2494 49),(R (R Z6334 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3614,(R (R (R Z7299 u16 16) u80 80) u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3990,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R u65 Z117 65)⟩,⟨Z1025,(R (R (R Z4989 u62 62) u76 76) u126 126),Z1025,Z1025⟩,⟨(R u100 Z1854 100),(R Z5687 u106 106),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2731,(R Z6570 u104 104),Z2731,Z2731⟩⟩,⟨⟨Z297,(R Z4266 u20 20),(R Z7745 u104 104),Z297⟩,⟨(R u24 Z1216 24),(R (R Z5125 u62 62) u126 126),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u109 Z2121 109),Z6038,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2997 u106 106) u126 126),Z6750,(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨Z475,(R (R Z4735 u20 20) u76 76),Z475,Z475⟩,⟨Z1403,(R Z5278 u106 106),Z1403,Z1403⟩,⟨(R u109 Z2319 109),(R Z6204 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3382,(R (R Z7071 u16 16) u80 80),Z3382,Z3382⟩⟩,⟨⟨Z715,(R Z4852 u106 106),Z715,Z715⟩,⟨(R u93 Z1534 93),Z5448,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2519 113),Z6374,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3651,(R Z7362 u104 104),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4915 u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1639,Z5527,Z1639,Z1639⟩,⟨(R u113 Z2556 113),Z6428,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z179,(R Z4062 u76 76),Z7513,Z179⟩,⟨(R u24 Z1107 24),(R Z5042 u76 76),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1925,(R (R (R Z5800 u62 62) u106 106) u126 126),Z1925,Z1925⟩,⟨(R u63 Z2802 63),(R Z6612 u104 104),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z340,Z4354,Z7820,Z340⟩,⟨Z1322,(R (R Z5188 u62 62) u126 126),Z1322,Z1322⟩,⟨Z2210,Z6092,Z2210,Z2210⟩,⟨(R u60 Z3056 60),(R Z6831 u104 104),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z531,(R Z4768 u20 20),Z531,Z531⟩,⟨Z1440,(R Z5335 u20 20),Z1440,Z1440⟩,⟨Z2382,Z6268,Z2382,Z2382⟩,⟨Z3467,(R (R Z7193 u16 16) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3799,(R (R Z7438 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z926,(R (R Z4941 u20 20) u76 76),Z926,Z926⟩,⟨Z1712,(R (R Z5579 u62 62) u126 126),Z1712,Z1712⟩,⟨(R u113 Z2603 113),Z6506,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z256,(R Z4126 u20 20),(R Z7605 u104 104),Z256⟩,⟨(R Z1147 u88 88),(R (R Z5071 u62 62) u126 126),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1973 u104 104),Z5966,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u24 Z2850 24),(R Z6650 u64 64),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z366,(R (R Z4506 u62 62) u126 126),Z366,Z366⟩,⟨Z1353,Z5218,Z1353,Z1353⟩,⟨Z2237,(R Z6138 u104 104),Z2237,Z2237⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6910,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z569,(R (R Z4792 u20 20) u106 106),Z569,Z569⟩,⟨(R u93 Z1484 93),(R (R (R Z5371 u20 20) u62 62) u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6313 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3559,(R (R Z7271 u64 64) u104 104),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3866,(R (R Z7454 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z979,(R (R Z4972 u76 76) u106 106),Z979,Z979⟩,⟨(R Z1791 u39 39),Z5639,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2667,Z6546,Z2667,Z2667⟩⟩,⟨⟨Z285,(R Z4190 u20 20),Z7715,Z285⟩,⟨(R Z1196 u88 88),Z5104,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2044,Z6008,Z2044,Z2044⟩,⟨(R u113 Z2928 113),(R Z6708 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4685 u62 62) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1382,Z5243,Z1382,Z1382⟩,⟨(R u100 Z2273 100),(R (R Z6176 u16 16) u80 80),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3328,Z6952,Z3328,Z3328⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4824 u62 62) u126 126),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1500,Z5422,Z1500,Z1500⟩,⟨(R u113 Z2507 113),(R (R Z6341 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3619,(R (R Z7303 u16 16) u80 80),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3996,(R (R Z7471 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z1035,(R Z4997 u76 76),Z1035,Z1035⟩,⟨(R u100 Z1864 100),Z5694,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2757,Z6580,Z2757,Z2757⟩⟩,⟨⟨Z302,(R (R Z4288 u20 20) u106 106),Z7788,Z302⟩,⟨(R u24 (R Z1224 u20 20) 24),(R (R Z5136 u62 62) u126 126),(R u24 (R Z1224 u20 20) 24),(R u24 (R Z1224 u20 20) 24)⟩,⟨Z2150,Z6052,Z2150,Z2150⟩,⟨(R u63 (R u60 Z3004 60) 63),(R (R Z6764 u16 16) u80 80),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z491,(R Z4739 u76 76),Z491,Z491⟩,⟨Z1408,(R Z5294 u106 106),Z1408,Z1408⟩,⟨(R u109 Z2323 109),Z6218,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3408,(R (R Z7075 u16 16) u80 80),Z3408,Z3408⟩⟩,⟨⟨(R Z721 u80 80),(R Z4869 u106 106),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1556 29),(R Z5457 u106 106),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2524 49),Z6386,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3672,(R Z7373 u104 104),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3756,(R (R (R Z7415 u16 16) u80 80) u104 104),(R u65 Z28 65)⟩,⟨Z883,(R (R Z4921 u20 20) u76 76),Z883,Z883⟩,⟨(R Z1655 u80 80),(R Z5535 u106 106),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2575,Z6436,Z2575,Z2575⟩⟩,⟨⟨(R Z188 u76 76),(R Z4075 u76 76),Z7536,(R Z188 u76 76)⟩,⟨Z1127,(R (R (R Z5052 u62 62) u76 76) u126 126),Z1127,Z1127⟩,⟨Z1943,(R Z5838 u106 106),Z1943,Z1943⟩,⟨Z2817,(R Z6620 u104 104),Z2817,Z2817⟩⟩,⟨⟨(R u103 Z344 103),Z4378,(R Z7831 u64 64),(R u103 Z344 103)⟩,⟨Z1328,(R Z5196 u20 20),Z1328,Z1328⟩,⟨Z2215,Z6106,Z2215,Z2215⟩,⟨(R u60 Z3066 60),(R Z6840 u104 104),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z554,Z4772,Z554,Z554⟩,⟨(R Z1460 u76 76),(R Z5341 u20 20),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6280,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3493,(R (R Z7197 u16 16) u80 80),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3813,(R (R Z7442 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z933,(R Z4952 u76 76),Z933,Z933⟩,⟨(R Z1735 u36 36),(R (R Z5596 u62 62) u126 126),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2613 113),Z6518,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z264,Z4136,(R Z7631 u64 64),Z264⟩,⟨(R u24 Z1155 24),(R Z5077 u20 20),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u103 Z2015 103),Z5978,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u24 Z2859 24),Z6660,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z380,(R (R Z4546 u62 62) u126 126),Z380,Z380⟩,⟨Z1357,Z5224,Z1357,Z1357⟩,⟨Z2241,Z6146,Z2241,Z2241⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R Z6933 u16 16) u80 80),(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z579,Z4799,Z579,Z579⟩,⟨(R u93 Z1488 93),(R (R Z5397 u20 20) u106 106),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2467,(R (R (R Z6318 u16 16) u80 80) u104 104),Z2467,Z2467⟩,⟨Z3566,(R Z7282 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3881,(R (R Z7459 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z985,(R (R (R Z4977 u62 62) u76 76) u126 126),Z985,Z985⟩,⟨(R u100 Z1799 100),Z5654,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2681,Z6554,Z2681,Z2681⟩⟩,⟨⟨Z289,Z4232,Z7721,Z289⟩,⟨Z1200,(R (R Z5113 u62 62) u126 126),Z1200,Z1200⟩,⟨(R (R Z2051 u36 36) u39 39),Z6016,(R (R Z2051 u36 36) u39 39),(R (R Z2051 u36 36) u39 39)⟩,⟨Z2942,(R (R Z6716 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4702 u62 62) u126 126),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1391,Z5252,Z1391,Z1391⟩,⟨(R u45 Z2302 45),Z6184,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3351,Z6994,Z3351,Z3351⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4833,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1505 29),Z5434,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2511 113),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3635,Z7323,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z139,Z4028,(R (R Z7475 u16 16) u80 80),Z139⟩,⟨(R Z1040 u88 88),(R Z5006 u76 76),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R u100 Z1869 100) u104 104),(R Z5718 u106 106),(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨Z2772,Z6588,Z2772,Z2772⟩⟩,⟨⟨(R Z323 u39 39),Z4314,(R Z7799 u104 104),(R Z323 u39 39)⟩,⟨(R u29 Z1255 29),Z5144,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2158,Z6064,Z2158,Z2158⟩,⟨(R u63 Z3011 63),(R (R Z6779 u16 16) u80 80),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4745 u76 76),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1412,(R (R Z5305 u62 62) u126 126),Z1412,Z1412⟩,⟨(R u109 Z2328 109),(R Z6230 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3433,(R (R Z7079 u16 16) u80 80),Z3433,Z3433⟩⟩,⟨⟨(R Z748 u16 16),Z4890,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5474 u106 106),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2528 49),Z6396,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3691,(R Z7397 u64 64),Z3691,Z3691⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40060 ok40060)
