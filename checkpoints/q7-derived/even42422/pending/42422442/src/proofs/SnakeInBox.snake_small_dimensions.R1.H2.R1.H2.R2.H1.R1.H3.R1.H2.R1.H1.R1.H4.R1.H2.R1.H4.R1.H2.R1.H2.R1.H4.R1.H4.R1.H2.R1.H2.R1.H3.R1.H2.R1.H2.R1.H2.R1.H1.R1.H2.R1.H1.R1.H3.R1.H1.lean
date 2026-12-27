import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s35047 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309923) (lf 7305586274501646270484) (lf 57349)) (node (lf 96768365985928) (lf 1135001672419213328) (lf 96768365985928) (lf 96768365985928)) (node (lf 114912455598217) (lf 954862082686713908) (lf 114912455598217) (lf 114912455598217)) (node (lf 1049465172316979368) (lf 96768030367780) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 40134926016521) (lf 138551552344080) (lf 140749300744214) (lf 40134926016521)) (node (lf 855780697969082510) (lf 1135043453861691408) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 123159329734856) (lf 954873077803057216) (lf 123159329734856) (lf 123159329734856)) (node (lf 16712097975) (lf 138004682096696) (lf 16712097975) (lf 16712097975))) (node (node (lf 44531361882121) (lf 954862087988478004) (lf 11812110374) (lf 44531361882121)) (node (lf 11511308769138242388008) (lf 9150368779262130241576) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 1810587) (lf 8265105231896812109908) (lf 1810587) (lf 1810587)) (node (lf 141304291852512) (lf 639585917635510280) (lf 141304291852512) (lf 141304291852512))) (node (node (lf 156136825651220) (lf 1008922877850550356) (lf 114356994572344) (lf 156136825651220)) (node (lf 614467) (lf 109962706092076) (lf 614467) (lf 614467)) (node (lf 843811) (lf 85221546852364) (lf 843811) (lf 843811)) (node (lf 3457327) (lf 140746883907596) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1335435) (lf 3342709) (lf 96766955814932) (lf 1335435)) (node (lf 11745452171) (lf 954862082686615568) (lf 11745452171) (lf 11745452171)) (node (lf 59928820162629) (lf 8265096207105371308084) (lf 59928820162629) (lf 59928820162629)) (node (lf 13429720636300764741676) (lf 11812429862) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1006739467) (lf 10940039198) (lf 1153049058022850582) (lf 1006739467)) (node (lf 12148170899) (lf 9150368773764572102686) (lf 12148170899) (lf 12148170899)) (node (lf 7852433429) (lf 1135023662652096576) (lf 7852433429) (lf 7852433429)) (node (lf 1144050661036048566) (lf 140750642962500) (lf 1144050661036048566) (lf 1144050661036048566))) (node (node (lf 3556941843) (lf 1008913531129298998) (lf 108859436351526) (lf 3556941843)) (node (lf 2056383) (lf 1134999473396121640) (lf 2056383) (lf 2056383)) (node (lf 6241820749) (lf 139652339056726) (lf 6241820749) (lf 6241820749)) (node (lf 3178761) (lf 936823494652772360) (lf 3178761) (lf 3178761))) (node (node (lf 352291) (lf 1144031961552699459) (lf 1044942873474957380) (lf 352291)) (node (lf 112713432342661) (lf 136350985551916) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990819) (lf 85221680922638) (lf 1990819) (lf 1990819)) (node (lf 3375425) (lf 1153035863212032012) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9463472261) (lf 3473791) (lf 7674737328758622568468) (lf 9463472261)) (node (lf 130304007577771) (lf 112155286831120) (lf 130304007577771) (lf 130304007577771)) (node (lf 121509793800333) (lf 954863182198341686) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449960495) (lf 17181138982) (lf 7449960495) (lf 7449960495))) (node (node (lf 5167521805) (lf 918841537642201128) (lf 1062946280089419812) (lf 5167521805)) (node (lf 93089501971846011145191444) (lf 918821190502973470) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 118211661586583) (lf 112163608428616) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072827) (lf 1130531063778312272) (lf 2072827) (lf 2072827))) (node (node (lf 47832447049751) (lf 548928) (lf 11812110392) (lf 47832447049751)) (node (lf 499757) (lf 9150593959243499175976) (lf 499757) (lf 499757)) (node (lf 6510338079) (lf 738675560167014408) (lf 6510338079) (lf 6510338079)) (node (lf 3162391) (lf 140746615619592) (lf 3162391) (lf 3162391))) (node (node (lf 125906229469349) (lf 17046986878) (lf 8781695128555888640080) (lf 125906229469349)) (node (lf 1035945575462789314) (lf 954858784151830574) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15906676933) (lf 1130493676355878932) (lf 15906676933) (lf 15906676933)) (node (lf 3293511) (lf 7674584203072756809742) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2617368583) (lf 109955995164688) (lf 8560027923010472411158) (lf 2617368583)) (node (lf 8707709974640019669132) (lf 1117004865827602448) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12322848423588385046542) (lf 116560447045686) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 16309182643) (lf 138004682637422) (lf 16309182643) (lf 16309182643))) (node (node (lf 3154255887) (lf 963864889196724268) (lf 8781541981979301953572) (lf 3154255887)) (node (lf 11437260579666835947558) (lf 117658348077086) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 8120967241) (lf 8265096220299510841420) (lf 8120967241) (lf 8120967241)) (node (lf 2089087) (lf 138004547928172) (lf 2089087) (lf 2089087))) (node (node (lf 118208171532435) (lf 963882476215304259) (lf 140753327489132) (lf 118208171532435)) (node (lf 8523341871) (lf 9371756731943835041836) (lf 8523341871) (lf 8523341871)) (node (lf 1585320401457348688) (lf 1130531058946473992) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3195173) (lf 792711609138135052) (lf 3195173) (lf 3195173))) (node (node (lf 88859811120685952352403462) (lf 783718697226534928) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874309) (lf 9150593962542034059310) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908841) (lf 137998775926806) (lf 1908841) (lf 1908841)) (node (lf 3342681) (lf 140747018272782) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 155659) (lf 3260777) (lf 738671705299648532) (lf 155659)) (node (lf 127555161366664) (lf 95661806960656) (lf 127555161366664) (lf 127555161366664)) (node (lf 936859236700815496) (lf 1135006070465888308) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7449976939) (lf 137999715598372) (lf 7449976939) (lf 7449976939))) (node (node (lf 9740205152082650513412) (lf 878294296917508126) (lf 140747555143702) (lf 9740205152082650513412)) (node (lf 1071961176731410574) (lf 756691603112132638) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14430150867) (lf 1135017065582231616) (lf 14430150867) (lf 14430150867)) (node (lf 16711999703) (lf 17180876856) (lf 16711999703) (lf 16711999703))) (node (node (lf 1225023080250851336) (lf 1008913530995081268) (lf 114354578456614) (lf 1225023080250851336)) (node (lf 516139) (lf 7822230227550390878248) (lf 516139) (lf 516139)) (node (lf 1826971) (lf 9298167936022699835476) (lf 1826971) (lf 1826971)) (node (lf 3195139) (lf 675614713446580232) (lf 3195139) (lf 3195139))) (node (node (lf 1288081172555022350) (lf 1117009266760155220) (lf 140753326932024) (lf 1288081172555022350)) (node (lf 1663171) (lf 9150503889449974857772) (lf 1663171) (lf 1663171)) (node (lf 1925349) (lf 936833944040112140) (lf 1925349) (lf 1925349)) (node (lf 3359031) (lf 96766419435532) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 1062946279015677972) (lf 7158066364012550996100)) (node (lf 1417261) (lf 1135006070465789968) (lf 1417261) (lf 1417261)) (node (lf 100344237589254090412032012) (lf 117659824472116) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127590605) (lf 107762541953062) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5033287691) (lf 1134996726899245086) (lf 90163711885348) (lf 5033287691)) (node (lf 16308920467) (lf 8264952079822667284510) (lf 16308920467) (lf 16308920467)) (node (lf 120960574963908) (lf 1117010363385823296) (lf 120960574963908) (lf 120960574963908)) (node (lf 2039929) (lf 1130517868967493702) (lf 2039929) (lf 2039929))) (node (node (lf 5704687637) (lf 1144014371850010678) (lf 114356994572326) (lf 5704687637)) (node (lf 1400987) (lf 9298059825442386935848) (lf 1400987) (lf 1400987)) (node (lf 761933) (lf 139653010145376) (lf 761933) (lf 761933)) (node (lf 3326217) (lf 882802293115224072) (lf 3326217) (lf 3326217))) (node (node (lf 1466531) (lf 15033983072) (lf 1153052359644790852) (lf 1466531)) (node (lf 117111747289221) (lf 6715425586424339398702) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852597349) (lf 85221681070094) (lf 7852597349) (lf 7852597349)) (node (lf 3506497) (lf 666610813934665742) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10000375941) (lf 116559171977283) (lf 936830094138802196) (lf 10000375941)) (node (lf 103915728511141) (lf 136347495432208) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707800064226900869260) (lf 1144014369366474806) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 140203773452463) (lf 16845766712) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 112711552835717) (lf 11275624488) (lf 891802890870915108) (lf 112711552835717)) (node (lf 103915996881045) (lf 1144001175226941470) (lf 103915996881045) (lf 103915996881045)) (node (lf 14967038103) (lf 7896161336625625464904) (lf 14967038103) (lf 14967038103)) (node (lf 2072701) (lf 138002668879952) (lf 2072701) (lf 2072701))) (node (node (lf 10256777044238822162438) (lf 139648916504640) (lf 1044942877501489220) (lf 10256777044238822162438)) (node (lf 16980091061) (lf 138549740404776) (lf 16980091061) (lf 16980091061)) (node (lf 1040479) (lf 96767426232328) (lf 1040479) (lf 1040479)) (node (lf 3391773) (lf 1153029265873731592) (lf 3391773) (lf 3391773))) (node (node (lf 8412526040113757855906) (lf 1144052856904466556) (lf 1153051260938453072) (lf 8412526040113757855906)) (node (lf 1035945575395639430) (lf 9371846805035894243374) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449944167) (lf 85222083723284) (lf 7449944167) (lf 7449944167)) (node (lf 3457357) (lf 96766553014286) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4765048839) (lf 112163272884240) (lf 882787994900414486) (lf 4765048839)) (node (lf 61026049810471) (lf 14227767312) (lf 61026049810471) (lf 61026049810471)) (node (lf 5436448785) (lf 117659958689846) (lf 5436448785) (lf 5436448785)) (node (lf 68727329415221) (lf 17181925552) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 81604190059559036492267526) (lf 1144008874291871788) (lf 8707800041680603316260) (lf 81604190059559036492267526)) (node (lf 35737953558581) (lf 136350046027806) (lf 35737953558581) (lf 35737953558581)) (node (lf 1549304248285167688) (lf 8265105227498765598796) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 17249067199) (lf 17181139060) (lf 17249067199) (lf 17249067199))) (node (node (lf 7896026205551422750854) (lf 1008918479804039244) (lf 936856480001851448) (lf 7896026205551422750854)) (node (lf 17114325175) (lf 8264961094718503436332) (lf 17114325175) (lf 17114325175)) (node (lf 141302345474257) (lf 137997837041672) (lf 141302345474257) (lf 141302345474257)) (node (lf 3326245) (lf 792714907673067532) (lf 3326245) (lf 3326245))) (node (node (lf 57727112241189) (lf 954855485616750608) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259970569) (lf 138550143057966) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751456828358694338600) (lf 137998776074262) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3473755) (lf 8560181040999756775438) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1204357) (lf 3195245) (lf 7674584206371291693076) (lf 1204357)) (node (lf 3020251147) (lf 1008901980485435408) (lf 3020251147) (lf 3020251147)) (node (lf 1044949476249731208) (lf 9150485879449511854132) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15906726059) (lf 1130517866685792292) (lf 15906726059) (lf 15906726059))) (node (node (lf 13490004103) (lf 89620801388574) (lf 8560181045397803286550) (lf 13490004103)) (node (lf 97318457409704) (lf 8264916051025648255006) (lf 97318457409704) (lf 97318457409704)) (node (lf 14430134419) (lf 13690830912) (lf 14430134419) (lf 14430134419)) (node (lf 17114751159) (lf 936856485035114564) (lf 17114751159) (lf 17114751159))) (node (node (lf 10109185075051545919507) (lf 100066497396790) (lf 17180327974) (lf 10109185075051545919507)) (node (lf 1564861) (lf 9297969753449839362088) (lf 1564861) (lf 1564861)) (node (lf 2056395) (lf 139652204838996) (lf 2056395) (lf 2056395)) (node (lf 3285391) (lf 792723703497785352) (lf 3285391) (lf 3285391))) (node (node (lf 12819095695) (lf 1008923970718318627) (lf 8560181070686570725444) (lf 12819095695)) (node (lf 42336097181701) (lf 116559775957036) (lf 42336097181701) (lf 42336097181701)) (node (lf 1925351) (lf 1130533258238197772) (lf 1925351) (lf 1925351)) (node (lf 3211577) (lf 1062926485121597452) (lf 3211577) (lf 3211577)))) (node (node (node (lf 2483101701) (lf 3416479) (lf 1044916484390191124) (lf 2483101701)) (node (lf 59927477723173) (lf 954863182198259728) (lf 59927477723173) (lf 59927477723173)) (node (lf 130305886871749) (lf 9298167918430513791028) (lf 130305886871749) (lf 130305886871749)) (node (lf 1135037413930598604) (lf 138002668584998) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 11476787339) (lf 774711505823563816) (lf 1044925280483065892) (lf 11476787339)) (node (lf 31339638579221) (lf 9371756724247253647390) (lf 31339638579221) (lf 31339638579221)) (node (lf 990909030104334484) (lf 1144037459110920256) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8121032761) (lf 1130533262130511942) (lf 8121032761) (lf 8121032761))) (node (node (lf 117110136283283) (lf 116559171977280) (lf 140753058463782) (lf 117110136283283)) (node (lf 1548349) (lf 112161460944936) (lf 1548349) (lf 1548349)) (node (lf 16980386013) (lf 139654620758136) (lf 16980386013) (lf 16980386013)) (node (lf 3375377) (lf 96766151000072) (lf 3375377) (lf 3375377))) (node (node (lf 88253503491431971867082756) (lf 1135030262339436640) (lf 936857581929496646) (lf 88253503491431971867082756)) (node (lf 8412670170696942895236) (lf 7379517380278345973806) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693637) (lf 1130512367651176462) (lf 7315693637) (lf 7315693637)) (node (lf 3195205) (lf 675618011981463566) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221666949) (lf 95668450738192) (lf 1153049057888632852) (lf 13221666949)) (node (lf 130304812916909) (lf 954873077803057168) (lf 130304812916909) (lf 130304812916909)) (node (lf 7449747531) (lf 9371846809433940754486) (lf 7449747531) (lf 7449747531)) (node (lf 139654017663150) (lf 138001998282822) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 112161729912970) (lf 810742501865848876) (lf 140748494667812) (lf 112161729912970)) (node (lf 99517749035156) (lf 9298059819944828796958) (lf 99517749035156) (lf 99517749035156)) (node (lf 5839167561) (lf 117661166649416) (lf 5839167561) (lf 5839167561)) (node (lf 14020088513050138345532) (lf 1130533264412213352) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 14429642899) (lf 954873077803057187) (lf 140750777352262) (lf 14429642899)) (node (lf 4362592311) (lf 8264925065921484406828) (lf 4362592311) (lf 4362592311)) (node (lf 17114603743) (lf 137997836550152) (lf 17114603743) (lf 17114603743)) (node (lf 3522845) (lf 8560226073697495678984) (lf 3522845) (lf 3522845))) (node (node (lf 30239724216359) (lf 86865713807376) (lf 30239724216359) (lf 30239724216359)) (node (lf 40136939708425) (lf 8265096203806836424750) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927719) (lf 1130531059751780372) (lf 7449927719) (lf 7449927719)) (node (lf 3457359) (lf 96766553161742) (lf 3457359) (lf 3457359)))) (node (node (node (lf 10134610055) (lf 123156241842192) (lf 1062931982679588886) (lf 10134610055)) (node (lf 11142328850567594852366) (lf 14362001424) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 44535388905489) (lf 9150593966940080570422) (lf 44535388905489) (lf 44535388905489)) (node (lf 66528305913909) (lf 138001997414456) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 86871016292486) (lf 954858789453594670) (lf 8707908128071660404772) (lf 86871016292486)) (node (lf 66524816023607) (lf 9372062969021915398174) (lf 66524816023607) (lf 66524816023607)) (node (lf 761931) (lf 9298167931624653324364) (lf 761931) (lf 761931)) (node (lf 141304359002361) (lf 792710509358055432) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1220745) (lf 1117004870861127756) (lf 140750642249784) (lf 1220745)) (node (lf 1441187619047702584) (lf 918828887084367916) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1153045214564942032) (lf 698136016963354636) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3309863) (lf 1153003977374351372) (lf 3309863) (lf 3309863))) (node (node (lf 31338833158153) (lf 1144006672784883728) (lf 31338833158153) (lf 31338833158153)) (node (lf 7047028745) (lf 7527091336166825705524) (lf 7047028745) (lf 7047028745)) (node (lf 136904835915945) (lf 1130531059885998102) (lf 136904835915945) (lf 136904835915945)) (node (lf 3408225) (lf 8781587005880947834894) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 891794094777745428) (lf 1204359)) (node (lf 90068884478223274941366282) (lf 819754091852234768) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13758980235) (lf 8265060178308352278580) (lf 13758980235) (lf 13758980235)) (node (lf 68726792478765) (lf 1071946881670430756) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 110512261111941) (lf 954852741804097566) (lf 8560226081394077073430) (lf 110512261111941)) (node (lf 1466419) (lf 783713200876404766) (lf 1466419) (lf 1466419)) (node (lf 5704933397) (lf 963886874261880896) (lf 5704933397) (lf 5704933397)) (node (lf 17114521783) (lf 1062957274601717828) (lf 17114521783) (lf 17114521783))) (node (node (lf 12013723795) (lf 963870386754863158) (lf 1071964470836232230) (lf 12013723795)) (node (lf 2056381) (lf 100066832859176) (lf 2056381) (lf 2056381)) (node (lf 6510321749) (lf 123159664394326) (lf 6510321749) (lf 6510321749)) (node (lf 3482023) (lf 1153011673687425032) (lf 3482023) (lf 3482023))) (node (node (lf 1835166) (lf 1117010363385823299) (lf 8707800059272789360708) (lf 1835166)) (node (lf 97926681115941660810297348) (lf 123156845821996) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990891) (lf 140754333827084) (lf 1990891) (lf 1990891)) (node (lf 3391803) (lf 7674737324360576057356) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630618117) (lf 3359103) (lf 7674728321559367811092) (lf 4630618117)) (node (lf 11068532865973856059404) (lf 1116992771199516688) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 130306155323589) (lf 139650057355316) (lf 130306155323589) (lf 130306155323589)) (node (lf 9298226494919463764140) (lf 138004547862566) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1140957195) (lf 92369916002344) (lf 882802294994272292) (lf 1140957195)) (node (lf 31339638464533) (lf 100066161770526) (lf 31339638464533) (lf 31339638464533)) (node (lf 6376054807) (lf 1135043453861691456) (lf 6376054807) (lf 6376054807)) (node (lf 2056315) (lf 140750777180230) (lf 2056315) (lf 2056315))) (node (node (lf 117110136283269) (lf 123156241842240) (lf 114361021104184) (lf 117110136283269)) (node (lf 8389140541) (lf 9298113868637915480104) (lf 8389140541) (lf 8389140541)) (node (lf 1826911) (lf 1130480481410842632) (lf 1826911) (lf 1826911)) (node (lf 3358995) (lf 936823494652919816) (lf 3358995) (lf 3358995))) (node (node (lf 99517413531813) (lf 16643981379) (lf 1153051260267364422) (lf 99517413531813)) (node (lf 98531217821732469624815622) (lf 9150404811357684154414) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6778560549) (lf 1130533258372415502) (lf 6778560549) (lf 6778560549)) (node (lf 3342661) (lf 792723703900438542) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1543577607) (lf 10939269136) (lf 738672806019235862) (lf 1543577607)) (node (lf 6936768500368374268044) (lf 1135017065582231568) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449698375) (lf 9150503894947532996662) (lf 7449698375) (lf 7449698375)) (node (lf 7852679251) (lf 138004279984232) (lf 7852679251) (lf 7852679251))) (node (node (lf 17043571204107) (lf 900827139401121836) (lf 1153029267752779812) (lf 17043571204107)) (node (lf 31339772796967) (lf 9371864810638310735902) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120885321) (lf 138551887888456) (lf 8120885321) (lf 8120885321)) (node (lf 1153060609606910140) (lf 140754334580840) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 12282159239) (lf 13423370312) (lf 114361021399120) (lf 12282159239)) (node (lf 4228309039) (lf 7527082324569524437036) (lf 4228309039) (lf 4228309039)) (node (lf 17114587295) (lf 1130512367248523272) (lf 17114587295) (lf 17114587295)) (node (lf 3473695) (lf 1153051256106614792) (lf 3473695) (lf 3473695))) (node (node (lf 56628540137479) (lf 1116979577059786768) (lf 56628540137479) (lf 56628540137479)) (node (lf 7047028807) (lf 9371900848231422787630) (lf 7047028807) (lf 7047028807)) (node (lf 15638257863) (lf 140754333892628) (lf 15638257863) (lf 15638257863)) (node (lf 3178841) (lf 140749300678670) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1122313) (lf 548880) (lf 96767090032662) (lf 1122313)) (node (lf 131404458762415) (lf 1135030259721961488) (lf 131404458762415) (lf 131404458762415)) (node (lf 123159329734856) (lf 138550679928886) (lf 123159329734856) (lf 123159329734856)) (node (lf 112434528969722038816768052) (lf 127553751547960) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 783713206178758790) (lf 98966985769012) (lf 107763951239206) (lf 783713206178758790)) (node (lf 66524279119913) (lf 9150359772062875484200) (lf 66524279119913) (lf 66524279119913)) (node (lf 1827037) (lf 139651667968076) (lf 1827037) (lf 1827037)) (node (lf 1157564759124410592) (lf 1152998479547695112) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 1269899) (lf 963886879429279828) (lf 108859436351544) (lf 1269899)) (node (lf 175926223028280) (lf 1116987273641459756) (lf 175926223028280) (lf 175926223028280)) (node (lf 827427) (lf 137998104838156) (lf 827427) (lf 827427)) (node (lf 3391789) (lf 7674584201973245181964) (lf 3391789) (lf 3391789))) (node (node (lf 97318121808009) (lf 918828887084204048) (lf 97318121808009) (lf 97318121808009)) (node (lf 128107132035271) (lf 100067638165556) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108474212521) (lf 140747891458070) (lf 128108474212521) (lf 128108474212521)) (node (lf 3539297) (lf 6051207677487115059220) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 155653) (lf 3342691) (lf 7674521155976508391444) (lf 155653)) (node (lf 127555161366692) (lf 1144008871808172048) (lf 127555161366692) (lf 127555161366692)) (node (lf 128106595131529) (lf 1008905279020466228) (lf 128106595131529) (lf 128106595131529)) (node (lf 9150634525732254580904) (lf 138000521789476) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 9740061023700435124228) (lf 139648916504592) (lf 891795194289520662) (lf 9740061023700435124228)) (node (lf 1071961176731410602) (lf 1144050653250650128) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 1728595) (lf 963880277192015936) (lf 1728595) (lf 1728595)) (node (lf 17114800359) (lf 10402824248) (lf 17114800359) (lf 17114800359))) (node (node (lf 1224988445433233416) (lf 963869287243235380) (lf 17181311014) (lf 1224988445433233416)) (node (lf 516157) (lf 6715425583125804515368) (lf 516157) (lf 516157)) (node (lf 1827027) (lf 9371909876321398472788) (lf 1827027) (lf 1827027)) (node (lf 141304157634784) (lf 8559928836122088685576) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 156136825651212) (lf 14228414548) (lf 140751447654456) (lf 156136825651212)) (node (lf 680003) (lf 7822338316140471222316) (lf 680003) (lf 680003)) (node (lf 942147) (lf 137998104985612) (lf 942147) (lf 942147)) (node (lf 3506479) (lf 96766418944012) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1597579) (lf 3252619) (lf 882802293920530452) (lf 1597579)) (node (lf 15772016811) (lf 1008905279020367888) (lf 15772016811) (lf 15772016811)) (node (lf 44535388872717) (lf 116560312827956) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127639757) (lf 16845766694) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 2885787659) (lf 10603749406) (lf 1153052356557783062) (lf 2885787659)) (node (lf 16308936883) (lf 7379508364282998194206) (lf 16308936883) (lf 16308936883)) (node (lf 64327135043605) (lf 1144030862041055296) (lf 64327135043605) (lf 64327135043605)) (node (lf 1117025763931635894) (lf 140750642700356) (lf 1117025763931635894) (lf 1117025763931635894))) (node (node (lf 5704425491) (lf 12215148598) (lf 140750776483878) (lf 5704425491)) (node (lf 1466539) (lf 7527172394363048755240) (lf 1466539) (lf 1466539)) (node (lf 8389369941) (lf 9372062999808240975958) (lf 8389369941) (lf 8389369941)) (node (lf 3211529) (lf 1044909887320277000) (lf 3211529) (lf 3211529))) (node (node (lf 417827) (lf 15033172003) (lf 1153049061109858372) (lf 417827)) (node (lf 125908377215173) (lf 138550008840236) (lf 125908377215173) (lf 125908377215173)) (node (lf 8929278100447367282850) (lf 137998239055886) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408193) (lf 1044912087149379596) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10000343173) (lf 3506559) (lf 8560181044298291658772) (lf 10000343173)) (node (lf 95119232770189) (lf 116553870213136) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886822541) (lf 1008906378532094006) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523735143) (lf 17181925414) (lf 8523735143) (lf 8523735143))) (node (node (lf 5167751181) (lf 954855490918711336) (lf 96768030048292) (lf 5167751181)) (node (lf 93091568025198314593337380) (lf 10603724830) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134423) (lf 9150503904843137646664) (lf 14430134423) (lf 14430134423)) (node (lf 2089211) (lf 1062963871671484496) (lf 2089211) (lf 2089211))) (node (node (lf 10256632915856606773254) (lf 1597504) (lf 17181311032) (lf 10256632915856606773254)) (node (lf 8389107757) (lf 9298167911833444024360) (lf 8389107757) (lf 8389107757)) (node (lf 778327) (lf 1130493675550572552) (lf 778327) (lf 778327)) (node (lf 3277079) (lf 7305793433487435923464) (lf 3277079) (lf 3277079))) (node (node (lf 99517413499013) (lf 17046683715) (lf 1044949470544724048) (lf 99517413499013)) (node (lf 963880284776317062) (lf 1008901980485582894) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906676901) (lf 85222083575828) (lf 15906676901) (lf 15906676901)) (node (lf 3342663) (lf 8560027918612425900046) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4764852231) (lf 109964249595920) (lf 1153011674626949142) (lf 4764852231)) (node (lf 8707709976289488437388) (lf 1135019264605519888) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12322920488879407054862) (lf 9150539923744552026166) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 68727597867123) (lf 11812429940) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 25840603750411) (lf 963864884029186092) (lf 891802893958037540) (lf 25840603750411)) (node (lf 11437260579666835947542) (lf 123155906297886) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 12691900407449786155080) (lf 116561923440716) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 1720444884831944766) (lf 140754334613612) (lf 1720444884831944766) (lf 1720444884831944766))) (node (node (lf 100615985488007) (lf 963882483530252364) (lf 140753461706862) (lf 100615985488007)) (node (lf 8523341855) (lf 7379517379178834346028) (lf 8523341855) (lf 8523341855)) (node (lf 141302345490641) (lf 1062934733338279944) (lf 141302345490641) (lf 141302345490641)) (node (lf 3227941) (lf 639588116658765836) (lf 3227941) (lf 3227941))) (node (node (lf 1384489) (lf 810740295393411088) (lf 1384489) (lf 1384489)) (node (lf 44535120437257) (lf 9298167915131978907694) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282196222757368004680) (lf 96767426347030) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3359067) (lf 7674728318260832927758) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309929) (lf 792723704303091732) (lf 77978150488493595035746308)) (node (lf 1044931881915941000) (lf 900815587817930768) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 8560226109437932765320) (lf 1144013269854847028) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315742763) (lf 891802896575283236) (lf 7315742763) (lf 7315742763))) (node (node (lf 9740205152083120300038) (lf 774708756708950046) (lf 8560172038198548529174) (lf 9740205152083120300038)) (node (lf 1071961176664260750) (lf 92369580261406) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16309199059) (lf 1144024264971190336) (lf 16309199059) (lf 16309199059)) (node (lf 16711999671) (lf 17181925432) (lf 16711999671) (lf 16711999671))) (node (node (lf 1225023080250834952) (lf 12080930868) (lf 127550328602662) (lf 1225023080250834952)) (node (lf 1007679) (lf 8264952085320225423400) (lf 1007679) (lf 1007679)) (node (lf 1728715) (lf 9371954912317672259668) (lf 1728715) (lf 1728715)) (node (lf 3219847) (lf 7305586267904576503816) (lf 3219847) (lf 3219847))) (node (node (lf 1288081174635470870) (lf 1117009268907638868) (lf 140753461166136) (lf 1288081174635470870)) (node (lf 1728707) (lf 9298077842039919706156) (lf 1728707) (lf 1728707)) (node (lf 1990885) (lf 1130517865075179532) (lf 1990885) (lf 1990885)) (node (lf 3408183) (lf 140749300662284) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1089541) (lf 3219847) (lf 96766956306452) (lf 1089541)) (node (lf 24741897609229) (lf 1144013269854748688) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114947084) (lf 9371909858729212428340) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127590573) (lf 138001863180326) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9597722763) (lf 1135014319085289502) (lf 882795691481808932) (lf 9597722763)) (node (lf 8929043885775664726162) (lf 98966650126366) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 990909030104334484) (lf 15033172032) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8121131113) (lf 1044943975603830854) (lf 8121131113) (lf 8121131113))) (node (node (lf 10182981059645083369476) (lf 112161125400640) (lf 140751447654438) (lf 10182981059645083369476)) (node (lf 2056363) (lf 9371846801737359360040) (lf 2056363) (lf 2056363)) (node (lf 1024093) (lf 9298276029010826690656) (lf 1024093) (lf 1024093)) (node (lf 3195149) (lf 891809492369981448) (lf 3195149) (lf 3195149))) (node (node (lf 1351717) (lf 1117015860944044067) (lf 140750642643012) (lf 1351717)) (node (lf 8412670172896167502018) (lf 7822230230848925761582) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047258181) (lf 137998239203342) (lf 7047258181) (lf 7047258181)) (node (lf 3522881) (lf 7305577264003856629774) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074117765) (lf 92369915805712) (lf 1153035863748902932) (lf 11074117765)) (node (lf 97318390243469) (lf 138546787123216) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898132620) (lf 109963377180726) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139654017663206) (lf 107763951951940) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 94567463469188) (lf 11274838056) (lf 936838887815708708) (lf 94567463469188)) (node (lf 846776247694688404) (lf 7822320294045380313118) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14430036119) (lf 116561655005256) (lf 14430036119) (lf 14430036119)) (node (lf 68727329366109) (lf 140751448268880) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10256777044239291965446) (lf 139646432993344) (lf 140750643134532) (lf 10256777044239291965446)) (node (lf 16980091053) (lf 139649252048936) (lf 16980091053) (lf 16980091053)) (node (lf 778271) (lf 138000521560072) (lf 778271) (lf 778271)) (node (lf 3440925) (lf 7674737322161552801800) (lf 3440925) (lf 3440925))) (node (node (lf 8412490009117514285188) (lf 756691601501437968) (lf 1153052360450097232) (lf 8412490009117514285188)) (node (lf 1646665) (lf 8265060175009817395246) (lf 1646665) (lf 1646665)) (node (lf 7047274567) (lf 137998641856532) (lf 7047274567) (lf 7047274567)) (node (lf 3539277) (lf 882783596853903374) (lf 3539277) (lf 3539277)))) (node (node (node (lf 9597689991) (lf 116559171977232) (lf 891795194289373206) (lf 9597689991)) (node (lf 61027123585063) (lf 1117009263874179088) (lf 61027123585063) (lf 61027123585063)) (node (lf 6510223433) (lf 9150548930943806783542) (lf 6510223433) (lf 6510223433)) (node (lf 68727597867093) (lf 107762541953080) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 96217938911371) (lf 810743601377476654) (lf 8781587017975575740452) (lf 96217938911371)) (node (lf 31339772813353) (lf 138549069316126) (lf 31339772813353) (lf 31339772813353)) (node (lf 1549304248956272712) (lf 117661435084876) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 141304358887647) (lf 17181925492) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1237141) (lf 13691543628) (lf 1044942872669356088) (lf 1237141)) (node (lf 12819226783) (lf 100067101294636) (lf 12819226783) (lf 12819226783)) (node (lf 15101305041) (lf 140747891343368) (lf 15101305041) (lf 15101305041)) (node (lf 3162407) (lf 666609714423037964) (lf 3162407) (lf 3162407))) (node (node (lf 31338833174537) (lf 11274616848) (lf 31338833174537) (lf 31338833174537)) (node (lf 7047094345) (lf 139649654702126) (lf 7047094345) (lf 7047094345)) (node (lf 13282196222757367775272) (lf 1130511268676403222) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3539291) (lf 1153030365788028942) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1335429) (lf 3244397) (lf 8560027921910960783380) (lf 1335429)) (node (lf 7181017131) (lf 11677319184) (lf 7181017131) (lf 7181017131)) (node (lf 1663051) (lf 9298059832039456702516) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 1044925283906158628) (lf 16040943819) (lf 16040943819))) (node (node (lf 110512261111943) (lf 900809546275553310) (lf 8707754997987748134934) (lf 110512261111943)) (node (lf 11879694508) (lf 94568603549726) (lf 11879694508) (lf 11879694508)) (node (lf 16309182611) (lf 1117004865827602496) (lf 16309182611) (lf 16309182611)) (node (lf 16309215415) (lf 1130517868833275972) (lf 16309215415) (lf 16309215415))) (node (node (lf 10134659219) (lf 900827140072210486) (lf 936856480001851430) (lf 10134659219)) (node (lf 1548467) (lf 7379517376979811090472) (lf 1548467) (lf 1548467)) (node (lf 1663131) (lf 9298276022413756923988) (lf 1663131) (lf 1663131)) (node (lf 3293443) (lf 738665109437841416) (lf 3293443) (lf 3293443))) (node (node (lf 122606218043535) (lf 1008923977362178134) (lf 891820486144081988) (lf 122606218043535)) (node (lf 97926681115943860034904130) (lf 9150539918246993887276) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990887) (lf 1130534357749841932) (lf 1990887) (lf 1990887)) (node (lf 3277113) (lf 76973599031308) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4630585349) (lf 3441021) (lf 1062930883168108564) (lf 4630585349)) (node (lf 59926403915789) (lf 963870381587218448) (lf 59926403915789) (lf 59926403915789)) (node (lf 112713566560397) (lf 9371954894725486215220) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135037413930598572) (lf 127553751547942) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 13624270987) (lf 810740302842593320) (lf 90167738417188) (lf 13624270987)) (node (lf 29140480991253) (lf 819741997895434270) (lf 29140480991253) (lf 29140480991253)) (node (lf 120960574849172) (lf 16643981376) (lf 120960574849172) (lf 120960574849172)) (node (lf 1693419988130267192) (lf 1071965573368102982) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 12147925125) (lf 116553870237760) (lf 17180819494) (lf 12147925125)) (node (lf 4362575925) (lf 9150503887250951602216) (lf 4362575925) (lf 4362575925)) (node (lf 14832804045) (lf 139654889193596) (lf 14832804045) (lf 14832804045)) (node (lf 3408145) (lf 140749300629512) (lf 3408145) (lf 3408145))) (node (node (lf 88255274378863047984037892) (lf 1135030259721961539) (lf 1153035867104346182) (lf 88255274378863047984037892)) (node (lf 8412670172895966150788) (lf 7896026214343152943150) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693605) (lf 936833944174329870) (lf 7315693605) (lf 7315693605)) (node (lf 3227973) (lf 7674521152677973508110) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221798021) (lf 95662008287248) (lf 140747421417492) (lf 13221798021)) (node (lf 130304007577741) (lf 963880277192015888) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449747527) (lf 7822338321638029361206) (lf 7449747527) (lf 7449747527)) (node (lf 139654017630382) (lf 114361021718608) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 918828891447050372) (lf 819749701120606252) (lf 7305793448880598712356) (lf 918828891447050372)) (node (lf 846776247694688404) (lf 8265060166213724373022) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 8120885333) (lf 123158724870216) (lf 8120885333) (lf 8120885333)) (node (lf 114852565098911132447113276) (lf 1130534363923857512) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10671546503) (lf 954873083104755784) (lf 1044949474571255888) (lf 10671546503)) (node (lf 4362592303) (lf 95669054717996) (lf 4362592303) (lf 4362592303)) (node (lf 15101321375) (lf 882790748243132424) (lf 15101321375) (lf 15101321375)) (node (lf 3359007) (lf 8781587002582412951560) (lf 3359007) (lf 3359007))) (node (node (lf 30239321546759) (lf 900806791724777488) (lf 30239321546759) (lf 30239321546759)) (node (lf 5436416071) (lf 116559910174766) (lf 5436416071) (lf 5436416071)) (node (lf 6912794663) (lf 1062934734143586324) (lf 6912794663) (lf 6912794663)) (node (lf 3539279) (lf 882802293517877262) (lf 3539279) (lf 3539279)))) (node (node (node (lf 13355835527) (lf 123158389325840) (lf 1071939182068547606) (lf 13355835527)) (node (lf 11142328850567594819598) (lf 1117010363385823248) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 53331750395921) (lf 9298167919530025418806) (lf 53331750395921) (lf 53331750395921)) (node (lf 68727329300533) (lf 114359611818040) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 95667109314694) (lf 1008901980485607470) (lf 1044925281288912932) (lf 95667109314694)) (node (lf 66524279136297) (lf 7527046293573482151976) (lf 66524279136297) (lf 66524279136297)) (node (lf 1007709) (lf 9371954907919625748556) (lf 1007709) (lf 1007709)) (node (lf 141304359002337) (lf 630578718380752904) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 10067542152) (lf 1135019264605519939) (lf 936857579513495608) (lf 10067542152)) (node (lf 1441187619047702584) (lf 954857684640202796) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 843877) (lf 1130484879725854732) (lf 843877) (lf 843877)) (node (lf 3326247) (lf 792723703766220812) (lf 3326247) (lf 3326247))) (node (node (lf 57728185999397) (lf 810742494416699408) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912455614661) (lf 7822239241346715402292) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108608430249) (lf 1062934734277804054) (lf 128108608430249) (lf 128108608430249)) (node (lf 3473761) (lf 1153035863346249742) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1335431) (lf 3424627) (lf 936830091722539028) (lf 1335431)) (node (lf 11745468587) (lf 98960341893136) (lf 11745468587) (lf 11745468587)) (node (lf 15772246155) (lf 112162266251316) (lf 15772246155) (lf 15772246155)) (node (lf 68726792233005) (lf 137999716089892) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13490266249) (lf 954870333990141982) (lf 1153035863883120662) (lf 13490266249)) (node (lf 3691421747) (lf 7379481342685233922078) (lf 3691421747) (lf 3691421747)) (node (lf 46734814781461) (lf 1008922871206674496) (lf 46734814781461) (lf 46734814781461)) (node (lf 15503909047) (lf 1130533261996294212) (lf 15503909047) (lf 15503909047))) (node (node (lf 14161436819) (lf 963870381587324982) (lf 140750642249766) (lf 14161436819)) (node (lf 1564851) (lf 954855485616947240) (lf 1564851) (lf 1564851)) (node (lf 6510321741) (lf 9150593984532266614870) (lf 6510321741) (lf 6510321741)) (node (lf 3514795) (lf 96766150361096) (lf 3514795) (lf 3514795))) (node (node (lf 1335331) (lf 1117010368419266646) (lf 8781587035567761784900) (lf 1335331)) (node (lf 97926681115943859833552900) (lf 9150593961442522431532) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925315) (lf 1130485979371716622) (lf 1925315) (lf 1925315)) (node (lf 3473723) (lf 1153030365653811212) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2483200005) (lf 3383707) (lf 8560172037099036901396) (lf 2483200005)) (node (lf 11068532865973856010252) (lf 1135007169977434128) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 114912724033677) (lf 9372080995515052818484) (lf 114912724033677) (lf 114912724033677)) (node (lf 1135037413527748780) (lf 130852286480422) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 3020005387) (lf 900812295390167080) (lf 891809494249029668) (lf 3020005387)) (node (lf 64325255864357) (lf 9150404802561591132190) (lf 64325255864357) (lf 64325255864357)) (node (lf 5839052823) (lf 1144052852273938496) (lf 5839052823) (lf 5839052823)) (node (lf 1024123) (lf 140750776918086) (lf 1024123) (lf 1024123))) (node (node (lf 954862087049461892) (lf 123151745310784) (lf 127555160834104) (lf 954862087049461892)) (node (lf 4094074925) (lf 9371900844932887904296) (lf 4094074925) (lf 4094074925)) (node (lf 6510338135) (lf 698136016694919176) (lf 6510338135) (lf 6510338135)) (node (lf 3522835) (lf 1044909887320424456) (lf 3522835) (lf 3522835))) (node (node (lf 95119098552453) (lf 16912769148) (lf 1153052359779008582) (lf 95119098552453)) (node (lf 127008023060679) (lf 9371765740242601426990) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906709733) (lf 137998239694862) (lf 15906709733) (lf 15906709733)) (node (lf 3162439) (lf 738668407972724750) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2617319431) (lf 4496818192) (lf 7231862349700968775702) (lf 2617319431)) (node (lf 8707709976289488486564) (lf 1144024264971190288) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449698319) (lf 9298077847537477845046) (lf 7449698319) (lf 7449698319)) (node (lf 13651140117478999998514) (lf 129754184507500) (lf 13651140117478999998514) (lf 13651140117478999998514))) (node (node (lf 25839664226315) (lf 918828892922937388) (lf 7674737337554715590692) (lf 25839664226315)) (node (lf 34638441930791) (lf 116558836432926) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510256201) (lf 139651399532616) (lf 6510256201) (lf 6510256201)) (node (lf 1153060609606779068) (lf 1071986464089030764) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 14429642887) (lf 1117002671837872200) (lf 140751448440912) (lf 14429642887)) (node (lf 4228309023) (lf 7822230229749414133804) (lf 4228309023) (lf 4228309023)) (node (lf 1843297) (lf 936833943771676680) (lf 1843297) (lf 1843297)) (node (lf 3490079) (lf 1153052355618258952) (lf 3490079) (lf 3490079))) (node (node (lf 88858040197222780681601030) (lf 1134993975837704208) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4899528713) (lf 8265105211006091182126) (lf 4899528713) (lf 4899528713)) (node (lf 1958119) (lf 738675561106538518) (lf 1958119) (lf 1958119)) (node (lf 3211609) (lf 936826793187803150) (lf 3211609) (lf 3211609)))) (node (node (node (lf 22541129293831) (lf 1597456) (lf 882802294054748182) (lf 22541129293831)) (node (lf 131403519221903) (lf 16643981328) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027423944) (lf 139650191573046) (lf 14027423944) (lf 14027423944)) (node (lf 112434676557187076642734132) (lf 138004279394360) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 9346855575561) (lf 900818892459933748) (lf 114361021104166) (lf 9346855575561)) (node (lf 66524816023593) (lf 6715398561528040243240) (lf 66524816023593) (lf 66524816023593)) (node (lf 1810643) (lf 9298276018015710412876) (lf 1810643) (lf 1810643)) (node (lf 141304291885304) (lf 6051171642093026263048) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 6241296397) (lf 963886874261880899) (lf 140750776483896) (lf 6241296397)) (node (lf 175926223011896) (lf 1135001672419377196) (lf 175926223011896) (lf 175926223011896)) (node (lf 876647) (lf 96767426265100) (lf 876647) (lf 876647)) (node (lf 3457325) (lf 738667312487628812) (lf 3457325) (lf 3457325))) (node (node (lf 128104984289445) (lf 954857684640038928) (lf 128104984289445) (lf 128104984289445)) (node (lf 114912455614601) (lf 9297978767246163886132) (lf 114912455614601) (lf 114912455614601)) (node (lf 136904835670185) (lf 140754333909014) (lf 136904835670185) (lf 136904835670185)) (node (lf 3162467) (lf 675621310516346900) (lf 3162467) (lf 3162467)))))) (node (node (node (node (node (lf 155655) (lf 3178857) (lf 8559964871516177481748) (lf 155655)) (node (lf 1044931881915941000) (lf 810743593928343568) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 128107132035209) (lf 12080119860) (lf 128107132035209) (lf 128107132035209)) (node (lf 1117020816129196200) (lf 90170355810340) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 9740205138888510980100) (lf 139651063988240) (lf 936831191234314262) (lf 9740205138888510980100)) (node (lf 1071953480082866318) (lf 1144052852273938448) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 5839167571) (lf 13422362688) (lf 5839167571) (lf 5839167571)) (node (lf 17114800343) (lf 16845275192) (lf 17114800343) (lf 17114800343))) (node (node (lf 10035389073414974177288) (lf 963869282075697204) (lf 107756703383590) (lf 10035389073414974177288)) (node (lf 499755) (lf 810740296198815784) (lf 499755) (lf 499755)) (node (lf 1827019) (lf 123159530176596) (lf 1827019) (lf 1827019)) (node (lf 3162371) (lf 1152999579059339272) (lf 3162371) (lf 3162371))) (node (node (lf 1302559) (lf 14227767363) (lf 127551134302264) (lf 1302559)) (node (lf 1614019) (lf 8265060173910305767468) (lf 1614019) (lf 1614019)) (node (lf 106994141370981130044981282) (lf 1130511268005314572) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391797) (lf 936845488912203788) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335443) (lf 3424633) (lf 891809493175287828) (lf 1335443)) (node (lf 15771984011) (lf 12080021520) (lf 15771984011) (lf 15771984011)) (node (lf 59928820162573) (lf 9150539922645040398388) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127639725) (lf 10402332710) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5033271307) (lf 1116982328389730334) (lf 140747555635222) (lf 5033271307)) (node (lf 12282388627) (lf 7527082316872943042590) (lf 12282388627) (lf 12282388627)) (node (lf 117112149942421) (lf 1008923970718318656) (lf 117112149942421) (lf 117112149942421)) (node (lf 1144050660230742198) (lf 140754334285892) (lf 1144050660230742198) (lf 1144050660230742198))) (node (node (lf 3556941829) (lf 1116992774085738550) (lf 1044949469739221030) (lf 3556941829)) (node (lf 1466523) (lf 7822320299542938452008) (lf 1466523) (lf 1466523)) (node (lf 761941) (lf 136354475212896) (lf 761941) (lf 761941)) (node (lf 3260681) (lf 140746615472136) (lf 3260681) (lf 3260681))) (node (node (lf 1351843) (lf 15033720928) (lf 1062957271984472132) (lf 1351843)) (node (lf 117111478853765) (lf 139649520484396) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876069) (lf 96767426281486) (lf 1876069) (lf 1876069)) (node (lf 3440961) (lf 140746884546572) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074084997) (lf 3539327) (lf 1153030366190682132) (lf 11074084997)) (node (lf 130303739125925) (lf 123151745286160) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854109071898132676) (lf 12214337590) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523735087) (lf 11812429880) (lf 8523735087) (lf 8523735087))) (node (node (lf 81000834017446539126980612) (lf 954870334661230632) (lf 140749300858916) (lf 81000834017446539126980612)) (node (lf 93091568025198314593337364) (lf 1116979577060065310) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14967038151) (lf 9298077857433082495048) (lf 14967038151) (lf 14967038151)) (node (lf 2056435) (lf 1130533262801600592) (lf 2056435) (lf 2056435))) (node (node (lf 10256777031044682629126) (lf 138549404860480) (lf 891820490170613828) (lf 10256777031044682629126)) (node (lf 1024061) (lf 9371954888128416448552) (lf 1024061) (lf 1024061)) (node (lf 8523604055) (lf 85221278269448) (lf 8523604055) (lf 8523604055)) (node (lf 3326231) (lf 7674728314962298044424) (lf 3326231) (lf 3326231))) (node (node (lf 125906229502117) (lf 1135043456478969976) (lf 1153049061915164752) (lf 125906229502117)) (node (lf 1035937878814244998) (lf 11677466670) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15369543845) (lf 96767426330644) (lf 15369543845) (lf 15369543845)) (node (lf 3375437) (lf 8781388847497343172622) (lf 3375437) (lf 3375437)))) (node (node (node (lf 2617434119) (lf 112161125400592) (lf 96767089885206) (lf 2617434119)) (node (lf 1433647) (lf 1144026463994478608) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 9371900852629469298742) (lf 1712209) (lf 1712209)) (node (lf 66528306159669) (lf 16845766772) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 2080497675) (lf 11544059948) (lf 1153030367264423972) (lf 2080497675)) (node (lf 12282388631) (lf 9150593953745941037086) (lf 12282388631) (lf 12282388631)) (node (lf 1549291054145634376) (lf 9150539935839179931724) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 14093884496544365527102) (lf 138004682145902) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 118208171532423) (lf 1008918473160097827) (lf 17181311092) (lf 118208171532423)) (node (lf 12819292335) (lf 7527091331768779194412) (lf 12819292335) (lf 12819292335)) (node (lf 15101321425) (lf 1130533257969762312) (lf 15101321425) (lf 15101321425)) (node (lf 3260709) (lf 7674485122781442850828) (lf 3260709) (lf 3260709))) (node (node (lf 31338833174565) (lf 819747494782369808) (lf 31338833174565) (lf 31338833174565)) (node (lf 7047028805) (lf 9371954891426951331886) (lf 7047028805) (lf 7047028805)) (node (lf 13282196222757368004648) (lf 138000521674774) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3391835) (lf 1153029266276384782) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1106053) (lf 3342697) (lf 738671706507608084) (lf 1106053)) (node (lf 1400875) (lf 918829986595848208) (lf 1400875) (lf 1400875)) (node (lf 1044945627757707400) (lf 7822320306140008218676) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040960235) (lf 1130512369127571492) (lf 16040960235) (lf 16040960235))) (node (node (lf 9740205152083120300036) (lf 810737553727979550) (lf 8707745990788493377558) (lf 9740205152083120300036)) (node (lf 97318524526761) (lf 9150341752166807830558) (lf 97318524526761) (lf 97318524526761)) (node (lf 14295916691) (lf 954875276826345536) (lf 14295916691) (lf 14295916691)) (node (lf 16711868599) (lf 891820488761327684) (lf 16711868599) (lf 16711868599))) (node (node (lf 1543675923) (lf 1116991674574110772) (lf 129749620293670) (lf 1543675923)) (node (lf 417835) (lf 98967321215016) (lf 417835) (lf 417835)) (node (lf 2056403) (lf 136353669906516) (lf 2056403) (lf 2056403)) (node (lf 3227907) (lf 1153003977105915912) (lf 3227907) (lf 3227907))) (node (node (lf 1288081174635470862) (lf 1135023665269669972) (lf 17180819512) (lf 1288081174635470862)) (node (lf 1613893) (lf 9371864818334892130348) (lf 1613893) (lf 1613893)) (node (lf 1876163) (lf 1130531059214909452) (lf 1876163) (lf 1876163)) (node (lf 3424567) (lf 882782497342423052) (lf 3424567) (lf 3424567)))) (node (node (node (lf 872488965) (lf 3375485) (lf 891794094777892884) (lf 872488965)) (node (lf 59926403964965) (lf 100059853537296) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912724082885) (lf 123157382692916) (lf 114912724082885) (lf 114912724082885)) (node (lf 130307497500845) (lf 108862053597222) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11476770955) (lf 1144003926154002462) (lf 891802890870767652) (lf 11476770955)) (node (lf 1482805) (lf 9150395795362336374814) (lf 1482805) (lf 1482805)) (node (lf 120960574963860) (lf 1117015860944044096) (lf 120960574963860) (lf 120960574963860)) (node (lf 66528306077753) (lf 1130531063107223622) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12147925139) (lf 112155286855744) (lf 1071984262045827110) (lf 12147925139)) (node (lf 2056347) (lf 7822338313941447966760) (lf 2056347) (lf 2056347)) (node (lf 15101305045) (lf 9372063005305799114848) (lf 15101305045) (lf 15101305045)) (node (lf 3244301) (lf 936845488643768328) (lf 3244301) (lf 3244301))) (node (node (lf 29140078370853) (lf 1117015860944044099) (lf 8560226107782356140102) (lf 29140078370853)) (node (lf 7822338331541218279556) (lf 8264952088618760306734) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047258149) (lf 882790748645785614) (lf 7047258149) (lf 7047258149)) (node (lf 3547567) (lf 8559955861018387841038) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221601413) (lf 107213658325008) (lf 8707908119275567382548) (lf 13221601413)) (node (lf 130304007577765) (lf 139646432968720) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854107422429315212) (lf 9150485880549023481910) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1144045712696983726) (lf 138001864065092) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 112159649513604) (lf 13087604776) (lf 1044925280483213348) (lf 112159649513604)) (node (lf 103366241173668) (lf 7896107270340352737310) (lf 103366241173668) (lf 103366241173668)) (node (lf 999917328870719638) (lf 9150539933640156676168) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 14020088513050675347516) (lf 140754334384208) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10671546515) (lf 918844280247222307) (lf 936857585956028486) (lf 10671546515)) (node (lf 138551150149804) (lf 9372062974519473537064) (lf 138551150149804) (lf 138551150149804)) (node (lf 8523603999) (lf 85221278416904) (lf 8523603999) (lf 8523603999)) (node (lf 3473693) (lf 8560181037701221892104) (lf 3473693) (lf 3473693))) (node (node (lf 8412526037914533249156) (lf 810734797835190288) (lf 140751447949392) (lf 8412526037914533249156)) (node (lf 4899528773) (lf 112161863598126) (lf 4899528773) (lf 4899528773)) (node (lf 7047274535) (lf 1130511268542185492) (lf 7047274535) (lf 7047274535)) (node (lf 3359055) (lf 891790796242862094) (lf 3359055) (lf 3359055)))) (node (node (node (lf 10134560903) (lf 116553870237712) (lf 936831191234166806) (lf 10134560903)) (node (lf 61026049777679) (lf 1135023662652096528) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436416017) (lf 9371909859828724056118) (lf 5436416017) (lf 5436416017)) (node (lf 68727597867061) (lf 138001863180344) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 96217938911367) (lf 819750800632234030) (lf 936838890231824420) (lf 96217938911367)) (node (lf 66524279136309) (lf 139648580960286) (lf 66524279136309) (lf 66524279136309)) (node (lf 1549304248956256328) (lf 123158993305676) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 141304358887615) (lf 6051162634893771505672) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10134659209) (lf 13690830915) (lf 1062957271447273528) (lf 10134659209)) (node (lf 17114325167) (lf 9297978762848117375020) (lf 17114325167) (lf 17114325167)) (node (lf 17248821469) (lf 140746616168456) (lf 17248821469) (lf 17248821469)) (node (lf 3211559) (lf 7674512144379207122956) (lf 3211559) (lf 3211559))) (node (node (lf 57728185999399) (lf 1116985074618007568) (lf 57728185999399) (lf 57728185999399)) (node (lf 5436416009) (lf 819754092523339828) (lf 5436416009) (lf 5436416009)) (node (lf 13282196222757233557544) (lf 1130512368188047382) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3318163) (lf 8560226076996030562318) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597573) (lf 3342701) (lf 81367618863124) (lf 1597573)) (node (lf 3154468875) (lf 1116988373152940048) (lf 3154468875) (lf 3154468875)) (node (lf 630859) (lf 9371846808334429126708) (lf 630859) (lf 630859)) (node (lf 9224444023324234301610) (lf 1130531060825522212) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11342520453) (lf 900806791725080606) (lf 891795197376643094) (lf 11342520453)) (node (lf 11879694504) (lf 9297933719155262193694) (lf 11879694504) (lf 11879694504)) (node (lf 8929188018558074372242) (lf 1135019264605519936) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17114652887) (lf 1044942876092203076) (lf 17114652887) (lf 17114652887))) (node (node (lf 12013707411) (lf 918834384642531382) (lf 1044942872669356070) (lf 12013707411)) (node (lf 1548459) (lf 7527091329569755938856) (lf 1548459) (lf 1548459)) (node (lf 9224371956932425629850) (lf 9372062998708729348180) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3350935) (lf 7674584199774221926408) (lf 3350935) (lf 3350935))) (node (node (lf 8191210140077751713934) (lf 14362001475) (lf 1153030369411907652) (lf 8191210140077751713934)) (node (lf 97926090784102505085681668) (lf 8265105209906579554348) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892547) (lf 137998105477132) (lf 1892547) (lf 1892547)) (node (lf 3326265) (lf 140746884055052) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1409392645) (lf 3506557) (lf 81371645542420) (lf 1409392645)) (node (lf 11068316684945203691532) (lf 1008906378532012048) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 130305886871693) (lf 136351522422836) (lf 130305886871693) (lf 130305886871693)) (node (lf 1067481769849749676) (lf 138004279394342) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7453250302387237781643) (lf 819747502097350696) (lf 140748494520356) (lf 7453250302387237781643)) (node (lf 64324987412517) (lf 7527091324072197799966) (lf 64324987412517) (lf 64324987412517)) (node (lf 1761367) (lf 16912449600) (lf 1761367) (lf 1761367)) (node (lf 17249018089) (lf 1130534361642156102) (lf 17249018089) (lf 17249018089))) (node (node (lf 14295408773) (lf 117653516083264) (lf 107763951239224) (lf 14295408773)) (node (lf 4362575917) (lf 7896161319033439420456) (lf 4362575917) (lf 4362575917)) (node (lf 16980353237) (lf 129752774959212) (lf 16980353237) (lf 16980353237)) (node (lf 3457297) (lf 882780298319167496) (lf 3457297) (lf 3457297))) (node (node (lf 88255274414891845003001860) (lf 1135030264486920288) (lf 1044943972986585158) (lf 88255274414891845003001860)) (node (lf 1630279) (lf 8264961095818015064110) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 1130531059349127182) (lf 7852564549) (lf 7852564549)) (node (lf 3260741) (lf 1153003977508569102) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1105927) (lf 98966985670672) (lf 738672804811276310) (lf 1105927)) (node (lf 103915460010125) (lf 13422362640) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436399631) (lf 8265060179407863906358) (lf 5436399631) (lf 5436399631)) (node (lf 1144045712696983726) (lf 138002669371472) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 112161729912964) (lf 94568939257900) (lf 7674728330355460833316) (lf 112161729912964)) (node (lf 103366241058964) (lf 112160789856286) (lf 103366241058964) (lf 103366241058964)) (node (lf 6510272585) (lf 9371954905720602493000) (lf 6510272585) (lf 6510272585)) (node (lf 141304224653501) (lf 138004279492712) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12282224791) (lf 954873085252239432) (lf 1062963873080770640) (lf 12282224791)) (node (lf 4362592287) (lf 810742495222071340) (lf 4362592287) (lf 4362592287)) (node (lf 17114587351) (lf 1130511267736879112) (lf 17114587351) (lf 17114587351)) (node (lf 3408159) (lf 1153035862943596552) (lf 3408159) (lf 3408159))) (node (node (lf 30239724199943) (lf 954849988058529808) (lf 30239724199943) (lf 30239724199943)) (node (lf 57729796874311) (lf 9150539919346505515054) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040927463) (lf 1130533258775068692) (lf 16040927463) (lf 16040927463)) (node (lf 3359063) (lf 891809492772634638) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13355901063) (lf 286736) (lf 82471157022742) (lf 13355901063)) (node (lf 131403519221931) (lf 15033171984) (lf 131403519221931) (lf 131403519221931)) (node (lf 53331750363153) (lf 9371954895824997842998) (lf 53331750363153) (lf 53331750363153)) (node (lf 68727329169461) (lf 114357464334392) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 95668115988618) (lf 1144009973803499566) (lf 1153049058962374692) (lf 95668115988618)) (node (lf 35737953542185) (lf 7822194198753371848744) (lf 35737953542185) (lf 35737953542185)) (node (lf 680011) (lf 136353133035596) (lf 680011) (lf 680011)) (node (lf 141304358969569) (lf 7674476113383164837896) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 1302683) (lf 1135019269370642508) (lf 1044943972181000248) (lf 1302683)) (node (lf 1441187619047702584) (lf 1008900880973955116) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 942181) (lf 1130485979237498892) (lf 942181) (lf 942181)) (node (lf 3244331) (lf 738667308461096972) (lf 3244331) (lf 3244331))) (node (node (lf 57727112224777) (lf 94562295316496) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147973) (lf 7896026217641687826484) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835899593) (lf 1130534358420930582) (lf 136904835899593) (lf 136904835899593)) (node (lf 3490145) (lf 1044913186661007374) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1597575) (lf 3195253) (lf 1044916484390043668) (lf 1597575)) (node (lf 11611234443) (lf 900818886352863248) (lf 11611234443) (lf 11611234443)) (node (lf 1053954476615417994) (lf 9150503893848021368884) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 13429788191944845590604) (lf 140748495478820) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 900812293645844612) (lf 963859941058854942) (lf 8707908120375079010326) (lf 900812293645844612)) (node (lf 3691405331) (lf 8264925058224903012382) (lf 3691405331) (lf 3691405331)) (node (lf 7852433477) (lf 14227767360) (lf 7852433477) (lf 7852433477)) (node (lf 1144050661036179670) (lf 1130534361507938372) (lf 1144050661036179670) (lf 1144050661036179670))) (node (node (lf 7748434236364146507923) (lf 963877534855512118) (lf 936857579513495590) (lf 7748434236364146507923)) (node (lf 1564843) (lf 1008898681950699560) (lf 1564843) (lf 1564843)) (node (lf 8389402717) (lf 9371954913417183887446) (lf 8389402717) (lf 8389402717)) (node (lf 3547567) (lf 74770549096456) (lf 3547567) (lf 3547567))) (node (node (lf 303139) (lf 1135024764781297750) (lf 936856482417868868) (lf 303139)) (node (lf 117111747322053) (lf 9298167914032467279916) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925283) (lf 738675560569667598) (lf 1925283) (lf 1925283)) (node (lf 3506491) (lf 8560226075896518934540) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630683653) (lf 3408255) (lf 8707745989688981749780) (lf 4630683653)) (node (lf 97318390292645) (lf 1144014369366392848) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306155323533) (lf 900819985864589366) (lf 130306155323533) (lf 130306155323533)) (node (lf 1957999) (lf 138004682096678) (lf 1957999) (lf 1957999))) (node (node (lf 1140957189) (lf 900827139132686376) (lf 936845490522816548) (lf 1140957189)) (node (lf 64325255864341) (lf 9297978755151535980574) (lf 64325255864341) (lf 64325255864341)) (node (lf 12617996332616565440534) (lf 7822338331533634011208) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1040507) (lf 140754334302278) (lf 1040507) (lf 1040507))) (node (node (lf 1237015) (lf 123158389325888) (lf 129754184122424) (lf 1237015)) (node (lf 499765) (lf 117659019165736) (lf 499765) (lf 499765)) (node (lf 794719) (lf 1130481580922486792) (lf 794719) (lf 794719)) (node (lf 3195157) (lf 1062924286098341896) (lf 3195157) (lf 3195157))) (node (node (lf 125905692598437) (lf 16912449603) (lf 140750776860742) (lf 125905692598437)) (node (lf 118210990497927) (lf 900815587818078254) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241477) (lf 140747891392526) (lf 15638241477) (lf 15638241477)) (node (lf 3211591) (lf 7231862345302922264590) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4764803079) (lf 109955994902544) (lf 7305649325995941199894) (lf 4764803079)) (node (lf 8707655931444491223180) (lf 954875276826345488) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449665551) (lf 9371864823832450269238) (lf 7449665551) (lf 7449665551)) (node (lf 1990867) (lf 138004548419692) (lf 1990867) (lf 1990867))) (node (node (lf 25840603766799) (lf 918841537910636588) (lf 8560181053094384680996) (lf 25840603766799)) (node (lf 34638441930775) (lf 9150539910550412492830) (lf 34638441930775) (lf 34638441930775)) (node (lf 8120967253) (lf 9298276015816687157320) (lf 8120967253) (lf 8120967253)) (node (lf 9445872513899808129212) (lf 1130534364192292972) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14429905047) (lf 1135017065582231619) (lf 140753059053672) (lf 14429905047)) (node (lf 8523341879) (lf 98967589650476) (lf 8523341879) (lf 8523341879)) (node (lf 6510338129) (lf 1130517864806744072) (lf 6510338129) (lf 6510338129)) (node (lf 3522847) (lf 140746616111112) (lf 3522847) (lf 3522847))) (node (node (lf 88859811084653856798556166) (lf 1144001175226662928) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259986953) (lf 117659421818926) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911047) (lf 1130493676490096662) (lf 16040911047) (lf 16040911047)) (node (lf 3277145) (lf 1044913185855307790) (lf 3277145) (lf 3277145)))) (node (node (node (lf 40133315338247) (lf 138549404860432) (lf 936845489583292438) (lf 40133315338247)) (node (lf 131403384971407) (lf 16912449552) (lf 131403384971407) (lf 131403384971407)) (node (lf 15034097868) (lf 9298276005921082507318) (lf 15034097868) (lf 15034097868)) (node (lf 17114800371) (lf 129752774836280) (lf 17114800371) (lf 17114800371))) (node (node (lf 44531361898509) (lf 918833290969448500) (lf 127555160834086) (lf 44531361898509)) (node (lf 11511308765289750364200) (lf 8264925063722461151272) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1810635) (lf 9372062994310682837068) (lf 1810635) (lf 1810635)) (node (lf 1157564759124410592) (lf 639585916427550728) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 156134677839884) (lf 963886881576763476) (lf 1044949469739221048) (lf 156134677839884)) (node (lf 565315) (lf 1144008871808335916) (lf 565315) (lf 565315)) (node (lf 942183) (lf 96766419492876) (lf 942183) (lf 942183)) (node (lf 3359023) (lf 1153011673955860492) (lf 3359023) (lf 3359023))) (node (node (lf 128104447385737) (lf 11543085072) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595147913) (lf 9371765743541136310324) (lf 128106595147913) (lf 128106595147913)) (node (lf 1117020816129425608) (lf 90170355662884) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3195235) (lf 792716007721582612) (lf 3195235) (lf 3195235)))))) (node (node (node (node (node (lf 548871) (lf 3211625) (lf 1153003977911222292) (lf 548871)) (node (lf 127554691563656) (lf 819750793317302288) (lf 127554691563656) (lf 127554691563656)) (node (lf 1044949476249747652) (lf 1116991671687970868) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1117020815994978472) (lf 90168208326692) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 79791760605864921497911300) (lf 756694358199435294) (lf 1044917583901818902) (lf 79791760605864921497911300)) (node (lf 8781505959783715651726) (lf 6715371534432717832222) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 7718232147) (lf 1117002666804314176) (lf 7718232147) (lf 7718232147)) (node (lf 17114800311) (lf 17181139000) (lf 17114800311) (lf 17114800311))) (node (node (lf 1225023080250851340) (lf 1008905283517022260) (lf 108856349229094) (lf 1225023080250851340)) (node (lf 1007677) (lf 7379508369780556333096) (lf 1007677) (lf 1007677)) (node (lf 2056415) (lf 9150593983432754987092) (lf 2056415) (lf 2056415)) (node (lf 3187075) (lf 1153002877594271752) (lf 3187075) (lf 3187075))) (node (node (lf 1288063580368977934) (lf 14228676692) (lf 140753058463800) (lf 1288063580368977934)) (node (lf 1630403) (lf 112161729380396) (lf 1630403) (lf 1630403)) (node (lf 1892581) (lf 1130512367516958732) (lf 1892581) (lf 1892581)) (node (lf 3424565) (lf 1062946278478807052) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597587) (lf 3449251) (lf 936845489449074708) (lf 1597587)) (node (lf 8633859947400709554314) (lf 1116991671687872528) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928551661581) (lf 8265105214304626065460) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307900154029) (lf 16844783654) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 2885804043) (lf 1116999920575774750) (lf 96768029409316) (lf 2885804043)) (node (lf 16308953267) (lf 7822230222052832739358) (lf 16308953267) (lf 16308953267)) (node (lf 121510330671253) (lf 14362001472) (lf 121510330671253) (lf 121510330671253)) (node (lf 1144047361695858870) (lf 936857584546742342) (lf 1144047361695858870) (lf 1144047361695858870))) (node (node (lf 5704425477) (lf 1135007172595253302) (lf 1062963868517138470) (lf 5704425477)) (node (lf 2056371) (lf 109962437656616) (lf 2056371) (lf 2056371)) (node (lf 8389369933) (lf 138553498501216) (lf 8389369933) (lf 8389369933)) (node (lf 3293449) (lf 96766150508552) (lf 3293449) (lf 3293449))) (node (node (lf 1400995) (lf 15033172035) (lf 1153051260133146692) (lf 1400995)) (node (lf 125908377247941) (lf 9372080991117006307372) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315726437) (lf 138000521609230) (lf 7315726437) (lf 7315726437)) (node (lf 3473729) (lf 6051198666989325418510) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13221568645) (lf 10939293712) (lf 8560226080294565445652) (lf 13221568645)) (node (lf 130303739125901) (lf 524304) (lf 130303739125901) (lf 130303739125901)) (node (lf 8117504253868195217548) (lf 1116992771199598646) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 140203773485231) (lf 11812167736) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 112711552835723) (lf 11274616867) (lf 882795691481956388) (lf 112711552835723)) (node (lf 99517816152213) (lf 1134993975837982750) (lf 99517816152213) (lf 99517816152213)) (node (lf 122609976533143) (lf 9371864833728054919240) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056427) (lf 1130534362313244752) (lf 2056427) (lf 2056427))) (node (node (lf 10256777044239291965458) (lf 138546787147840) (lf 936856486444400708) (lf 10256777044239291965458)) (node (lf 12685058221) (lf 136350717116456) (lf 12685058221) (lf 12685058221)) (node (lf 6376054815) (lf 137997836402696) (lf 6376054815) (lf 6376054815)) (node (lf 3375389) (lf 8560172030501967134728) (lf 3375389) (lf 3375389))) (node (node (lf 6641602578041397330052) (lf 1144052854756982908) (lf 1062963869054238800) (lf 6641602578041397330052)) (node (lf 8486466154191170060422) (lf 109962840309806) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892455) (lf 96766956363796) (lf 1892455) (lf 1892455)) (node (lf 3391821) (lf 738668411999256590) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4764917767) (lf 112155286855696) (lf 82467130490902) (lf 4764917767)) (node (lf 25841409253391) (lf 1008922871206674448) (lf 25841409253391) (lf 25841409253391)) (node (lf 6510223437) (lf 8265105215404137693238) (lf 6510223437) (lf 6510223437)) (node (lf 68727329415253) (lf 17181311131) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 3154370575) (lf 1135001675037114412) (lf 8560226089090658467876) (lf 3154370575)) (node (lf 104465887019158) (lf 9371954882630858309662) (lf 104465887019158) (lf 104465887019158)) (node (lf 1549304248956272724) (lf 9371900864724097204300) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 17249067247) (lf 140754334629998) (lf 17249067247) (lf 17249067247))) (node (node (lf 118209782210711) (lf 1008918473160097859) (lf 891820483057057848) (lf 118209782210711)) (node (lf 12819292319) (lf 7822239236948668891180) (lf 12819292319) (lf 12819292319)) (node (lf 17248821471) (lf 1130534357481406472) (lf 17248821471) (lf 17248821471)) (node (lf 3309861) (lf 666609713215078412) (lf 3309861) (lf 3309861))) (node (node (lf 22542605918217) (lf 918826688060915728) (lf 22542605918217) (lf 22542605918217)) (node (lf 4899512329) (lf 136351119769646) (lf 4899512329) (lf 4899512329)) (node (lf 13282128667113555558440) (lf 85222217941014) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3440987) (lf 7674737325460087685134) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1138821) (lf 3178861) (lf 7305649324896429572116) (lf 1138821)) (node (lf 3154485291) (lf 954858784151683088) (lf 3154485291) (lf 3154485291)) (node (lf 1044949476249747592) (lf 109963242962996) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15906726091) (lf 936838892849070116) (lf 15906726091) (lf 15906726091))) (node (node (lf 11342520455) (lf 819744752982736926) (lf 1153029266813255702) (lf 11342520455)) (node (lf 97318457409704) (lf 7527046288075924013086) (lf 97318457409704) (lf 97318457409704)) (node (lf 16309215443) (lf 1008918473160097856) (lf 16309215443) (lf 16309215443)) (node (lf 17114751191) (lf 1130512371275055172) (lf 17114751191) (lf 17114751191))) (node (node (lf 3422724115) (lf 1135006073083625524) (lf 7785087014) (lf 3422724115)) (node (lf 11585104751533025017898) (lf 9150395800859894513704) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1728667) (lf 138552693194836) (lf 1728667) (lf 1728667)) (node (lf 3260675) (lf 738665108229881864) (lf 3260675) (lf 3260675))) (node (node (lf 10671546511) (lf 1144030864524427348) (lf 7674737355146901635140) (lf 10671546511)) (node (lf 46734412161093) (lf 8265096202707324796972) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876131) (lf 1062934733606715404) (lf 1876131) (lf 1876131)) (node (lf 3178809) (lf 936825693676175372) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1409359877) (lf 3391869) (lf 936830091722686484) (lf 1409359877)) (node (lf 59926403964941) (lf 918834384642424848) (lf 59926403964941) (lf 59926403964941)) (node (lf 130306155323595) (lf 9150593965840568942644) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127393965) (lf 138001997414438) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13624254603) (lf 1144021518340046878) (lf 936838887815561252) (lf 13624254603)) (node (lf 31339638579237) (lf 9297969747952281223198) (lf 31339638579237) (lf 31339638579237)) (node (lf 117112082825364) (lf 1135030259721961536) (lf 117112082825364) (lf 117112082825364)) (node (lf 8121131065) (lf 1062958374113345606) (lf 8121131065) (lf 8121131065))) (node (node (lf 14295408787) (lf 116553870213155) (lf 127551134302246) (lf 14295408787)) (node (lf 9224227824150015983770) (lf 8265060171711282511912) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101305037) (lf 9372081019704308629600) (lf 15101305037) (lf 15101305037)) (node (lf 3162383) (lf 1044931879700856840) (lf 3162383) (lf 3162383))) (node (node (lf 29139809902597) (lf 1135030259721961507) (lf 8707800060372300988486) (lf 29139809902597)) (node (lf 8412634141899923931268) (lf 98967723868206) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852630117) (lf 1130511268139532302) (lf 7852630117) (lf 7852630117)) (node (lf 3178821) (lf 6051207674188580175886) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074183301) (lf 94562496643088) (lf 1044916485195890708) (lf 11074183301)) (node (lf 103915728511117) (lf 918844280247222288) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707854109071898083468) (lf 9298059833138968330294) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 131407344877742) (lf 108863463579718) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 918828891447050372) (lf 783720904101576748) (lf 90167738564644) (lf 918828891447050372)) (node (lf 103366241173652) (lf 109961766567966) (lf 103366241173652) (lf 103366241173652)) (node (lf 6510272597) (lf 9371900862525073948744) (lf 6510272597) (lf 6510272597)) (node (lf 14020088513050675216444) (lf 1062977065811017832) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 12282159251) (lf 918844288233209928) (lf 1044943977013116998) (lf 12282159251)) (node (lf 1564735) (lf 7822203208151649861676) (lf 1564735) (lf 1564735)) (node (lf 15101321431) (lf 74775045537800) (lf 15101321431) (lf 15101321431)) (node (lf 3490077) (lf 1153030365385375752) (lf 3490077) (lf 3490077))) (node (node (lf 8412526040113556504708) (lf 819741997224149008) (lf 140753058562152) (lf 8412526040113556504708)) (node (lf 57729259987013) (lf 9150503890549486485550) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927751) (lf 1130512368053829652) (lf 7449927751) (lf 7449927751)) (node (lf 3408207) (lf 1044913185855160334) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13355786375) (lf 117653516083216) (lf 1044917583901671446) (lf 13355786375)) (node (lf 11142112669538808283150) (lf 1144030862041055248) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 6510223377) (lf 123157516910646) (lf 6510223377) (lf 6510223377)) (node (lf 66528306044981) (lf 108862053597240) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 783713206178758790) (lf 95668450885678) (lf 1153035864822644772) (lf 783713206178758790)) (node (lf 35737953558569) (lf 9298275992726942973982) (lf 35737953558569) (lf 35737953558569)) (node (lf 778333) (lf 9150593979034708475980) (lf 778333) (lf 778333)) (node (lf 9445881521099197104318) (lf 630578717172793352) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1237129) (lf 13691805772) (lf 107759924707384) (lf 1237129)) (node (lf 17114325151) (lf 900814488306450476) (lf 17114325151) (lf 17114325151)) (node (lf 17248821457) (lf 140754333794312) (lf 17248821457) (lf 17248821457)) (node (lf 3260711) (lf 7674521151578461880332) (lf 3260711) (lf 3260711))) (node (node (lf 57727112241161) (lf 1134999473395925008) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874249) (lf 7379517383576880857140) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835915977) (lf 1130517865746268182) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375457) (lf 8707800029585975410702) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 882786895388786708) (lf 1138823)) (node (lf 7181033515) (lf 1144009971319816208) (lf 7181033515) (lf 7181033515)) (node (lf 15772262603) (lf 7822338320538517733428) (lf 15772262603) (lf 15772262603)) (node (lf 1941613) (lf 1062939682415673380) (lf 1941613) (lf 1941613))) (node (node (lf 13490004101) (lf 918841536971112478) (lf 1153030366324899862) (lf 13490004101)) (node (lf 11879678120) (lf 9371720695450234617886) (lf 11879678120) (lf 11879678120)) (node (lf 1744981) (lf 1144026463994478656) (lf 1744981) (lf 1744981)) (node (lf 17114652855) (lf 1130531062973005892) (lf 17114652855) (lf 17114652855))) (node (node (lf 14161191059) (lf 954863187500105782) (lf 1062957271447273510) (lf 14161191059)) (node (lf 1548443) (lf 8264961092519480180776) (lf 1548443) (lf 1548443)) (node (lf 1810525) (lf 9372081013107238862932) (lf 1810525) (lf 1810525)) (node (lf 3449251) (lf 8560027915313891016712) (lf 3449251) (lf 3449251))) (node (node (lf 1843359) (lf 14362894422) (lf 8560226106682844512324) (lf 1843359)) (node (lf 97926681079912863791333380) (lf 117659287601196) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892515) (lf 140747891376140) (lf 1892515) (lf 1892515)) (node (lf 3359035) (lf 7674728317161321299980) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483134469) (lf 3539325) (lf 140747420925972) (lf 2483134469)) (node (lf 11068532857727317475340) (lf 12214255632) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 121510062301381) (lf 138550545711156) (lf 121510062301381) (lf 121510062301381)) (node (lf 1135037413930401964) (lf 129752774836262) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1155085) (lf 92363272028195) (lf 96768029556772) (lf 1155085)) (node (lf 64324987412501) (lf 7896026205547059920926) (lf 64324987412501) (lf 64324987412501)) (node (lf 5839151127) (lf 17046683712) (lf 5839151127) (lf 5839151127)) (node (lf 17181909224) (lf 138001997791302) (lf 17181909224) (lf 17181909224))) (node (node (lf 14295670933) (lf 123151745286179) (lf 108863462883384) (lf 14295670933)) (node (lf 532541) (lf 116559507521576) (lf 532541) (lf 532541)) (node (lf 16980353229) (lf 698134917183275016) (lf 16980353229) (lf 16980353229)) (node (lf 3490065) (lf 891787497708126216) (lf 3490065) (lf 3490065))) (node (node (lf 88255274414894044026257412) (lf 16644333688) (lf 1153049061244076102) (lf 88255274414894044026257412)) (node (lf 5839069255) (lf 100067235512366) (lf 5839069255) (lf 5839069255)) (node (lf 7852564517) (lf 1062934733740933134) (lf 7852564517) (lf 7852564517)) (node (lf 3293509) (lf 738668406764765198) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1006706695) (lf 100066497314832) (lf 792723704437309462) (lf 1006706695)) (node (lf 130303739076749) (lf 1117002666804314128) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449747471) (lf 112162400469046) (lf 7449747471) (lf 7449747471)) (node (lf 1990771) (lf 127555161251944) (lf 1990771) (lf 1990771))) (node (node (lf 1171471) (lf 900814494413422636) (lf 8560172045895129923620) (lf 1171471)) (node (lf 1499191) (lf 9298077834343338311710) (lf 1499191) (lf 1499191)) (node (lf 8120967255) (lf 136352864600136) (lf 8120967255) (lf 8120967255)) (node (lf 1153060609606910172) (lf 140753058881640) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 14429708439) (lf 963880277192015907) (lf 1071971072335528016) (lf 14429708439)) (node (lf 8523358271) (lf 7379508371979579588652) (lf 8523358271) (lf 8523358271)) (node (lf 14967038111) (lf 891797947497889800) (lf 14967038111) (lf 14967038111)) (node (lf 3440927) (lf 1153049057083326472) (lf 3440927) (lf 3440927))) (node (node (lf 56628540203047) (lf 10603446288) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535120453641) (lf 9298113871936450363438) (lf 44535120453641) (lf 44535120453641)) (node (lf 1908967) (lf 137998642348052) (lf 1908967) (lf 1908967)) (node (lf 3424599) (lf 936845489046421518) (lf 3424599) (lf 3424599)))) (node (node (node (lf 891795199122014343) (lf 1335312) (lf 140747554996246) (lf 891795199122014343)) (node (lf 105015240155279) (lf 1117015860944044048) (lf 105015240155279) (lf 105015240155279)) (node (lf 123709085556937) (lf 136351656640566) (lf 123709085556937) (lf 123709085556937)) (node (lf 112434676557187077582258228) (lf 138002668585016) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 95668115988614) (lf 819754099167117364) (lf 11811618854) (lf 95668115988614)) (node (lf 66524816023605) (lf 94569274638376) (lf 66524816023605) (lf 66524816023605)) (node (lf 12765696389844770111562) (lf 138552156323916) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 141304224751841) (lf 8559919828922833928200) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 1269907) (lf 1144026468625399884) (lf 1062958370958917688) (lf 1269907)) (node (lf 175926223028284) (lf 11543248940) (lf 175926223028284) (lf 175926223028284)) (node (lf 827459) (lf 738675560435449868) (lf 827459) (lf 827459)) (node (lf 3326251) (lf 7305649320498383061004) (lf 3326251) (lf 3326251))) (node (node (lf 57728185999369) (lf 900814488306286608) (lf 57728185999369) (lf 57728185999369)) (node (lf 110514274869385) (lf 8264961099116549947444) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835899561) (lf 137998776565782) (lf 136904835899561) (lf 136904835899561)) (node (lf 3514795) (lf 140747018764302) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204363) (lf 3277173) (lf 1062930883167961108) (lf 1204363)) (node (lf 15772000427) (lf 918833285130780688) (lf 15772000427) (lf 15772000427)) (node (lf 1679437) (lf 9371864822732938641460) (lf 1679437) (lf 1679437)) (node (lf 13429788191944845590572) (lf 140754334023716) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1138699) (lf 963877533244899358) (lf 1044917584707518486) (lf 1138699)) (node (lf 12282405043) (lf 95668115193886) (lf 12282405043) (lf 12282405043)) (node (lf 5704818709) (lf 1117009263874179136) (lf 5704818709) (lf 5704818709)) (node (lf 1144050661036179638) (lf 138001863573572) (lf 1144050661036179638) (lf 1144050661036179638))) (node (node (lf 1220629) (lf 1008906383028650038) (lf 1044943972181000230) (lf 1220629)) (node (lf 1564827) (lf 11274813480) (lf 1564827) (lf 1564827)) (node (lf 794717) (lf 138552827412566) (lf 794717) (lf 794717)) (node (lf 3383707) (lf 891787497707978760) (lf 3383707) (lf 3383707))) (node (node (lf 319523) (lf 1135024762163740739) (lf 1153035866970128452) (lf 319523)) (node (lf 125907840344261) (lf 9371954890327439704108) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990851) (lf 738668412469018638) (lf 1990851) (lf 1990851)) (node (lf 3350935) (lf 936825696092291084) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3441023) (lf 1153029266679037972) (lf 4630814725)) (node (lf 97318390292621) (lf 109955995140112) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306960629957) (lf 918834384642506806) (lf 130306960629957) (lf 130306960629957)) (node (lf 8523735147) (lf 16845275174) (lf 8523735147) (lf 8523735147))) (node (node (lf 3020038157) (lf 918826693899681832) (lf 1044931881579905060) (lf 3020038157)) (node (lf 64324987297813) (lf 9371765731446508404766) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430134471) (lf 7896125307828606435400) (lf 14430134471) (lf 14430134471)) (node (lf 1007731) (lf 1044949473161969744) (lf 1007731) (lf 1007731))) (node (node (lf 30238650327059) (lf 1335360) (lf 130853695766584) (lf 30238650327059)) (node (lf 8389107765) (lf 123156577386536) (lf 8389107765) (lf 8389107765)) (node (lf 8523620447) (lf 1130485978969063432) (lf 8523620447) (lf 8523620447)) (node (lf 3277077) (lf 74774575775752) (lf 3277077) (lf 3277077))) (node (node (lf 99517145063557) (lf 16913031292) (lf 8707908152260916215888) (lf 99517145063557)) (node (lf 127007083520135) (lf 918829986595995694) (lf 127007083520135) (lf 127007083520135)) (node (lf 15638241445) (lf 140754333843470) (lf 15638241445) (lf 15638241445)) (node (lf 3260743) (lf 7305649321597894688782) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1543626759) (lf 109962102112272) (lf 7674584207470803320854) (lf 1543626759)) (node (lf 8707709976289488486540) (lf 13690830864) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12322920488879407054918) (lf 8265096208204882935862) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 1990835) (lf 130853696135278) (lf 1990835) (lf 1990835))) (node (node (lf 2080514063) (lf 954857689941966892) (lf 8707755005684329529380) (lf 2080514063)) (node (lf 31339772698647) (lf 9298113863140357341214) (lf 31339772698647) (lf 31339772698647)) (node (lf 8120868937) (lf 9372081006510169096264) (lf 8120868937) (lf 8120868937)) (node (lf 1139548160517701820) (lf 129752774901868) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 100615985488019) (lf 954875284275494988) (lf 129754184188012) (lf 100615985488019)) (node (lf 4228243487) (lf 9297969755648862617644) (lf 4228243487) (lf 4228243487)) (node (lf 6510321745) (lf 1044920334828765192) (lf 6510321745) (lf 6510321745)) (node (lf 3178789) (lf 6051171644292049518604) (lf 3178789) (lf 3178789))) (node (node (lf 88859811120682653817520134) (lf 774711497837576208) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436416069) (lf 123156980039726) (lf 5436416069) (lf 5436416069)) (node (lf 1892551) (lf 85222217793558) (lf 1892551) (lf 1892551)) (node (lf 3293529) (lf 78073110659086) (lf 3293529) (lf 3293529)))) (node (node (node (lf 40133315338245) (lf 138546787147792) (lf 1044931880640380950) (lf 40133315338245)) (node (lf 131404458745999) (lf 17046683664) (lf 131404458745999) (lf 131404458745999)) (node (lf 15034097864) (lf 918844280247222336) (lf 15034097864) (lf 15034097864)) (node (lf 16712098007) (lf 138004547862584) (lf 16712098007) (lf 16712098007))) (node (node (lf 44531361898505) (lf 918833285130903604) (lf 129754184122406) (lf 44531361898505)) (node (lf 11511308769138242404392) (lf 95668786282536) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 2056413) (lf 9372081008709192351820) (lf 2056413) (lf 2056413)) (node (lf 141304291885280) (lf 792711608869699592) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 156136825323532) (lf 1008922875703066708) (lf 1062963868517138488) (lf 156136825323532)) (node (lf 581699) (lf 7822320301741961707564) (lf 581699) (lf 581699)) (node (lf 843843) (lf 138000521592844) (lf 843843) (lf 843843)) (node (lf 3408175) (lf 882782497342275596) (lf 3408175) (lf 3408175))) (node (node (lf 128104984289417) (lf 1116987273641295888) (lf 128104984289417) (lf 128104984289417)) (node (lf 128107132035269) (lf 900818886352961588) (lf 128107132035269) (lf 128107132035269)) (node (lf 1117020816129425576) (lf 137999715450916) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3228003) (lf 7231799298206673846292) (lf 3228003) (lf 3228003)))))))
set_option maxRecDepth 524288 in
private def p35047 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c860b89010a63f127c1cc531da62a052298dc0590292000c04453198f3e20342f24f79806200b47bc531786fe0ee40a29315a5fe1efa989d2f500ba202c04493118fda1c9a987c5df00de0f1a959c19d25654c360cf9306a617067c0f581dd26134b4c04453078b9a01940ef5305870e0f02981c19f021a0b7c0ef814926031dbc97fc8170e850b5603983c485a30b5418982d0a5fb479c0c552fb87fe16f42fe4b5f96be30241a18b5496bf0ce4199833516bd18ee0d2804b038d18de31d85890c6d4be623b852f089d1dee40c877aa5ef19b43388ca0a5eb172c2f452f38ed603840ee52f18b8a073a977c4a50a294bae05580caa5cf0d941734ff58b4200a27eecff51fb93f7e97392eb25dd3f767ee86ab1fbd4bbe973917c9feb1ac43578ff4a5db1704221863aa5d71abc8e1478184e21af43c052e98f3e20327d1c6b10d5e3e8a0d9c19d006e08cc0d952e78d621aac8c046a58156033a350c6a10b261a92972c0f3043a02ac13052e3870a14b429783b2907f0b8c41f878d904e1e32970c5db0dce1a7a96fc0ab01994b760bc80cc903b20ac40e52db815603c296cc1a7043a00a2376c01b0b4509e613c86ed0c994b5e1bf80690771207e40b881ea5ab0a7c19752d38ca61c82968d2d1145219ac51052d18cda19c453652cf810e1d863b092cd90561c8a965c65310091eee3dd88290e414b2600c929687ab0fbc1ea8d58a58f3a1415c8dd6a58b011c1d852c38b461b1432e8514a58317542ff52bf80161d7c4148704836f067492981b6904b0d4c1b947178e2e20921cbc37d072d4af641487baa57714042898446a57306740d946cd8d761b3295bc5d50bf94ad61be85ab07c20e5a959c2b90b5a00ec0da52b18b560f942f452af85fa1dac414878ea55b105428d8428a557055c2ab819481ab15641b786ee81a3034400780d4a55314cc1ce8446a54f0d7c073818ca5230d4c94852a58686186c36852a38672147429d92a18ac24a7e1bb929d8fea1fdc3d4529b8a621b6a949c6c10a6a1b7a944c4a103011b7629b86dc8db71b0436d470b80a20eb2384c00b0e161c22839c61308390f2603a83c8a0db1584372906590721fba7e6c5bd07553ec62d681b2800f016402d805d1f9a41ac7e6810100b2016c8368fcd00b2016c02b90651f62001c839827b0ca21b9c83b400780aa3f3402c805b24fe4a2402c805b20ce001c837511d8c9e18341304fcd8202016c02e9293223a4a4c02d805d00ae3f340c791230ade066294cc55b03314a5e00f80f0854f0a9c19752958a66112a949c05507930e1c26585df07914a4619c8376a51f01f43c847dd86920d2c0e747118e221f742744793902e1e4a944d06907e64a22946c385034a014c014528b89121452944c5df24e91cf6415873ca50f01f440352858b8a014c1d747b78fda1eda941c4cb02d14a0603c8172a0eb1f6c03ec82b0ec101ee0c780f4800f01ec03e805900b6001c24e9074a4ff0fe43b4c5d924e91c5638a8768816b05e405a4007800e00042d585c90d6217a49238398a4fb202493dc8170fb949e605980f0a4ef0af461243c3870e0f0a93ac387078949c60dd80288ea749c43a9484188c21c643ac47d190821f42939c60d0c9549c641d87eea4df04bc09a8028a4db086c14347cd8a6612aa38fc53d0a3e118438f87cca4d70e1c1e45255a4aa1582934c52f08ee111a396c8230e59499e67686f319ed499641d87cc8e7f205c39f48139046204a931cd270c5e2e62930c52f088d497e92584e4a4bb1b0436e525b90561ec292cc81310461eca3eac83b0fa9495e3a487f08e331c643e8477990621de238fc71f0fde158292ac82f0fe11f5e38b87d6a4a71edc3f68766a4a314dc226524f8bf61042926c4e924971ec441587daa4931e1c413874aa48f1ec44158806a48b05d40bc80f0a48719b419f86cea4831834319523f8f0e209c419523d8bb6192a91dc21b050548e62eb85fca46f086c31681bd04b5181e2c3869e8c0b18142c38606a46b164c2cc864aa467161c2c4864aa4631d3c41a522f816e185c913522d907220b290ec33d243948ae191828aa453069c0d4832ea44f086c12f522588321452911c6c1069618bc36f51ff8d7647fa910c06b013a003c078521f80e203c290ec6bb0a5619b4367521b86a2480290cc7190e6a041a90bc7a30e9320c43a44737a40e0dca38dc71b0e6d48560dc834704b1484e3d1878590621e12431c3890716145242fc86310be00a2908c11f0959483e14f920aa41b037c2a591f2a417086c1a3832ea41314ac0c05207905e1e8a902c0e713a5480e12f81b905292ec61a983511761480614d82e2a3ff14ac36751fd8ebe194e414876a8ca319442c8865281eb03d400b80f68ff721143d5c3730e3b1c743d547078e0e1fec2c247818f021b92420c81910811e0642088190f0147ee1b686fa8efb20ec3be51f9891212b28fbc1bf040d20be418882ea3eb01ac07851f386aa47c61bb91ef831a47b63d091eb90761d4a8f4c18d23cf210c3adc7f70eb520e641d8838a3cb0d1c12d51e386ee478641c883b0f41477e1a991dd866e0ddc05f87a903061d3e38d874ea3b702fc0c181070e9220c439951d9a3b22e2406089fea3b302fc0618a6086f714f42b0437986f60c0c1bc51d78a3e0cdc0c051d58a820d540c551d3882e11128e8c46719e9) (ReplayFast.packedGroup 6 0x417e0a6802884c70f949a041df8b9a067c97781de84bb097418a8262a0230fdc93a480da64e492c276479780ca067c9bc9301260d1dce1f290ec80f71dac82f90af00ca404403d85cd21961dcc0f683cb0f2e0e1c9ca876a8ee7417c80883870ed601ec86586b1215e067c2e681ed05be4c1c3b9879f0fc2203495885e921aa16941fb92c5092e13a49cac4b5261d4e4e0379274a72300f4876538f8bba49d29a2c60d0c614bce2e092f2a41f0d9490753438f3e1dca991c1ed264540463b5817120214c0e20c844aa597176c9a250dba596179a808d01100f6436c2e590cb215e07b4981816f0ed54c0e82f84bb26054d0601e92b1248e43b298fc1ed26814bbe96585e89e2b1c243de476b80f63c549a1876a8e8b1d140a4476b9e2a01ec1f8876aa1db0df42d5931ea1d300cc04450bd830a06627bcd21706e1195e1bf86568ed71dac0b58f15215e016c03d85cd21961ac480890ed25d11dae78a90cb00f642f42f0905f00b242bc1039323267a1dac87488290e4202247bc8253052d43b6394879f101a43b2253c4a725dd43b603d85e90b5243b29c6c19f04da07721ccc37d07314e060cf81dea647067c2e69322a6e3176c9a453458dce1a72995c0fb010d4c862d486ab25e94ba60178088a1cf01cc9354fc18c1a1b9c3254e11a5d21ca2707c4c526e10f161c3807509960f1a1e0c06526050ec629984ac80f73f0487385d900f60f2c1c383b100de0f121d8d321003600349958f1521ce3f042ec838700f60f2c7088e0f07ce43542de83b1075e14cc1e084bf098a19fc28a84170b450f067e0838721ce01ec1e583c0a6573c5403d90e7265616f41f390d4a6573f0487385d900f60f2c2fe53219f8201ec1e5876921cd41b629f906c9f83436c99093451e2a01ac7e090e7270217549955381a68a3c5486d807b0796439c1e690d5217a16f49acc1ff0c014d1686d83db00f520464158810a643436c03d83cb21ce0f6c1e68f1521aa011c85e90ef83fe0272397c8290e5d205e00f80f88f2f4c0c990474390761e5c18747278e86205c392407ba1ce01ec9c0806f1e2a01d402a93450e4d0f062ec83c08e4f42bc86581eb20be0b7c9a890d50066022439387ed0ee24d6487753518bb24d429c0c07b2702439a9c5c10d2713127c01e812a84eb09d41975385868e0b4a9c0d0db270a42bc2e990cb00da417c16f837f00aa4e029b9c4bb26e54e1e2dd808aa70b436c02a938500e2054c857934521963c547e090ed0d5e05ac87685d321964044168802f057a2ab4073930aa6e70dfc9b95385a0be3c5486590db06fe015425d90af26e707ac2e9937309670b7c9a5407b80f63c5487384b327070e1c2ec83fd078912ce03d8f1502de4e0a257c4af09f612ca3a2c7450f3e1f829c1d05f21b642bc86582df0ba6019c1bf938189760ee43df88170e8605240869320a6fb0e141d85373a6520ee29b1c5890c9d4d4e19182808e830c54140465789760ee2046c8290e8101ee873807b011a432a07bc04902750236046865701ee4d4c82f85d9070e132c1e383f521aa16d487653538cae03dc9a9805901121c9c3f68771215e15e62bc857326470b7c0ef52f3870a01349b940f7a6c6436c32b85790ae642bc865932300ba022498587270e4209943f688290ee24bcc0ef8fc105be4df407b537f894219e232bd3450cad4df60c7905e8f631ec424f882b0fb613b29bdc6090c41195e9b18656a6f304340a4534d831e03c299bc5950b2e00a2994d3370f81195e857865721b64d4c9a64657a19642bc02d865726511ff602d80888caf1c8c394872710561e7c3f687fd0f861dc432b53778f6220ac3918088a6eb0e1c2dd804d07ea4dce22183aea6a70e1c2eb9352888311042198514a69b016c044872310561ec42eb934d21aa4d462de9350a6a700cc9a95371897e1452994c05b01124c8e00193232652417a991c5d300b60b7c25d8149262e1d0c40b9322a6df0994079536d8cfa168a03dd36300f54dae1fa8600a6d320ac3fe8584a6cf175c2ff53658bb20fd42de8602a6c742bc0f590caa6c302ac079535f8b1617fa9aec00302914d6e00f80d2811b07ac857408b8c1a18d2000c08b000202329a8c3f50bf94d26306864ea1d7175432746578ba6067c0ee826506fe175c9a485990cae1614320864f21d501ee873807b215e432c02d808b0e4620ac3d887270fda1dc402d90ef26b20b7c9a884cb20bd4d660cf81df03b6174413290eb0dce19429abc7490ea94d56111832ea6a317641c39350a6a743541fa83c4a59b4b343d85351878e43b41fa90d5269f00cc993534d80664c9c876534b833e174c0ef5325833e0b7c0ef93250ed54d261bf819f0ba6077c1dc82d7096a1a8a992c8290e42022a03dd0db215e01741bf85d301161ca43cf87c3077212ec82f819f0e4e1fb43b881dd03be0b5c25a826500f63f0422e90eb264a4cba9a3c05102e54d1635a90eea5e7067c979534383ee432a98cd3190ee54d0616f86ad057a4cfe957930ca67b173416f86b1261a4b2c998533b8e521e7c40685e6a673093c11f832ea66f1fb43b853358a0a1112999c2530886033a998c5a70bd14cbe2ed86a70b321952996d2bd10094cae22e90eaa65300bc0b59010a64f0df42da849d07314c9637390eea647061439280890116037c7bc92db1f814b161c383f72589)) (q (ReplayFast.packedGroup 6 0x2941fb80a91f863ef42ae8fba9c0f1774935455d8b9a07b49588263100a3e9c329816d1f5e036e0329322815302941fb80db20b60f2c0b780a902e2433483082df00c2404c086803d093e038c2ae84ec81c70df4030819f0fb61f6492d8709011a194c1cc81430ae6038c0f0455d807a04342ad855d0f5e023485e81428abb4c9c87944b7807a02842118ff8815301ec05283cb01b60fdc82d816f00c2067c0f6817120b2381c1be900d021a00f43d6849f0f5e1ed4382873f24f602a4050938b09da13a419e851f0306157425b90d78f321d1a3d8c7b10f59416e86b81ed218d3fe61be810d093e1c143d7839481b70294030819f07ee42bc1e5816f1ff23d7c86690d720c20df416f81712026043401e849f20b6076c2bc80db261e0e6282dc76d0ede1c2497f80d902853fe60308f5f02e2435c809849f095e27a27afc5eb100a194c0b885cd1ebe4c8c82d82631ff142be04d80a49f8b14b42554f5fa19a1734863900d04c61aac8674d9fa4960e4a65fc52f088904c6098811c8d5b16a435685e892af00e497749518b6a0e624a6c047078f16f41d742dd8b9a174c86e40a5a54e0b740b780a51f5e3efc25d806702e23e9c7dd8fb705be174c9bc931507710296052807b05ba4a9c0b8845500f642ec1e387ff21c10f1e864900f0b7a434c25782d1256e438a1e1c6b10bd5029695382dd014a05bc0b883c31f5e3e9c7dd8fc31f6e4e547df43c380f60f0c22a90c887870f1c22a90dd201e42b40f686b11006437c85742dd80f60f0c16e45ed854a04722afd21b216d0296052816f00f60b742af8f5f1f7a3ebc21192a71f7e12ec65f81711f4e127c2bb8cc88abf01ec05282dd02de157c9a58171078e017c03d845521a63ddc807837d00720284211810d093e0e543d78705129a25442bbc5330956142c223455f80f6029416e816f254e0f1c02f817108aa434c86e8f77201e43241be803925de16ac35880a1021a1ebc92d8705100e16042f143c788aa417216ed1db00de0f1c98540a582de15dc7af83c300f602947e185bd26963efc7e287ff1f7102967d78d9f254e3efc1bf80670976172c4ab83b90f7a1efc97f927b0bda15742af81711f4e3eec086803526f21ac40a2870905ba13a4052818d09321d7427b45ed89d61aac7e345778aee16f49a5804726fa0ebc0b8807b21c21ffc877457782e24a9c1e1816f00f6115482e90dd1eee4324807805f01421ac408680350aee42b22f5c5ed0ae617aa9cac1ed05be12ec3cb4577833e0b7c99181ed03be1db42bb87089077417486e90c9215a438c02f82df03da1ac42d481de878701ec1e1883b26960f4c7df534b80de0f1a41dc83b00de023c1e185bd26964e462ea8600a6e705c4256534ba1c201ea41dc83b07860f1c03d83d321754d062ac8194a1df14cc2de83850baa12b4285848b089618349a4864b0b460db40d38280a1c3115422b90e090770f0c02390ee878701ec1e1806f10754cf620c80b49c1b382c7068514a64b050c005d2ff00150f0e03d83c310754c863898770a62f108c1cb53138b761802987c7050f5d4c2e1f583df21ad41ce057843320e5437e97990dea60f16ac2f352f1a6524aaa977c42325694ade24f82bd18194ab62e083aea54b48d434e5289a4664ada921c2d70d4d3f1622a84531f8948de9a181dca43742fc0f690a6a3b70f7c1e990d29f631cfc005483b87d60f4c86e43c78bb20f1a418c51f251120ae03393169053016c985482787ba4c4a411c1eb2649206e1a091da903301a49b9480383da4cf23b5c3850ed520061ec93208fff17549ac457980ca15e2259c06909651fde0ce8fb08feb1aec95247ed88ce4ab2369c6bb0da506c60ce81b0836b06740da439386fa0e4a1cac37d07290e6e1be839a8fd70ba490d41e1833e07820edc19f03b50ee61bf83b883bb067c0ee46e38d7a1b8a3f4c28d246d1f9e35d92428d9f1aec36746d18d761b42372c6bd0dc91eb61f293908e1f1eb4387475d8f5a1d723a8c7ad0ea11e7e3fb87f48e731e7c39c47958f3e1e52394c79f0e511c4e3f687128fbf1fb43ef47c18fda1f023e4c8190f911cd640c87348cb7209c32d4787904e1e1a3bbc8310eed1cee418873a8f8f20c43e3479990761e62088c83b02211e2641d87888433208c10c472b90561caa382c8290e09196e40d865a8b0b200c2c247e5900216123f1c7ff0b0913de3f584f68f3b1f9c27b479b8fd213da3ccc7e309ed1dde3f284f6861f1e7418747758f360c3a39dc799061d08663ba82188e731ddc10c41118e720442387c73b0221002e387800a8e1b1c3400547058e0a002a389c71300154ace2ee9304a55701a49a552a7870e4c3a16ac38705a916ce0d292f0836716cc0d9528582ea4aaa839c38920e51b7636086dca447152c95351ff83e64aca385c3850e151f760d287dc9f9b0e147e6411d82ee0472113c1a7044d1bbe36186ee883b0e2420e41cf834a073a0e6c1a5039907260d281c8839706940e543ad870a0eb21d9c3850765185636386148db31b0436c46d78d821b5a1e3c387078d0aae0d482aa892b0e2c24a41c7834a071a0cac17503291b7e36086dea1db0d148ff43af870a0eba1d5c38507550f162ef83c481ab1b0c06a50d5870a4a12865c537244542be85690d30b9a098a031c06300d23eda3b5c43b075d01ee3b5816f00f5) (ReplayFast.packedGroup 6 0x5e446d8425084e394c72583850052163c71083af08020ffc6a4820503ce22c246ecd7b1cb60c5c194825f0a2605dc2808179034a4a34014844d1c96109c46e80bf10d151d61aa837491b705dc0bc88db11ba00a2a39d27528e30fdc1fa8204a8df14d41a486daa8db030c0c1546b826e05caa34c4db09ba295aa33ca6928cb137453d546387160e1c26647a58b8212a23c6c3750f1a1e920b2c6c70c26145209cc139095d05860b0816500511dde29f86bd0a3e1ddaa30c4890955517e1c283890889517620884090bb249aaa2dc51f28a95166237853d28af147ca2a823ba4ae158211bc23b060a08daa2ac341017e060aa29c36f0e0151468cb8f5107a246b2a1fc3e307c23d5a626d19f1e920fbc8d14289866a50fa142c289063a0a125f7cc4d18220bc45f74c4d85ee0ba4626544f8aa21bd4a26c36d0ddd0dce1b9944ba3c21b8a3c0c6450f0109be3be826ea8930d8c2a686e4a88f170c0e55445823e0b3aa21c65d09291e0e3c18270a883170c0e447838eb61e0aa1fc20f04711fd629387f4a47f19d491f442b882a10aaa1ec6170dbd1f9638987e4a8771514371543986ae1b8aa1bc837280150d619f86750d9d50ce0d5861704c150c6298834b0de61b6aa17c29f059d50b6282844aa85717049be542986e6481c3685427895a5096285844aa8470d2ca10c6f72535507e09b84aca47f0cfc91f86cea83b1e343ab541b891a0472a0cc1e721f9505e1a294158a56185c368541383720b32a08c48909994fce0e882e0848f091c19782ab0b164fcaa07c66b0cda303282dc5db20b547a61b191e90dc550362ef9304a8171914372523fa47e0b123e8c6e50fa2118aa04c32304b5501e24484a8a80b148c33586cea80715249fe54018cd643b29ffd22d0d9d4ff61ae86e2a7f74fdc21453f9a4664e429fbc7c90e994fd62ef9392a55b12a402892aca7e7166431841c7809e071a78fc5bf03912bfe0738afe9e171cd43ac4f09a7e63c2c03480671e113c2e9f98f1f00ca3c2a9f9c05900b6017483547bb80b60f6c2e980890f760ee2926c49f007a49341cc53f18b7e4fbe02281caa6970ff49a5536b8b7a4daa9f6d3c105764a3a8d2c5bd2349045e08b8028a7d7174c0ee53e984ca0b5c25a90af831e205e038881702d11dfe2d680310e461c8403e86530fee06d4857833b041e1dfa9f3c7672622001e00380888eff173402d90af27020a6c1ac877ea7cb0d64107877f8e761dfc13853e380e64e3a974c03326ee4c9a966c02f25d24b343b953e1831e05a24a8c4a312a14f7e2e686b125614f7601783e7272d4f6e3a193d98f420dda9e9c5c527a51d863b081b4a7af171402983b2a7ab1e8c1ba532b805a015c9954007800e00029e9c05326f94f4695e8656a67700b42e481012676021a8edd1db03694f3e13690aea7970fcc9e5534d80e24d329e6c5bd07fe4f2e026876a8f371f243cd53c98b7a4e929e3c72101054f0615d93c0a78b01d43b453c38b720e5a9d4c5d927514eb62e8802d01f64eb29e0c5b703694efe3948088a77b16e498b53bb87fe18029dcc137059d4ede20b86148523099414853b58846279a947d28f05f9476e8ed812aa767099441453b1831e01c496d4b1385be2c4a9d7c5d100b603fc9d6c26d010e4eae96981dca7530fe416a53a78bb218029d2c3f5075d4e8e01e82b903694e8603282df27014a1e01f83cf036a4a1c97a539f826e47e29cec15102394e6e2df81caa73300fc2dc939705721ee438a81b4a72f127c1cc539589760f4c1dc53838b724ae49298398a6df17140e65323808e100404e41498b8a072a005c10d0016052298ac24b03954c2e03793828e23195c25d87110f7d4bbe08680a1006a3c561bf8f150cad4ade0378768a54b01f40da521b80de0ff404e51db8e7e1d92877c04708060272871c24b019543862b7847ea1a709ec9b050af8b9a07bc0ee444f80b607bc9744449889213f422750558ba601a4329936f03b929ce5398a77099e29aa249c4930cbe047232bc0670cad403e25d90588eeb1dec3ba4fc789763efe0b790569f7b0a7c1654f77a48e17aa052d2470bc5018e05280631f713d7e2ed92a481531ad486240a59eee029403d806302de02a41fe90ba81531154853855f015201841e590bb07ee3d7c85f4faf8baa20ae2dd85fe80c7018c4158fbb0d5e3f1a7d3c4bb20a920ae7d3806300f6115405283fd1f5e432206cc5d306fe01840cf810d007a1c2406c882a9f5f1abc8714fa780c6029403d84550153024405490dd0d624322071c421256902a62ef926a80c702941e580a907fa100c0718fb71f7e3ef403185d302de3ebc25d83b90f7e49ec0b884e9093e3e9a804c4ed24960e52071c0a501520ff403d900901c63dde22a807a896f12ec9bc40e3814a02a41fe840321a642bc1e584b702de41740b890c9201e0b7c01e849f021a038c276855b21ca1ad43808297052a0db4373823f051512de05280a907fa100c86983cb00f63ddc030819f02de05c482e84b7201d15761b4832e815302a405283cb0aba3edc7e18fbf05ba018c0b78faf09760ee43e1934326463eea86fd27b0f7d416e91a86a6a01311548564ff98a621b5a41dc5a70bc5157605480a5079601ec0b78455107502a605490b1215202941fb90ab0aba05c4804455d8f5a1ed439f816f20aa4e2c15e90b28153))) (q (q (ReplayFast.packedGroup 6 0xeba8d2c4551d5d2c5671b872f07da4cac96980a100ae38dc22b8edb250637cc0cf802d08ca144c28080b708960c7c192932b0e46496c03e84551d5e396c2ee931727024c342bf8ecf0e1204346e98e7d05ce469470b81fb26d62c542118e98a34b11942898501016e112c9de93c11d32469402893a4a62f0b7c73e52839c6e00b402b949907da4cac391872124b6115475793170ca64e0416b9282a62f15cc2e68ecf078a0fd498b8e98a50705dc0ba84551d5e01d494153aba7564caaa4cce370e5f07ac73e413f87960212074c19f0e5e194c0ee81db01d215fc09f8704a92f07a470b54958a9a0632a14ce3703de3b3a759c5a703de179a6d9c52b068a1b426c4c52b0da134ee22b8d3a9ae314aca144d3b88aa3aca69bcd3b1a6e03ec07e8d5a9a6f34dc07f8d889a7734ec6b881011b65524e0ba8198904738dc6f98eaf1cfa3b0c2e983d710453ec67d8812a90330f6c40c549189761eea1e0c5d307813aae00083290a120c7c2878d7b1d56369407d8d4900da01bc6f182811c9e133425d8ab79c42378c18f832502ea391417382df156e03745d94eab80d601cc0388d491c9e38846f183db1032391274ace9507ca3aaa74ace8d07b23a52755c3cd1d5503e62e08047080203e2a47c4bb12f9523606f8d70a9170fdc9f150eb8c1a43aa527c17702f20e14023802893ef1bc436d49df949e030c4fb40998132279c06189dea91306940228028a90f15c40cc548582ba05caa41d1fd03b952061ed83e71d1935de018802d1aed51ee378864aa8e7175432548c5893a231246ec5db1f81001e0168006909701741dc40019af6000472b8e451096352401681f707e2001c988880b11b951c62e592b091bb1ac446e8e4b27be388246ec17702f24a3470085ad0bd21734710484b8002395c72286b11af6236c194831711ba51c40d282591c02388410180370b5a07cc2e688bb0bd222c440388050186496c42583971c9e0fdc72554718002395c72288db11ba51c4358817702f200a41c283871c96393c2d5817102de37146f184bb249951c602380450086392c7008dc503e64e6246ec3e511ba0f2c1f283eb1feb392c7298e638b8203e246ec0471c9523660bb81790b3e3fd207cc439075d00066bd851302ee14040bc800101f200a41c28e4b11b2394c2238423070a392c280850f1cc612a424e895e91b335ec0bc8177000203e401483851c9600e41c38e4f0b36022c46d85bb06520c5c1e688dd04b2380431a85b9083e0e5c3dc872911b235249f38e4491b305dc0bc840511b202fc42f53e780ba07c404448dd870e393c1c28e4b007223741c38e4f080a352402e83851c960f3401c817902ea2e0c04280fb01e2369299bc1eb011123761e6860103c607f47108d4900d22e0c04440f99af606947008037062e0ca412c859d0002022c46d85bb01f2078c46e83cb0c6a107c99b8e53257651c42018e4f1a92017442581010e42021a99bc3cb034a38041ff83f91c96393c2dc884b0f5e0e5a46ec1a5062e0ca412c859d0b76140431985fd0d6a1b6a07cc0010116236c2dd80f9117f0f2c30040f981f235246bd81a51c02388418b832904b222fc0f28e44917f144c28088b11176030c2018405088e22fa425ce2100d2174c0d28e0102ee05d432992bd0cae0ee46f184b502d20b5c72281e5255503e66bd81a51c02388418b832904b2079c45880bf1095022e0bb8179266d000646d8015002600040f1808b0b7603e430085ff07f2393c92288dd0c1a4db432548dd9b4a117472f40f986520c7c2ea85d91cbe0a0c72788dd169d022e00081e311b6022c2dd85ff0d6a399a045c5d901f2022c72740f986520c7c0bc81750baa0a0c07c53dd8b2218e2507c5d70c0100060008e4b0056236c2dd8329062e283c30693dd1a92011402182591c02371431a85b9093e107c1cd87b90e2a4e8c72253dd80024f747254b8387ce2e0a507c0011c96283c6a493dd87ce00ac6bd800717071c8c92d934f1cc52d3e22e8da4941f00047258d7b06520c5c280850f008a010c12c8dc50956127c72f8329063e388414188dd1b4a09b45a780bf141d000646d8d7b06520c5c029804704b238046a493dd0001022e72984551b49000600085bb07420ffc1fa8e531c9e114c0458e5e8003011c6a4805100a63804280850f000210e42568fcc800300ac729810107da0004391807d1cc64f0472248db91b6396c6bd8b831c96011c6a493e707960f6c1f89472a7cf011c6a480531c0200ac9ee93e703654f760f88e44970735ec72d88db005616c45c182331c0201140278d491b8a0f9c9ee87b90e5202fc042805b1c4151cea3d8e5697071404289838d089a35ec72d842711b60c5c194825f28e6013c5c1547f80ba51f60808084970737141c685010a1e2e0aa39c5010a260e342268d7b1cb6109c46d802b062e0ca412f94731a92380421385b11c8a07c40d98af30ece082c3db839707960f44a3dc7691c9d51ce70080431b8a51cc15c8e44a8e70c5c1929472a8f30164041547787960002a39c2cb16b12e0e255849f170523760bc817501f1236e18b832904be144c0bb850102f205d472d8d7b11ba380411988db089611341c280290b2e222c710947703c651cc0d98e4f0ebe174c034865303ba099407c80e71b4951de71085970b1e22c40f493bb1cad236e700823302ee) (ReplayFast.packedGroup 6 0x2e091885d1ac601bc757837f1c6e067c06c8e9900aa026476192cf1b1e02840b88e7d1ba612ec16f800a90bb036474c80991d86217407d88d7a59e363a42ec13d0246035c03c807701b23a6442e942910cb17649b5485d824638dc06c8e9900aa026476192cf1b1e028442e80e9278d21760ba80e713950f8e42e8d6307c6036474c812301323b0c71b88651b6e01cc03892cf1d5e37cc6c7802d2921219671b885d1ac60f8c0ba80d91d32048c02a80991d8621946f980751d5e174c96791a51b1d219671b885d1ac60f8c06c8e990246015404c8ec302ea4b3c6c7802d01f64cac0508721240a03a242ec3e302ea048c02a85090a1e01ac037806d1b6e38dc7578df3099a174c25d8657159a294c3e180dd246d0f8e06c8e990246015404c8ec32932358c035806f00da36dc71b8eaf1be64b3c0b8819f0ba6363c9778dd281b30f8c09185090a1e21746b1806b00de01b46db8e371d5e37cc26685d30976195c52987bd01b2217e0b88dd290bb38dc01983e30246015473e933710a31c8c92d934f1dbd0f8e1f183e71ac51dce2df81fb0c010f8e091806f079a3aba091c3e31d9e048c74c83e50ee6363c1f18ecf02463a6442892451b6e02842d5803906fa1404289844d06520c5c42f8d6301f6277c42e8261009e070c6e98a1d025204841cc8057261d217e42881231d3214042898773089a363c19483170a1e010c02284ab1ba6098424f8cbd01862dfa428d24502463a643b98d8f07c63b3c1948177062e05e46db885f079e0fa47578d63070e4e3c014886504c2214242fc1231d321dcc46d8d8f02ee05e442f80fb1ac602740f181f902e239f470b93991ba5048e3b98d8f07c63b3c1948177062e05e41c2928d04c2048c014924510a24e3c75783d910be02fc46b48519b6e38dc194831f1db60a2c1368851017e233a091c7731b1e05e40bb928d1c2e0f8c767804700a2358c6e981f51cb60ea49228db707e2015c07d80a1006e0674995886114a21c8c09187089cb7011c6b183290ee60c5c0bc8177251a09846c783e31d9e49146db80fb07e2277a3b9c3e31d9e026476192cf1d32396c0158041009601246b18e171ba607d43b980991d864b3c74c87b90e2a43bc73e4e5b87c63b3c04c8ec31cb63abc9c78edb0b920e1c9678e990b5605dc0bc808b019600a416a82291c6e06946db8e1700c209b401f81e92505396e1f18ecf01323b0c9678e990b5605e472d930d262e107c99d80cb0452092c70b803f27861ee438a92b903c607d43978d62a6774c3404c8ec3259e3a642d5802b0082012c1cb8d631c2e1ee402e81f5277d4c5e98680991d864b3c74c8179019a010402580491ac6385c6e9805d03ea4b32967c04d259d4c3604c8ec307ba0f3c6b18e9900824b3e21d92dc9a6b0ca418b8179019a0344025825a904749146db43e381323b0c93f8d351d5e358c41183e3279a3a641e8803308f6107c72d80991d864f3474c81e303f6385c73e93c324a643ba1f1c82303c602647618d351ac649fc757805d02ea363c71b85d3248a36dc1f191a581f648149d5482381323b0c93f8eaf02f205d48d288231d3216f49dd85d51db611740788db69047026476185130a020e3441151a581323b0c69a8d6324fe3abc280850f279a3a641e892451b6e117476d85d50c0216fc76f8e170952127473e81f1164943be2dc817925724e8c1148dd30092032a1f1c3db1ac60f8c87783cd1d3134d6289850107c61cbc8778823889a11ea397c04101390f8e194831702f207f40ff800104b601040654099904636dc8d283e30132363c026872f07ee01bc04592748e5f208c6db872f1c2e358c01880ff00ae34d473e93a5010e1c8c03e93c11dbd34d639792cf1c2d0f8e23285010a26111474c88231b6e1cbc70b80991b1e1dfc96e82290082358c07f83e300ae34d4967c1f11cf934d62dc803f259e4ae2411c72f1c2e02646c784650a2614040bc81751cb61dfc1148d3500e6208c0778e99088a099413d803f0b724b7476d8e37008217446b181e700b64a0ea4192b89a6b396c0ba8d3521c709ec07a4d359d5e114c76d48238132363c026838508ca396c3bf872f1c2e05dc0bc817500e603bc014808b051a38dc9b58ecf03d223223bfc5130a0205e406880cb009a1112397c0991b1e012c0bc90e31cb502669de8e372506358c397877f2506358c08080991b6e11942898501016e112c0bb81791a6a3b3c41188db251a07ec9da8e989047016c0398071104534d69418d63020200b402d80870e46496c3bf80991b6e11942898501016e112c0bb81790bc2255c74c928d21aa01cc207477fa506358c0168101013234d470b930d1d9e0fbc0fa85ad1c6e016c99d877f010d4c3671b8e17261a3a649de8329016e0c5c13092831ac6079c98b53bda5064e961f68d62a62f4a0c6b1805b005a040404c8db708ca144c28080b70896021c3908653257a277c0ba83f51d5e174c95593950772077416b8df3096a099440b530da506358c016810107c64ef43dc87291c6e016c969c1e7010d4a0e04c8db7162b05e40ba91f490cb05dc0bc9488813311942898501016e112c0bb8179014203f458a8d631c6e115c22a8edb1d5e0e1c2ee806f250649d474c83fd0072108c76789570f661cb40628229013221940144099808a525c04c528380de011c52783f70b1e)) (q (ReplayFast.packedGroup 6 0x353404487210ca6358c6d0d3491cbd034e1c38d811c42016c21e8ab7001605dc0bc8001005235349ba81a51c9638042dc83e701121c8c92d807d27864ae420f80d29b030034000804d1c960f9c0068001009237140258e01009a392c55b93991c892dfe2dc93a2887b002c5bf843d07964bcc6c0443d887a395a6bbc1a5009600a221ecb7f087a00340268049156e392c6e28d771b4a015c9664d7782ea4b6a21ecb7f1b4236a40058179019635dc929843c9b534b745bf4da196fe3534005443d883e10f42218e53256a392a6bbcab7001608a412b87f71c0135360bc8d4c81a708a40694d4d805600cc0188e4b1c02110c12b80d296ff38846a68b7f1aee00040388ab71c9e52446f14d4d96fe35347274d77805a35ea6a6cda5063e0ca4140800b08ba4dc472f4d458b560e5a5bfcd4500022dfc18f807306520a040068ab7001635346c78d771c41363e1f98e629aef397c6bb800100aa3aac6b187712622021c6c0ce5707d2392a6b1c5d103ba09b46d24b7f863e000403983290502015455b800b1a8a35345bf8e5f1c9638846d28e571af60fa49d64b7f87e62dfa6a6c60d0bba193a6a2c31f000201cc1948281156e002c7108da51cae35ec729802d07de4ebc72f860d0bba19343738e669a8349543684b7f8872435255bc00b156e2144566cd491c4207ac72248db8096236a55bc00b159a21440f18b7f156e34ee02780989993014c04c4b7f90a2078c18b8325156e0b3c1268f1e959b002c428891d923a357c6a281ed1a992ade5bf8d411a8a07946a6491982f22462519cacd1466357a48ec91d156d2dfe5bf81f103d637f25bfce2503ce3812566cacd1c66079c7094acd83de07d46fe4ab79cf207bc7124a339a8a07a46a0491d83ee07ac719491984a6032a46dc5c304ae072a428c16f02e2236c56681e316fe28cc20183fd0a12143c26681e3063e0c941738d3b156e0b7c0f288510976024448c48518a261424280850f1c9e2144706491982ee05e448c891d00512ade2878501095605dc0bc8dc31c5a33247144a3383c62b345bf85bb013a01ac0378a331b4238b471087ff08ba38ea519cd3b0a12143c2668325063e0b9c0f1832905be07946b182811c9e369425d8ab71465358e2dd88510ffe382c6ce845d1c3134ee0f18ddf03ca378c4288dda96ff34ec5bf8e249a7737246f381770a121404287817908060ff42558e6b099a39bc664c49f097625f44bc809100512dfe6f38065033e3724284850f013a01ac0378da9099a39bc25d85d316fe03e49798e731b020f4c9774b7f9b92140428784ab1cd6127c1e68cc8959b078c04b85d72625236e0f188db1cf2395c4288e1303ca38ca46dc8db1c4207b472249df880e027246dc1e310a2236c0f981e91c49236e70281ed1bf9235e21e92dc90bf192c1454851808a0262411c5bb274d1dae0bb81790b36167401441239ca634ec6d240d98bb6193a04cc24d288d002e04c8ec300161dac70b88231ac6101476780d903e639f206cc00b01323b0c4118d6307f63abc2028ecf02463a643b58e170b720f2c428925b100e036497a48518016026476188231ac60fec75784051d9e048c74c876b1c2e16e401f83cb02ee0e649cb84971ba6010c09d82ad1cfa1ac4943482390463abc0918e990ed6385c01f800b079621449f38e7c90a3002c0918e9907962142411c1231d321dac70b803f00160f2c04c8ec307f23b3c0fa88230112217c6e9876b1c2e0264761800b07f23b3c0fa81231d3216e401f83cb02ee1c8c92d807d07320e5c0da87f7092e0ab407b80c31b1d217e3b58e1701323b0c00583f91d9e07d40918e9907964b34411c05500ae208a3b5c1231d32002c1e580991d861dac022804f1ac6374c42f8eaf07f23b3c3d687b90e52113c71b485f8ed601146b1805d001a012c6c7802b00160f2c42f808501f6208a42fc76b0016048c74c804f1ba600ac1e5872324b6254476f485d8b7e4d9a3b5c76b1d9e002c04c8ec307f23abc2028d630796048c74c8edf269e1ee4394805d006639f499b8e368ed706940918e990016026476181770a12140428781790ed6358c1fd8eaf1dbe12a424e885d012205b40148df328c6523a42ec0991d86002c3b58d631dbe1aac0918e9907f63abc2e585ab034a0f2c0bb8317064a05e46e9803d272e098c3d781e3257a195c6f9806d0052163416781cc8ed7048c74c85e1034a002c1e5817702f200cc3b58eaf070e00a4a14805510a202223b5c12300f2178400583e3876a1032091c0991d86235c04c8ec3001610046b1802d07e63abc02e83ff1d9e0f2c09180892622202c4008ede82470264761800b0802358c1ff942881b31ac473e400b82460f8c0058db700e601ac06c40e98b6e0afc8ed400b87c6048c0058df300da01d406ccd6307b63aba005c0d91d32048c00680991d86002c0748d63006200b470b8d8f0b8a1daa074c00b10ba0f8c06c8e9901323b0c03f92cf1ac6363c01a885e80170f8c06c8e9902460264761800b01d24b3c6c78eab01f6358c03781ff1d5e0f6476740e98016048c04780991d86036474c92cf1b1e028400581e3027a035c71b83e3024601546b1807711b61c84074826504da3b6c2ee8651260a0fc434292fb1d9d236e091805501052176091806f1d5e04f471b8509063e0c9428784cd1cfa0b9c25d82df1465) (q (ReplayFast.packedGroup 6 0x1e8c3d086bb1c960a643a154d586be0632905c1770542482aa69c52b068a53240c054d182ea0dbc361920b0542086ca67828b294b03b4a5254cf838604cc16854cda256426c16f9182a6eb037c2a59374a99703741af9332a99348c4876428985121dec3a64b17a9922c5c5a054c985f60bbc63854c79bb63152a62cddb1795530e0e192dea9831d2490454bfa27e43dc1348742a97b11a4083426f86a64a44107826f0f4152ee0798dd2a4b349643104b1785e22c5aa5cd21706ed47c606f854b23e14f668f593d8a96f1e8c1bc54b585a2052425754b3813604f40b94a9d86a60d5454e54b1868e392aa57c53310c54d8e2c39362a95b4cdc1918e4aa66f4cdc12f54a9852a52a2a55c29f1c9552a65ef8c6f167e074417790f6a407480c16854a786460c5416654a581d600a2a51c12d005152860b582cea93f17ec35b549d859a0b3c02781caa9370d441bb54999c5a0662a4bce2d15c5511e4d29446a91f1b44986d30d106d52261508028a90f15640a98194a90726a4a3c546d8ab251b2a3cc347241648a415185a2a8db05ac0ca54479352168aa22c533073a4b342544783a4460d7c3c15375a5060d6c3a391eb03190d0e1a185270c361b4441a874f1cad1a5e34b9374a86b03b4142471b8e361ea2113c4170832089aa14c6c30a2a177c32e84bf0d455026110828aa7e3012c9cd53c786a64f1a9f5c35126554f9e039840ca7bf518c2d153cfa42e0de29e3c351176949b61b6926ca7870a8c19753bf81ba06320c3c141030d33866ed8ce0a4a7162c2c386a285a7494c16953bd865e48a410f85a2965f376c59753bb809a0eca9dac65d0b454ebe23e915aa75b01ac6e953ab8822101c037926aa74f4dc406a53a58162089a9d1c7a30e924e669418b98a72f037c2a5818ca72b036406a53838c92168a9bac6910b454db62a39314a6d70a349adc09b041110ae234842aa69f087c9db534186a21cda99dc11f095d4cde05b8ddea667151c0c6532b86ea4c5e3d187491bb54c5606f91f2a61f191c9db530d8e3a0dda97dc21f0c294bd60259314a5df0504967c54703154b362858444a56f0e7495ac137095d4a1e1a883770f461d24941c52b28a949561ce84aea4a70c8c1305237858e0982902c66726d147a608f9208a3b70974130821b05291a2e0d582368d031a0434585a2a34b0a6416750ef8efa1e8286dc053019541b635e906c9b8b0f3c6e2412b807604aa052c3f101493ace2e68eb29feb0f6c9f34fc187ca4b323d8c3e50f613ec62e4883a9a7716dc69d4f1f805e51e2785c54d23d13b7e0f693de9db70d1ca09444f87e2113a767c5bd27753b0e03393949d5f016c9e74ea7807e4e0a35fc04d2665196e35f865a8e73068439c42198342086272dc28d1cb53a661a08e569d2b0d74a1d4e7d86921b626efc3451bbd36960378da49cf300fc9e14e7380d24faa737c523286939ae1f3934e92a300f44a842578b86095a0a4c0530291398e0fe93f0929b100c4a645b380a616ca72fc8391c9f15347274e5b86da192491d4e578a5251b2729c52906ea485ca364e4f86c61b8a725c3450a561d24a2281809c8b0d249dc4e3b866a0dc271bc52528a9376e2948dda9c670a8c9054e2d853e37f2714c2ef06f138960c68f0b0211388605080351f61386683286e29c2f0d941404e13882a148427b4e0b89f2140ca0f4e05a53a15826fec15506ce0b9a6f9c323062606e412d4de7868e50241664de3867250126efc52b03051b7631786dc9bb703040c146838d064db26e9c36f2681372602281f90131095e0258257039d10fe218843f0a2937160198dc38b56172c04488270e461c8492d92bd0732134c4254db783220db407a41898a9621040c44da9806216b4413412b89420afc09540f780924d6c07b40a58b564d3c35580a49b4b0fec3974d8188064ada6bdcfb91f92079c77f4d7782ee05e46bb4d498bba192a69dc2bf0369072600692748017002c069824d0b860c5c1928d3b059e07225c1c55b0dfd2d3e86d81dc956f192c529c6852819246616f81de8247034c00580491231034e06981231a91235e46b8ea707be3a3246bc3cd07a63a42091cd810016048c1e588d700024b746bd8443156d235e048812380161424287812300023aac037806d099a235c72b8e4f1bc62d3c25d8a52969f3a5407c83eb1ca5235e091800100162e0c0378b4e8247360400588d725e63694045806f00d636a474a85d5024536a66d4800a9b4b002c6c092f31af636946db8203013910f62dc843c9b6f36040058d7b00de3a5455b4da58016360446b92dd02f2032c31685fd0d6a36926d4cd7b156d3696284850102ea521a6d0c6b50bf936060068041000135ee0bc8257019510f601f843c956f3804725803f156d353601f85b925712d3e7278e5f00d62d3a376c01d0dd92e0e00d801d0b7618342ea85a30bfa19f43254ab7956e002c0bc80cd0196107c11482571c0216e421ec39724a64ae2069cb831ca6002c0698e4f087a114c72f85d51f82399a5c1c00b1b02034c7278d4d087a2adc6b18e4b11ae00cc727805d1d562e0c0434d6387fe398a6a6c3cb07a20f5c7fa40d39b02002c06983ed07ce394c6c78e4a81a7034c0398da5063e0ca41408e2100b610f42ec8ab7001635346bd93ad1b413536069831f065201cc1408e2100b610f42ec800b156e) (ReplayFast.packedGroup 6 0x38cc5cf868b0f460cd4a4d468b817e0cd41a487490ef2259c5cd868a952306c411c8b9d1c662a44a839387273231d29c3d0cb19e60cdca748dda9c670d243788e7d0db613e429b944d1c664e1c35b4e3386921bc436d84f9289a191c324867d1cfa18aca234b9d83622a446978687152231cc1a882391a5e06c419b8e3329da2e7405f89b513621d243bc8b9b1bb638dc6788d09095e0b442e281ab046e08d430b820d261e1a0a719ca91047234bc4da89b12a0e06641b6920b274e53aca678e32a74f0db40ba94d11c8b19243239478847306c45488239053e4e9c1a48e45059e047c3438be51a160cdc1a985252a0752e40c053a78d0e34ba11cd3c7282a0d249d38be52a062e7c10780bf066e0ddc8ef87a30a2e1de436f86170471540e19b90cb24ce33ca9d3d41503621bc473e93a7033153be0e082d0a82b2a446935413a97238da0d8d49903614fae19b835324cf52e46ed4df3a6ae376a4b2c54723e506c64b281b0935f4d5c9cb41b19522541c0d889af1be6349ca3793eb18ea2e7c6858351066e499a9f5cdf306da0d240cc80d50c924fac942946d0d460a8c16753eb84f6450a933c371242e38da6f9c9651be538cea52946c837f06fc1684df386f21e8c3a487030e02524c19b8967173638cc6f981990ab2218c1bc87a30e920cdc5cd834906da48a4167834906da0c8c1518e5b0506191c2d1911d8c521b7a72dc36d0c920a0a6f9c70306f21e8c3a48337173638cc1a48701052e37cc1674e338e92259c19b8ddb0ef20d245c280bf0d1537ce1bc87a30e920cdc5cd896706920db4a4992291be6188c3148e3305a12e6e08f8137173538ce15082a30646524c0df819906da156443185a3294a19241454df392ce341e1a486de973706040be8525017e2e3a58bc7790e920d245cc89b3017e259c09b868a935f25941a381b1135e2c5c36e8b51866e31bc9f58cec962f2a44a8381b1135e34bc6398d2b06da0bc40cc9143292638cca0a49af8e061c0410d834716a226bc58b8e5b242a504c6f981a9054618bc312862b0b46533c01180cc935f0cdc4d7870296a30cdc381828d162e26be1bc829d8f461d246ed90cb19d906c60d88a9105260a749e389af066e52e4a37914316a20bc45cd8e371a0d2d465b48e3718bd26ce5cc8e371a0926be63994c11a55259e29b85352a050a7638193c7066e0ddc3d187490ef20a74a628537135d0a769e3833706ee1e8c3a487a10e06259c4d982f116d238dca2a820f053a317a4d9cb9b1c6e51541078d07053b13cc14e49678e060a4c7238966935f0d245a880bf02fa047c345c6df05a2185c345429d853a1d0a4b3cbdf1732083c71b87431a0a0a7614c8e4483632a44a838347036234bc63a8d2d0e021b74178833719e64c5c1bc41b1833253bc0dc81e324ce0d1c54880d50bb60a74a3786dd0362259663782f11a4906c619b93c706e21e843d187491bb65314a638ce112ca259c29281830362444214ec17506de03542ed8559066e4f1c63989af136634ac5f182f1104a1e843d1914322221d240d88f9503064ce428b85250546342406c86a3091205920d8c1d521a23a241a38229055a02dc05c80bd03621d7c382829d0e86083488e54efa9de499e9e3870321960cdc1bb87a30e92376c5489266aa130c7413055078d861b0469755059bfa0662729c3371ca5540e19b8ce11bb638dc5c25501866e376a5a1cb4303a22f8aa01c3750f4220e4a01540b8a92502aa7fcddb19dd525e1aa939695232a44a4b94fd86724832943c35727460dda548ca9106722e649438c6ea9f71e84a7cd1eb272d53de97e8e4ea9eb13ec285844ca9e70dac94254f1826e0a84a7054e986a252e2a44c46d02114cde0b78dd3033147a60d49488952347a4548835704ca4cda8f4d1e91a5152c62139168a9071b449188ddea3d347a4a4c835118dd47a619c83770f4647a40cc542d89f250b28f4c749067247a4548836d0d8605d4a7594b10c92191ca4154b18d860d1c1b68175245226a4a6854158ab20db4381944d0c9209ec94286a2a733524c9074a9197be4a443d1874915224e62725c82f0e920d1c2958e4b2412377c368832328292a46548835706720ddc3d194b106720d5c1bb87a3105e1d241a383230a5648246ef94150da12a465488d28a9cb1b1c10f832ea9af0d1c0e282cca77f15349df471b8e36042282fc15320bd4cde19c83770a560d1c11487a329ae1d244178ddf1bb643b436880a30b5e536254ec06b01392a4699b94e90d320ce47168a9d06ee1e8c3a48a9129c953a69e3833906ee1e8c3a49337273153061789142a66f4cdc716829f153a0d1c19c94e906ed505608f80b70c2e480a99bc1990ab20dbca0a80d7032a05ac9e3834706720ddc3d18749105e4cdc19182cea82b50545ef54a9a9724822a0ad4152522047c19c94c10f455056a5492910c7a4f1c3d087a30efa1d244178271041a4cde1a3833905a206e414a9415266d53be14a8b17228552a636480d50e061ad4a5481b9040e43be0b882d084e70d4c13990ef252153b63d18376a9d707141684a918f421e8c8f58749152153a672587a2a43348643ac54e7a9be0edc5cac4f509792a4654894cb25062e52548d283152153969418b50a9c74a0c5b454e1829a506aa6fc46d076e1182a6ec37129b747b40c554d98c161ce440a8620a9af))))) (q (q (q (ReplayFast.packedGroup 6 0xa6c87b819f03a607444798bc3278e0dc43d087a30e861d2441792091bbe1b44090812501724e8e305870ca493002cacf8bf6a3bf48248688b9d857e43b214ccb3f0532349a569c33d0a4a04a40c042998016563c569829917ee310c19f852b06f21e8c3a4882f29c6531c9048ddf1cde1b4410d811f016e4e8c62f429983322b4c92491df05320a5a5c7cb8f193655bc5ce429985321bfa366c33f0d9a50cc161429982ea0dac10d86c3065e0a6411486bb0016563c132852b068a5634a6cccab06a255a43d087a30e861d24417951b1bbe43b436880b90ce653629d1c6172b394bbe33e868305560e9c08a84aea47f14ac094923ea3bf2b4c977800b2b1e0d1465593a32ad12dd65ba91df195953263d19568a5df002cac7834516d21e8cab48caa96d30d142958749105e2da2917c35b25dd477e33694c896d3377c91786d095a7002cac78b6915a60a5487b4b69852a1aec005958f2b422fdc5da8c43067e14ac9e3837523be1e843d18b690e9220bc9048ddf21da1b44ad1c2b7016e185c3a1820d04bd5686005958f21ee07445ef559f8016563c5d681d121ed5676ab882612b270ea41d381cca4932cfc693800b03324924ac9959d04eb0dac13a80d504f6197c6e9814d055556760058c2d067e34a46559387a70e075aacdc7a1107250e29b7c2bf20291d2e029936e85831d2c3c382c0a493492463755998e9220bc90482bd21d949269249598a83b05042a382e3283a062aacccbdf03a24442acbc011055549260059248a4270dc490982c2ab2b0ce4a9dd53b06e1564e005958f228556461749142ab1f49245fb82f51885492617582ef18050b1692482c4a977046400f8019297556360058c2cab17008400980cca93b0e2c1c284a88cf714dca4e46779cbe1e822bac67b0aea19daac4cf8f1e7203ec7ed53838c8e4e0aac3d2db00e601ac205549d8692527436f5585859e013c166558388fa3e84ac0c46919d955fe00b800d019d55f63238696aaf7037c78555799cbe1d1aabbc54d06c6062aabac349252552561b19494aae7101423f55718a66113428584b09cf30f2c73c556fa42e38eaab6c5930bfd50262ca85db281200a213ac1750d8609d406a556b8776103aab4c35106e1559e2df82d0a6eb2b8c9ba8c6eaacb0a0c142822123e9558e2cc85910d455586244955f873a1f32aaec6ff2285334e2368cd2aab71fec3725559834e0a0aaabc06b25b5555691981caaaa7170c31953558d8e4d52aa8c4890a660e74254554f8b2218ca0b1c16302be00a2aa6c35b272d4f0e36293c2a517012402582d093ef0d244fb4eff8a664a2a778cef11dfe03ec07f8f849e2b0f6478a554b8a6e1b6aaa4c4910a29551e19a8376aa8b06940d482ccaa87478474a543d86ce50f2a4ec2cd0b8652723c0c5490f01550642186e4844f089c19747e580f204220dfc133037d075e1ab837683ab075c0ea87e4aa7f0d84a05553d8aae0652a09c33706ae504a5ced283173954ee90390ecaa7314cc222553789de1b92a9ac55702ce0652a99c35906c231d2a64d4c925052b9e0f990fc86bf0d7c1b08ae69e474e941974f0f9e3a3c3c0f98f22aa6313e4255552f82023c02a96c55910c5548e2349522aa57086c146825aaa4703840835419aa4642fca0c8f2eaa47548c0f781f5214d1f462a487d0aa5301ac140415982b24b9aa93d3bf0eb6210ca0555259e66440c0f390c4aa473c440f48f1aaa4316542cd864aaa3f175c2d154f7827a53da9afc5d726be1a7aa8ec0c102fd546e1a28ddaaa330d14904470d84321c32a8bc16f210154560b682ce8017002c6555513879e3d2a8f3c36323cd520e14f82e6a75b01b49d64f61868a14aca414eff9dfe3d840808fd6aa23352ca87ce4903ee3962778ceff1de203f4796550d9c92388c0f58d4aa41f483c7924dbd9b7a35ac07d8d96aa173a2c76c81f31c3d259e4b38f94aa0f175c34f5437868a48243a89436aa070a8c35385d70d6d4bf62a383631d2a050497e54ed86c250ea163c2c7065d53a68888f2503e242d2a68c5fb040d392e1a28e4aa3cf086c140923b01ae18f48f39494a9370f2c2f451e7a3ce5122a44d4e50d0150f60b182e69c8b0db47225427893a45c2a0ac3770f424e9e41c940a8a4f149c21286d0a41f3c640f48f569c670384a444b43853e535c7194b2f8a66509a58bc7a325212b4e5a18c72848b0ce436741ab9bb651545c2400b80160cdc0d58357282a0ddc58b87a280175054a6790cb0692091410d800b03723b6c146831b04b24b7c140400b848a505486583490d8206ac597829f241e0b34280943d00150916a0a90cb035609140dc94d105a10916a0a90cb03562cbc19b8349053e0b3486586c106ae0ddc3d087a323d61d24a6293bf274e185c122800b065e0d9c56953a786920a7c167811f29352cbe19b835706ee1e8c3a493a7165e0bbc5a854d1826e047c19b835706ee53443d187490a4a3382a68c3572a052b4e6ed8ad2a9370d2436f85170301500e0dc82d0a74f0cdca635399866e4caa9c3c7a110720d5c0d84e33a41e1b1c3404b9f826e0b425cece371a112e6e2ed86a695230d1c169496781f63d02345c35705e2500a11cc7a1107206c62a486e2835706c411c8b9d152238cc5cf8335069202fc34587a312ce31d414f82cf059a2e6c0d5874d0ef608d4184837692cf) (ReplayFast.packedGroup 6 0x342c1bb8cd5a42e2b4a14ecbdf19aa040c655800b185a56a4199829d06ed38ce9d3874699c32b4c6704cd580163db46978be5186632c41a2815525221e8c3d387490e6a546c9048ad319e6047c685925519aa05cc03c8e32962f2c5caae546d868a51b2a43c1bb1f8302541054f6d9eda3f02a36c83d108a1eae5c787aaa50f0cf48a1928703ad502e19e8376a70f06941015321804600544b480cd01823e2a7e0c00b1f822f8c5d68bc3067a075caae9287971e1e8a7e0c00b2aba4c846164f6d80161bfc7e08d2f17ca30cc658833f25221e8c3a4882f171e4824876811f057e05547b64fc18dfe002c0aa928717c62eb45e1833d06ae0ddc3d18749105e2e3c7e05287801630b4ad492871a4e2e3c41e940aa643349c6558b17971e2c5a943c1550dfe349c655833d25221e8c3a4882f1f834824876811f057e3db686881f902e538ee29a86da88c710542348462936726cc69442c582520b124d9c64517bd1fae02080cc8aff20b43a3833d24120c2615b90ec8207040c5cc42af86ae08d617b837482072cfc081819883570ba41788c2e820726cc15782350356002c6558e3b0de230b494380bf0612099463787eb1ba6035c083810319a60f2c2bf47eb86f21e843c4813d0fd53d961bf93209deb0bdc6384e3b936632ac05f83411c760ddc3d1874902fa047c3d387350f4220e46378f6502e6055c77a4f6580f2026c669810a9deb34a474a8d189c770d441ab8c749367066411a800b195626cc3438e3b1859395e04d81729c7702fc1a089a91c750c261a087330e6a1d243bc87a702fa0ddc1bc82b9061138ee4d28d2505ee0de43d1874902fa047c0aa8dfd1ba60a94a528b51812a05ca4d9c341270e34a23c5d59b06ed0abe1578b3e8eeb08bc3a145f185621a0a157d583055e17c2324c3db0ba620a22f8ccab18de0d441a0800b09de3064a5c8e5689df31bc1748b50855f06642f881ab2b0602fc11a82af09de32ac3248c6e8aff02fc1a083511c761e8c3a4817d005e1e843c4829b0eea1fac09082e10342084402c80890e461c8438486530afe0772324c00b0c925304617464986a20ba471d8f830f421e243f5813d0f16374a157c1750a6e02fc360800b056232ac157855901aa218c32486470cfa168c0108013120e247c06582e91f050abe0058c6f055e564461942af86a20dac05f834100161af461682af03ae0ba41068f830f160a1c31e95368be3066411a836b02ea06ac29b9583017e1b042f884ef0ab2035413d864928da521c9428dd30d4649ac0b7858b0cba1b5c21f8515086a10bc2048cd30bfa3d9477a8f6d1f2e3e7402b8fc089df34a4655834103ae1e843d188390e92515427794388be308d40d585372b060ac42f880d50c92191c33e94468be334a405f83411956075c3d1874902fa26cc08f86b7095a47e42f8848b0d4d0ac629b82b08f174bac0c780490f1554de1ab87a10f4620e43a4953728a95666adc86e4ab07566406880bf2b0556ee65882f71a595666acc8198ab7318f414555b781aa09ecadac1551ba55666acc81aaab670bdc65555af86261b6aacccdfd0626552a215c529085508d611a8198855f02fc15742b18c521b5a157d5990f4638ec15782b0a403199433785849b8f17642d142359732002c616823517bd35f617b82e917c21a1c5da478b808205ca3bac0bf0e9256642799454846b1dd414995af04691dee00680f2846b083c05f834106de1e2c158874d0e921dec3d1823506ee0ae458e8dc71afa51b2158c0bf068251540be84f3056135f610782af2b6635f23c5c20f0682391c7c195990f161e8c1bb8b1d2b66374c09e8155240156ce975804b2b63010410055af86a632aa900c3712402310a3bac00b0eea30b2a9ac3672a691dd65ef80bf0676083cad495af28aa13ccacc8774ab5f56a43a487758f460ddc65542b185720ac43ba82349b8f40846e382af86760abaad4c35306c232c2a99d533176a0d745f2559986821d243bc873b02fa4dd61598234835706ac693532180d24c84739430d827a56a470b41ab973206ac9ba830d2b3156ae14195a986464b9a186d2830ea220dc343830cab3306ac941874715c6397c69441ab8356349aacbc65f2b2d4a1e17b82e918e12e3e1a2959896eb0a9497347e784f60a4a0d5d58d0a5606ac5ba8d2505ee1f9c9038379195506aeac695a92b560d1429586bb00160d340ba92870d860dbc6558c6f06a20de414d87a10f4648fc3a18749171e083490481ab0a660cbc08f84ad2b5b123424582aaab5732ac1748c6eab531a1c943c3451a524a1c65542af8e8e1d343a1877b055d0c36ad3958c855f0c341578234907f0d7441f8e94ab4f487469255a586c64e5aad0c5bf0399567e0d68b98ab3b05c42084309861208d2ac9cf8b0c764312a71c363135d53662df825ca7e7557c28592a885332cfc693829918dd1e363c687ea91e724f449c8c8f19361a0c1d3957085330a64005834d11e60cc4ac6800b2b1e0a6c35d822904ca14aca6c4c31808a05ca479c2990662002cac788f318622f8c6398caf06b20a6c1b887a10f124fca479c29900160d34198829511e5531e5e18be1278e50ce1b89249a40e4872479c52b0452002cac7924911e6310c9e383710f461d2441794c72412377c56986d1023e02dc62f86172ae2564c12e48f3a49214ac35d800b2b1e)) (q (ReplayFast.packedGroup 6 0x3ca161c0c12a45085e0cc800b185a085c693423f8a661b0cad692ef082e145210bcc330d760cf408a81030452002c11f81ab298e0c246ef9209016e02e405e8121061e0a6c1ac82c306ee1e843d187890e861e1441782e10342083410b86cd243a19cc33489ad03a90b0e14d833d126e24ec656866d243a20b441987890f0e1c5c17082e305861acc03292bf0fed0c3e638924918850c2619e87490ea21e8c41b8825243a32b211fc6bb067a002c64d820d0482087c11f83090e921d3c3d18c4305360c3c1a88bc286133db435d833d1bb6482408f88f3278e0ddc3d087a30e8620bc1844bc386b22f0a621cbb52522310a64dc67d06de1b0c0ba832f29760aaa619c00b185a045410a89ab8d0e1c0a10ac2d7022a061406a868702aa374c06b82151a4d09ce1ce847e842b18f410a866d2b66463210ac33d17c226b44d58cad06a64a4413987a10f461df43a48bd104e2377c9049089042a02f409080652649009e013832e98431b9c1054027804e086c72d80d50c8e197c2d182ab0fd206f400f8011019a0962601c61704b92fde3a687352a452f96a57898097c70d545e5d4fb06e9045608a8d2896d3198424882aa822b2cfc08a819883572da460181ab17ed2da65b481ab1de92da665682ed188524f6146836523cd082e14683652475059e1ab955a82bf3ccc7c5810122b5052e0608c18822b002c0a58103051a04541a5815f0626059c1058c6e82cf0dac14692e72476059c7af4247813617f2105d55d185a0bb4692415f8296040c146811506961bfc189820b0376057c123834b051a002caae8c2d05d232aa0afc28d127a0dac10d8e1725ce48eca90815f2949082e081814b022a0d2c37f820b020524f61b585970b3a192caac424780162fdc621928718e5082e146820b0bf6091a105c20b0136091e23f8cd322b50456081814b051a091c9138b690e020454317828d195d0456081814b04360a341b582810016040c0a5828d16d2086c1238259037606945e5893d294a04541b5828d186648ea123c14b06d6040c10d824716d20a3400587010dba1b6412b828125be11f4ac0804d009201ec825919f0db6473425185351841091e5b486fd02960dac0ba8103051a086c6588be319360a04a95800b051a24f40ba836b0dfa32c410d82470fd2032431394a517ca168c91d85d50405326e081814b051a0dac10d8281020606ec005814b051a2da437e817506d632c45f1893d294a48ec6198115823204540a58103051a1bf464d81fd02e5326e104809b08fe334c8c1912b213647148e6931f20952f8e1b5828d247648cc5e581bb01924d14a954bcb86d60a3491d8bcb18652da60a5836b02ea040c146821b16d21b04197922917c6489c12c81bb17960a04005817506d6086c360832f004e18ac3129229051a52945f28c9a97970dac146821b1c2e0a945e5923a97c70dac10d828d05022f8c0ba836b04361b04197828d001648ec91a82ab0022432c96f4c21857e30825f1c17506d61b04914821b065e0a3470b82a524762f8c5e5d52129492da6081814b051a002c5e5893d16d2040c0a5821b051a0dac14086ff0206052c10d828d04b2489c657821b02ea0dac0d281bb294a2f940de828d0c4e326e91d85db0b452da6081814b1796326a49ec909127a26d4490833d06ae2da417493d49937052c1b5817502060a3400586ff1962326c484893d136a24845b482e9296d32c6734922899371bfc0a58103051a326c657c47d2b02456a123c36b02ea4b7c23e9581002206ec76682472a55326e0a5836b02060a3410d8c9b0501329608c811502e5326e0a5810304360a34064836b02ea52945f2923b1866046408d811502960dac081828d2476176c353855702e6133404d93e298670dac0ba935524792f9636282a9065d2f2e1b5828d0436002c91d863d17ca2f2c91382590c1a06940de868097cb242449e89b50a920d5c5edd46d0dc92f2e146821b1c2e03b4075836b247605d45f192df0fd254845ed8bca97c706ecad84bdb8b2e16743254bcb80520a94a4440278b3e009c1554b45803e00440664b1d84b21fac100435f891612b20a5c14b1a510abe19982ae82972f7c0a5835f2a4e052c5714b17866e0dda57ec33d19c10a761b194f91059052e0a58afd163a2f6c5a2414b853a1c0458b4147829600140a34b17853a040c0058b1706961b745f18bad17ca2f845e18bcb067a4c5c1574be382062c5c1a586dd053a002cad48be3186632c4add8cf3067a4caa5f1c103162e56a41a586dd00162f8c6018c19191f0cdc9334be3ab520cf4a0a833d2b520d2c36e8e32962f0a740058b17175a2f945f08bc317c60cdc90e9207055d2c5e00595a9162e30cc6968cb12b7634bc19b9432962f2c5c5edd5a9274d2f4617b8b8f1a552c5e0058c03195a32bc19e921d1eda20b441a8c9b10721d3ca768ddb24123294647811f09120ec214ec10300160a74a998b17175a2f945da8bc3066e0ba41ba87a10f4620e43a48e95298a2b4c5ed8bd10a6631d4685d0cb17c531d6904811f23f12c5e14e95330206002ca608c75186632c419b82e906e21e8c3a48ddb19e6342c69786ff066e54cc1b887a30e9248244178b1721da0afc35b81fb21a1530614e953319564e9e19b9414a4270a6c17492129c67323c7198dda9edb2b4c9188e6e9a170cdc1a5862f2526) (q (ReplayFast.packedGroup 6 0x7bc0f5913a97ef2fdc65484dd1931326e0ab84cc98e701c4a414c718f3e158262fd20706f13156a348a6b09c22942621c07100d605ca619c339261a091239bcde306721cda601cc03193e136c6434c2185f60bbc55d4a8995122b141798ab29807138426e8c8097ef135c2678c9e97a30cd419c8a00973b4d5c91740198032003409d4afd9d32485caa347fb86ae1feca1d49a58a6a1b5a1acc17506b20652160c12905822b4a4b3c3450e9220bc6ef8d89016e300a162c6710589217617a8afc8fef3f843578ff686b3046419742e5866647ca08cc2e502310a664b38fe084e70d441394027804e066213ac071252e05a2013c02704ea0a641ac478580824b7a1acd1032286078c0f281ed218a21748ae42998f0a0dbc0ba802703c609d400587f70d861a14343958f05321b241a58b1d06b22e7487b89a5216d0a663c2868705311dee007877a8533009c0f18298973b2f445ce868297cb003c00680f097a31624a72959703992f0e43193b50a2909d613a819885f30bd417c8cac84eb009c0f187f70f0a0a54adb8274976b405481881e920192e7600a81cc84eb009c0f1800b05320d2c13a4b1d8c561b6257ec1ad216d091ea5280d88407080c1238200935b0aec15c902a934b07a40f3913b1e4e4d2c0b78171226e450483c902109760afc6134119823225a632f82aa92770d6ca0e49378a6a12a248fc14f16e920fe0a0883e8f0b34a40058c2d0fee1e1405e891e92434c040f04785804e1e140058cab1a4e247c1ab833306ee0bd42958f6d0f4634143a4882f2412377c3688109023e02dc30b957107520e9c0e690d0923f32ac67683570666499a479c1e91ea120ce1b093be8fef002c3fb8c2c904b567c59f41c7a88218ec2d981c72ae11fde3c282970016009c5cc81ad017e564a3f4c61127491e3614d82c48f0f09b4881478583c6009a38bc3390da11b762108cc08da7177c96146cd841e0cec39d423f867e1b4a08ac3630a9a53dc9734103866e483205ec34b0db9009e59f8199004e02f40818115047e002c61086cd03560a3438190cb08fa560489c46cd8de2349a11fc0270d921c0c0818115017a009c373958d13520a3435a948724da03ac1058cab00163db411f847d2b0203346378ced05d203047c7423f851a0db4aac8d050dce1a1c2ac8175051a49b4a1a86b501d608fca43926f29c200a2013c02703311ace6f9939689df0d2c36d4255a3da55a2013c103022a02f412a86c306da05d41ac80d50c8e0a340138dfd09de0c4c4da86dd2641009e0058103022a02f412a86c306da05d41ac80270696349a013c175051a0db410d86c3004d13be146821b1c2e37f434b80eb062606f43f48b1c86b348a41a589b085870d2c1974255ab1a040c08a80bd1eda15640ba828d0d8632bc5f289a50206045405e86c919560ce400580d504aa05d416183131bfa06ac0818115017a1b24655833904aa0de43d1882f2b4d095606a828d0d0e19f412a86cd06a2247c490938284ab0a3412a42c386da086c361832f0fd2197c9c14255837a17dc10140bd817a2cfa10ac0b7023e185c1d8814b8a16085a05ec0bd033104265ce9208817b563410a810302960d2c19881150e061a1c1618cab278e0ddc3d187a70d661cd41a5870321ee067c37386850d6a042489f8209227609542e8809b02e205bc9538f83204241e489b80b9017a04840328f14858704540a5821502060d2c38186870662092465593c706ee1e9c39a81098d6a081c03c809b02de374c06b8cd302110856ac68103022a052c10a8cab06960cc416193c70d990b0e343835922860d4c17b8be0842b002c616814b020609241a58331042a0b0c65593c706ee1e8c3a4882f0d66376c8ef8cf0858708540a5810304a2093c08a855906221bbc1a5833119560b0c9e383770f461d244178ad32b4e342410b8309882e036210ac10302960d2c10a42c38ab21bbc34393c701b2162420b8217293e11fc224937d001e00340798dd3027a09cc6398f6d18bd09ce174878c842f14cc22682730895052e0cc8cab066e085c08a8103001613bc161814b17590b0e19b82c3298a35f49e742c38e2e0cdc1a982c30de20ddc3d087a30e92376ca7f82f70612315414d8e470f0d0c2619b835306ee1e8c3a48ddb12d20c2457e42c386a61c5c19b86db0a6a2bf43a687490e6a1e8c1b882e90f0a0b0c62a4785866e0d4c3a487a306e20bdc3a687350d0e0b0c677471797be0d4c19b83770f461e143a48ddb19e113beac68cab066e085c08184ef278e1c5c5da82e92ad21e1468547178e2e32ac2778115042e040c8658337278e0ddc3d186b30fed1e1635d87848fef1e84723878518e60a6c3c3c6e7297d1e163d1882f0e921e846ef920921da568c6c4471782061b7465584ef278e0cdc10b86cd86ee1e8c8a186b385d22e3c63944ef822a040c27790cb135513be6558217022a040c34384ef17c20bdc8a144ef8d0e1b741a98359866e0ddc8a18bd10f45096612c860d061f170c31842c5867a0b1210bc21703310b161628ad286130dbc361817524520c3a10bc00b042e30b20a5c14b18322fdc6ed4217822a085c0818cab061213bc08190cb042d0c2619e83091afa0de43d1874921965312184c33d06de1b0c0ba922921960c246ed8afd12d20c3e29a86df0c4a18ac34b430986a652e2171c01f0032) (ReplayFast.packedGroup 6 0x1b7258cc68d16323d241ed9195078a423c16f911a814f029c2df81af05a21ad41f3849d2775029e0d785f70b7e0f3405386dd973e2cda053c5bf035e1b2c36e82ef014e2e7c63040a78d6a17d42df81af053e0b3405385bd0b7e4ef236ecb9f19391b2e36e86b50b7a17d43658ccb104b509c8c646dd8d6a17d42de8d4e8d9716fc5cf81af8d6a17d42df85bb0b7a17dc07b8081035e301458686cb0dba12bc08f82ef17f21a343438c29187220562a29439107a20363a495188dbb16f436594350bea06bc60786b50b7617dc8b883df079a0f9c8c4918322f620947a08da5183614cc22646cb8bee06bc5868c050d6a17d42de8c230d96509c61186dd181d1b2e2fa81af181e17dc5868c050d961b761778bf90d1a134461446cb8bea06bc66c8c0e835f1ad42fa85bf0b7616f42fb80f7010220545938c8505ea06bc6658675231906be17a918d286a125c17a8f1d1a1e1b2c36e90d1035e4c9c3da927b101a1aa4a3484e3108714fc4219438901b12bc08f880d0a7608ec8eb480d8d522032687c2f52311205635a85bf0b7a20547808d0e9e3b45c415d90d89e0312bc780817127693c0625783e702e251026a7c5d71e01343e2de86b50bea17dc2eb8b1f1a1e353c58c82e91e01353e35a85f50b7a175c3468d4f05763c0666a91709a9f16f42df90d9273a0f9c9a58f189a1f17dc58f85bd0d6a17d42df85bb01ee020466c82e916321a343438b3d16961514876922d287133662de8cd8902b1ad42fa85bf0b7616f42fb80f70102205458f8b370cea343c58c82e919b345bc1e683e719b1343e34684d11679205635a85f50b7e16ec2de85f701ee02042eb88151a1e327433a8d4f05d6311434684d1194d353e1e683e722f24e4c9ea4d0f8d6a16ec2de85f50b7e17dc07b8081102a175c17a8cd5879a0f9c66a4cd98bea175c8bc93931e7d33567a0939322f5205640a8c9d05ea45c2412c4271e82460c8bd8da51f29205633a916f09a20bd41758ca70d1a311207bce7d134a0d6c36c82b10dae14c407b8cab190a06b626d8c9c81ef20545938c0f19962e0466082f5025206b4061900d01ee3dd240ac815274a2cda40ac81505ea343c616481599aa0d4466c8815104a343e26d8c2299b3433c863849d1722394c6714825904a30b266accd518c2136c6374cd58d1a029ca438815185213546164815835a4f1c41240a786220c4c1e282e6810317dc2de85bb0b7e17d42d285d7196a2d2466c8cd5293a343c5cf8c3705ea029c63c868d14fa02049828f36814f2d2417a833319b20d4414d94a31e6e3cd479e8f131a9e0f7c0d68f1d1e7207441b893a90f421e8c78087430e9229f430580a70e72376c40a861ca9470f9c86381e72209527666c84d11a3e1a3463c82ef27aa020453e53d59e6a127479f4cd58bea16f42fb8cb519b22d249ea8d0f09a2347c3468c7906a20bbc0b89567066e30dc66a8370a91314b42545487a18e0f34864546da2460f3488d4f379e6a0f3479b46dd88ca54e41ef86dca76b4ed47a4546999b61a146685441a9d23c640f28f40a86b142c27e84a8a867153ca08541d8a5a12a49eec5030ae14f560b884aea78f136c5c853bfa5161cba9ded39d224607948bd53bb82e23d726cfcd9f09d1386629f8e18a76f14cc25453b5a1b207c48b841b7836e0e6a9d3c07b239a0aec8c1480d893a20329d2c4db167d4cd629793350ae14e7687283cd21b14d5e29691f885a70d1c0dc82d2a6ab54649ab818aa6570a7c9dc45f18de2269431185f0a64b1764982437386ae0dca3fdc33305ee1fea990c623276d08d61998234a63f0cf40c053178e3a0de27fac5292a39371602e8dc49b5307d46d44b1d80623fd21adc34b1639061e1ad8186a61f04bca70530d84464c3a69dc03b1a753de6018807a9a8314746a04139866e3de208bd49d027212a408b84ae97770d5c1a9835117754c061a08182a5df04dca5a4ab395663a5456452c389aa136c4be4f799ef2060a6f3c12d1bcd4afe06e94d4a52f1fc42b0528b802e00340654a8d88862a32943c1f503ce449230ac2250c2949b619b92a098e3142c27e84ac908731c44214e199c321582933c53f2871492618d8311059948ee29f8357254148261a3825b2986097a903c35720d904c62468130a3e712340b4481b8a3e206a8f3d3d3049611228aec337030544fe19c81d6a1fb170c31c502ba7a6112280ad28b0d49379e2488de68e4f1c9c0a24cc382ba520a65ec47508e632f426e8cc29fef435438582d09e7716fc1664f2f8b7a4df278bcc9701822932681cf1709ae13746814f179a46133c68a4f158a6e1112787c33728e93bd60d2820099530ebc00985a29907320c2708ca89c670a7c1b482e682630a840984df38b864fba6f3c2a1273936262c393dc9afb0d541bb4a09977e376c5044d2f829212a2077c00f001a03ba696c2d1059e0d1c0e54d2b868e4ef2685d4b122fd012602494a298431d2474c43ab8b820eaa546c5c127752a265448c21151a0bc45434d0980de011404e4cf385be4fb2678c35523dd334e0228a9c8abb1b0c14f855c996332c46708cd303d207d47874ce1996207dc0f68f0e99a73c4c0f790a8996332c466981e503e23c3a669d10b03ce3cea658d0cd216207ac78b4caf831e05ca656c1c51bcd326664c90f721fa07dc78d4c9999323cbc0f68f269933)))) (q (q (ReplayFast.packedGroup 6 0x2435a93cd09921aa4040804d1172078c095805b0106044416b868725564e040ed85d104ca19448dd4083805a04ac02d8ecf07964df49e980511b3e1c6c15d85b727821d943b3881f2622020c07d80ef04ca07742be937e81df0f6c45f8feb031e03ba088c0090d6a4f3426486a9009a22e40f1812b032610dc76785d7092e1d8c08f802d00b6067c1e58e890ee6367c15d85b727824fb43af876505b20b6c16f8793103e0c042ba86790d760ce42c1865906ee1e84088870501461d0a3b1c497005a1ad476788b903c6013435491f90e360af477c85730afa19e441087150ec53be6016805b03c64e840ee826507b6425c77c808301f642bc7f54ef9805a078c391881780fa1d8e9e08d9f03f63a2238dc3db208913261ed8f9a83270f2c23d412b87b6448a004c6b51d9e1aa4040804d11724f340f183cb0bae3be47928f4f1e661dcc6cf82bb0b6e00dc78e81b505ae0b6416d82df0ebe1d8c3b28f0d0ca61cb439f8793103e39cc180847b1ada0024133833727b5002621c8f59046610b420f82651ad635bc2328f0500123c1c028937d094e13240c98816801300dc250812b0aea0024948871b01893c7e65788169e3b4abc9554ecf9eba0f6c8de4e8987b64542743ce8707b60fb48d94e879eaa0f4c7a74d9f9e320f6c8724d4fa9d207ac0f28f188e571cac8d983df232934ee15c82bb20a533ce15d8cd989422c2245fd1bd224633cc84b47c38f86454245cc0810bae22fa45ac8b51e920f7c7aa48b587da0f9c8cf4825879a0f6c7a447c3879a452a395c3b507a63362274c4170895129645a88b905d222ca15acd8122a10a460f29102809b02042eb86b505220ad402684a51e8236048bd83d3230636948a144a58bae0fb4274404d856a0f2c14886b5231a02040f184a500a2014c0268047206e43447a08d3b07b61d9c8bd9311078a1cac78f9088894b078c1e585d70f863d041f683db230645ec9e58d8f27523e5439591891fc200b402b80830e4601f40d984a48f8707fc8a14433832e03d215ac6b5056a3d042198d4e8d7f0b5c32992aa88671ad414882b51e8236048bd8081231a100c74486a92222174c38842b585221ad42eb8d9f2112016415a8f95005a10cc04280070202078c274cecf230510ce35a8d9f211210cc8bd84bb1e3a1c8215ac6b50522367c844843322f612ec8c680810d5213a47448f35056913a627486b50522367c844843322f612ec02c85fb22223c043e18729104a43443fe914289d31ad414893cd230601346cf9089086645ec25d918d01021aa407f91431fc202ac88886bf1e0246243de87bf0b5e01f493d84e91d1217ec3fe92eb21a208a401881e7257110ce35a82910bae0fd4219872b279a460c07f82d51fc11cae03c8f95053204049d4918288671ad414880791b3e42241fa93472792107c02c80810bae10cc8c193cb1b1e4ea47ca91891fc200b405080850e461cac0628233094b43443b9914288671ad42eb80810522367c1fa8079268e4f242328f3726fa3a1c74584a508663cfc25344a5852202041fa86b500f2367c9a3937d0bae4f2479b84a50a663a1c7458f3d087e3cfe26293049e7b02042eb844b281a1da420b867f0dd93cde03c934726fa14cc753d1f926093a2624b84a126fa014481b4d9f85221ad46cf917b07ea0f126cfc6b522220a4435a85d71b3e1c8c390807d0ca64af47448f95279a460c22a84531fc2462c03890d322853a2635a91431e0212d414886b50bae3a240f18ecf230611542298fe1231609ec3288687215d3a2678084b5255639cc16b8265215e3f8422a845d2306462c1ff90eb0ee646240d990d09b3f01746cf9183279a3e540168ecf03c602226cfc05d08aa3f84038818f25b63e54016947c99ab07ec19d482580624b4a3fec24b02910a4635a829122850ad625d84e885231ad48b8918d1b3e3d0473587b90e5200cc66a829123060ad48448059011202140f181011f2a44440f390d10677092c9f842b58d6a0a448c19171231a367c7a08e6b0f721c5439487af0ca633544128081056a0f2420442b58bae0f148bd860100ba00cc2da8e8903c607ec04390d1222203fc75381b5255639cc19d82b508a64f92148c6b522e246346cf8f411cd61ee4394803319aa02042eb82910c02078c3fe911085231ad48b8918d1b3e3d0473587b524f6335441280810d520fe42fd917b09d23d0402e8e6b0f721ca43da927b0f5e194c25d90892222174c14890d11e6e3d040199009010a156c79e93f103960a64007934c9e7b092c14c818f03313cde20f84ed0ab611f2148c1e71d4e077411482909b3f335435a882522e2463404085d70d52450c6cf91831b4b10149ac4d9f9b4a16d46cf917b09d23cd63ec8f1da57a3c048884d9f83fe0ff441191890842367a780c5d325ad369625a934b22f612ec6a7c16f2111335635a91710bae0f2c66a4d0fa2f60f348b84cd9a33e0f348d94cd1a2e246ac86c908f22360b7c15d82fc999719e42be93a09853173c3834b3d8576467258cc07b2302205615f902e8dbb01bc93f46cba282127489a41af823e0d5c19c94a881ef52e48eb40a786ae1514a25913e810317dc2de85bb0b7e17d435a80f7010206bc168811f0d96029c5938c8505de312c346868719a2205466d40a78d6a16fc2de85f70bea06bc36580a721de4ed458c8b3d09a2) (ReplayFast.packedGroup 6 0x78c4008e8490630fa41ee8e6d1ce220962ef871a9043109c1cb481f8d8e1b0413447818d8e12ce3618d4884d30934aa940a98f1e07ec193832105ce0f0c0f186c50d8602a41348d611a8e34fc2e680db0bbe194c38d869f100a355435492b084d309a471a8de100b2177c38d8e2b1c7e12cc13542698bbe09a2135c3e921d109a602d83870d8e1b140d2871b0b46169413487810b9a016c36286c30d3e1aa448c85e91bd637dc13588068f0309a474b8723a5d23b52259c72304d7496c735426987e20f9c74b40a98f1e07ec193832105ce0f0c0f180a90e36205c78486c50d8612cc1348d611a8e355416f869f0b561aa40ef4269896609ac13444b38d8a1b0c6f88ded1bd619e4353869f096a1aa41dc932d28e109ae16f826b0966036c756426b8d8a1b0c3b7877125fe4c4498d84b50d4d09a636286c31c6a38bc715869f0b5600cc354882681530f0c3c781fb03c6171c0548e351a8e378471783dd1c7e1ab4067d3d1100902a62ed85c707863c243c781fb064e0c8417381e304d20b7c69f8df11bda37d41ee845d1b3609ac405931108a637bc0548deb00a6001c6ba80ab049610ec06740a987ba02a2134c5070a1a13340f185c72702194c402876f0f26161c0fd83c30d8e1b0436186a10d5220841348265051a18cc3c0881f1ac235942f2c5a70bc91e062e383c303c61e046b093311ac91e062c385c710521e0417e48218b8e0f0c0f18ead10421ab475b482187e23562134c1e30b8e4e0432988050ee24c443b7879325fe07ec1e1826904d5207e1e181e307ba0bf432c82ad0b651e06156802b039d09ae69f8df107ba1ab46fb42698d861a841348bb707961aa43618c7b0c8a17ac76942698d861a8435486c1103e09a46b38ed307ba4c6c17f8c4f014e3142134c6c304da09a41358781097631b240fc4bb17651e3e193832105ce0f0c0d282090b7e1e3a40bc8171aaa0f6c7474817879a0f9c6ac478f8d8e1b1428386c30bae4f7c35343c383f20f0c1e5878f27ea0f6472847c387b239c23c8c3d907ca3a3a3c7c1f903fa39621e1c1fd03f20f0c72c476382de37c21e1c3c303f21d8a3b9c16d1b9d1d8e71186531c92036c0b78de4878707e40fe81e3100a39641e18e488eb71774730471b8d8e1b140d283850b8a168a36ec5af093a10841c946798b96173471746599d5a3a5c1e88d608b0716ac2d48e9e8af34f4c23b93d6899347f46a6448194fa186c52f44378b9a17a2192c5cd169d0c162a68361244619143ad954084e30d4c1bb830504e10c7e1aa854125410c063618e4485b718140408a0e856b0d24a1041c98f461d24417883121d906de1789568825716e40db40a9806607dc6e140838cf220743ed4009809a1ad435483cb1172078c0048083015204ac0fe912b223644cc85a85b5093a51b401f93c126961d943b384b524f61edc273839b0ab6107c240412b8d6a0024054911b07ce3c92054c6a90d6a013445c800903c60f2c2eb80a92356452c0ff8773104a3d2486c919500620f149f682df211d02a635a88b900120f2c1f383cd01520f147a781ff0f8502a635a88b907ce04ac05481fd03f63cca095c6a90d6a013445c800901060f341f391bd239a1b747ae40a98d521ad402688b900120f340f1849d01524e7484b80ef8576064a054c6a90d6a013445c849d07ce078c05482bb03263c340ff908081531ad41e585d727263c62041c1e30796119445a872b03fa4d2c1e284b501060f7c8d590d919a2423c3c782df00ca02349ae93ec81070f7c88d40098d6a0024041912b07a6448c6c083ed1e49020e00488b903c60f2c02680810d6a020c743804703fa4df405493a7239a125c354819302de426a054c0090d6a020c74388b903fe0f4c15a4083801222e435a81c90152020c7658e1d07da07f46b540838d6a002404181c901520f2c1e2812b1172078c02680810bae1aa416d83ed00f606949e990d5092e064c15e904b260a0e1407742db8106360435a8009039202a41e583c502560e1445c81e3009a02042eb86a91e3206949e990d5092e064c15e8f07260a03be33f84c501de168a0c9c2df05fa1e3c0c986530af107268e683ed1b023d72054c04d0d6a00241e583c502560b7c45c81e301021aa415d85b701524df424b82fd03271e443c7881d0ca6332a095d09b07da36047864111864a0c7c17340ef882e129a054c02b27d9020e00483850796013404085d70d6a0c6436286c71dd63b342d183ed07a60694aa28d6f1d7a387c721934b078a0aec3468dfb05be23da004c385079602042eb86b5279a00249d480a901060c8418c86c506561b1c6df8ab70b4632a477381a50872098470f8e4305163b8c119826d119d020e054800907960f149e688b903c601342eb86b50d52020c7748df91c8203bc6b581ff00de0002077c2df005a4fb473387731c39020e1e58009010600241e585d7039102a69e686b51f024f3435a804d079600241e28f711b2e3e946cc88b903c61aa416f80830056014c9f68f7c810700dc04085d726fa0ebc21b842d094e3a9a01bc4c5281900269e688b90d6a00240ff8f8b001222e40ff86b52206002445c81fd03fe1ad404180372189020e00488b903fe1ad402681e30106459435493ed05be545a041c8b903fa07fc05440098d6a013445c93cd03c63b3c00484c9005a020c40b876c8107)) (q (ReplayFast.packedGroup 6 0x12b225bc4b700aa09a46b083db1d5912de02a826907e20f646ac43d587aa35741ee8ea883c3121c86a405584d201540f08ead0cb639420f0c64900da09a46f68e2f00d636c4003850706420c9c0f0819503da0b7c173845d93ca037c543405587b201520f0c2690f850156324806b00da015432c865b1c6a37c422e82651cf6174c16f81e10ede4bfc0b884b71ba1117636386c308ba176c326445d9b6a1174769465b8c9201ac1e5800706560c842df87ff05160a5232cc64900d6196472c85d51cc211746d346598c92007436386c5034a1c6c2d185bf079a3a5a324c007008a14861e5809c8997067c7b243c387860f7c1e68ea887873a3c1e98e9284d30f2c00382691a120f0a258c1df1cb1121e003851109fe33243fe844a84d30fc40ef8269104a3a5a22cc81f1c990f0e0d282691aaa171428383870f1d09a61f2800703be0f9c6b083cb1a11077e0d285bf05b1076e01980e2839f1aac95841138d563a7a054d247086d01c63909311257a202c78085eb096a1aa43504007878602a413481df08b2121c1048e35000e073c74b871b0bb63b4c28381db034a13fc3638511065a0e143698ead0d121a041e184b108ba36d4038811327c112c622e8db51ba200bc32482651e3d073e1e1838d0962073c40f8ed089630f2c1e28658839f3b542da81db06320c9c26594a10c2e3b541c6851109fe14340e7804f009637442588d8d089a0af42518427182d132e019805b03c6092c6c6842726ee0e5a0edc05b0786078c36286c30b0e171474b803303b63ab432c85d30a424e0416b86a7096a1eea0edce9700b6078c36386c50d860f1426583cb0d4e0b5c290938103b61744132864d1da514860199308800f02a436286c3000e1484265869c8a43121c0ef80070e3638d41e181e31d5a196436286c30d3a1a7c25a82d70a41001e22c81df090e38d402d83c3041202a40f186c30b8e16542ef85db1d5a3b4c32d86a105ae4e043b893110d4a36341ed80068d4b3b4c75686a508ba36d2352c04b034a01c4055802902c64b2232dc4b50f761174015802d1b6a363412592ea890f175c24346418d861bea30fcbef187a2ffc1768c86890f06942df82d908b202a41e186c70d8a1c6c2d184870d8a1b0c30f86b51d79121e24383d109fe143432086b50bf612a44aa849d1dd5190636286c30c3f1a740ae869e8a434bc4780448783c61b143618e2b0ba6121c34e869f096a0b5c40b92ab2652212a243c6b51d4911660ef83c31ac207ec6a5444f8d6a35ba16cc6c70d8a0e1c6e341df84d202a41e1844f03be351c6aa82d9079235621e7c04b04961a9216cc3c303c63b7c2d583cf00d20df42e6819f027a1ae43618807100a202c92d8653257a07749c083b904ca0b5c16c84b50a864cbc6b3845d08b2190469e936900e24d8482a84871a72027c01c871307320e5c2908e130f3a1c3c4a8865a83bf113c1e185e1041202a40f18a0f03be187c01985ab104d187e1ee85cb1c56187c1ee805d0b961b0c4028653257a07749c083b904ca0b5c25a932f1d3a11748578dae83bf283c22780a903c6069445c8e2b00b6077a30fd331103e3a6a0efce8f0d8a1b0c30f84cb0bbe0f142d286a707960b5c0ef48b9941e02a40f185ab07d222e492d88070bd20f2433c48b983c6283c1f485ab11724c444058437156d22e60f188b9156f39ac71f4a0f8d6209a245cc05b04d5187e3638511065a141c27f8e8f070e1b4a227c2690d620f0c2f08209089e22e40f1861f141e169c2d4881f1dc1283e01688268c3f0f0c2f082090c3e1c6c36085a70b523654770824b0886362230fc1e307861784104844f1172283c1ee805d0e36171c36086c303be10dc16b8807100a20244088653257a49ec0ee83b904ca12d42ed86a10d6e0a4c11481b9049a092c37f8d951b22364c2ad86090c8a13b430f86751871283e38d8a0f005a35e412585b30bb638f422e84531b4638c421d9014941f209c2d48e3e9173113c1e182690152351c03483c30e36171c0f183d90d62176c6b3845d0bd634f44028653257a4aac0ee93e90771113e2e2838507861b1c288832d0a0e13fc0d2844f0da63562227c3c30bc2082422788b5904a207c758444f904a113a3c7c4ff0d8e144419686d2889f078c1e185e104121c6c71785db1d6a113c402880b0ca64c447578db107e2001c6c3824b0156436a227c3f11d6509a605483c303c63544713878f1cda1c6c1348e710bb2082438d85dd1d02176473d807500a60e140d288b5100a202c32993111d5e36ac1f8844f1b96044c01480ab117122d638d85d91cf60fc4507426984d222d473d42698f1e39b438d85c70786354471380a903c617841348208941f3acc418426987ba1b1c36088bf1d6609a473f48bf87ba016c36188051016194c98881dd04ca1944740845d1b5601c49b088b9800e360a3c7c78f1ce222d473d83c31aa2078c6e248b583f639223c7ce27034a02a41e18d5100b61e3a418c81f1cfd1e3e1c381e30d8e1444362832d0a0e13fc36183c50996177c36983cb0d4e1a742d285f705ae1aa40ef8e7a81530f0c0f1878f03f602a46a88e271cf637a402d85cd106222d4736930710164c4413548b5878635440fd8e7b106217343638511065a141c27f81a5070a17143698e71019e141c0d2838509fe1b1c288832d0b8a1b4c73881fb1cf6) (q (ReplayFast.packedGroup 6 0x119425b80a500ae38fa052c05508ca12dc00385cd014a07b459840a5809e073c92d8807014a178a0e7c04f07261274742411780aa013c6b08d551ad21aac08b883b100e496c36e41179ac217346a340cf88222c8a054c16f0239015e27f850d095212746714055809602a402b8055019e3ab408b8d60819f001c2df81df1ab210149c881cf1d69015602b80a90096098c75685d7009639c42df80cf0d8e1b140d285a304d239442df804b1d1e001c02a92f51182109c6c34269809607ac717426380ae077c3b7805703be3a5c0ef804f1c6a016c39140578096015c1318e8f0f023a72131c057015209a419d80cf0096013c6ac8e2f0cf239c42ba86b11006098c3b98dec8aeb07b4717433b8d8e1b0c08b8d491acd09a602b804b04d23ad4019804b009e1b1c3618e2f0cf239c42ed93b30c990c960f7805b064909a602b87811d0207dc0278e811dca39ac3588f76814b1aac3588e8480af02a42e4833b00ae39346a580a51cc9015e054833b0b92033c134857524b618ec06785a7009e3a140fb85e710164c4474f85a7009e160c02780331a8a107c0fb826b00ae36541e78dba8c7702a406785c9067609a42ba925b0c12001c31d8e6b1cd918ee2d386c103ee2d2428684ff0952232c35c45758b92169c02788070bce3acc0fb8e2684d3033c2d3804f1aa209a440386b10bc509a66aa80cf0b4e013c00384ff0a1a496c40e85831a72092c31d82ad1ad21ac424e8575095209a232cceb31c450cee06785a70096013c00384ff0a1a045c7478e511ce21ac47d8880724b620742c18d87049618ec6978eb7055a12742ba82698726186c5c841cf808a18f402780070656141c1908a9d013a38bc6d8828b00da09b4505819501be2a6a08bc007022d033e02580cf1d62207c72840cf83be0cec36386c31a92001c067881f1d363b742e481171aca00cc1348e9b009e3b849939247039d09a640f80070cb2045e1fd8d08819f0e1c3638511065a141c27f81a51cba170c36940a9896e02a40678ec4815339dc0258ea903be3b0476486ab04d23a4c2d5804f022e39541258d8b1c6202a42c1426980963aa40ef8ec1096e001c3768ec51cee045c13446ed8d8e1b0487e42699d923a4c27f86c10a1a12a424e8b2d15ea186c59c411783da38c2067c6391ca9012e02580cf04d23b0408b8e3103da39da134c0cf096e16fc13485bf0d8e1b140d2951f0096033c762878f1d8e182438785b10b7e013c0038015273608a437692f51b16109c92c85828ddb012c376478f8d8e1754361864a80971b1c361879328e61e4c387878f0842108c06784b7000e1b0c1878ed11b22012c91992f48097012c3d7478f819e12dc1da804f0f1d1ebe19583210d860a04328479d88aa369a025cd7f1c46012c08b80cf076a001c0f78d4b00d6277a3c9c453019e1c3c25b87931da639842df830f1dba16c4027800725ea364c01c85830f5e1ee495e87290f3a51fc6b3479d800e0114ad08319064e38f42e98ec32a2a37d23c9c70f08a6033c25b830f1dba10841da804f0bc21e3e2038cc08ec7108c6bf470f819e12dc36386c10e1e3a5c2df8793019e3a4c3b1870f1d2e16fc0678e93096e1b1c36281a50baa168c3c78d85084a25ba3c7c0070e1e3a5c2df878e8c731b1c36085c3049a18e2387c70f022d1e4e3188e9a822f013c0038b27022e001c36386c5034a16fc2eb88cd0b451e3e97a8e4c8ec7114c74e46ed819e3952352c0071dc2236c6ca458380722082187c6c70d820c3a08bc0cf076a101a089c0070842108c6ea88db1ae5033e3c785cb0dda045c1da804f000e1b1427f86c10d8614340d284a90b06033c0898e9f0bd2201440492bd0f26195c6f58763094237340b6840d1aaa196c42582ad096a39b435282fd0b0e490a3b1ce9f0a1a13fc254804f000e0c641938b25081a05b46e687631cd9033e3c786ed1b8a172c027879d093a127c7428d691bae1ac40b692b1019e37da3cec50d09fe12a43768007166d1e3e3768117076a013c003850709fe143474b84a91daa1274592840d0f1e05b42668df109762cd23c7ce7b1daa0c641938dd10ec70b3c15e8b088ddb045c37687631ac21dbe73d81eb1c691d8e37687631aaa07bc71547638ec6172c3768d51014a3a123b1c6ed03ee1c4e0f68d468e1f39b40f68e2a8ddb045c02786ed1d2e3b543b18e7b0d5e16d425d924d02e23742376c6ed1d0a07b471f46ed8dda013c2e586570f82202c28683b50a0e04f426686ab0d8a0c84361832705ce1a9c2ed870f03da3a047248fb110611c3e715849d0e211bb60b78de103da37a235cc8c7240a2cda352c6530d8e1b1436188bd1656168c2ed8e2b1d3a1914739465b96522c9433a8b06889f113c6b246599cfe07dc6b2433b9da2207c72c41178cb6196419d85bf000e1b1c36284ff034a1a942f785a30dda008c00a95a1022e393403c8e652a1a2312352c5bf000e4d9a32dc5bf000e4d9c02a86590b7e001c36386c5034a17bc2d180150396092c43d896f0d6a03046cc46598676196402a847a8cb3001c03c804f2a1a2c9a324c64519b5113e40f8d4a86770cec202800705b50cee2df8007089e4d9a134c6c70d8218c202ac0070a2213fc40f833b0899013e02a82690796013c9e98816896f001c28884ff088e236c222404f8c9212dc003804f026e5682324c4ff0a1a) (ReplayFast.packedGroup 6 0x1fc43a4882f1bbe109c6d94459822614ac1bd444f822614ac22c84a3089d116619283850fe2098c22c44a38ac214ec29f89630d0a25da192c113022e14ac1c284a3064a1fc41bd8486896303049fd44a3930e044c29584a30a7a15843f88749105e546425090ec8947044c08b848688b30c944af444f8ac214e44b883870716158426b854112c6326c44b4117889e15bc2b58116889f0e148cf8e931d220e4a089c11312b10cb61ab837483bf026c2ff411388ca0cb422c81df0a5e113c7b681131301116622c896e890f166c2ca858d0b3e511a22cc46910f5113e439800b12110e4e2b3856d10c50cb61c9832d0226102e4cb83cf899e261a1cbc97d09ae262a1c9c465070a0e1c204832d03be13e40b7946286770d143a4882f0a4e377a196c46f08ce21a2192c74926765462187c557193509a69188db284c71d244179519094643b20f0c385071652220efc389070a517c223861703b702dc7b041cf893a127ca694117870a3a84752856510c5044e1c2838b276d033e1c3838507da0f6c8c74087880a1812038c4892a625042027d15303e644e2025c4030b7a1ffa024c55108fd001e025804900e2001c24b8086800f01c4024804b0e36033c0248071009e012c38d80070e96044c18c8327059e17842e385df1d521c446f78e5502da103c0f04113809201c4025871b1cee1ac4067c5d71d81029674586b11db101c6025871b0b8e001c0a4804f06560c6403893d327ae10041ff843b0872097c0528e7b1ac236340168e351052099414a40a5800e012c0a4807127ae4f4c20f840104521c6c02780a51aa2113c3898d690b5235442e386ad100e176c408937b1acd0296027804b0e3601c42bc93d307fe0fcc9eb843b0872001c05281f70d621b043618b47018b1bfc35b40a59d0a39c46c18e7f0d5600b42e385db1d02389c7d881ef117e52446f44087a7ae121c72a4049809201c600380c50095015e1a28d7080ab0fdc953404988ca012c9eb84870b8a0124962805500ad01260248071014a3942024c071009222d4025407180921194025871b000e0ed403881e11992021c2298edc810f1754207407180961c6c0388e590baa114c730407180aa352c2f08049000e013c361805d2a1e033c0388117010e00b408941178092001c08081139cba236c6bf40718e421afc03840cf88a638f202ac04b0bb61c6a024c0cf00aa352c06781131ca2001c02581490c2e0cac18c80cf04be1e74003804b0e96014c1c283270a1a06940244113800e012c1fb8d08809301ac05592db251a417c024811c819f012c232848727ae001c062c74b06320c9c9dc40a5904a012a02ac07908ca012c38d80a500aa12c4067840f0189033e2ea80579cc2114c7284055809611940f0871b0b8a0e1428384ff0d821b0c0d2805703be17542f780550df615c202bc0790d8e1444196850709fe015a052c07908ca178405280c58096013c00381e12a222c9a052c50700960e140d285c509fe1b1c288832d00f211942f080578da6103a02ac6c30d821be477384531d79012e02b8e4d00aa031402780a50096077c02b8e5903b6496c403865880af031402581df014a015402780571d2e38d401985b10842016c1cb87b90e52033c04381eb1cf5033e02581df014a015423284b701fe04046da83cf1b19015e06280a500aa119425b804f000e1b1c36185a700ae38ac0f78eb3064a20141328653019e10946c292f5079e161c6d78eaf0caa3a72067c04b03be029403c805508ca12dc0278007019d015e02a8057018b012c0ef80a500aa119425b804f018a044c74d8ed10066108c6c88ee11c7217340f7805b1cba0f3c6dc80ff010e4c4440586ad1cfd044e062805508ca12dc00388db0c721d8c22c40c5814a01e402581df00aa1194208804b03be029402a8465096e013c0038b23018a18e476881ef1c71031602581df2a1e0292025c05508ca12dc02580c502263ac2062c04b1d1e0314756805508ca029403c840b096e013c0038421164607dc73840c5814a012c747803300f2015423284b7009e1b1c36281a50b7e031475885b108420e5c3d98813022e08a49bd8eb50baa168c204894e822f16fc00386c70d8a06949cd80152a3d031602a8465096e0c3a052c04b014a077c72880a50096077c6ac8e6304523a3c2df805508ca12dc0278007034a18e497a8eb11b0e16c421085830f66204c36386c526f63ad42ea896f0b45029602a84650096001c0528d591d5a01140e78d8713be012c08b8eb1008a01ac0628db0839f073c022805508ca12dc003824b2afe277a062c05500963a3c21080070d8600e44ab80fd01421ecc39680c508ae08a4aaa8eb4839f012c72841178096015423284b7022718e472840a580aa119425b80a5022e044c6b286391a95044e08981cf0d8e12cc76e41cf870e015423284b70d8e1b140d285c30c721d6c2d1411380aa119425b81131d3618e472641138b92015402785ab039e178c403925b12ae1a9402785c900aa16ac0e785e3100e496c4a8849d072605c408941cf80aa119425b86ab061e3b8208bc0a500aa119425b8ed10c723962052c055009e045c0528e971daa1b743da873f02de05c46f88dd11cf60af49c540a5814a3a7c027800709fe14342548e2b1cda07b44018deb02da39b418c83271b9a0b3c15e8cd8814b015402bc4210b4e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x541a036cb03160a0bc458740439d16001c70f83cf07160e5c721804303fe3b642e686b107ca3a9407c8ee30a421792021ce43072e3a2c2838321064e010c035806d1b7e37ec173819505be1172021c397079e3a2c0038e1f06321b04193872f013a3664991802b00863a946ec82cb0b722dfc15c87671622278c06087b7039e0e6a1c5ce8b000e387c1c58e430aaa3b640ff82da8aab1554745440b8b0e1a721e7ce8b000e0f3c205950b1db2390c2aac0071c3e16b42e686b10bd21486403880500fa194c8ff80db1bb205b46fd440b802a0f3c74580071c3e1b1c362831909fe1b04193850d03fe390c0f288bb0bae168c79d85bd1dd612a432d43cf9d9a0f3c1ef8ea4879f3b341e781ff008e0f4c90d8ebc879f0fac76c4397800e387c745838b83ca390a1c4c46f06f50e1e1aa83370a3e52e40c14385a52247b44194325802a097c12d80ab24e1098e040860083bf00546bb800080e355f400ac0151352102c1e78325070e0e2c03888a709ae137444f889b0aaa1334290816b071101c600a89a908160f3c03883970a82250c28f8385023e475c3a487f10ac211941314071802a26a42a0840b079e250c1c3838b0d321554266813d23aa47ac3d087ef00e2077c23285630ac101c603880151352102c1e7894312b6195448946d385f60de22b1c0150a3e26a2205c5630f42250c3b9840a8ac700544d48943081612ce41c9266881722144a18325115e0d5400a89a90da61e0a192c70f096626fc4a1840b0ab60c94259856306ae0cdc1c4811f01ed158e2b189c88f07250c3c0c3370a3e12c623792a08817065c4d484b108151dce1ab8b16896f1c0405e432593520c9406a84b7079e14d4381432d866e0cb23b1c3690ddd1d6e7ec878722c51cfe29f80228e27483c0f381f52261157e2af871303ca2b9a1c2c385095d0e5e1cb84dd099e266a396c51f0ac11c8e1e891b28e3703047c246bf86c2191407087d086570cac35f4713a1ee07a489d470f802a26a237cc35d20d91bb68f0913e8d7f001c12d459ba87e31322cac11f016e05fa192c59b0b2a192c00a86bf064a26fa35fc6bf002a066423e8537096d1b4e29f8541115d1afe00a89a92a420f3c131c26303bf0e1c1c281de8b1b48640c641df881216542c68387070a077c20346b986aa2c5a12ac2e90666095491746ad8a3e1ab21e7c6850966265c4df8563079d0c7e199851b063d1ab619b831e87bb0f747a246a586a24a8a32cc35306ed195617883788c9b119c2b044b782ea12da31dc0e1103518e63a4945a8a4312cc45544b78d8654b2258c38707160c3a24dc20f01ce1e0a243c2f706f110f6380802687270a6c176893a87130e141c581178a6a12aa089c46324ca1d1a011c4730ac100760fe81cc802b21ec011811704c61014089802304c611dc2b7801d002a0e249228dbc87131b0424340158d82005496e848680470e240898531070a0e4c2238023002a12dc31780ca8727165408986c1022e16341c38385087a1bdc2fe85ff081207fc1c9801d002a4b74000443d822614c42cd858d087a13bc31a443d9ff2044a1e1c5310aa21bcc2b8411380e2044c4df4117870a0e1c13184070ad615bc206847700e2166c2c6801d00461fac1e186c1090e05d418b8b150002497431a8dc910a208a404d884d111252340ba83850182045c6d6843d1b390f0e1c2838704c6101c23b840d00461fac2598975110203042b78d971b32121a131c07112b1045e06f8896819f153c266407180e20f4c13181170c720e141e580cf0a42451a038c3cb00e2098c1c283871d1a3a3c1e1826300e20f2c2ca858d1b4218e2131c3cb0b2a16341c383cd07ca0f7c08b84b10935045e08b82628a4316542c6935880e3033c1e5801d002a0274290863b03c6033c1c38385022e19348ca83e502de05c48db9097208a07f424f939d28da01c415c8b7f05be1384947464d83c60e1c1c283cd02de05c4847903f078251b231dc387070a343a290c4d5096a045c2908563096626d2038c387070a260403889928c730e1c1c2863923220fac8c7463987b20f4c8cb45c78a9e15c22cfc5d127410f0e1e1847e8b070f6c1f883e7232115d62aa85148ad30f341ec8f46825700fc0954563870a0e2c49b4521a586264c2688980819f0f2c067847f070a0e1c40b80cf0a420f341ed8d53090d14e61f28f4c8a43033c1c28387102e14846ab84868a43033c1c28387102e5204243c3890716121a25bc52f28bd12ce089811706490f0e1c4838b0ac615a428a4117822e0e1c1c283c30966235c2b783cd1d710f0e08b8387070a0f0c2b783cd1d7912ce1c38389070a0e2c1c9872b090f15ac2b28514822f0e1c1c483850716045c232872b0ada159c1e188d70a2911668fe93c0864b0e141c3832508b2121c08984b107be033c1f5919103fe4512258c0cf070e0e148c783e5235a07fc8a644878226033c1c283d3079a0f648cb81ff228d033e0678387070a121a251c3e92a2511660898459002a0074290449b8c0246b222cc32502260e1c1c28459090f121c7a183d31e89121e1ef83cd1e9511661928113019f0f9c067426984d25462227c4b12a350c960898263879611fa0f0c49b0f31044e19281cf130e078424381130a560dec22c844f064a0e143f88749105e098ca8c8ddf1b66047c05b86172ae2261a22cc32508b2) (ReplayFast.packedGroup 6 0x32c46a80bf1ec513d641486f7034a13d431a83111c76226444882e905ea223c443868d113a1344449809b29a118d631a889105d20bd4447888703520b9c0b79423109918d6343888f05d2224227ac8290c6a1a1c27a4635906220a4a11884b034e18d440b854d06c620ec46a833d017e209c3a391eb1072525441980d72b3223ba41dc81706660ba446980bf29c6209e009883b02fa047c413481792920ba449442eb85d60bd448846358026212c37b81a905ce05ac0b78827109a004c01080cb034a0a5c31a8ce1102e230c0948f688c6b14c42ce85970b1e006c01086010dae03c431a84771de1213600d802101e22132425c0130352216444182e906aa153442b82e7027a05ac0c58827109521362ce8597034e3bd442f8292906320a437b83111c760d3c4268859135e20c2426c82906661bdc1888e3b069e212ca5c884c90a34e5c441484d90761a1c1b28ad3131e21ac41988f090971d548f587490f42502c418483b90620ba4569891690632b4c49844f589ea0ba449f48298dee20c4480819711f2223442a8355135e215471b9501105120c637b8013035238ec413831106620d2c08f88d1032e05ac44688550ac60b9c05f890311ee2e740be482991a202f447e48278dee14c44d284af0d6e12b46b193dc904b223406e88ea90431ad42ff481f99e20de240ec31105cd205e05f88b08f1b0ba43c648138bb2439a406c46b14a9120624089fc900f15a47a1480583ee42da143c2872ab2196a401c017001a03323e8d2b521aa2e7a3e1c29f25cd1eee1a98afc8f6b0d549ec92be8227044c6ed44f5988a0cdc3428c690dea154455c854706aa28dc9cb87550eb21d5c3da87490e321f5c63095010a5a315c2b8846508ee312c06f94df076e13c427a8181023e12f4712813d25011ed63428c69146e1bd42a887550e92540462b852f0ae211dc2688c4a8f673ff425d90248f5f0d5419b91e28447088c99043e3882a11a439a87c90e320414214846100f20e341f1479dab4a1d4e3a983888f271a5434785068f23478419647838a824afa375c339291d197e3a48c748c63047c40645638a62153c2b889a526ae501ca0880511b1d10de3a492112a3109e62eb865f0a0d094601388708483012c2ea81ff0b76369421b81ff0baa18347d7947b0baa183432585d50b76369430686310096158c12992bb04a2090413c81ff0f061b0c375832f24520a54283827b055219843c884fd016a1e3a3c8c6c30a2a10643c7c097012200a221bc60d0baa192c875836d0f1e3ebc2dd8793086e140636d85010f211e4e318863304a2094c95d8791a45217a221bc251052d09ae2d5805b03de09ac70884368f0f4f3ca2a47838baa4c4a3b8c60d0bba141a397c3391af91c3ea8c8e211bbd1576351855d0d3917c630780af0839005600a85f08d2f00546954683802a47a2123c015048d058e00a81628d03005482f4679802a4e0a32dc01529490c0600a83008caf0054a3c4649802a2d0a320c0150d2d17a600a86828bc300543404161802a05822d4c01524dd168e00a92d88a0f00542d14029802a00a2193c37f18510b360379010803b011400e417b808e0eb2021c17b0086141c19385a9059a0fc46b445a987e23542193c3f11a8d0b36003832706320b342f0820709fe0c841f88d4305760f646ac83c505ce34fc16f8b028a0f05ec2f080070086081c59384ff800e13fc32b8e0889ff001c0f981ed1bfd0f5e1749568808705ec00383d7008638246ff86b103da173427f85a902da377498c80da89ff001c7048dff03da1ac427f8ddd05be4cfa27fc0071c360c9c18c82cd0a22141c27f850d02da12b46e084a1181a0f641e28e0c808705bc9fa80428aab0a3404e404386420c9c173817b0cae0f5c02186c50a0e13fc36086c30a1a13342aa86fb0d521a9c2c385db0bd219043c845e98cf217a44028653257a196c3248e7101b637b232dc6491c5d195e0f981e91c4d192632b8def08a637d2320c04726e64df2031ca9d00c5179635a86048b5b30dc5ae861b183505ee0bd80430d6a1b0432080428b53001c2d48e091c360af46e045a9a58e0aec15f8dca8ac716ec31943d599be30547b68cce879f2b445518f6d159505ee021817b1ac20f541e78e35000e38540188e7b03e21b1419086c3064e0f142ef8df105ce0b7c34f86a927da3b521eac17b1c6a001c1038e7b1c2a35840f88321064e0f541e28df105ce2c4a1eac0430d861b042aa86c70d8648f41ea43cf8d821b0c2aa83ce82f7001c70a8e7b06320c9c0b8816f0596374401d82b90ac636340bd8df1000e385473d83210d821b0c19382e71c6a079416f8bfd17f62fb41ab8c330d5e4fb22b1ce7b000e385415c8df106421b043618327016e0b9c71a82df17fa2fec5f68ddf242e44fa2aac56f0dfd148641c953e88bb001c0f781f51bfd0f5e00385ad0b52386a1eacec11da6114c75643cf87aa3b046b083d71d590e5e3248bc687171b1436180a58bae1a72021c0071c3e3a2c0218d6f03e20e2c05283971db216b41e78ebd078a37ec1f880591232390a1e7c0071b52387a1cbc01507163a2c0038e1f0d8e1b1418c83270bae073c04080090b463bac16682bb11f5029635481cf01490e2e16b8e8b000e387c0218d6f03e20c841938e4305ce0f1475e92ab0ee24c4458e4043808639a20e7c6c50d86)) (q (ReplayFast.packedGroup 6 0xc6618c832a90ab189c9a74851800e350a424c0071c0507560cf81d4908f150ca73483f86a2484a084c33d021120a612691e68e1b16ec65646ad84461e4a34ec6f11c7518e6379929a85871b04161463181823d82139c36d065d069e14d883e82d30cdc1aa85410d5a0ddc07e91ee80430cdc09480f6803705a4360801b06960084a49922880430d3c00d834b034e069401082610c5e24fc647896a84cf0cdc07b402180360d2cac585370c5e1b7a00dc26702d20944237870d28b218c413383370a3e05a400d81a5004248ec474888101aa0d2446882731ba603cc13d88711162456c2af95732a4909ce09e815504e6234a133c70d0c6205a4a4986c11052211c914833106921a74378826706ee1e8c3a4884884cf06a41a88dfd04ce18e4469469d8c62074c34e8357109b0d444944849a8b6239234ec69d1051211e4148631069e0dbc34e482982d2165c2d0858f0b3a511a413c217023e31c2412c3570f011c360b488248d3b1a7429f87810e1912c619b84b0904b24e4386d45911a91a76a2c88e88c6305a40cc45858fe60e2222dc33d1bb50bae17588f905de23da16ec1a92a0905a60b4893e84cf20a449282e9121908be1ab835311e9066e2a886ee82d3065c318833706ee1e848f593971141028e28e86ea814319cc3348584804b0bbc1ba401386721b24417874902120ab40098f6d104e028c0cd81a5095e009482c816f031e3c4c7dd805b01f6099c423870c804b06943548597027a05cc166804d21920b7486683d90e21004e0668013004a241c434890c804b004c06680250d3a26c2012c85902d2137417b8337131a54ec1ab8351131e245c26b869912f1004e19b8825002626344878ad30e921e8c267899d08b60dd4174868d124d004e0098901066e009444681d311ee0d4407b8025111a074c47b83510a3e12846194025866e0d540e4837680270094009813b0141074e0d48dfc81433db40d481d3118602845c782e90eaa245c3468dfd12f2226426a91d52966254a050cf6d03a6230c19b81a9104e0284a3a9569113237f448b40a19eda212435d8337033606a40d287a10f461d2441791d71bbe22446d98125024219cc33482b7014237f4435891728b602e41a888df0e862144305828d03aa23c20e9c2f5104e074c9e791d683a70bd47b688490d760cdc0cd81a9034a0494090884d219e0adc1bc87a10f461d244178ddf1b6602846fe886b122e516c05c83510e86182c0e940a1a3d621240cd889906aa1504449818d0e86019413380a1045e4e8a426c2f5057e317c4484827834a42a49b7910e83a707440e9870c904b03344d889070d3b3db44bf445b86ae0d444e38699124d05a64e2890d1eda2622066c0cd02d2116c41389c50d3a2092413c0cd08b605a40cb884d104a209c34c888e909b0cdc48788a910fa0bdc5f1482985ee0bc447b48258a560cdc1bb8c330f4621643c3c7491111116e0b495450622330c0cb888f034a26ec101c33708b60dda066c19702d2033434681a5173e223c3429545068e080c4c688e710fa0b2e29291dc840706940d789c082d305a44dd82030595121619b93d884071214101852b11ca1e1c43b4485840626dc24283551099121619b87372a76260c414813709091a761aa81971149080e4db82f105f60bdc34e8825045223242cb858f034a0a4c10148258d3a209446788e111a2234c1a992911c66065c3d0813d111647ac9674825866e22b44818855032e20944b2888c8d3b1a7445388ab116622b61a395449157165c2c781a5051a080a453c8e111a2234c7198e2d027a222c1aa8547113f536c35c469d8a56242c49188771c5a4774318c355114112160d481a5270905a616589bb032e0334012801b0d0e05a44478337090a05cc08f94a8890b0694877445b8f4618c416842cb93821a7416580cd034a06be0d782d0859706940668b9f035226744e3898d0a8a0d5c2928485032e22a444f82cb06220d1c17388e7027a062c3aa874928aa21f2165c3570d7a033419b81a9034a0b2c08f81810e8e47ac41c8799031a116c372489f938e267497e8926913b271c49488e911060d44ab7928284571e843d187430e9208ac980469d8b2e168434e489b83d2351a44bc2e906724d0436748938a825372448c51d048922060ba8880911f0d541a8888e9113546408f935684db09b487d48878a7e1b92442c51d18652206361836f245118e61bc86390f4521ee3d4879f071121c62cb858f034a21c410148738f42551a438d3870d6a4e1c2fd8ef502e2069416881a5009a002447d8d3b21890a460d290c50522450a434c4dd1201216642c89c5121e19c44c6485990b22404335890c90c7430c88081e71e6107ae85b81eb214d217e85b8f2703ce43da42cc66d0cea2622414c90b136e19b44dd433f85d20de2066c829019a0cfc4a2887d032e22a41aa94fb281521464b394c8909b065c450433f9052065c450893f06aa0cfc42686f506ee1e848f58851292a037c43b484d86aa0cfc0d283770f4620c64178749067e20c2425c35106a623b241dc33f227e1e8c3a4882f10632e3c8ef4829819a2154487819711f253f4446482786aa0d5c45644f588ee15c2066c197114221dc0cb882909ea033431ac35506662f2a066c1970dee2164009801b004203c406f8635017a033449580c11ec518d642c80130042) (q (ReplayFast.packedGroup 6 0x113e2ef88bc87af4a740db437d917e0c2c1be836f11520dfc1c0928501ae21e41c1c46f0e3d0df61be88a9117626521bec44f070626f41be86f10d3a1a1c00a946f0662245449683d711fd0e0e454853d1152147c1c18381097a1e64183872f0fe21d2442d88c28e5f22a428f856108e621e225ec8a90a3e1d1c3f7885b0ac211cc43f444f9152147c1c183810d760d1434284bd12da113c29d87990a4f1d1c3f7882d1bbe149c2b0444f889e21ba25ec8a90a7a0d1435d88a90a3e0e0c1c0879910a61d1c3f7882d023e377c2b086d1016e119430b8b2e86fb1ea43cf87a30e921e843ea830b1152147c1be838306fe0e0446288c7137a1bc406a86850e5e14ec25e87990ac222ac436813d1d763a8c8ae81011ba6522c6b6472f86161bc434280d506de1b0c3548777115225ec49a8ad323ae2414427811f1cfa0d2429b82d10c1a14040e2872e918f1e84454851f07060e0446348c58f461d243d088a90a3e0e0c1c0868510b62314463c6bb0a7a1e62462c7a90f3e1e8c3a488a90a3e251c4cf833722ba475c29d84d5016e047c2b0895d08ca4fcc4b988c39bb621fa227c8a90a3e11cc22748c1859a05ca45fc7771385216e29a88a90a3e1bc434e89a506220cc40c0811f095e12b42e085030dde183424d430b861606623bbc8a90a3e0e0c1c087770fe222fc1c4885a917f22a41c183810eee1e8c3b9472f8e5e258245ed26b079201cc6e948bb899e261245cc6890cfe0692429c3830702214a45ac5350dae0bb631486230a0d0b1614d82ed058922ce31586de91631c0c0134195812a247c047802882c3155c0b08194915f1b9c36d48ad9ba621f403980b30b2e03ca436c86f099e21b2455c935099e24ca454c30b134d229e1b79284914b14f423048a38dfe009a44ad44908ae5252185c30b1281113e1be8381089d218620b81a490a7546429590d686170c2c42988610616214c0cb81031129214e0cb88a310a621e2441c25100520ea4255485388da214a440c3af10b1214e1aa885290cf177c16a485381be22a2427c9a1120a27dc4cc47cf862e18e227bd21d05ee317a185c1970616228a0edc39d288a50d430b81db2551117e17887368617117c42d84f708ca11dc496854b01be22a4185888289ef13dc452845f0786252a22fc4f706fe0e0445383c30de6119423b88ab01be219c2a5888110a6066c31c863d0696117c4278c210f9d22ae1aa88a986fe0e042a588410319229e4e188a5aaf621e2441c383070214a43cc87472a0225023cdc79b08511cbe74c88e289ef1cbc27b894089eb14bc27a472f8a96220a27bc52b07060e0435d854b09ee1c74397489d8aa21bd42b8488390fe251c19b93149103152c073837f0702119423087d30eba488a43ec557282121c607080df153d0b362ef82cc90af165c0ca484d8016291235fc46714c513c638984f10d7d212e34b883ba4ae116a418c3451a81205e31181a48f2714c436f478fa492520a3b8c28d1c2d0eae21c83aa8e7f0d5c19c851d06ea1abc9ff92668e270d84237864520d91ab61a992a08d2f146c39f4681a1961bfa33cc21b0515196e18d922a8c93175c6d28081010d058e2eb8da08027004c0b1464180261ab2305c0130f1d17a600987708bc3004c3c9432580260c92038c01300e10056009801485b3004c16c42478026091a2d4c0131785168600986808b3b004ca04459b802619e22cbc0130cb5163e00986488a0f004c320449b802617a2175c0130bc10a460098a4e82c3004c0b04251802616a20d2c0130a0d00a601480138522004c12881a50abe078c2cb858f10410b76322849a85230944009829081d3128401d80e885130ccc91d4251802621c4464422f81860a2474c41d3989a166c8e283e91ea906be6a7911121a2079c7a041a983ca44c2066d187222207a4868401b8e26483c85a81ef21e9004e009801b1375004e49f822f0ab6006c0d481a50332004c6fe80cd11020d3410183511245033637f81a5019a242c10181af109903360d2883b102e2272009c01b045e156c0cc80cd034a0a3400986ff03a622b448582eb106252da009c0cd051a08a4117855b03320daca49801b0b2e163c2d081a90d861a5c6fe890b0672156c0d282eb06f21e8c3d4879f10621c0c009835110ee215a117c59d0b2e163c2d088a5288d03de06f854b103d033600d80cd114a1bfc128893f137608bc19c83770f4220e4933822f06720ddc3d4879f10ee220a066c01b019a16742cb858f0b42511c14981991102006c1a3890b06620b7411488a70e0624fc28f884b06ee1ea43cf8013071221f2009c0f7024a048408f83770f461e8428f86bb014630cc15b82bd0e8604e43058012914f16742cb864f01a90b7616e88a580360336066893e91430d4c28f887b06ed148629087a090ef14741c4419b86da066a00dc01b10ed22661b582c2912706f4a95488f9bb633fa3b0c5370dbd058e07680eb0052058c5ba45b7821a017c38240318b6e00c458e82bb03e21d82074c10d01d1223604086b69117002435b488987ce4ba2435c3570a7e2f6a027c04f00f520fe94e95468c770ccc41f456988de18ea252c3db0ad1128e1f084a285d70bac25246dd87be1b722e3c52d0b8d09e60d4827890d314d48fc48598a5a501a2f8c3492655021e0ff8086886b14dc88e432b886a17c200ec5bf0039) (ReplayFast.packedGroup 6 0x187c1bc42c38696055c2ab868f0d2a0b5441384cd09f61b7a122c46f0ab6147c12289090a3e210c1ea424588fe1c0c0ab88a70d321a5406a890d0aae133427d886f0c9e4d243bd82450b124df48e942458ef609141d6872a801311bc2ad847f05862384342815710fa1a2400482d529e60e5a161c55b08fe11bc47f84db0d0a20c416181ac90631a0405e41ad835a24042788bbc89b7147c48a8685122214fc2b087f109b61d24417887f1942244c30b883091ff2464342846f122e02f416188fe9133086c44c491792321a14237855b05861a0447f42c382ae155c0ba821b06d64a1416189170d1a2da426649178d120b5247fc51f11fe245a48cc46f0ab611fc34286ff02ae24642ab89230cfe133434488cb09f6142c248844b0192215c44583969247055c491801900de05ca48cc51f0ab611fc2ab86850dfe055c48c836b250a03b449184cd0922215c49283d5124f14fc1c490652871249674380470e55248e34492749233156c37f846f0a3e0e5c47fc4db12320a2447f49218182324a094c45b263e04a4646491b992e116c6054919982e4fac5d543758a3e32f41ba891790862402469d2d111a50dd623a8908848b187c19b8bb106ea1e8c3a4882f122e0914a078ccd1cde304243fcc8d10fe328248bccc508b6304a489cc011942377c0848912922b32045ff8f6d1911244665189111815244e03d80b7205524467b68cba9217242c537490f874a1032486c0d527c6229a004c009238a0f941f8919f059a3d52470c6850dfe0a661a5829891a7234c53548d58e9220bc47088d514da2b4c514490b94563db454249099806138426d8c2505123452483c8a72a6a1a7a482c311063a097c13081bb0529240e0bb95488d031a1434048b3869622ca480cc8b17924fac66348ff99ce328c9f58bd891fb209c36f48c99192031c01448fb88ce297a47cc3330d5923de06c9349043e097a47ad1d10ac109ce361821b04e5235646a92d1048923c610382949187230c56e48ef81b21bba476c8ed180e32e433a8c9e91db4bdc604866b180123ae2398c9086ff0dfc50948e99472137451848e794c2137452e48e594720abc50c48e38c1605ca470ca43149639bc50d48df9506137453748d7949a2a145418de314dd23565138e6f14d5234e5408675144d23461919236919718b431381a49193232c01444a389ba2f9a1cbc651072e472a163c007058d0f76a2884a307ba463a2f7c5ef0bea069242bc36b10ad0a66464929281f70a6430f84751eaa3fcc07d8fa082cb059442a48cf891222e4466c3a7276d232e2d1933c919318ac31288b882a3056c0a848c7854a0b0a462c4890a66507a461c6750cd62ab20a8c151005122ee0398028909f0cf4359458d81be1632242ca71194e22ec5708355090a213a45fc9a50c460baa45ec34b1c7522ee0cb865691570d6c24d411381c2044a454d2570d2d207e178881e8caf195c68c46cd8ef20ccc1a9820f26ea1b3232bca71194e195c050851f14e20e243f887492a02432c67548918de213ba42dc3570a3e4772429c67d0b35209e315862503491ebe33b86548f531ebc727479f971e0cb23c1c33d0305008e3c191eb0fde150428d80228143028468f47398e921fc41c446e590064b6a2a4c61729e9051e1d484ae814302845388197194e0ce4570835510a502860a38ca70f5229c43cf8d1d06ae264419c82650d76002c89f8c270f421e8c2a488390e9220bc37286430c7e14ac8ee8ddf2a3243b405c82b701421ce43a1479f94e2002c61384f70f3e346c1a8868718cd1e7e538852b0016309c19c83770dd63db464788268b1f0d1ca1741478332051c65394930a3a1ea4538858f172e47741ab8d208b1f29c419c851d0b1e11bc3cf923b0712216c69187f109ee30ac1a394aa8b1f0ce428e8a7108de1e7c91d838910b61fc43fc858f0e3a30ac5c78378828f29c40a38657a8b22e5a0a3c6c30f520dac0c28ca729260994538846f0f3e0d4445488910e0603542ed844f0c8e195c0aa8dd304f6440c8a8908100ca174c49081468caf31ac92984f70cae2fd2448c46f0a3a1a1c29e838910621fc43fc86170e921c74986951906f2047c5c7889117e922a63d4847d18d205546e986870e0621bc06a47a98f523462413cce90f46340430b87491bbe546405b88268f53329c3cf835317b91e7e538833906ee1e7c3d4487990f219323cfc79f10ed2246a75849a90ff21e434b47d58e9252b23a9c7530f05086610c87d490f31fc43a4951a90df09ec8ad469d88d2037c34e486d88ee51120b3c54902cd216e1ab835118d90a9e36282a690a70ddc3d091eb109f4e5c57045b7868e480a185c30b0b6d028618580a08e1f0c2c38747e3861648020eac30b03a91c1618587048fab0c2c3f1470786161c1a384c30b0e111dde973816f04111cbe2a580df022508fe2918675047d1c7e297847711391a7690c94948abb101c2ef93aa897b1fc43fc8b8f262d0f5e05b8216870f4f0c2ae4359a9ca0d6417182aa870711bc278416982d20e1a117c617045d0e061ab833528290dfe2338645240d0df63d0882d06ea1abc4484115853e0452185c8a906fa135c1c0830b01ae0dfc437430b870222a41be84d7126a0cdc45f830b0a3e374c0aa886f12360f5c1c4438190f222fc18588a701ae0dfe454837f07020e0a1bec37d1371)))) (q (q (ReplayFast.packedGroup 6 0x6dc34a88b9094631520c1c1b70056060c2ad8009118a06640ab85572926194442a824718aa168c266848f09461a6c465869b0ca221546f3864d032231cc0e244a38a3e1a7c46f84a311d2210c17782f108ca27b404d80848c9b055c326809100ed168e0db855b001200ac46281830ca221541238c55292606642ef83bd038a232c1518693094623a417782f11db627b20e2cde7068e19340c8877b25ca168c0e293c30349193694288c901922412123c681111a22e20c1c55b001200ac0cc88c50d0a1a641b781571bce524c0db83470d1e1a544658c550306091c10f864d052a097c12d80c7058e238a326c1b905a2047c474835104cd060e0c18702805700ac2ad800905a60662251c8df0f22499a1bfc46714c902162ef85d7081d00ae251855b036e11f41bf88fb0ab6066400481571bce155c42b8133005606140db84b50c9a412c84d8c55021a0f2c04b8f5500b21c9c042464d8012156c0cc81571bce155c42b813306d64a141a3949304364f0c38187010c7e190e04b81728c7f193c27d8695104e341a1bfc4a30ab606dc28f80090c7e1904473864306fe237a321c8fb0ab606640ab8699299a23a2320c19902ae379c2ab94930e061c04a2988a70d1e1a5441385b78ef64b7c3bd83471a0e13ec26683bd25ca168c16385b68c7f128c0db8c5489e30c6c92482cf27ae5672251c55b001206640ab8de70aae128c25bd4cf10ad128e34281b70a3e297c1bf8a7e81731b9c05c4247914e0354171877b048d1186a35837581364fd2187c6250c5617820dbc55b033206dc00482d3826e4ad40ab88c110f906de2ad81b703310ade1ab8351157d06de237851f07121fcc39a81b7048a00220dbc30f066e147c1c487f90e3a19643f887492a02156c0db8701179a02f42518374836f0c3c19b851f07121fe438e87f10e92475c08f915d016e5404004855b0d320b4c0db862f0cb20ddc1a88bb915221b4c0dc8afa836f0adc0db8c56861f147c1c487f90e3a0cdc3468685061d0dd65eb8bd90e7e2f52187cbbb06ed0b4e1a3870301aa1a5447b937105a60a5215bc659179d09161b58de702ae4a142cb80d702661f940b941838a6e341a094c66b186502e642a85e0801302e4523855b033200240c18489017204a429a9551048a1fc43a491d7023e51840ab830f07ee05ca122c53d0a3e193452f41298252060c24480b90a3e002412283750fde1fc43fc92650e921c748eb833f10ce047c06b9561061e0ed41cb82b714c50e5e29e841508ce11821bac53d0c9a29f415bc3332aa2298417b866d112e54ec51783570d322992122c1290012060c05c851f0d1a09143f887f90e3a0cfc39542458a7a1934aa88a5e830702e40c1946684331d245698a68830702e40948a6915a61d243d1833f0d1a28da094ca250173002405c848906ea091429e851f067a0e243f787f110721d24417845b263e060c08f95610252248490e8c950a6a12b2094c68d0d0a30fc9fe891a81730dd412280b90a3e0e243f88749105e2b4c0948c9f243a432c65040b9848a0dd423782290a3e0cf41c487ef0fe21d24417931f15a604a40c1892f01721a1486582c3194213c436786690ce60adc10c868d1881086635e835d0df21d0c31f864304310a6606b829910f90dd61228c0483c3147c29e8ddb018210547fa830703c21fb2122c46f04890cb62cd8640848b0914004851f07121fbc3f887f910721d2438e950123ae047c196956106ea0e5c243926719f90e5e28f83890ff21c7412287ef10721fc43a49501065a00248eb811f2ac20dd419f8699090e31621bacc1d0caa2fc434c8374865b147c1c487f10e9254043fc871d048a156c1cb8ad30cbe0cb425b8ce7055e3392196c74915a620bc28f879f065a487468b479f8e922b4c689879f1a29197e28f83890ff21c7419f87f10e922b4c34c848718c50e5e1228c3509ba308a196c53f1c0a0aba14cc3b51149091623782450012147c196829907121fc43fc87490e3a1a34a808ad3067e432c629432d8a3e0e243f887f90e921c74a8091d7067e047c1cb95610d1a316c5c78685065a31721cbc51f07121fc43a487f90e3a0cfc569868505121a3463242458a3e0e243f887492a0209148658c1a848b147c1c487f10e92475c08f95010fde20e40048685048a1224aaf8375a4ce307a122c51f07121fc43a487f90e3a0cdc1ba923b04890dd689f8c388013156c004851f072e28fc50d846b0a7a15843f8874915a6290c98f811f105e0cf41ba8a4b0212197c29984af08f2435403d4397801220341cb46db88d628721cbc55b217a00241cb86db13a613844ec46db906200241cb855b10de0d2c62a84890a6a193c45387010db521be28f853d0ac21fc43fc88d50e3a122419f864f10cf229ca9a88e5147920c60048a24872f002428f8a2510620dd429e85610fe21fe43a4871d15a60cfc1cb48318a3e14f42b087f10ff21c7419f868d0e5728ec3428b8f065a28f21cbc68d14610dd62448535069621a494990cb255900262ad800903310b0e6518ad31815091661d8ad31a2d00262ad847f08de00240ab824510fa12249fa85df0c9e229c48392850e02162c1b58f550bfa0e5c1f891c4848b0024601855b001209141618701017a1cac1ba836b0c9e4a12395c34b09f61b6a327c1570aae219c26642c38012091416188a689b7) (ReplayFast.packedGroup 6 0x1e849328885014616bc35d826722ba047c01a822f13f628c41078619017609bc3a1810f03a908be0ab848910fa0ec425783b508c24d940a48397051e157c4f341139502044c50081c989ae19ca089c35315fa099c53184d709c2137408f848514b2558453641078a760ce428f855b06ee4a843d184d709aa29cc52b833b256e298205ec8d70e2604dc24483b114c900960e4822f017a009450290cb06ce0d6c28f8a0d0306285c3918e18804b072411780bd144a0d9c1ad83370ce628dc53f8e95108a133c38e8a69004a04dca0189ea817b08bc0e480bd175e432c1b3835b020e147c5dd8e1917d502f633984750a760cdc1c18c390de2035405e863d0226306a23ac67321960d9c1ad847527d633e223ac33727d61964aa18c56845f11d45098475039228941a4835313fa083c30386f12a9639f41178a5e8c0f0cdc53f954704ce1af43d0811f234a1d0a23ac1c9114211d42428b5328b61d243f8853b0a3e47742b084cf06ae041c5e9801517d511d628f86850d1a2d4c5dd91dc840721ec32c41c983922ebc509820306ce19cc5f48bb706a20ce428e853b191e4a840518bcd09aa133c2328617178e51145e9420394262fa45a9851d23ba0d5c1a88beb0d0e2eda0e4c1c90ce6080c5128353186e4a8c051846508ea11cc30b84cf181e306ca228c22840707241a9878114fa22e43438a370c0e06e4101460786720d1c14a89eb0c0e1e8c01248b9868e0024339855b0dfe22bc2678a68915f4ee499595029157076c52d4781839219cc1a9853b0f0120361a9846f254507264508a2511422f441a98a7d06ee147405184810a7a4a840e4880d256e29a2452ca6f1d2a28c2450c33711410d6e1b7835a912f0e2451e4873a0520af48af47758a561aec43980570eea04e2441c533110507be0f78fb690c3112494a83a710c1201e1a6832e8057225c0158806912f0f7c1f583ed1e8d22467a883d91e9521fe02883ae90df0c7419182e6903b0c4c40e42a5854a04bca0d432d89122334347832c8d9b0ac445f449b8e924c040be84f30d99088e29b88af0446141a17cc6f105620be433e859b0446069217cc5910935068e17c81a3185d13e637884f885f30be417b8b408d130d2c36f4647825a04cc01444f9912213e4a2686470d111cfe244873e83470bec58541a18342068c3a141c3838600a231cc3490c71219e29684ac804b0d4c01242af8cee0aba418c52922b920562b7917c900f465c1f38f508feb086c1b288c68fe7160c40347ed88221764204470f821a1c3a3f2c66d05ee56523eac10714191c5e28e87168f8f088401447a59d322dba395c3031bb5140674c89fa86b70d1c36186f11cfa0d6c312850081b3558c06c44b384421caa1b3c29f06ce05d41a394e509651e7e1918315059d165674c89f483c306e40f0859505a112cea6b82ea86fb0ce41ab84b306f90a6614c8dd28f230d441aa8ab48ee32994a2c8b8c8e7f14d43d289a4866b0cd419989f28e570d9496a4527868a146c2934727874612ba391c473142511ae322846b20d91c4e54287f5140509b68ab826d1fad1be674c89fc8d9f11cc1bf40c38182030c50141a98352181234fc46f10190b2623788fa858f0b2416346898de222aa340c34711a1158e37b8562856f0d5415b4673801212121a0c21b0ee108ae1a0822a8a031bc4280467186aa53720e4c34503910a1e1b582868cd3119c648465f9d322df230ac3532a8d106e20d861487d30cf45af426b87d209aa326c15100e613320e9c1d30ae9181e417860681cf039c50a464193c227c418289ca8c7f011c1d94607a82e1f522dbc2bd09422fca070c0e101be2a822d1c2bb1029164e0698eab0c2e34d22c2c67115bd15d63618574822f122408b44f18b76536225bc48f087d05862c58606803f123c34f4011803e004417181608947128c24e849f02e24122251d19d02e2128481c41a98d12098a066c0cd035207b40f990b485a701ec16981f303ca4492169d17d03d244220d4c1a921e904ae0958a9e84c317ec9ad42478a1e074a122c58b0b2618020f0c1b9294e48520e9c50d16d20cba095c38315d9041e2398bcc80570fc41f28f448013156c0cc800905a600ac083812a835b074c7aa919f0bfa1764391412b9966137464e41078056291c0f0841f035a041c00482ad0452156c0cc836b1bce0c3c94281c3026632bc04b804708fe11bc8cf904b00f6127c09541e1835a00ac004855b0a3e23ac0cc8261048906b62ad81ad0d0a194442a8246835b00ac523802b0d0a078465b41078056291c08381ac861f155c0ab8856835b156c00486ff0d8206b494c855706d6482c0ab84b6820f1a140d6855b0e060024865851f005623ac361836d2416086c1a3855b0332229c18780d70b2e48240e1828d23b602dc08382618e6a16120f0c46f0a3e14fc2b087ef0fe21d243e38713178207845df41c58a6a4e7a0dbc0df01c22a620d6c02b148e156c0d687032196156c0d680090c82156c00487010332229c38187010d1e18fa0d6c0090ab6379c0cc81570aae524c1a3867f0d0a0b4c37f90cb035a11f434486b5104e13c42db9284835b00ac004855b0d0a1bfc86588eb03320b4c0d6419189f64b320c1c35106a6281a015c55b0332060c1b5800904360d1c0ab8de70aae215c0e1802b0192330ca4993c304c2232c3168627118a)) (q (ReplayFast.packedGroup 6 0x27cc29c856106ae14fc35e83370a32099c1bb84990f421e6441c81c48a730d5c41f44e18a3200c423c87490f461fc4259833f112d12ce0188a2b28b22d8223ccad3145638dc5b0428988de0a2223ac87b067d118674a91e1067d00c61568031022506363d087a30e9247ac35d818d03420c221d8c74928b628da1cbcb7b13ea546c5b8438785921cb21a4c35115790cee1648560859f0cdc150c2b706ed0a1e23282c904f3076c34f41c18ab6121426b8a72825b0a7c0ac80450c8d031626784d71a1902f679d8602808b05e425940318ab606641b58031008a031407580ed0c8e0b443cf80bd1cc61adc373828303f20a5a05ec045006202f4062c36b1ba605ac3cf847529de214c1454045806201142ad9337008a03140ab84e1012a14e2062c031008a4eb40758647018a38b404a85a10b2e124c35182d10f3e07e472d40c5806201149d680eb0c8e0a849298077a7de0b42022c031018a011403b80bd1ba605340a9812d1ba605ac1a492532ac607048fb8153029a0dac0ba85a10b3a08841c341c1869209e4167412d86920dac14b8568818b156c018804500ee494c05e8dd302d60314096870301aa166c32e81bf0f3e0ec463885a101a202d2096c1e3017a374c0b581530ab6011403b925306d606fc168879f0b421c0c06a8e07025a07ec140412d8ab604b49be869f08fe47148cf91b31b8a3d52096c40d081e4f5c21d8460818b00c405e8dd302d60dac3cf8474817b03ac0768647195d011614f815502b2374c65780eb0c8d00c61508045017a156c0188171012a138406286a0806301140f180310ab606fc270812d0382527ca0687d108f23fdc16491b3239a467c7aa805d111104b602281bf025901de0ab833b09c101163318045017a00c406881c10c6e01da096c4e10d4101de2ad82c908fa0a5c8e4815f090100c603b80bd0ab604b40188171018b0b4473180c48063198c24286a90ab62e0ca4f888b0d6e0134a06905b0d3e11fc8e591cd1eaa46cc2e784cf0e2200c484d807b031e07ec142412d8cc604b4022c17105a201141cb412d8cc614f41cb94a705a204b482d8297050d0e5e1cb81ca8a7b04cc2d7836b195e11d614b82808383156c05e86fe826311fc22340778c8602f42ad81bf09c2121429e859529e204dc92a8b9f0262070428f807708ea1a7c2b040778b42032c0148857011e01dc28293050b221862270cde7061d11d623080b70a3e1fc43a484e108e9190e32192ef0b29190e1b58157250a379c1878539826605cc3218cd305a114061ce955f27e6140c945945d02de025c42b40bd817a0a8614f815525cd02f615081bf0692140406880bd0ab6140429c82a108fa197c0df8663090a198426a84cf14a1198604d924f072e0eca32fc46f0a02034415081bf0cc612141a484cf0cbe02f6a788e0b026e4ee4098885718e20c8c05e465f8a76147c2b087ef0fe220e43a486611d2a197ca808ce68a0314e415081bf0cc612141a487610cf61404356846508a21a7c04d85fb081e0f240b9811f099e28c4521835d04cd1ab6280851f054206fc1a487610cf6198c242853b0ac21fbc41c84cf1149140615081bf06921d84280867ba9e2382c95a813110ae110c23085a08a03198c24284cf017702ec64e42a18cc60a8433d82c925de147c242853b0ac21fc43a484cf0a02297233dc46f05424bbc3318485099e14ec28f85610fde1fc43fc88390e921c743308e95167638a432f42a186d619ec14b82a126a603ac07685970c8e0b440228cae8cc7155c0ab8de710ae04cc61882d08cbf197c64b466198a654046204595890a156c6818bf709ae133c1ab851f14e647745c945838b2a290229cc6a10aae055c6f3885702662d4414b855b0e0214e416493ae8a73156c38083492a9512963f98583094a14e2098c1310b2d186631982168c0f426c25d91b28be713eca1245af86460c54ac24569850215a419195848ad31f1c1404093812601da2a4c5f30bf20692288c7490a3e11d2270c7f10e921fbc41c851f28aa377c5b68e95174d11d66ef93011401007e00f84cc88c3088499e445194fe51645d243978b16161c353437d8612062a1b3d45917210d0e0048a4b068627d21adc7a518fd0d6639187d4867704cc0b94339899e19ca184c05f0e1e0602089d299004b044c0128bc48227044c0128c0485571984155428f88e6306a113c6c302ea4e5410f83588227044c0128227148e0a3c24284d706120d6c6594309851e121429d846f0a3e15843f88e4b1969044e0128112851f0024089ca470ad22dda06cc5590d8605d406a811301b109be6ef8db3016e1522117cc8309ae13546434227804a32dc1c18a46843b02143534131831e04c2107c511044d07561a388ae838b1144443411386123bfa087c5370c5e341a05ec0b50b41028e10e933c804b00940518a12804b028c01280bd0ce6135c5f341078476540205ed45916a5028e0518025186a228428f80bd039227ca05ec3370a7a0d4c3dd82672542287c08f84d709ba1b6c24295611441028e45080a3004a29ec26e80bd038a29a205ec4850a76147c2ad84d709aa29cc52b8337256e474435640bb9722216c68840a3804a22840898353014619cc00481068147044c19c851f06a60ddc44287a3105e29ec1be81290cc6135c2428157017a374c34c80d706720d4c1bb87a30e92) (q (ReplayFast.packedGroup 6 0x1042ad818f0ac2181c3f887f90e061c7434384d5021104660758251195d045e020855b114e121429d8dd302d6055406c851f01a202ec23e82c90ac21fc43fc871d09aa04240a383a502a504263a4803102120d6c19f83b116c503ee06c80d10082156436180bb02ea14d408c80fb022e0e940a680eb0b2e063c152848d0a2a104c20e95630592060c28f837a83071fbc9328298829b15640a68dd302a716841108c710169045e05d80410232045c0a984890c9d054e02080bb01b203ec08c811701da03ac1288153008e165c1d7891f24a5054e657811781b20b242ad847d01a2010401888a7266e374c242815509c2562426a861e81f703642ad804108fa02ec29a80fb028e03ac0768251022e12ac11a945c828f229c1908dd281f702ec07d80eb01da094425740fb808203642ad847d0592046401888a7266e374c2428155089e14ec1c387f10ff21d2438e80fa82331bc406a867d111a166a084ca1d28b62d5a07dd253035a136c1ad40d98176010406c8479114d0366084846f023203ec02084850176156c149844f028e1c0c06c915102aa12ec84041478526156c01880bb008200941a6836f0d8605d4343814702a6374c171877b25d625a4107832f0fd2085a0a9c16b24a9051e2ad847f229a12ec8ac913920fa0af40b59026823300c407d804101760d341b785590d8604640a3414d825e05ac42b40fb8176010400a8485006207040e2839d01f6374c171877b25d6053417694f524a2233420b8506829b00541b786c302ea03640c1833481f70e7422780150a661564361817502aa054c0a6956324a603ec285816f0b52175c20641c589ae07120e0c0410ab202ec0e081479ba603ac0768251028d08d6246860a8383010422780bb002a14cc2ac86c302ea156c0aa8153029a558c92980fb0a1616a42eb81c1073a103499b80eb0c15070602086c30ab205d405d8533002a0554929956302a6053407d850b0b520dbc2eb848b0b3600c42ad847f031e05ac0b782850b3a0a5c1d482070aee095c78a4183a76e1b54a7a41098212070405d846504f229f2084c51f090a14ec0848025008215843fc871d148e060c3438234866b558c4b48f22821307040848484828f14cc25684af091a0ea442b410980620d341f4851f0a7601041b786c30176156c08c8dd301d603b412885610fe21fe43a4882f0a221c7405b81810212495423f4109806228940208dd301da02ec07582510ab215dc2d983a900f6215c08482b9054a292cab48c78823305d40a98119065e088412881470b41070602080bb0ab600540e084650d3e0e74227855d08124cdc04b809b25d64d9c31484488643054c0b7945c861f05ac09a812f10ad070605d8041002a147c242853b038215843fc871d061e009411a8a46861f374c07680eb04a2005492a84e083830104242844f0176005428f853b02aa558c929830f004a15843fc871d03810c3e0a68153002a14cc1b785590d8605d40c7816f01f6142c2d484e10bae243c2ce41ad835a058c1ee41c1838208d624382348383135c524418380620cd40c192a081f714cc28a84191105010607d845103820104237851f0a7e158442187f10e92515c1cb404181f6070401883e908a2010435f866906ae499c41e883908ce27e450f8b8f0afe1dd2020c0fb008212140e084510a3e210c1a18a40838302ec0208485091203ec018855b0a6a21a423e82c9095204d409785b3061e01ec012829322b20aec89c40fb817601041c081750062156c242855702ae122426684b30dfa070423c953d2a6a0c8477f9551276e4fd4220842d01f511e624495510c9d070605d8041090a11e425984510ab6070223cc4890aae055c266836b250a193c03980eb08f112ce244855702ae05d43609551276e193c21f953d06221d821c0c48504cf14cc0ba855702ae122426688cf0d8e105c707413190761582061c56109aa1194455404180820b2429d80c30a3e515c2b087f10e9204c41339501170d099e0188b7110962d52098c4b308b61dc2061c041059214ec28f85610fe21d242c1833722ba48ec0618a64808314ec0208451104a51645bb4041808229fc5098a47070227f2020c0bb0a7614f42b48155054a147c25a8a7f148e0d5c936826708ca1a7c08f8500801f14cc007800d026a0ea444181730a16010404b81308b2b177c8734569946e51645b5453d8a7614f42b4846f0a3e515c2b087f90e3a0cfc5bb45698a7a11442308a468a7b147c01884b306ba386429cc46f1449138626b84d514ad12c683e84bb229911e6128955e86cf1bc406a93950c1a26920e2c4d519ad070632882930dfe458c3228a128177071405d8b73038a02eca2c8a428177071405d8031038229a428f945916b60e243fc871d067e1a645b341c1838a11e41b381c088f3071405d868714d22e4428f91dd06a231820e2c0bb038a11e426e8685149251645bc4235942a0d4c30a823513fd11e60e280bb114e1464342847909621ce456944b181ae11bc40d84b088f311e456987490f460cfc1bc82f70d3228e223cc03108f112c60188b5c88f3137451340bb804202ec53480218a32008423c8ad30e921fc41c48a4688f300c450d945916a907162678484804307140108519006211e43a487f10712133c242868d11bd0716270802186ae00841ab853f0a3212c429f85190062) (ReplayFast.packedGroup 6 0xa24534410981b20d2c08480ed8a6a4a4c459862505d5030e13c84d701b2009406190cb06ae147c29f91d124d9030e13c84d701b2432c076402584f20094267853b022e0cf428f802301b204ac0a6811b022614d4256811f0302030c11d40258a760614012411784f2045c29d84cf09aa147c06c812b018615843f887492196055428f931f023e05cc3c180b7004603640a7821b067a03140de8ddb19ce331c04b860b18e2165c05a412b818a2bb208bc1850a82009606c811702d2432c0124117a196045a08cc28d04c1044e0628d1081bb037c51840c3818a11bc53f40bb818a2b0455990650d2d00960628a4d13ba0dfc18f8a64804709e401180dd018614ec05d802501b2432c0898357023211bc28f82a517d1046605d8a12818702ec0618a1281bb02ec06e411381762f12061c51f0a7e02ec011802506b215843f8874905820aaa05dc0bb0706030a05dc0c30176008c01280c30226008c01280c30232051c06c41198a3e14fc095833a81770d8408c851f0c8a02ec8368a3f08ca19a40ed812c828f432c53e412d81b2432c525412b86660d8494f411981b219cc2678a4281870364339812b00460094096811906a6203406c86730a76147436482ad018a242c0c780c2823304b401181190049045e0628116825b04ac06c812d028e008c012851f0666080a0a3c0c521962a12096c0d9018a432c65d412b8046009415680c50a3e0364339853b025604b447c847319f104b6339853b0a3e04b2095c0c501b219cc29d8023004a045e52680c51e2e325c28f80210f05044e322886a80470314011812b13ae008e0a380230226045c111822717d214743ce4227a1960362111c11701b9070e1118436822f09bc0894011818a344419c80108227284c18281bc8047045c01180dd179a212c08940dd818a2faa011c0dd1e16008c0628cf8822f297c08b8541037a397c29341bd818a29fa08bca13022e29f453d8a4714be03641a5829914e2150428d812d25fa133c53492930c4a28dc31582ea825b0314515837f11f1045e14c8116818b1b0c113836d018a00c49058347043604b20baca37188a540462b412da53205d42ac93c3299e165c42b816b29d6166c1454045868e0114096829f1f7a05640e140c581b203143398287186e08bc29c81bd0d4a2fe20dec227018a19cc29d8287186e14745128879183608bc0b48aab0a7215843f8882f0e2e185c98687491bbe02dc3fc871d0ab6085cada868704f630d412e85070da606f4586428781b20a1c11382f9018a19cc26b8c34850f08bc0628299090a14ec60d8a250a3611cc083422f818a3012113c113018b0364339853b25320314156855b045e0ccc113851f0d0e0b8c26782a710f20c8414385610fe2063c3a4882f06a24c7c3c186d1042a315a190cc6110ee0d440c742a781b219cc267851f0a7629a451b8351054d0b8e53e847518f10aa60c78876854f0a1c152c18f0ac108be94c822f02330cf428f80d90ce614ec2ad8109148e04c429988770fe21d2441784370f060464368410981b20424339422f855a031406c8cb5044f0dbc3788687069613e433e82268447142c1eb41318a3a291c43c8c90818b0364152833302620314154834b086a08bc28f83890ff21c7419f865918ee088c5f342a5855232ca062c0c52532036415480ed06660a64242851f026214d415287f10ff21d2438e833f045e19641bc82f52a0231645e782a7166503b614c84850a76147c52480ed1925031606c80c50ce50a9e14682a6858354045e642a78436396c1a5836f02ea0a9c47e42ab867a2822154c4d704f10a6600480d883930d541a441318392036400484850a7604c4117851d08de12f42b0422f81b2002414c84848263072406c8009090a133c26b853b0a3a327c5248879192621dc3f88749026208ba0e4c0d9001212140e48a810a3e0e243f8874915a6116c6898cfb0262135466e42a58a76135c47a429989ae29ea13cc67301b1089e2ac822684df147c3a94257aa9a525c624423594d20b1451b421793560352107ccb5193a3db460241c5993a133c65341c1a5fa30fa0d6c3472771063e19e87f10f561fe20c1c33d0581055e20f86ce82a7162c2f0414f82ee1fd20a6c1751131052e0898bac8237046c15540a3818e028a0a3c2ad022504a6291812882634c7c08f92548163076c1ce84650ac21fc43a4882f0161046605b86170295045e26b8a70816309bc21b402188e608ea008c021002213745d040218022008434284cf172d0046a2c8a6928b25194a2c8519002200c44eb8541144a133c538868514fe02c45694109899e327207dd1bf232e109c7ce40f3829e0a92076c47302610366008929881631d1c3a480b1252d02ee1b0846a816347ac41c8894808321cc89e401181da01041b785590d8602ec0ba803101b2229c0ab869909121334008877b00e622b44b480f30aea02c429a880681b30364164848501f6036406880ed0082156c23e8637052645547c284810212035c060881b170d042699b8ef081f703b406c804101760b24068855b08fa0d9c1498f8509ae4762076c11701f60364020855b08fa0b2407686850e0603543f3915a81db0364164855b08fa045c07680bb01d6094407d804106de121422781090232026c3058297261e0aa419182830e4e166a08cc0ed0231042629d80d90a3e))))) (q (q (q (ReplayFast.packedGroup 6 0x9e47b687e514d229ec0c28a7f0d0e28dc19f82550f461e1c05041df8a8e0df20eac67706ed06160c28a4683774ea41e28dd2835711dc0a3418f832e06f2076c1bd01da065c54940ed96ee0d5419b8b970a8e06f44fe81ab16d61a1c0c78ba5052e0a4c0768365030a04645d185310dee06ec3a391eb0316071609e95af05cd06ee0de86f71bb62b4c0dd41ab866e06f491781410eaa1d643ab87490e321f5c6ed8b8725fa2e9438f8b8101be211a0c7c9fd16ee0d540de8687174a063c5d182b50dee04640d587550e922b4c22d81bb97221b345c341ab8a8e4ccc419818b01ae0c345a9418f96ee061633b913e81db03b45b586870f522e92076c1bd056a2e8c1aa8547245e05048f593550f42047c89f94ef022e2e92069c5872a9d0316358820a818703b406140a796422c147b68b1a800300040ef8329062e034c30b825b0efd00c60bb85090a1e05e4326802880130614018810f0012052c0628337031e03046ed874d0e6a1a6405395b501ae52f20c7c25905ee07120a5c00b04f1029e242810f00620614062818f004e0d542a387b502960ddc3d091eb2666062c06b813d014d00260048198831f080c17b81d4801300c40c295b501ae05540878009031e0bb46fe83130ec1063e01881850176063c10b81bb018a08146f1863d053e20b441b92e70efa1c741388288801300c40c28155001202ec71980c4801300c40c28155021e0da42f880c50012009c37381ab0a0e10d418982e6835703cc0aa82ed2642106c191943d005209445a84031835600c40d5828f05d606aa0c2c18503560984175c00b03750986130818503560a3e178800b051d0616a4c82a70189052e0c282f702950986153826085c7100c023937c85931ac415242c187ca1eb4925823a82330b0408c8aaa858330141aa833723e228920d1c4890a621b042a787cf134a1cfc28a860f0bc1002600481a2855700244d942a98012228a153c0090879009e0048026835700240d542a580121ec214cc00924c50a3e0048a348513002450842878012268a13cc00914e909be0048d2684c300245224259801233ba11dc00909c908be00484e6844f002427542238012138a105c00909d908160048a668407002455441d580122b920e8c00915c507160048c18838300245c241bd80122e620ddc00914ed063e0048a78831b00245ef418580122f820c0c00919d905d60048d0482d30024637415f801234920acc0091a5104660048197185901c6038811903d2421c25d917482af07cc0f690b2829b44bc87981e52309046688384bb20cd01c680790c880d701ac9f3401382b2082c146815706264b9c009811926d613c4038815d1ebd004e146815908f6082c0c0814d02ea13c41d785d50bfa1ad412e81fd06821a340098687043648540508199283a057c0c284d102d106164ea893d14dd06060ac820b051a055c189877682eb082c0ac828d037609749a285bb1f8105a61e7893d07a905660ac8313068237f43724159851a082c1a0821b0156200c5a292df0fd60c940dd93450b7608120abc21b04b2489a0a7c72b272d05362dd9344828f14c437b857082631b1436381a4825704ac2fd85f5022e04c44f586870dea28dc0e88295220504c608b8a12825b02fc0608af2825717d408b84330bea045c2fd82950dea3f640cb8870822f214ca27411380122cfa087c0091955042639b83550a560cdc787818d0ce1041e373841b0bc103b60768aa70cd62aba076c66d0b09036689d913507ca002489d913520421eb424f925e818b00245118a4505ee29da061c8c315dd02ee00488b081630d949a98158814f0d94437869125960a2a044c29710b9002e004800a80630024426402387960222010c3330023151c3da400984f2004400480a7002200241ab8279066e030c00880bb004200c4011929906d602c463c810f18ae22a40ba40bb80120cdc008835704f202ec061d1e31d2902ee010802325320dac0588a3680130084018800904f203142ad80bb0d921bfc26b81c503aa32ca05dccb5148e147c00880210062008c94c836b016209e429d810f11d615843f787f110721d2474a81748023008413c8031001203142ad80bb0d921bfc26b801103aa34c205dc0c51a6602ec28f802104f214ec01880c5021e030c67c8157020d030e01080c50062043c05d80c306a20cdc28f82790a760dfc95040c38042008c94c836b0162031463d40bb818a32da058c15529050096360814f00890086058802104f200940538c048163008405d8c3704f214ec06c851f0042432c147856101621fc205dc021144902c63a480d90042432c60295011835009601080c51871008601280210186036400480ed021202ec13c84d5038a02c464241098a3e249c65a40ed84f213542678a7d14d202c452a40c3804a008406182790a7604c41ab818f070d030e53e884b19ed008613c84d5018a0084061801119b602c6299851f04f214ec05840c3804a03146994021867a147c13c853b004a031401081bd10f233e2010c0c519fe2a14010888e81770d5c15440258186009405d80d904f2118486580ed1096315a076c461146d02ee01280c3067a147c29f802301b209e400481c50a6a432c05d814d023612b408f8181059208ea05dc0ed1096070405d40ed945a4bf44e840c3804a03641a580c3021203b413c84cf0a3e) (ReplayFast.packedGroup 6 0x15c05d4009804e008400781690de2043c0048351273200440758139001e05a401380210de2057c0058119058a05d4087800906a24e64008811306f21e8c3a487a10f120ccc14d86c9050e08a405f8089052e0a4c10c817d04260844092812102aa08b431d866f0cca187440787050e0e0764170415583c60664196844f22ee132c8864139801e05a401380210de2057c0058119058a05d4087800906a24e64008811306f21e8c3bc874906661b2436186170daa18bc14c8293017e0db410c817d046e083408f82bf24aa3e4c74192f3065e046c3e641138042003c0b4810f06a2028402b80bb00121b24005811906660cfc3d193990e921de400881130c2e0a6405f914102fa0afc11b41138142008402b80bb0016043c0048119001e05a41a89399002214dc0af82c502ea0cfc3d187490f420ccc14d8e47227a1d0c34481bd017e08b40be90b7023e16cc25740578016009c378826f001e05a4087835102320a6c174833f247e015c3d1852b273205d430b8139002214cc0e14021801e05a40ac80210cae028474a88450e3a003c0b4810f00160cfc08c402182b2028408980211e160742010c00f02d205641ae810f054e002c08c82e9067e4e643d180210e92099c569817482270284089818d01ae037ca7981d08227044c0ac80a10016043c007816902320ccc174816682270994155400f801e0662075d0cb0379003e007818d02960464050810f06660d4c32c93eb0f4600843a48ad302ea03ac137852b0dd6377c10a951881d7052c08c800f031a028408783330cb21e8c04481bd27d6432c010408986660952007c00f0ab21a6432b81550d0e374c0af80eb09a605d41878089032a05ca044c00f0d32195c0a581190d0e057c2698175014202ec08781130da61e8c3a4845b0042432c0de81c70111003e0ac814b02320cf4087835729720284154810f04b205540a58119067a2b4c22d8175004203cc299800f2196063c42b80bf0a0648440be42598296046419e8159031a043c290865884ab02fc24d4235a26e12ec83c422b8b16102a10fc01115ee186c5a4421986a20cfc174829b02721e842798742842f080c44042058ba24e32101c85900a24d5a0fac49f058107be314881683cf011c9a341e18e160eb4023817283ab17fc3f68604838b07147818fcf03ce3f0a0e2c1c51dfa07a477d41c583ea07ba0d3caff1515068e03d928711e63c820c5c18b07da0fac1e98f4c831722441f883db2359061688781e90299060e1889508830314c44594109a2da45fc2118f90804b152c44f4013a8561d841d640118142060464881a719d600440098c57032e062c56a4013830202840d38ceb002232440c18181034604640c282ef16620d4415a8cf70a5648bc2a381410eaa4d543a4811f28aa500c5c34011992233d40128cf9002206040d18119032e2b5431c83550a8e042467b4011804a33e40c081a302320cdc17882fb18ae2cc40cb8ad50c720d5467b852b23ba00445c38013179900960d18119066e0d5c2a2943b108a0dcc38e82f105f6551c32c8c5716622e1c5e680250025069e05081811922069c67a81c519f2060c0d18119066e1ebc2a68c570f6a057414f92e71799071667a818119220cdc34c8c5706a20bc40cb8bcb15a9069e05081a70d0a33e20d3c181034604640c2868d18ae0bbc5988351056a33dc29591dd170e065c56a83851cbe2f343a3828d03c1068e1568c91004304640c080a1038a33ac0ea819715aa0d541018cf5030a0bd4598802119c62b4c3a391eb29964ccc5e680d703460d040d34021840a00845e642058302068c37b88bd034d080e0e28ceb0302065c56a854706aa02843fd87e519f233dca1883c3170e119405f858c83ab315c1748184838b06040c181c519ea0bdc31a80a0838b0614174868d18ad069e5c38337030202fc0688185032e0bd456a8b3103021bdc298868719f206140d387550e9205f415e82b90d6e3e240fd8f7a834f0d940e2957683471a1c67c835719ee14ac8ee8185170e0bd40098b3083170cdc3438cf906c607520c2cc9103020cdc0cb8ad506aa0dc43d091eb0302065c56a94970141060e0cb8ad48253154418e821b043e23ba08ac6f71c75028605089d7032e09e2050c0a1148e045453f8129055e29ea094c279040629f437b820314fa045453f86bd148e0d540508279025228dc17481a714e206142b18a690306508c4fe418385d20a6c0c1852504560cfa0c2c20314fa028408a8a7f025228dc52382e9034e29c42a68355027a05ac0c5886904321d52094c20314fa045453f812914d222f43668a5f2af21be2094c279040629f4298811514fe0284569874723d655dc09e84ef13fa04a450995af25cd04a608a82dd14fd045608a8a71030a04545388a4706aa028413c87e514fa1bcc34c81a30469045613c8a4706aa028408a8a7b0fca0bdc1c984d314fa28dc53486f3286227f445a8e5314bd0456050868704aa28da050ca47014229fc1028a7b0f5e28dc08c8115025102865238279023218e40508a7c840b046413c82b514fa080e0508a4682530c1450940a1868a0d541bb87a11072028453f854d0dc502861aa834501420ddc3d187490f4247ac2958875040629c42a3922f12ca062c51b83090d0e04a453d4203868a0ddc3d182790f0e29a409481858d0a29ea050c3550d92)) (q (ReplayFast.packedGroup 6 0xca61948892867b17e419dc289014104e609c8b70867321fc2538587066b0a7c00b927486671bdc4d2432f9eb246e412a91a6832b46fc12c91ae82d301ec7bc803f1e8904e609c8b88821304240ca8168853f16241d3841c83330a7c27d852d017a066214fcfcd03c307848cf826f1e9107860ea81251ea902f6327953480b30574004868d0a5e14b40f0869b0ad60cbc01580bd001214b40ae856b0a5e07841978058817b057414f8cc30f1e0c440fd80bc865f00240ae82ee865b05d42b782bf857e096c7a78237236d0b1612d823f1e510b06162829905810ca61888740863f420425d915086274fdc0aa430f8f920552184c2b920910c167f384bb1f650bfe7a4823f1e9d0bf67ab82991e910b961728fed04ae3fa2172c21504b23f9a15fcf5704b23d3a154c0df1515088e7cb82991f3907ae9ab91f310cd056625086af24ed050e163813a827f14b4244941102b2145202ed3430fc1016602c826f03aa3ca202ccf2d024a451a019c0331e5a096c8a6403384ae09bc795402f833a174403086090eda4d0c3f192a4805b47f403040238dce3522001c31f005e415c85b800305be429a001c1eb1e2242dc02e90bf03ee08dc017905700b2000c01187210ca6036c853400383d63c4485b805d217e08dc017905700b2000c01680331ee642e408084bb21760fcc03d813f018a125c54690c10b4e015c853413f80b208dc08084b903ee1f643f0808d0e521e540a1947705fe0bf407f82e482031d14113405d83d63c4402e810105b607ac78883f521720704861410183d60802017c1eb1e2201740f58f11044642e4092802f217e0fe403d807500660afc7b98101060a0aa409f430583d63c4402d90a6857f07ac78882232172049401790bf07f201ec05080ff065d0aa6392927b044e12d4a2e4223805e42fc0f58f11044607ac788802f217e0fd402ec05d2175088e12d93c5217500be0f58f11100a0aa4405802f04450aa60f58f11053608da017c1eb1e2200bc1894223a622429c0f58f11046e016c01141eb857e07ac1fb90bb080642fc2e58305216e1ac411387d9257a0aa20f5c2bf044607ac1fe830883d742ec18782bf02da42ec85c830500f605bc82b8ec30f7e49ec0f542a9860a0afc1538069214d07ae0f5849f0475088e85c8305057e088c7b982a921760ca4199832d0f7d0cce0b6807b1d86415c22a832fa7623ee2194d0b905520c3c85d42a9857e0ff485f817120160b2485b4223a1720afc182803902da01ec2118223093e07aa111c2a90445082e10582a9a4960aa2182c16d096a0afc7e390bb07fa0fdc2ae416d857e10141fd8401217e42ec85c90b70592402c19482bf080a42fc85b86b1080242e41fd90bb0b960b24805816d20ae089c0338304865b49ec1134329897605b482b42bfa7ea42ec15f825708fe01ea15fd3f52176096485f823f21722534108825700f610b44248e01064a0afc24243258a9e3bfa15fc2bf1f7d0c8602383af0b0e4e4a15fc4b5057d0c2618490be863f42dc35790c286131ac485b41eb82e2402a02ec25b03d601720a5c5cb0d560c2202ec05d20ae42dc40c90a680bb05ac02e900b005e008c392927b218612840a5431d81d6033a189c16b20150c36358830c861f174c853430d8b960c261138305a1be0a9a0e0c49d1cd6492c105414b84161abc85b413983820c243d1882f060a2e3419b830d05e20bdc5b28b59032e1a64547814b090a0d545c5940502710c364fc830d01ee2a3a186c19703810c260e08197066e35f454743058ee627e40e087a1060a065c5474305a3d60d5c9cb42fb829232fc46d926085bb2be458082dd1699043e1b2810e85f31a4c0f742f5a5c622720bbc17902ee182a177c4fb27ea033a082c0c101be11a408287310e6647ac3a4814e85db400c25d904085d73e6425d8f6e85d3011c43383ac85cf0b9c12b823f23390b9e8c981d523610b8e0ea91a085c30d1c12f42c5a29208fc8a742c184b2451215fc4bb254e42ea15ac3cb0bc50abe1e585e684770f2c11d42278796089a155c3cb07310aa61e5839484470f2c111420b8796082a153c3cb07710a6e1e585ea824b0f9c092429987ca049203fc07f02490a3e2388124851311b4092428789be049213cc3e1024909c61c8812484df0fb4092426789b20492130c4d10249096e1ed812484b30f64092425787a6049212ac3d1024908fe1e68124846f0fc4092421987de049210ac3eb0249084ead2825680af173402b42058c8a34ca062c3f101890186030820483770fe40dd41538b32054a108c5bd05c5052e31c814a831f063c683420d856a052a0efc1310b5107662de887e83ab0f7c09241d18bae20820e3c52f04ba15e422541c38982131c21f41bd8a5a00220bed58902fa54bc7b140e781c2039c4ec41a183aa00ae0158411024906562128d0a831f14c40a5418d800e43549e9842d1dfd062e1db812482fb03fc07e8ef282eb103c0c5812482d304247c684211f1d059e252812482bf0e3c0924159816622ea092c12519090556060842a82730ddc3d086bb034214ac27b87a30e9247ac0ef8964824b044c567812182060282089c1970011043e905804481d713ec9ee40bf8bda182a05dc11b100d02269ab83ac80af036c0f69318804f0d94ad54021804e0282007c0df0141002e5699231047d002605080210012) (q (ReplayFast.packedGroup 6 0x3540044181830200221cacff900110cce1998008872750cc004431d863a002217dc2fb00110bd617a8008819f033c00442e985d200221c8cfc500110c96192800883d707ac00441c7838e00221c7d26100110e2665f8008870f219c004438589ea0022075c0eb001102260448008842f085c0044115822a00220d5c1ab001104a60948008825704ac0044147828e002208bc11700110e0ea11800887032054004437f8e3e00221bec79300110dee44e80088337066c00443798b8e00221bbc85900110dce1e1800886e34d5c004436fa66a00221b5c57900110da6971800886cf4be40044361a4d200221aec54f00110d6e2a8800886b31bcc00443538aa600221a5c47700110d2637b800886871bd4004433d8ae20022197c56f00110cb62b680088653159c00443278aca0022191c52f00110bfe0ea916685fb00242b780bc85df161c9be42d9a4fa526a035c06b25b50b160378e0682cf10340b342c18b760b6215dc07103e60794837429f90a2226c6b04289865a002209fc0090a9e04fa141d089097645ea13dc605004217f2102c205058a45120f8c00303e2217a102c2c5024a3caa0f8c1e503e23c6a101d085042a421a039c07324f102ce05980ab24d106ee146828482d312440674159a2de46140fa903482af21c4050414d991e004203fc07f014104460b48157029901668e182992339006600480190ade016200cc01900b211fc02c815d2866216434d92750222005c0ac842d00860c920acc85926ae080c2a780430409006602c868d08fe00640dd817127ea06cc13e81590d5609648bd827b208905668c3815920a109f68de8259239d06668de823f235500660ae801903320cb4070820983ce3cba0ccc69b24e9006602c868d02ba521400c81b3017a15e43c740bd85fa08dc09291a280b3057405e80090a9e171c18e85710d364fd4297805924ea06640068019011200aa05ec68d017a08240d9817484cb09bc12b81d51e8508260ae80bd0d1a08240f18009286606ec0b881b306763f7c131826522e6410413dc4a124ed099611f8259232e426482393d301d201ea131d1b104b2470a12ad1750422459a104c00902ba02f434d86990d261a341779433103a082430286fb0dbe209c14b82c08413004c37d420791a6037c06140bda7ea02f2100cef1014102f634d84c5097e0b5493a82010179081638583af053e129a05ec1dd0056010c05e8441100502f634c80bd040a3bc41048c9901621902102c68d0d3200242b6802b0d361a4c0ae86fb040a0d2c47e4205852e0a4c10387c30b65080634681b283bb077475f82371ab5077613782151abd004e0238012837705c4a178311198506de8ca8299236e06ce30280212471067e1a8845e830b0a24085416d8a8a0d5c3c54169830a433a09cd27d056904762168051094e3cba06ec1ff050503562979302810f1754131860480ff0a3c008404985a21a0476d402f847e4392016c427046604e2010c0210b7e0cf4016807b0b7a16ec2fc858703c601248bf9199238e449c01f93c10ebe194c03f939305aa3fbc01780dc80ff0cf4016807e8093008401785bf067a00b403d85bd0bf2161c2d281e3010e4e4c16a9275278a05a402480d5023a03747ed8ff10b3e3eca08ec1251e41037603081251ea50356889919b00c23f8a024c76d00fa06d4024876d00fa4ae411481b5036603540928f3881ab0aec9458f9e810f0cf403fc5bd0bf2016c0ff834080b7451c11f914c80932cf48b44021804200b419e85f90bee078c2df807b0b7a161c2d2919f22564e9c01f81b50ebe194c024805b26c6099473991b32726078202dc19b01aa472c07a80611fe5012632985872512472c0308ff305aa03748d9402d814216f42fc802d068601247928125223501262fc8343005a16f42c39393223608fc891402f8dce48ca016c5f908fe15bc2c385f9005a0b542fb8049251211fc2dd8ff9033e11ec20f85bf0b7a16940f1805b00fe021c1978f411eb63d2478c8f4f0c1200fc9e0875f0ece194c19387b7005e39ca043c08722a208fc8a5407fa2ca07fc7ae405b80f201fc197805b235609548de405b8b4a016c8b890d9232a4f043af865301bb4aac16b816080b7016c0cf8255237645ec87285d10c124f043af87670ca61c1c3db81dd005f0e6c3338204805b17dc2fc8049251216f40f1802f005a3c140928fe4805b16fc2de811d00fe03742df85bd024a45c486c91a9005a4f0208ecf411eb63d747a48f1900c200fc22c40dd824a46aa017d2890b7616fc2de85a5010e05b41428fd922c2452c8b2875b22c600fc0178be6809303742fc80490b7a04720cbc0df15b504768b881251e81037602481970bf211fc2dd8ff90b7a17dc08e9325278a06ec34c847f10b206dc16f82010fee0a1c06e8ada84032aec63e94fd188d06de84781251e1904762fc80490b7a038617f825b024a4652024c1970bf2012423d85bf0b7a17dc2c48587010e4e4c100827b023a4d8c9ca87630dde03840db924905ee0bc43ad8ba8823b16f42fb80870b760db4194828106460884047809502e205bc065802929ea047213dd135047e44da100cfd3047e3f520cbc5f908fe01242dd847b0a5e16fc2de8db70dde4d8c13d827d040254a40cb92db24f211321a1c5f921c10d061a08f4504b6463a1a0c125047e3d2a19fce0f2819) (ReplayFast.packedGroup 6 0xa3c030808f232e08fc9c791ac80c3026c147841f02f6000403087850182088a030c09b051e107c0bd81e3016601ec03080b4817308fc8d64061883e0a6407d91c1224a3fb406880610452132205ad19727ea01da059c09b051e107c0bd81f9050a09b45e9815f228d01de12c8299231d016610f812d1f0d00c69258226803f176413d40138062559c01880131bce002c1ae80770bae073c0d9935f00b2007a03bc03100161b0c6f385d7036617fc72b80598136056c204835d09860b449eb82b7251900c6009800b026600041ae817102d6033c18e84fb0a16143c24785d725c2007c0d984090b7a041c0ef83b30c8e4bec94585f2802700040ae8699063a063c37d400b837a002c1b8817102d60e4c2ef8013008606cc0ee8e0f00560cd410b401386e205ac1c985df026a04bc0b8800b06f206f40898001077a09440bc801300560e8c0988107027e383c05780a102fa00440608fa31a621a745744013a7920dda005c3712aa205ac1c9835d0bbe04d40b883790912000402181b303ba0b540158325074e110420b81a50bc248d437d837d06220c543ee828b11e20802000c35d053a07bc00084892aa24edc1b88043036610fc0b881dc8003028402c801303de0004314862306e61b041ae800b053a044c06f803126ce175c2a48e5705f2007c2478213077a0adc3aa91eb0c8e1d243d08f0b059e0b0a018c16f00b207bc000862909860f24018405980260a740d9401386ba07bc191833d00021b54317800b053a044c03b80b50026016405c81c90166142c357838f25164b6c53d80df05c902e603b93f5016b01dc00086c103de05d401581dd2856070c0f34077800207bc1d781ef000218a4317837306ba0c8c19e800b053a044c04b809b052e072c46e855f00ee0a1406b8f0b169501de07a82dd034e3f72000c07703de000431685c30b761704015817105a205bc2c384b52726395c14b800301b2024e4d6811880ef07bc000862d0b8616ec2e0802b02e20b441f4829d0016101c173801791da4834469400183de0d74191833d053a1bec05c801703de18cc92084170c2201dc0f7835d06460cf4006829d0df61a641a6811317ca1ba40e9800105160a4a03bc35d03de0c8c19e829d0df61b0c20b89030d3218441a682c10dd2091a00bc35d03de0c8c19e829d0df61b0c00586171bce1a640a981bf0582024c00b826901a6490407380b501ae130c0818171013601da081c173023e040a05ac6330c22034c285829d016a4bb425f8409080e026c41540e78d86379c160850b06ba07bc191833d053a044c13d9275285605d4059838f05ce05c435792db05a20b946e486e92aca039a134c6951195024e0f7835d06460cf414e86fb017207bc0df8de7005205441ae8323067a0a7437d86c30582142c0a986990016185c065838f2856182c1de8173074a047c0e8809301ae040e165826902050b2e1348a81149628ec2a5881e858307bc1ae82b7058106fe09981bf299e0b44319841705f50b0614e835d02a200a426683bd27ea06cca15802a856f0c8c0bc922483df0044050800b0c2e053e0aa87c50f9647ac3a8814e8247004423480a0820b324c0828a488017028400582e30226185c0918ac915b20c4ca8041238016044c30b837315860b2c008400b82262b0c0f782e3053a044c00589d913ba0dcc4ed81db15b6067c34c89ce80170a7415b800b03de16ec187803126a20ef4160832305c6044c30b835d079205cc09185150832105c19592790c8e17840be8ab105ee2bc2091c123257500c6191835d081202142188443074204c40188514861f0d740b7930b09990ade0f7800b05c60a7408984b515da072436183bb056e05c404d83f70d1e1a6454488cb052e036215bc35d0056110c1d0843f006300c469b41ef86ba002c14e8043036607249fa81dd087e00aa0e4c0cf02de05d2005c2e3053a044c30b850b09122b6c15b81c90032002c1b9862f03dd002e5758adb1ec209a400580b7023e0e3c9e982d1050e2ab215bc11309122b6c171829d0c2e0adc576837315860c3c165839115ad0b2e06082ca87231494134863100161bac08f8aa50b1e1e42187c9d913b609a4005819f023e27342c789ce859720c47b0874d061e276a15bc63706e62bb20e4c4bf098607220f7c9dd15922a5c15b82ca83930e44089848915b603ac247829d0c2e05cc1cc811f119607bc37d8699075a0724a1b89da875b09a457741c98a4a50dc56381c923ba2a521c8c0eb0a1e143428582e3053a044c0b8809b075a101c2e08aed06e61ba434c80b90bc20bec30882d101750b8e0898ac301420b8c1ab829d02262bac5748c8f066e0044345862f15722a4c00c91dd2aa2149456d42e386ae1b8414e861706ba1b2437d833d0a2e1baa14ec11306ba051c14e8aeb053a02841ae81470207040c65a429d8142185c1c882e3053a36ca171c3910d0a185c65b835505c50e46342811315da044c561861706ae0b8e29586ea838b12241c8405980b2085417141a38346071407e80ff1dee3bb40f48eee875f05d401586c106ba0e641d083bd03de236425b43ad8b764d9a1d2c17500561704191835d08620e641de83a1034a1daca1443998bae55aa17fc0d1015a4792059c0b304ae0bfa059d169047e45ca02dc05b04ae07548a24009816600220b4c16900110e5e436800881ab)))) (q (q (ReplayFast.packedGroup 6 0x172c11387d90fbe4af440582a700ce41c42d382b4807b3fec80e8067061a096200cc16f002e001401680cf09f60064346881d0d321004000831d0dbe1bea009c067002500e60b78017000a00b401883930422442c00b8005005a00c4883816f007200c425a906700ce052c8874039806200140b78017005a0e4c108910704b2442a018c16f002e00140168393042200c401c803d04ae09641c09186807b00e401885d300d205bc00b8005005a0e4c0b48171096a100430582a700021efc93d823b007a12d42e98069054e1efc93d82270f82202c2008211029600fc31f93d702221694157403f81aa02ac7ef84551fb900f610890310942461201cc0310ba601a40b78017000a00b41c9821102e212d401c82a70f7e4bfc93d82270d5e1ac401e82df26f2413a01ec02d0726084484f4039806200140b78017005a0e4c108804702e2044c25a801904b22a749e982d100724014830909f0572079466c403985a20b7c01c81e5022216dc809403985be0f044f28a8701be3eb2018c00502de005c01683930422011c0b88113096a00c401c8019153a4f4c168803d007e410c86e91b503ca03a201fc2df03da1e5c4f28a8701be3eaa01ed0012122417484a81ed19e500e6018800502de005c0168393042205c425a8401000200e484890930d6217340f685a705b2089a01cc393042212d403282df0072410c08681010d5e46d201cc6b101b60174113403182de005c002802d07260e340b884b5205a420c12a85cd0062100400091770b4e45e425086ab027208ea018d3d3219245e40f480e8805b011c03783f70139008e1ae850b09fa184c26680230679004e086931d054d001600993f50009004e002801702de05c408984b507fa025c1fd8001005a00e4009902f2066108401e8fa9008200c406c8229206216ac210824b201a39e401f87b90e2a2ed495c40419ed603f4050403d80d60d9c0084039805a00141fe916b07f600048b685a702e212d401c86ab02b100e611387df10160ad42e69104805b00141fd8001012e0ff40b78171022612d40168039007a422c086911505be019408086af234100f625a86b1044e1f64329803d211a036c88b403d8b4e12d435882270fb601f48ff87df10161f6404683fb05360ad40f685810b9242ac834911921f204348718fcb00be0514072830b006a3dfc1258030807340ec7ff903d0d62169c02b9016805b00141fd8001012e0ff40b8801702de12d4009802d0d62089c3ed87df24b6202c76f901f0072038c80d4039896a1ac411387df10163b7c3ed88110072406c2d58421056a15ec31082291ece00c606580d1015e0e22016c4b502de005c1fe809707f600040098171208e413482786dd0d5e00c2009c49f03ea00f411d87db24b61cf415585a50b7216c484e806d21e1001600b816f02e212d403b80970026101c197802d0082016424f81f5007a08ec3ed925b0e7a0aac2d285b9000a424486e806d80da4e2a002c03d093e08ec3ed925b055616e42d285730fb24af439e81f5054e0014033938920c201b615681cc80b3414425a86b1044e1f643ef92bd10163b7c82285cb054e019c7fd404180ee004c203832f234600b403b8013080e0cbc25a86b1044e1f6495e919502de12d42e582a700ce423a016c0770026101c1978171096a461c81b81f522e1004e0b78077012e033c28584fb002e05c41ae840500020cf422286b500264d9cad080590d321bec0c0829701a2000c08c89ad008244d40168f8280b301dc04b8017080a05bc06784fb06ba0cf435a80132b42143c2858001088a14340b881c502264d7c08d83730dd201643c280d12672028400180931fa21b2c0cb405982e2044c02c8109014201b407b80c3016501b609184a31919016603c8a8900b20a5c8ed8331015a025403681e5024601ea036c06d05ee029a056c0d7241a29ea04ac6af024644a202cc25d0142000c02c89ad03ca16b487f4077802e06a4017832f00c3018410a807680c3018412b81d52321018605c9196805f02d411f8299236d005e0b781710136018420f8017020a0cbc1ba81e3012a1aa405681fd009a066407d85b5005e34ec01f81b50ece1edc24e839a815b02d411f9045054a46da04ac1b3016a08fc0db401781364fd40478095013602b4069806108760d74148818d01f20cbc216832302de05c4089839304221b5c00b88c9038e155407a40178d6e0b441f4827d002e030a056c08f05220184191809b003202540b78171022601e41ae8001067a010c0838393019e05a49be93d30be600a416880b7015a031c05d8161028e0fa409682a1041d04b605087a70e6a061205dc3730dd202ea083c09b011e02540b8927506e20bba082c00100c2026c0b7835d03224fd4266410395b6037c51040d382de034a07dc6a9009a40fc847911b0942039e15e819281af041456240d3a7ea05a205ad19504b2468a030c061013611ea030c0a102e2026c04a8089038a018400840b3954a2b6c560878d1569018604d841f02f602540f18001051e01840ff81fd0b2601ec0ce914704e2057c0598229063209746a68b450fd61e1405782ff0ebe1d9404f813b24f602d47ed902f02de0c2c84240b5896a08bc35791cd05ce0cb470740b38136107c147806103fe034438d40618136023c030841f02f60a3c059938f00ed02ce04d841f02f6) (ReplayFast.packedGroup 6 0x9740c1807300c9006e010834b00ae078c014803b005600b403a807d077e0e8404583bb02260e7405081a32592125400d843e80eb0084015839f03c600b4014803b00ae0d2c03480828057177c010802903c600ec1a5802b00264eaa01dc5d907ea0d841b384170bde20aa014c03b00ae00a403a408383c60a5ca0c407583c60a5c2af403b8052015c0f18297261607c2014c05700420d2c19180750076176446591d30bde06941a5836f07124c2c06380c901060ef401481810a26078c37d81f1049e0a54652827281070e5c0c0834b06de1bec373881303024c2c0f186fb089e01bc386808280df0a541b68064807701d406380c900ae00841a581e3007601bc01481710026044c16295870abe0194129831b032202a201dc0750076008203ec29f08ba1dba00dc329003501d60f1802d00ae00841fa8cb080d30c8c0d288cb09d1015e0f1802100d2015a031c32300c501a61a583230bb20fd42df81a500c7105c8e988db071d015e010834b00ae0fdc049405780420d2c19181e300560e7c1d08149123a326497a80990be650b40b28094809f093412583668047069442a81ca80435034009802300d2008c99280630046078c41180208047078c43281e300ae025c2ee804f00fa026c04e832308964e3c03a8023256502760f1802d008641cc51992b30646383a04dc5c527a64bd4430407da5660d740f1802d00fa24740c6409780fa078c2e280530396215404ac5df034901f60f1802d1961015e0f1802d1931013e2e085e880631024018403b869600aa001c04f012a01f404d805700761194001809309fe157c04e874b021e0522027c09500fa026c009805700761194001809302de13fc0898097012205dc0b8855f0e9605242e2836902460e7404e809f2aae49e4964844b2886013c1ad83290d6e1a8204fc8c9050a124c1808b9a813b01f404d80570142044c43880f51fa207b47e4409580fa026c01d84650006024c016816f00260254242407d8076000c0098257042a4a9c8a740578226004c24280a1163e0cdc54582a912c900ee01d800302e2015c03e83fb02de004c242823502de05c401d800300ae01f41fd8013090a1ecc04f82c9012b453c25d907e80af00ec20083f702de004c25884848077000c009848500764a9c02b914f097605bc83f405780264a9c12c832f22a100ee009800322a60964953914c8007027400184b5269605bc02b8163063d000e25a934b080a000c0b784b0800705bc2018095080a026c25a934b02e2000c2fa85bb24a608ac1c5835b0246064415b80be8007027c25885d703a217fc3548123093e107c191836f070a141422388db000600ec105409fa28a12ec83d409d8026121204ac171204607541fe8171002612140b787b2812700ac009855c80fb451c8a991390592409a00cc07d026a0062047c3370d72075c576408d880a0b6a044c58b2ad9020e6bd820710c501f60e283a9003101ee99280e080c7004c0f181a905f90086010836e809f10fc1d9403f866e4db201ac16f00e1009e04480a4802f4fd419d816f0026121403e8047002e161c2eb85db26fa044c0138a9d060a02840ab82a9050a196c1698297035a1d2a013c1710646044c2c88587004e47d401f80f5260612c4303828d069218ca013c08f0226011c2c3937d0b22009c2218035091a0e1a01ac02911924cf431983150229009e182808f05da176c2eb8079032a02840ab82850cb606ec0fc941b01da01ec5cf859d046608b41188119069e042c15c82b30e6639d439d401782e2005c0448026802f4f4c1688016804f01f4191837b090a1a9c16b8171004e0bb40898047074e218407981a52aae013c42a88c90ca2023c05893f925ea018c1698034809f555c16b80cb277e089420d81e30ca2385c3ff81f900f600d601d86a90119009e03e8323022612141bd80472856110c2e092730106022435381a5004e03cc3088305267a00a40478df30c020a5c0278285034d009e16b82ed00fa110c175803502261aa48fa80f5244208840f18365004e03746e4807b011b098c07493ed04050226245838681070c8c1af88ca80fb05ec86a87d102e201fc00bc07b002e046203bd09b04f2428200bc017163101b62ea927280d727a44f7867513c501a617e802a80cf0d7419e4065852e19e414a405f988607aa02ec11d03b1016e33f84170102069201bc03700ba177ca06805b24ea0034044405d864610b419f405b86721c2a02cc05904de096c8d940599e9e095c7aa40578b0e020413d40418a96062c4208186807f044caab4039806200841b785d7262607fc02d40218bca00840b1403184ca0d0200cc35d02a2130c15b40178b460c22009c017000a05bc0168393003210040b4860b000200f40098039006208440b884b5223e406485686b123fe41d4113403d82924f5c06380d48033004c01c8031000a05bc00b802d072608440b893d3215a4484835911f203207cc0744013807200c4002816f002e00b41c98211008e05c408984b5007a004c54e93d305a209647e790b1225e0ae42508102802712d40b8816f000a005c0168393042200c401c803d0032033c24781690802182c000831d013e00fc892906f002615cc2be85cf225a4b84354912f044e0af425080828027043403380131d861ef43df927b044e08ec17882f3116e049c384403f8d62)) (q (ReplayFast.packedGroup 6 0x6e4024402186920ac200fc1bd0951007600f8337003a0d74242835306b605b4576401f86a62b0c00ec35d06b6007424280a1007e32da00ed57b0141005e91781410eae06243eb8b94801b0cbc0b7800280130d2c004400795721a1c5764005866e001a001c00d000600149fa802e800b00349858003002e00340028485033202340fe81e3003d005e001800d002e018400292a6802f00349858003001a00142428607007201fa001c00d003a000c0b8801701d6004c174848506460cf4953835b097600840138210804346cc10a91b68007003402381710042078c01180cd129a0914001402383c643542e2874b00060a8c6964021801a004c2428171254e00841b58497003a099c25d8283208a448c07391bc8043003400992a7090a007425d91bd003f0074130826709760a0c89180ef21c90036006805903c200c400f91c504de3d5a00fc237042a3d52006c00d057e007c05e8043006d007e6b582371dad003600683b501c2007425d848507260822006c01d003e0034070805100a6411487282db03c603a48de400d803e003493f401f8056008c092807b01c2007c6b585d9008611ec1918020805706cc797849700860074354802b1d720b6c02681e3237a45440fd83272246439402e8d3b032500ae1e38f2f085a4f3402193a9264a0c946de80a0804711ec070801f0bb23a840218323264a008602d8e0e803b37ec6fc801d213600841a58023214200ac84b85d924fe007c9859325001a3c341ae805b1dfe0494797908e8057007484d8021069600ac12d8f0c8057008c850801d213619248404023803a426c010834b0532096411b908f212e0b3478640218046401c0108f0d0056428400e909b005a100484782c92111008e01081711e19008601590a1003a426c03c8023212e429435580211b52418a010c02b2142007484d80790046429484b803300422002019c02b2142007484d80790046059c1b58497101249ec0629088805b00ac850829904b208dc847909706423c32015c01d213600ac202847a80573c3400e909b08f6007484d83ff211e42940e086af21110076091801d0056095c84b402b80560074016908f08ca00c63b49325001a0de4797402b803a0854850401d864600b48478465003a0e141ad835300563c3402a909708aa3ed48fa8453214600c4aab93028063176c939402b806242842328079005605d2018c02d211e0fd484b8033005a423c1ce82111e1a0e141a9803101fe42048718fb4806300b4847838506b601b400e8395214a1194a16839d246a3d7c82d80030bf642043fe878f00d500b60ea803502460074016838d08ca0e14018836f06b6204c0368fb508ae428a01ac123005a0e3423283fd070a0dbc84b835b00da00ce22990a2805b119403b8123003a0e342ae402b8056008e011907680573c3484d81230432007405080ff0b2a3ed2011cf0d046e3c341f9908f04d61ac4844402183ee422200ec35d0709006e1d58394801300240f18003011232c2004c0030b16078c0d083a102921d2c00d829501324bd411e818f285a00248fd83848037000c0f18089193100262c58323009e4bd466482490e96112c28993c2800f0d1465a40038036078c010801d0696044c00384070062018c2df8e630bde0024001804f25820a12003c01d0696008400d81e30b8a014c3a581490056028c003817502e202443418d2c8007078c14a8002800f00741a580210b8a078c0a480070bae01a2003c01d0696006c0f180210b8a4bd4003800302ea014c011837f26cd008e3288022800f00840f181490486171497a802b050200840f185c525ea00741a5801b000e000c0ba400786da008400381e30e96052408785c5064600741a58403043a0744033402b803a0e7401081e302921d2c02985c50696044c00d92c901ea086c0158175005a00f4078921f0066335401a827f00470214011403582e62b340a1403384360c8c22582e10a2609dc1638c42805b00741a5802103c605240158085119500ae191801d0696044c01081e30122555c93c844b1992000a00ec021000e006c0f1801d19a600ac3a5814902264b2407a804527a61d2c089813719a6017c0b9402b806a00c200ec0210036078c01680330062018401580871cc6007414292b5105100ce01680210036078c2e280530292432c01d803305ea181414486e703c601bc001403383c61d2c0a4834727a61bec9dc8017063605d40438065006500ee9e981e30e960c8c705833c805b008400d81e3005a17143a593d3029210ec21c8137068e0cbc01d8057285e012a02bc2db0511012e00988af0d4100ee094825f052a166c0cd402d8036078c0168035865e0382016c32f011a00ba015c1e3052a000c1024021805600840014009801247d2010c02b0042006c0f1802d03c60232016c0350bae044c14b802d052a069446585bd03020dbc2249557007201942f791fa806b0a5c01685d50482012c32586e706dd00b62c48591082e21543138da500960e22015c1af0042006c01580310b7a078c0e8402b8042078c1a582da8043006c0108013090a00ac0b7807103e607b47d390ac805700840098485006a0084009848502de00ac15d81e50976447a015d0dd09764182014c0df158500860ba834b0511006e19181e300420d2c02b8029007600ac016811300ea1774041801b0896) (q (ReplayFast.packedGroup 5 0xe52001c00100060014003800915b6500441a874f001d00260008003000e00140058011001200c424287490d321e8c32a8ab88013048c00884150a860032003c00115d500160018001001600141a583730dc200245758485004e134c56d4005805a001c002400f80620042005c0011586002c0008aed0472023a005c35700022bb2004c02d000600045768ac300160dcc56d8aeb033e1a6455c40058006001401d8036800b000c0008113050e2b6a000c1210002048c008801b0052185c31e80050036185c20a854b001232740068cb52aea0d6408c8cb706c600e2004c0170a5210542a58033004a00ac183849f09321e6a000c02d005e00741a5800f007a121400c801300023274004852500662c7c0108ad3002a2ddc08c80b7004500ce00187470ea247ac41b8033280232dc1ac8cb4802b00843c1817f16ee046408f9402800b005401a83310db2001200ac34f06c6005465b400f8006003c00e8f0b196e0d6465a802709a63272017c003005e00de1338484805f00b4021802f08f600dc00c8c9c806f0a1c001402f805a000c0058287193900a6007854b006e00bc18187d30eba00a201dc00b005b1aa4001c1130005007e01293f70075003629480170d7600b43a3874d0f321f242418429071a007a003c32f06960c8c00381b3001900f636186c10df5007600e8384807705540504039909e028201bc72f014100d635980a0806756940504031aa020282017c463014100b6a8d80a080573fd40504029a72e0282012cddb01410086a2a80a0802f03040504015803a1bba003c01d0679000e00b802901420484003814d0142000c0908a93000e551c3d1874925060054575400786ae0d4400340158142000c0908a93002a0084576941315b5000e050802b06aa0534015802d065e000c09e8355004900b601680a106460dec017402d81420d540a6402b80562bb434284850d0e0d0c016800306fe05bc13a8a5303160a247f58081022e055a016c0a10d0e2ae41a8814c805700ac1c18aea80570d5c37681b08053005c19b802c802f32cc00b80a1002214a40608ac3024600a40158cb706c61acc4278005041a0462015c0a1082a152c3428687090a31140c380410eb204ac1f1401781422b0c65983230052152c0158cb70d0a0dec343837f090a119400b8c4480573c2c561401b829e028200ac01d028e0d2400a81ab000600ac00d816f01c100660058019065e000a00bc18b002d00be1aa939723d61e84047402d81424834574400d801a00ae1e48002801b00341444003803a0e140014021803a0c8c08a833300420d240a383170c461adc21785d703bd009e1a581da8047) (ReplayFast.packedGroup 0 0x8980011586002c0018359000a0cdc008801f0c2e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35047 : (runProg 6 (evenMask 217) (s35047,get4 s35047 0) p35047).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h44 h56 h64 h72 h76 h80 h83 h92 h96 h103 h108 h120 h122 h123
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u123 Z2999 123)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s35047 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3773,Z7179,(R u1 Z3 1)⟩,⟨(R (R Z1036 u83 83) u92 92),(R Z4811 u72 72),(R (R Z1036 u83 83) u92 92),(R (R Z1036 u83 83) u92 92)⟩,⟨Z1857,(R Z5601 u96 96),Z1857,Z1857⟩,⟨(R Z2677 u120 120),(R Z6354 u24 24),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z160,(R Z4044 u72 72),(R (R Z7342 u24 24) u64 64),Z160⟩,⟨(R Z1195 u83 83),(R Z4901 u72 72),(R Z1195 u83 83),(R Z1195 u83 83)⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z5710 u96 96),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u123 Z3029 123),(R Z6520 u92 92),(R u123 Z3029 123),(R u123 Z3029 123)⟩⟩,⟨⟨Z366,Z4442,(R (R (R Z7575 u24 24) u83 83) u122 122),Z366⟩,⟨(R Z1439 u12 12),Z5337,(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u109 Z2317 109),Z5838,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3315 u96 96) u120 120),(R Z6737 u92 92),(R (R Z3315 u96 96) u120 120),(R (R Z3315 u96 96) u120 120)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4656,(R (R Z7709 u92 92) u122 122),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5469 u56 56) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2498 49),(R Z6058 u92 92),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3540,(R (R Z6970 u64 64) u83 83),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3849,(R (R Z7227 u24 24) u92 92),(R u65 Z29 65)⟩,⟨(R u93 Z1082 93),(R Z4831 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1936,Z5633,Z1936,Z1936⟩,⟨(R Z2757 u56 56),(R (R Z6402 u24 24) u83 83),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4238 u56 56) u120 120),(R Z7387 u64 64),(R u1 Z195 1)⟩,⟨(R u93 Z1286 93),Z5232,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2152 44),(R Z5736 u96 96),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u123 Z3048 123),(R Z6566 u64 64),(R u123 Z3048 123),(R u123 Z3048 123)⟩⟩,⟨⟨(R u14 Z465 14),Z4496,(R (R Z7602 u83 83) u122 122),(R u14 Z465 14)⟩,⟨(R u93 Z1492 93),(R Z5371 u96 96),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2334 45),(R (R Z5859 u56 56) u120 120),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3351,(R Z6810 u83 83),Z3351,Z3351⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4691,(R Z7756 u122 122),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1751,(R (R Z5503 u56 56) u120 120),Z1751,Z1751⟩,⟨(R u113 Z2519 113),(R Z6118 u83 83),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3614,(R Z7015 u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3884,Z7257,(R u65 Z62 65)⟩,⟨Z1125,(R (R Z4850 u72 72) u96 96),Z1125,Z1125⟩,⟨Z1968,(R Z5656 u96 96),Z1968,Z1968⟩,⟨(R u39 Z2803 39),(R (R Z6446 u64 64) u83 83),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R u14 Z262 14),Z4280,(R Z7507 u24 24),(R u14 Z262 14)⟩,⟨Z1328,(R Z5259 u96 96),Z1328,Z1328⟩,⟨Z2230,(R (R Z5757 u56 56) u120 120),Z2230,Z2230⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6608,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z531,(R (R (R Z4539 u56 56) u96 96) u120 120),(R (R (R Z7640 u24 24) u92 92) u122 122),Z531⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5409,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 Z2386 45),Z5974,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3422,(R (R Z6838 u64 64) u92 92),Z3422,Z3422⟩⟩,⟨⟨Z924,(R (R Z4718 u56 56) u120 120),Z7804,Z924⟩,⟨(R Z1812 u103 103),(R Z5535 u96 96),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2554 113),Z6180,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3649,Z7087,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4011 u72 72),Z7314,(R u1 Z100 1)⟩,⟨Z1146,(R Z4873 u72 72),Z1146,Z1146⟩,⟨(R u39 Z1999 39),(R (R Z5689 u56 56) u120 120),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u113 Z2939 113),(R Z6480 u24 24),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u39 Z310 39),Z4346,Z7535,(R u39 Z310 39)⟩,⟨(R Z1382 u59 59),(R (R Z5299 u56 56) u120 120),(R Z1382 u59 59),(R Z1382 u59 59)⟩,⟨(R u44 Z2259 44),Z5797,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3211,(R Z6680 u122 122),Z3211,Z3211⟩⟩,⟨⟨Z551,Z4599,(R (R Z7681 u24 24) u64 64),Z551⟩,⟨(R u29 Z1568 29),Z5442,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6008,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3489,(R Z6889 u24 24),Z3489,Z3489⟩⟩,⟨⟨Z962,(R Z4785 u72 72),Z962,Z962⟩,⟨Z1830,Z5578,Z1830,Z1830⟩,⟨Z2628,(R Z6244 u83 83),Z2628,Z2628⟩,⟨Z3732,(R (R Z7127 u64 64) u92 92),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3797,(R Z7202 u83 83),(R u1 Z12 1)⟩,⟨(R (R Z1040 u83 83) u92 92),(R (R Z4815 u72 72) u96 96),(R (R Z1040 u83 83) u92 92),(R (R Z1040 u83 83) u92 92)⟩,⟨(R Z1866 u108 108),(R Z5606 u96 96),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u49 Z2682 49),(R Z6360 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z165 u12 12),Z4192,(R (R Z7352 u64 64) u92 92),(R Z165 u12 12)⟩,⟨(R Z1199 u83 83),(R Z5197 u96 96),(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨(R u109 Z2110 109),(R Z5715 u96 96),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u123 Z3033 123),(R (R Z6531 u64 64) u92 92),(R u123 Z3033 123),(R u123 Z3033 123)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4452,(R (R Z7580 u83 83) u92 92),(R (R Z378 u16 16) u24 24)⟩,⟨(R u29 Z1474 29),Z5345,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2321 109),Z5845,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3319,(R Z6766 u83 83),Z3319,Z3319⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4662,(R (R Z7726 u64 64) u92 92),(R (R Z746 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5478,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2507 113),Z6070,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3572,(R (R Z6979 u24 24) u122 122),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3866,(R Z7233 u24 24),(R u65 Z34 65)⟩,⟨Z1095,(R Z4836 u72 72),Z1095,Z1095⟩,⟨Z1946,(R (R Z5639 u56 56) u120 120),Z1946,Z1946⟩,⟨Z2777,(R Z6410 u83 83),Z2777,Z2777⟩⟩,⟨⟨(R u1 Z207 1),Z4246,(R (R Z7490 u83 83) u92 92),(R u1 Z207 1)⟩,⟨(R u93 Z1299 93),Z5242,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R Z2183 u108 108) u122 122),(R Z5740 u96 96),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨Z3052,Z6572,Z3052,Z3052⟩⟩,⟨⟨(R u14 Z478 14),Z4510,(R (R Z7609 u83 83) u122 122),(R u14 Z478 14)⟩,⟨(R u93 Z1496 93),Z5380,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z5865 u56 56) u120 120),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3359,(R Z6819 u24 24),Z3359,Z3359⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4696 u56 56) u120 120),(R Z7765 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1756,Z5509,Z1756,Z1756⟩,⟨(R u49 Z2524 49),(R Z6126 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3618,(R Z7042 u92 92),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3947,(R Z7269 u122 122),(R u65 Z66 65)⟩,⟨Z1132,(R (R Z4856 u72 72) u96 96),Z1132,Z1132⟩,⟨Z1973,(R Z5662 u96 96),Z1973,Z1973⟩,⟨Z2831,(R (R Z6452 u24 24) u92 92),Z2831,Z2831⟩⟩,⟨⟨Z292,(R (R Z4298 u56 56) u120 120),(R Z7513 u92 92),Z292⟩,⟨Z1350,(R Z5267 u96 96),Z1350,Z1350⟩,⟨(R u123 Z2234 123),Z5768,(R u123 Z2234 123),(R u123 Z2234 123)⟩,⟨Z3158,(R Z6620 u122 122),Z3158,Z3158⟩⟩,⟨⟨(R Z536 u12 12),(R Z4550 u96 96),(R Z7646 u24 24),(R Z536 u12 12)⟩,⟨(R u93 Z1533 93),(R (R Z5413 u56 56) u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z5982 u24 24),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3452,(R Z6847 u64 64),Z3452,Z3452⟩⟩,⟨⟨Z931,Z4732,(R Z7811 u64 64),Z931⟩,⟨(R Z1817 u103 103),Z5550,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2576 49),(R Z6190 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3675,(R (R Z7095 u24 24) u83 83),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4016 u72 72),(R Z7322 u83 83),(R u1 Z104 1)⟩,⟨Z1161,(R (R (R Z4885 u56 56) u72 72) u120 120),Z1161,Z1161⟩,⟨(R u39 Z2034 39),(R (R Z5694 u56 56) u120 120),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z2953,(R (R Z6492 u24 24) u64 64),Z2953,Z2953⟩⟩,⟨⟨Z321,Z4366,Z7541,Z321⟩,⟨Z1414,(R (R Z5307 u56 56) u120 120),Z1414,Z1414⟩,⟨(R u44 (R Z2266 u12 12) 44),Z5802,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨(R u123 Z3244 123),(R (R Z6706 u64 64) u122 122),(R u123 Z3244 123),(R u123 Z3244 123)⟩⟩,⟨⟨Z564,Z4604,(R Z7689 u92 92),Z564⟩,⟨(R u93 Z1592 93),Z5449,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2475,(R Z6020 u122 122),Z2475,Z2475⟩,⟨Z3496,(R Z6905 u24 24),Z3496,Z3496⟩⟩,⟨⟨Z993,(R Z4792 u72 72),Z993,Z993⟩,⟨Z1834,(R (R Z5582 u56 56) u120 120),Z1834,Z1834⟩,⟨Z2652,(R Z6252 u92 92),Z2652,Z2652⟩,⟨Z3738,Z7139,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3811,Z7207,(R u65 Z21 65)⟩,⟨(R u29 Z1050 29),(R Z4821 u72 72),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1870 u108 108),Z5614,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2714 113),Z6372,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u76 Z176 76),(R Z4210 u96 96),Z7364,(R u76 Z176 76)⟩,⟨(R (R Z1250 u72 72) u120 120),Z5217,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u109 Z2122 109),(R (R (R Z5721 u56 56) u96 96) u120 120),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u123 Z3038 123),Z6538,(R u123 Z3038 123),(R u123 Z3038 123)⟩⟩,⟨⟨(R Z429 u13 13),(R Z4470 u96 96),(R (R (R Z7587 u64 64) u83 83) u92 92),(R Z429 u13 13)⟩,⟨(R u93 Z1484 93),Z5350,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2325 109),(R (R Z5849 u56 56) u120 120),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3324,(R Z6794 u24 24),Z3324,Z3324⟩⟩,⟨⟨(R u80 Z758 80),Z4673,Z7735,(R u80 Z758 80)⟩,⟨Z1725,(R (R Z5490 u56 56) u120 120),Z1725,Z1725⟩,⟨(R u113 Z2511 113),Z6084,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3582,(R Z6987 u92 92),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3875,(R Z7242 u92 92),(R u1 Z38 1)⟩,⟨Z1113,(R Z4842 u72 72),Z1113,Z1113⟩,⟨Z1956,Z5645,Z1956,Z1956⟩,⟨(R Z2781 u120 120),(R Z6420 u83 83),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u65 Z232 65),Z4254,(R Z7495 u83 83),(R u65 Z232 65)⟩,⟨Z1310,Z5246,Z1310,Z1310⟩,⟨(R Z2187 u122 122),(R Z5746 u96 96),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u44 Z3072 44),Z6584,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z495,(R Z4526 u96 96),(R (R Z7622 u64 64) u83 83),Z495⟩,⟨Z1500,(R (R Z5386 u56 56) u120 120),Z1500,Z1500⟩,⟨(R u109 Z2358 109),(R (R Z5870 u56 56) u120 120),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3392,(R (R Z6826 u24 24) u122 122),Z3392,Z3392⟩⟩,⟨⟨Z904,Z4702,(R Z7773 u122 122),Z904⟩,⟨Z1762,Z5522,Z1762,Z1762⟩,⟨(R u49 Z2528 49),Z6136,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3633,(R Z7055 u83 83),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3994 u72 72),(R Z7282 u64 64),(R u65 Z70 65)⟩,⟨Z1136,(R Z4861 u72 72),Z1136,Z1136⟩,⟨(R u39 Z1980 39),Z5671,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z6460 u24 24),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z4318,(R (R Z7521 u64 64) u92 92),(R (R Z297 u72 72) u78 78)⟩,⟨(R (R Z1357 u92 92) u122 122),Z5275,(R (R Z1357 u92 92) u122 122),(R (R Z1357 u92 92) u122 122)⟩,⟨(R u44 Z2244 44),(R (R Z5775 u56 56) u120 120),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R Z3182 u64 64),Z6656,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u76 Z542 76),Z4561,(R (R Z7659 u24 24) u64 64),(R u76 Z542 76)⟩,⟨(R u29 Z1554 29),Z5426,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2411 109),(R Z5988 u92 92),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3458,Z6857,Z3458,Z3458⟩⟩,⟨⟨Z941,(R (R Z4773 u72 72) u96 96),Z941,Z941⟩,⟨Z1822,Z5567,Z1822,Z1822⟩,⟨(R u49 Z2588 49),Z6212,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3684,(R (R Z7107 u24 24) u92 92),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4030 u72 72),(R Z7327 u83 83),(R u65 Z125 65)⟩,⟨(R Z1172 u24 24),(R (R (R Z4890 u56 56) u72 72) u120 120),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2043,Z5699,Z2043,Z2043⟩,⟨Z2962,(R Z6500 u92 92),Z2962,Z2962⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4394,Z7552,(R (R Z348 u72 72) u103 103)⟩,⟨Z1420,Z5311,Z1420,Z1420⟩,⟨(R u45 Z2299 45),Z5809,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3291,(R Z6719 u24 24),Z3291,Z3291⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4612,(R (R Z7696 u64 64) u92 92),(R u80 (R u76 Z602 76) 80)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5455 u96 96),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R Z2482 u108 108),Z6030,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3505,(R Z6931 u64 64),Z3505,Z3505⟩⟩,⟨⟨Z1003,(R Z4798 u72 72),Z1003,Z1003⟩,⟨(R u44 Z1838 44),Z5589,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2663,Z6272,Z2663,Z2663⟩,⟨Z3759,Z7148,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3830,(R Z7218 u83 83),(R u65 Z25 65)⟩,⟨Z1065,(R Z4826 u72 72),Z1065,Z1065⟩,⟨(R u109 Z1906 109),Z5620,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2743,Z6386,Z2743,Z2743⟩⟩,⟨⟨Z183,Z4226,Z7371,Z183⟩,⟨Z1254,(R Z5224 u96 96),Z1254,Z1254⟩,⟨(R u44 Z2140 44),(R Z5732 u96 96),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u123 Z3044 123),Z6550,(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨(R u65 Z446 65),Z4490,(R Z7593 u83 83),(R u65 Z446 65)⟩,⟨(R u93 Z1488 93),(R (R Z5359 u56 56) u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2330 45),(R (R Z5853 u56 56) u120 120),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3335,(R Z6805 u64 64),Z3335,Z3335⟩⟩,⟨⟨(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96),Z4683,Z7743,(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96)⟩,⟨Z1736,(R (R Z5499 u56 56) u120 120),Z1736,Z1736⟩,⟨(R u113 Z2515 113),(R Z6100 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3591,Z7001,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3880,Z7249,(R u1 Z42 1)⟩,⟨(R Z1119 u24 24),(R Z4846 u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1962,(R (R Z5649 u56 56) u120 120),Z1962,Z1962⟩,⟨Z2785,(R Z6432 u83 83),Z2785,Z2785⟩⟩,⟨⟨(R u14 Z249 14),(R Z4270 u96 96),(R Z7502 u24 24),(R u14 Z249 14)⟩,⟨Z1321,(R (R Z5254 u56 56) u120 120),Z1321,Z1321⟩,⟨(R u44 Z2196 44),(R Z5750 u96 96),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3105,(R Z6598 u64 64),Z3105,Z3105⟩⟩,⟨⟨Z505,(R Z4534 u96 96),(R (R Z7635 u24 24) u92 92),Z505⟩,⟨(R u29 Z1504 29),Z5401,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2382,Z5956,Z2382,Z2382⟩,⟨Z3401,(R Z6831 u92 92),Z3401,Z3401⟩⟩,⟨⟨Z920,(R (R Z4711 u56 56) u120 120),(R Z7790 u64 64),Z920⟩,⟨Z1789,Z5529,Z1789,Z1789⟩,⟨(R u49 Z2532 49),Z6152,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3641,(R Z7083 u24 24),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4006 u72 72) u96 96),(R Z7309 u92 92),(R u1 Z90 1)⟩,⟨Z1142,(R Z4866 u72 72),Z1142,Z1142⟩,⟨(R u39 Z1989 39),Z5677,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u49 Z2901 49),(R Z6472 u24 24),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z302,Z4332,(R Z7530 u64 64),Z302⟩,⟨Z1362,Z5284,Z1362,Z1362⟩,⟨(R u44 Z2250 44),(R (R Z5784 u56 56) u120 120),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R Z3206 u122 122),(R Z6672 u64 64),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R u76 Z546 76),(R (R Z4576 u56 56) u120 120),(R (R Z7664 u24 24) u122 122),(R u76 Z546 76)⟩,⟨(R u29 Z1564 29),Z5434,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2424 109),Z5996,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3464,(R Z6877 u64 64),Z3464,Z3464⟩⟩,⟨⟨Z956,(R Z4781 u72 72),Z956,Z956⟩,⟨(R u44 Z1826 44),Z5571,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2604 113),(R Z6232 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3725,(R (R Z7117 u24 24) u64 64),Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z4035 u56 56) u72 72) u120 120),(R (R Z7332 u24 24) u92 92),Z141⟩,⟨Z1183,(R Z4896 u72 72),Z1183,Z1183⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z5703 u56 56) u120 120),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2970,(R Z6510 u92 92),Z2970,Z2970⟩⟩,⟨⟨(R Z352 u103 103),(R Z4426 u96 96),(R (R Z7568 u24 24) u83 83),(R Z352 u103 103)⟩,⟨Z1428,Z5324,Z1428,Z1428⟩,⟨(R u109 Z2313 109),(R (R Z5813 u56 56) u120 120),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3311 u120 120),(R Z6730 u64 64),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4650,(R (R Z7702 u92 92) u122 122),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5461 u96 96),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2494 49),(R Z6052 u83 83),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3528,Z6951,Z3528,Z3528⟩⟩,⟨⟨Z1027,(R Z4804 u72 72),Z1027,Z1027⟩,⟨Z1850,(R (R Z5594 u56 56) u120 120),Z1850,Z1850⟩,⟨Z2670,(R Z6290 u64 64),Z2670,Z2670⟩,⟨Z3764,Z7174,Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3774,Z7180,(R u1 Z5 1)⟩,⟨(R (R Z1037 u83 83) u92 92),(R Z4812 u72 72),(R (R Z1037 u83 83) u92 92),(R (R Z1037 u83 83) u92 92)⟩,⟨Z1860,(R Z5603 u96 96),Z1860,Z1860⟩,⟨Z2678,(R Z6356 u24 24),Z2678,Z2678⟩⟩,⟨⟨(R Z162 u12 12),(R Z4046 u72 72),(R Z7344 u92 92),(R Z162 u12 12)⟩,⟨(R Z1196 u83 83),(R Z4902 u72 72),(R Z1196 u83 83),(R Z1196 u83 83)⟩,⟨Z2083,(R Z5711 u96 96),Z2083,Z2083⟩,⟨(R u123 Z3030 123),(R (R Z6522 u92 92) u122 122),(R u123 Z3030 123),(R u123 Z3030 123)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4446,(R (R (R Z7577 u24 24) u64 64) u83 83),(R (R Z374 u16 16) u24 24)⟩,⟨(R u29 Z1468 29),Z5340,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2318 109),Z5842,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R Z3316 u96 96) u120 120),Z6742,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R Z4658 u56 56) u120 120),(R (R Z7711 u64 64) u92 92),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5474,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2502 49),(R Z6060 u92 92),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3542,(R (R Z6971 u24 24) u92 92),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3854,(R Z7228 u24 24),(R u65 Z30 65)⟩,⟨(R u93 Z1083 93),(R Z4833 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1937,(R (R Z5634 u56 56) u120 120),Z1937,Z1937⟩,⟨Z2768,(R (R Z6404 u24 24) u83 83),Z2768,Z2768⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4239 u56 56) u120 120),(R Z7394 u64 64),(R u1 Z200 1)⟩,⟨(R u93 Z1287 93),Z5237,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2156,(R Z5737 u96 96),Z2156,Z2156⟩,⟨(R u123 Z3049 123),(R Z6567 u64 64),(R u123 Z3049 123),(R u123 Z3049 123)⟩⟩,⟨⟨(R u14 Z466 14),(R (R Z4498 u56 56) u120 120),(R (R Z7604 u64 64) u83 83),(R u14 Z466 14)⟩,⟨(R u93 Z1493 93),Z5373,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2335 45),Z5861,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3352,(R Z6812 u83 83),Z3352,Z3352⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4693 u56 56) u120 120),(R Z7758 u64 64),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1752,(R (R Z5504 u56 56) u120 120),Z1752,Z1752⟩,⟨(R u113 Z2521 113),(R Z6120 u83 83),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3615,(R Z7024 u122 122),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3885,Z7259,(R u65 Z63 65)⟩,⟨Z1127,(R (R Z4852 u72 72) u96 96),Z1127,Z1127⟩,⟨Z1969,(R Z5658 u96 96),Z1969,Z1969⟩,⟨(R u39 Z2804 39),(R (R Z6448 u64 64) u83 83),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u14 Z267 14),Z4286,(R (R Z7509 u24 24) u122 122),(R u14 Z267 14)⟩,⟨Z1329,(R (R (R Z5264 u56 56) u96 96) u120 120),Z1329,Z1329⟩,⟨(R u123 Z2231 123),Z5758,(R u123 Z2231 123),(R u123 Z2231 123)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6610,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z533 u12 12),(R (R (R Z4540 u56 56) u96 96) u120 120),(R (R (R Z7642 u24 24) u64 64) u92 92),(R Z533 u12 12)⟩,⟨(R u29 Z1509 29),Z5410,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z5976,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3427,Z6839,Z3427,Z3427⟩⟩,⟨⟨Z926,(R (R Z4719 u56 56) u120 120),(R Z7805 u122 122),Z926⟩,⟨(R Z1813 u103 103),(R Z5537 u96 96),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2555 113),(R Z6182 u83 83),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3651,Z7089,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4012 u72 72),(R Z7319 u64 64),(R u1 Z101 1)⟩,⟨Z1147,(R Z4874 u72 72),Z1147,Z1147⟩,⟨(R u39 Z2001 39),Z5690,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2947,(R (R Z6482 u24 24) u122 122),Z2947,Z2947⟩⟩,⟨⟨Z314,Z4347,(R Z7536 u122 122),Z314⟩,⟨(R Z1383 u59 59),(R (R Z5303 u56 56) u120 120),(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨(R u44 Z2263 44),(R (R Z5798 u56 56) u120 120),(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨(R (R Z3234 u59 59) u64 64),(R Z6688 u64 64),(R (R Z3234 u59 59) u64 64),(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨Z555,Z4600,(R (R Z7684 u24 24) u64 64),Z555⟩,⟨(R u29 Z1569 29),Z5444,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2469,Z6010,Z2469,Z2469⟩,⟨Z3491,(R Z6890 u92 92),Z3491,Z3491⟩⟩,⟨⟨Z989,(R Z4786 u72 72),Z989,Z989⟩,⟨Z1831,Z5579,Z1831,Z1831⟩,⟨(R Z2649 u56 56),(R Z6246 u24 24),(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3733,Z7129,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3799,(R Z7203 u24 24),(R u1 Z18 1)⟩,⟨(R Z1041 u92 92),(R Z4816 u72 72),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1867,(R Z5607 u96 96),Z1867,Z1867⟩,⟨(R u49 Z2688 49),Z6366,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z166 u12 12),Z4194,Z7356,(R Z166 u12 12)⟩,⟨(R Z1200 u83 83),(R (R Z5204 u56 56) u120 120),(R Z1200 u83 83),(R Z1200 u83 83)⟩,⟨(R u109 Z2115 109),(R Z5716 u96 96),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u123 Z3034 123),(R (R Z6532 u64 64) u92 92),(R u123 Z3034 123),(R u123 Z3034 123)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4454 u56 56) u120 120),(R (R Z7582 u83 83) u92 92),(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 Z1476 29),Z5347,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2322 109),Z5846,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3320,Z6770,Z3320,Z3320⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4664,(R (R Z7729 u64 64) u92 92),(R (R Z747 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5479,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2508 113),Z6072,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3574,(R (R Z6981 u24 24) u64 64),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z35,Z3868,(R (R Z7235 u24 24) u122 122),Z35⟩,⟨Z1101,(R Z4837 u72 72),Z1101,Z1101⟩,⟨Z1948,Z5642,Z1948,Z1948⟩,⟨Z2778,(R Z6412 u83 83),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z221 65),Z4248,(R Z7491 u83 83),(R u65 Z221 65)⟩,⟨Z1304,(R (R Z5243 u56 56) u120 120),Z1304,Z1304⟩,⟨(R Z2184 u108 108),(R (R (R Z5743 u56 56) u96 96) u120 120),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u44 Z3066 44),Z6578,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4518 u96 96),(R (R Z7611 u64 64) u83 83),(R Z483 u12 12)⟩,⟨(R u93 Z1497 93),Z5381,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5866,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3373,(R Z6820 u24 24),Z3373,Z3373⟩⟩,⟨⟨Z883,Z4697,(R (R Z7767 u64 64) u122 122),Z883⟩,⟨Z1759,Z5514,Z1759,Z1759⟩,⟨(R u49 Z2525 49),(R Z6128 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3619,Z7044,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3986 u72 72),(R Z7271 u64 64),(R u65 Z67 65)⟩,⟨Z1133,(R (R Z4857 u72 72) u96 96),Z1133,Z1133⟩,⟨Z1974,(R (R Z5668 u56 56) u120 120),Z1974,Z1974⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z6454 u24 24),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z4299 u56 56) u120 120),(R Z7514 u92 92),(R (R Z294 u72 72) u78 78)⟩,⟨(R Z1354 u92 92),Z5270,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u123 Z2235 123),(R (R Z5770 u56 56) u120 120),(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨Z3175,(R Z6626 u64 64),Z3175,Z3175⟩⟩,⟨⟨(R Z537 u12 12),(R Z4551 u96 96),(R (R Z7651 u24 24) u64 64),(R Z537 u12 12)⟩,⟨(R u93 Z1535 93),(R (R Z5414 u56 56) u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z5984 u24 24),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3454,Z6848,Z3454,Z3454⟩⟩,⟨⟨Z932,(R Z4768 u72 72),(R Z7814 u64 64),Z932⟩,⟨Z1818,Z5554,Z1818,Z1818⟩,⟨(R u49 Z2578 49),(R Z6192 u92 92),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3679,(R Z7097 u83 83),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4022 u72 72),(R Z7323 u83 83),(R u65 Z115 65)⟩,⟨Z1166,(R Z4886 u72 72),Z1166,Z1166⟩,⟨(R u39 Z2035 39),Z5695,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2958,(R Z6494 u92 92),Z2958,Z2958⟩⟩,⟨⟨Z340,Z4370,Z7542,Z340⟩,⟨Z1415,(R (R Z5308 u56 56) u120 120),Z1415,Z1415⟩,⟨(R u44 (R Z2267 u12 12) 44),(R (R Z5803 u56 56) u120 120),(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z3245,(R (R Z6708 u64 64) u122 122),Z3245,Z3245⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z4606 u56 56) u120 120),(R Z7691 u92 92),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1593 93),(R (R Z5450 u56 56) u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u80 Z2476 80),(R Z6026 u64 64),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3498,(R Z6906 u92 92),Z3498,Z3498⟩⟩,⟨⟨Z997,(R (R (R Z4795 u56 56) u72 72) u120 120),Z997,Z997⟩,⟨(R u44 Z1835 44),(R (R Z5583 u56 56) u120 120),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R Z2653 u56 56),Z6256,(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3741,(R Z7144 u64 64),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3813,Z7209,(R u65 Z22 65)⟩,⟨(R u29 Z1051 29),(R (R (R Z4822 u56 56) u72 72) u120 120),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1871,Z5615,Z1871,Z1871⟩,⟨(R u113 Z2719 113),Z6378,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z177,Z4214,Z7365,Z177⟩,⟨(R (R (R Z1251 u72 72) u96 96) u120 120),(R (R Z5218 u56 56) u120 120),(R (R (R Z1251 u72 72) u96 96) u120 120),(R (R (R Z1251 u72 72) u96 96) u120 120)⟩,⟨(R u109 Z2128 109),(R Z5722 u96 96),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u123 Z3041 123),Z6540,(R u123 Z3041 123),(R u123 Z3041 123)⟩⟩,⟨⟨(R u65 Z434 65),Z4476,(R Z7589 u83 83),(R u65 Z434 65)⟩,⟨(R u93 Z1485 93),Z5353,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2326 109),Z5850,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3325,(R Z6795 u92 92),Z3325,Z3325⟩⟩,⟨⟨Z768,Z4676,(R Z7738 u122 122),Z768⟩,⟨Z1733,Z5491,Z1733,Z1733⟩,⟨(R u113 Z2512 113),Z6088,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3585,(R (R Z6989 u92 92) u122 122),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3876,(R Z7243 u92 92),(R u1 Z39 1)⟩,⟨Z1114,(R Z4843 u72 72),Z1114,Z1114⟩,⟨Z1957,Z5646,Z1957,Z1957⟩,⟨(R Z2782 u120 120),(R Z6426 u83 83),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u65 Z233 65),Z4262,(R (R Z7498 u83 83) u122 122),(R u65 Z233 65)⟩,⟨Z1315,(R Z5247 u96 96),Z1315,Z1315⟩,⟨(R (R Z2188 u108 108) u122 122),(R (R (R Z5747 u56 56) u96 96) u120 120),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R (R Z3074 u59 59) u64 64),Z6586,(R (R Z3074 u59 59) u64 64),(R (R Z3074 u59 59) u64 64)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4527 u96 96),(R (R (R Z7631 u64 64) u83 83) u122 122),(R u76 Z499 76)⟩,⟨(R u29 Z1501 29),Z5387,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2360 109),(R (R Z5871 u56 56) u120 120),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3393,(R (R Z6828 u24 24) u64 64),Z3393,Z3393⟩⟩,⟨⟨Z906,Z4703,(R Z7775 u64 64),Z906⟩,⟨Z1763,Z5526,Z1763,Z1763⟩,⟨(R u49 Z2529 49),Z6138,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3635,Z7060,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3995 u72 72),(R (R Z7291 u64 64) u122 122),(R u65 Z71 65)⟩,⟨Z1137,(R Z4862 u72 72),Z1137,Z1137⟩,⟨(R u39 Z1983 39),Z5673,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z6462 u24 24),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R Z298 u78 78),Z4322,Z7522,(R Z298 u78 78)⟩,⟨(R Z1358 u122 122),Z5280,(R Z1358 u122 122),(R Z1358 u122 122)⟩,⟨(R u44 Z2245 44),(R (R Z5779 u56 56) u120 120),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3183,Z6660,Z3183,Z3183⟩⟩,⟨⟨(R u76 Z543 76),Z4562,(R Z7661 u24 24),(R u76 Z543 76)⟩,⟨(R u29 Z1555 29),(R (R Z5427 u56 56) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2412 109),Z5990,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3460,Z6859,Z3460,Z3460⟩⟩,⟨⟨Z944,(R Z4774 u72 72),Z944,Z944⟩,⟨(R u44 Z1823 44),(R (R Z5568 u56 56) u120 120),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u49 Z2591 49),Z6214,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3688,(R Z7108 u24 24),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4032 u72 72),(R Z7328 u83 83),(R u65 Z127 65)⟩,⟨(R Z1173 u24 24),(R Z4891 u72 72),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2045,Z5700,Z2045,Z2045⟩,⟨Z2964,(R Z6502 u92 92),Z2964,Z2964⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4403,(R Z7554 u122 122),(R (R Z349 u72 72) u103 103)⟩,⟨Z1422,Z5318,Z1422,Z1422⟩,⟨(R u45 Z2300 45),Z5810,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3293,(R Z6720 u92 92),Z3293,Z3293⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4615,(R Z7697 u92 92),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5457 u96 96),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2490 49),Z6036,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3506,(R Z6947 u24 24),Z3506,Z3506⟩⟩,⟨⟨Z1004,(R Z4800 u72 72),Z1004,Z1004⟩,⟨Z1845,Z5591,Z1845,Z1845⟩,⟨Z2664,Z6274,Z2664,Z2664⟩,⟨Z3761,(R Z7151 u64 64),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3837,(R Z7219 u83 83),(R u65 Z26 65)⟩,⟨(R u93 Z1070 93),(R (R Z4827 u72 72) u96 96),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1917 109),(R (R Z5621 u56 56) u120 120),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2754,(R Z6392 u122 122),Z2754,Z2754⟩⟩,⟨⟨(R u76 Z187 76),Z4228,(R Z7376 u64 64),(R u76 Z187 76)⟩,⟨(R u29 Z1255 29),Z5225,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2145,(R Z5733 u96 96),Z2145,Z2145⟩,⟨(R u123 Z3045 123),Z6552,(R u123 Z3045 123),(R u123 Z3045 123)⟩⟩,⟨⟨(R u65 Z452 65),Z4491,(R (R Z7596 u64 64) u83 83),(R u65 Z452 65)⟩,⟨(R u93 Z1489 93),(R Z5366 u96 96),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2331 45),Z5854,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3337,(R (R Z6806 u24 24) u83 83),Z3337,Z3337⟩⟩,⟨⟨Z830,Z4684,Z7744,Z830⟩,⟨Z1737,Z5500,Z1737,Z1737⟩,⟨(R u113 Z2516 113),Z6108,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3594,(R Z7008 u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,Z7251,(R u1 Z43 1)⟩,⟨(R Z1121 u24 24),(R Z4847 u72 72),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1963,Z5652,Z1963,Z1963⟩,⟨(R Z2786 u120 120),(R Z6434 u83 83),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u14 Z255 14),Z4274,(R Z7503 u24 24),(R u14 Z255 14)⟩,⟨Z1322,Z5255,Z1322,Z1322⟩,⟨(R u44 Z2198 44),(R Z5752 u96 96),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6599 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4535 u96 96),(R (R Z7637 u24 24) u92 92),(R Z510 u78 78)⟩,⟨(R u29 Z1505 29),Z5402,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2383 45),Z5958,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3410,(R Z6833 u92 92),Z3410,Z3410⟩⟩,⟨⟨Z921,(R (R Z4714 u56 56) u120 120),(R Z7793 u64 64),Z921⟩,⟨Z1799,Z5531,Z1799,Z1799⟩,⟨(R u113 Z2549 113),(R Z6160 u122 122),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3642,(R Z7084 u92 92),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4007 u72 72) u96 96),Z7310,(R u1 Z91 1)⟩,⟨Z1143,(R Z4867 u72 72),Z1143,Z1143⟩,⟨(R u39 Z1993 39),Z5678,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R Z2916 u59 59),(R Z6474 u24 24),(R Z2916 u59 59),(R Z2916 u59 59)⟩⟩,⟨⟨Z303,Z4334,Z7531,Z303⟩,⟨Z1365,(R (R Z5294 u56 56) u120 120),Z1365,Z1365⟩,⟨(R u44 Z2253 44),(R (R Z5785 u56 56) u120 120),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R Z3207 u122 122),Z6674,(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨(R u76 Z547 76),Z4580,(R (R Z7666 u24 24) u64 64),(R u76 Z547 76)⟩,⟨(R u29 Z1565 29),Z5436,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2435,Z5998,Z2435,Z2435⟩,⟨Z3465,(R Z6880 u64 64),Z3465,Z3465⟩⟩,⟨⟨Z957,(R Z4782 u72 72),Z957,Z957⟩,⟨(R u44 Z1827 44),Z5572,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u123 (R u113 Z2612 113) 123),Z6238,(R u123 (R u113 Z2612 113) 123),(R u123 (R u113 Z2612 113) 123)⟩,⟨Z3726,(R Z7120 u92 92),Z3726,Z3726⟩⟩⟩,⟨⟨⟨Z147,(R (R (R Z4036 u56 56) u72 72) u120 120),(R Z7333 u24 24),Z147⟩,⟨Z1184,(R (R (R Z4898 u56 56) u72 72) u120 120),Z1184,Z1184⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R Z5704 u56 56) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z2972,(R Z6512 u92 92),Z2972,Z2972⟩⟩,⟨⟨Z354,Z4430,(R (R Z7570 u24 24) u83 83),Z354⟩,⟨Z1431,Z5328,Z1431,Z1431⟩,⟨(R u109 Z2314 109),Z5814,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3312 u96 96) u120 120),Z6734,(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨(R u14 Z689 14),Z4651,(R (R Z7704 u64 64) u92 92),(R u14 Z689 14)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5462 u96 96),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2495 49),(R Z6054 u24 24),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3531,(R Z6956 u122 122),Z3531,Z3531⟩⟩,⟨⟨Z1028,(R Z4806 u72 72),Z1028,Z1028⟩,⟨Z1851,Z5596,Z1851,Z1851⟩,⟨Z2674,(R Z6292 u64 64),Z2674,Z2674⟩,⟨Z3765,(R Z7175 u83 83),Z3765,Z3765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3793,Z7182,(R u1 Z9 1)⟩,⟨(R Z1038 u83 83),(R Z4813 u72 72),(R Z1038 u83 83),(R Z1038 u83 83)⟩,⟨Z1863,(R (R (R Z5604 u56 56) u96 96) u120 120),Z1863,Z1863⟩,⟨(R Z2679 u120 120),(R Z6358 u92 92),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R Z163 u12 12),(R Z4048 u72 72),(R Z7345 u92 92),(R Z163 u12 12)⟩,⟨(R Z1197 u83 83),(R Z4903 u72 72),(R Z1197 u83 83),(R Z1197 u83 83)⟩,⟨(R u45 Z2084 45),(R (R (R Z5713 u56 56) u96 96) u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u123 Z3031 123),(R (R Z6524 u92 92) u122 122),(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨(R Z375 u16 16),Z4447,(R (R Z7578 u83 83) u92 92),(R Z375 u16 16)⟩,⟨(R u29 Z1470 29),(R Z5341 u96 96),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2319 109),(R (R Z5843 u56 56) u120 120),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3317,(R Z6747 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z724,(R (R Z4659 u56 56) u120 120),(R (R Z7720 u92 92) u122 122),Z724⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5476,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2505 49),Z6064,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3564,(R Z6974 u24 24),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3860,(R Z7229 u24 24),(R u65 Z31 65)⟩,⟨(R u93 Z1088 93),(R (R (R Z4834 u56 56) u72 72) u120 120),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1940,Z5635,Z1940,Z1940⟩,⟨Z2769,(R (R Z6406 u83 83) u92 92),Z2769,Z2769⟩⟩,⟨⟨(R u1 Z201 1),Z4242,(R (R Z7396 u64 64) u122 122),(R u1 Z201 1)⟩,⟨(R u93 Z1292 93),Z5238,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2171,(R Z5738 u96 96),Z2171,Z2171⟩,⟨(R u123 Z3050 123),(R Z6568 u64 64),(R u123 Z3050 123),(R u123 Z3050 123)⟩⟩,⟨⟨(R u14 Z476 14),Z4502,(R Z7606 u83 83),(R u14 Z476 14)⟩,⟨(R u93 Z1494 93),Z5375,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z5863 u56 56) u120 120),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3355,(R (R Z6817 u64 64) u83 83),Z3355,Z3355⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4694 u56 56) u120 120),(R Z7760 u122 122),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1753,(R (R Z5505 u56 56) u120 120),Z1753,Z1753⟩,⟨Z2522,(R Z6122 u24 24),Z2522,Z2522⟩,⟨Z3616,(R (R Z7035 u64 64) u122 122),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3886,(R Z7264 u64 64),(R u65 Z64 65)⟩,⟨Z1128,(R (R Z4854 u72 72) u96 96),Z1128,Z1128⟩,⟨Z1971,(R (R (R Z5659 u56 56) u96 96) u120 120),Z1971,Z1971⟩,⟨(R u39 Z2807 39),(R (R Z6450 u24 24) u92 92),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z270,Z4288,(R (R Z7511 u24 24) u64 64),Z270⟩,⟨Z1330,(R Z5265 u96 96),Z1330,Z1330⟩,⟨(R u123 Z2232 123),Z5759,(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6612,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z534 u12 12),(R Z4546 u96 96),(R Z7643 u24 24),(R Z534 u12 12)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5411,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u45 Z2394 45),(R Z5978 u83 83),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3430,Z6840,Z3430,Z3430⟩⟩,⟨⟨Z927,Z4722,(R Z7807 u64 64),Z927⟩,⟨(R Z1814 u103 103),(R (R (R Z5538 u56 56) u96 96) u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2558 113),(R Z6186 u24 24),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3671,Z7091,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4014 u72 72),(R (R Z7320 u24 24) u83 83),(R u1 Z102 1)⟩,⟨Z1148,(R Z4875 u72 72),Z1148,Z1148⟩,⟨Z2030,Z5692,Z2030,Z2030⟩,⟨Z2950,(R (R Z6484 u24 24) u122 122),Z2950,Z2950⟩⟩,⟨⟨(R u39 Z315 39),(R (R Z4354 u56 56) u120 120),(R Z7538 u64 64),(R u39 Z315 39)⟩,⟨(R u123 Z1402 123),Z5304,(R u123 Z1402 123),(R u123 Z1402 123)⟩,⟨(R u44 (R Z2264 u12 12) 44),Z5799,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨(R Z3235 u64 64),(R Z6692 u122 122),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z556,Z4601,(R (R (R Z7686 u24 24) u64 64) u122 122),Z556⟩,⟨(R u93 Z1590 93),Z5445,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u80 Z2470 80),Z6012,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3493,Z6893,Z3493,Z3493⟩⟩,⟨⟨Z991,(R Z4787 u72 72),Z991,Z991⟩,⟨(R u44 Z1832 44),Z5580,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2650 u56 56),(R Z6248 u24 24),(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3735,(R Z7136 u64 64),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3800,(R Z7204 u92 92),(R u65 Z19 65)⟩,⟨Z1042,(R Z4817 u72 72),Z1042,Z1042⟩,⟨(R Z1868 u108 108),Z5610,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2708 113),Z6368,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z167 u12 12),Z4202,Z7357,(R Z167 u12 12)⟩,⟨Z1228,Z5205,Z1228,Z1228⟩,⟨(R u109 Z2116 109),(R Z5718 u96 96),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u123 Z3035 123),Z6534,(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨(R u1 Z408 1),Z4458,(R (R Z7583 u83 83) u92 92),(R u1 Z408 1)⟩,⟨(R u29 Z1477 29),(R (R Z5348 u56 56) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2323 109),(R (R Z5847 u56 56) u120 120),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3321,(R Z6778 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4666,(R (R (R Z7731 u64 64) u92 92) u122 122),(R (R Z748 u13 13) u16 16)⟩,⟨Z1712,Z5480,Z1712,Z1712⟩,⟨(R u113 Z2509 113),Z6080,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3575,(R Z6982 u92 92),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3873,(R Z7239 u92 92),(R u1 Z36 1)⟩,⟨Z1102,(R (R Z4838 u72 72) u96 96),Z1102,Z1102⟩,⟨Z1951,(R (R Z5643 u56 56) u120 120),Z1951,Z1951⟩,⟨Z2779,(R Z6414 u83 83),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z226 65),Z4250,(R Z7492 u83 83),(R u65 Z226 65)⟩,⟨Z1307,Z5244,Z1307,Z1307⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z5744 u96 96),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨Z3067,Z6580,Z3067,Z3067⟩⟩,⟨⟨(R u76 Z488 76),(R Z4519 u96 96),(R Z7619 u83 83),(R u76 Z488 76)⟩,⟨(R u93 Z1498 93),Z5383,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2356 109),Z5867,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3375,(R Z6821 u24 24),Z3375,Z3375⟩⟩,⟨⟨Z894,Z4699,Z7770,Z894⟩,⟨Z1760,Z5516,Z1760,Z1760⟩,⟨(R u49 Z2526 49),Z6130,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3620,Z7047,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3988 u72 72),Z7278,(R u65 Z68 65)⟩,⟨Z1134,(R (R Z4858 u72 72) u96 96),Z1134,Z1134⟩,⟨Z1975,Z5669,Z1975,Z1975⟩,⟨(R Z2835 u120 120),(R Z6456 u24 24),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R Z4300 u56 56) u120 120),(R Z7516 u92 92),(R (R Z295 u72 72) u78 78)⟩,⟨(R (R Z1355 u92 92) u122 122),Z5271,(R (R Z1355 u92 92) u122 122),(R (R Z1355 u92 92) u122 122)⟩,⟨(R Z2237 u108 108),Z5771,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3180 u64 64),(R Z6628 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u76 Z539 76),Z4553,(R Z7652 u24 24),(R u76 Z539 76)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5416,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u45 Z2398 45),(R Z5986 u92 92),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3455,Z6850,Z3455,Z3455⟩⟩,⟨⟨Z933,(R Z4771 u72 72),(R (R Z7816 u64 64) u122 122),Z933⟩,⟨(R u44 Z1820 44),(R (R Z5555 u56 56) u120 120),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2579 49),Z6196,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3680,(R Z7098 u83 83),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4023 u72 72),(R Z7324 u83 83),(R u65 Z116 65)⟩,⟨Z1167,(R Z4887 u72 72),Z1167,Z1167⟩,⟨(R u39 Z2037 39),Z5697,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨Z2959,(R Z6496 u92 92),Z2959,Z2959⟩⟩,⟨⟨Z343,Z4374,(R Z7543 u122 122),Z343⟩,⟨Z1417,(R (R Z5309 u56 56) u120 120),Z1417,Z1417⟩,⟨(R u44 (R Z2268 u12 12) 44),(R (R Z5807 u56 56) u120 120),(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨Z3246,Z6717,Z3246,Z3246⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4607 u56 56) u120 120),(R Z7692 u92 92),(R u76 Z593 76)⟩,⟨(R u93 Z1594 93),Z5452,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u80 Z2477 80),(R Z6027 u64 64),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3500,Z6909,Z3500,Z3500⟩⟩,⟨⟨Z998,(R Z4796 u72 72),Z998,Z998⟩,⟨(R u44 Z1836 44),(R Z5587 u96 96),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R Z2654 u56 56),Z6260,(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3756,Z7146,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3817,(R (R Z7216 u83 83) u92 92),(R u65 Z23 65)⟩,⟨(R u29 Z1056 29),(R Z4823 u72 72),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5616,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2731,Z6380,Z2731,Z2731⟩⟩,⟨⟨(R u76 Z181 76),Z4215,(R Z7367 u122 122),(R u76 Z181 76)⟩,⟨(R (R (R Z1252 u72 72) u96 96) u120 120),Z5220,(R (R (R Z1252 u72 72) u96 96) u120 120),(R (R (R Z1252 u72 72) u96 96) u120 120)⟩,⟨Z2133,(R Z5723 u96 96),Z2133,Z2133⟩,⟨(R u123 Z3042 123),Z6546,(R u123 Z3042 123),(R u123 Z3042 123)⟩⟩,⟨⟨(R u65 Z440 65),Z4479,(R Z7591 u83 83),(R u65 Z440 65)⟩,⟨(R u93 Z1486 93),Z5354,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2328 109),Z5851,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3328,Z6798,Z3328,Z3328⟩⟩,⟨⟨Z776,(R (R Z4679 u56 56) u120 120),(R Z7740 u64 64),Z776⟩,⟨Z1734,Z5494,Z1734,Z1734⟩,⟨(R u113 Z2513 113),(R Z6092 u122 122),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3587,(R (R Z6991 u64 64) u92 92),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3878,(R (R Z7245 u92 92) u122 122),(R u1 Z40 1)⟩,⟨(R Z1116 u24 24),(R Z4844 u72 72),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1960,(R (R Z5647 u56 56) u120 120),Z1960,Z1960⟩,⟨(R Z2783 u120 120),(R Z6428 u83 83),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z244,Z4266,(R (R Z7500 u64 64) u83 83),Z244⟩,⟨Z1316,Z5249,Z1316,Z1316⟩,⟨Z2189,(R (R (R Z5748 u56 56) u96 96) u120 120),Z2189,Z2189⟩,⟨(R u123 Z3083 123),Z6588,(R u123 Z3083 123),(R u123 Z3083 123)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4531 u96 96),(R (R Z7633 u24 24) u92 92),(R u76 Z500 76)⟩,⟨(R u29 Z1502 29),Z5397,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2361 109),Z5935,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3395,(R Z6829 u92 92),Z3395,Z3395⟩⟩,⟨⟨Z907,Z4704,(R Z7784 u122 122),Z907⟩,⟨Z1765,Z5527,Z1765,Z1765⟩,⟨(R u49 Z2530 49),Z6148,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3637,(R Z7067 u64 64),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z88,(R Z3998 u72 72),(R Z7307 u83 83),Z88⟩,⟨Z1138,(R (R (R Z4864 u56 56) u72 72) u120 120),Z1138,Z1138⟩,⟨(R u39 Z1984 39),Z5675,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R Z2839 u103 103),(R Z6464 u24 24),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R Z4326 u96 96),Z7523,(R (R Z299 u72 72) u78 78)⟩,⟨(R (R Z1359 u92 92) u122 122),(R (R Z5281 u56 56) u120 120),(R (R Z1359 u92 92) u122 122),(R (R Z1359 u92 92) u122 122)⟩,⟨(R u44 Z2247 44),Z5782,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3199,(R Z6664 u122 122),Z3199,Z3199⟩⟩,⟨⟨(R u76 Z544 76),Z4564,(R Z7662 u24 24),(R u76 Z544 76)⟩,⟨(R u29 Z1556 29),(R Z5432 u96 96),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2420 109),Z5992,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3462,(R Z6862 u64 64),Z3462,Z3462⟩⟩,⟨⟨Z953,(R Z4777 u72 72),Z953,Z953⟩,⟨Z1824,Z5569,Z1824,Z1824⟩,⟨(R u113 Z2602 113),Z6216,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3716,(R Z7109 u24 24),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4033 u56 56) u72 72) u120 120),(R (R Z7329 u83 83) u122 122),(R u65 Z129 65)⟩,⟨Z1178,(R (R (R Z4894 u56 56) u72 72) u120 120),Z1178,Z1178⟩,⟨Z2048,Z5701,Z2048,Z2048⟩,⟨Z2965,(R Z6503 u92 92),Z2965,Z2965⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4418,(R Z7556 u64 64),(R (R Z350 u72 72) u103 103)⟩,⟨Z1424,Z5320,Z1424,Z1424⟩,⟨(R u45 Z2306 45),(R (R Z5811 u56 56) u120 120),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3296,Z6723,Z3296,Z3296⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4616,(R Z7699 u92 92),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5459 u96 96),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2492 49),Z6040,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3521,(R Z6948 u92 92),Z3521,Z3521⟩⟩,⟨⟨Z1005,(R (R Z4802 u72 72) u96 96),Z1005,Z1005⟩,⟨Z1847,Z5592,Z1847,Z1847⟩,⟨Z2668,Z6280,Z2668,Z2668⟩,⟨Z3762,(R Z7160 u122 122),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3843,(R Z7221 u83 83),(R u65 Z27 65)⟩,⟨(R u93 Z1076 93),(R Z4828 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1920 u103 103),Z5622,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2755 u56 56),(R Z6398 u64 64),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R Z190 u72 72),Z4230,Z7383,(R Z190 u72 72)⟩,⟨(R u29 Z1266 29),Z5230,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u44 Z2150 44),(R (R (R Z5734 u56 56) u96 96) u120 120),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u123 Z3046 123),Z6556,(R u123 Z3046 123),(R u123 Z3046 123)⟩⟩,⟨⟨Z455,Z4492,(R Z7597 u83 83),Z455⟩,⟨(R u93 Z1490 93),(R Z5368 u96 96),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2332 45),Z5856,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3339,(R (R Z6807 u83 83) u92 92),Z3339,Z3339⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4686,(R Z7745 u122 122),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1749,Z5501,Z1749,Z1749⟩,⟨(R u113 Z2517 113),Z6114,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3595,Z7010,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3882,Z7252,(R u1 Z44 1)⟩,⟨Z1122,(R Z4848 u72 72),Z1122,Z1122⟩,⟨Z1966,(R Z5653 u96 96),Z1966,Z1966⟩,⟨Z2787,(R Z6436 u83 83),Z2787,Z2787⟩⟩,⟨⟨(R u14 Z258 14),Z4276,(R Z7504 u24 24),(R u14 Z258 14)⟩,⟨Z1323,Z5256,Z1323,Z1323⟩,⟨(R Z2215 u59 59),Z5754,(R Z2215 u59 59),(R Z2215 u59 59)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6600 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z512,(R Z4536 u96 96),(R (R Z7638 u24 24) u92 92),Z512⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z5404 u56 56) u120 120),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z5960,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3413,(R Z6834 u92 92),Z3413,Z3413⟩⟩,⟨⟨Z922,(R (R Z4715 u56 56) u120 120),(R (R Z7795 u64 64) u122 122),Z922⟩,⟨Z1800,(R Z5532 u96 96),Z1800,Z1800⟩,⟨(R u113 Z2551 113),(R Z6166 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3644,Z7085,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4009 u72 72),Z7311,(R u1 Z92 1)⟩,⟨Z1144,(R Z4869 u72 72),Z1144,Z1144⟩,⟨(R u39 Z1996 39),Z5679,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u123 (R u113 Z2933 113) 123),(R Z6476 u24 24),(R u123 (R u113 Z2933 113) 123),(R u123 (R u113 Z2933 113) 123)⟩⟩,⟨⟨Z308,Z4336,Z7533,Z308⟩,⟨Z1366,Z5295,Z1366,Z1366⟩,⟨(R u44 Z2254 44),Z5786,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3208,Z6676,Z3208,Z3208⟩⟩,⟨⟨(R u76 Z548 76),Z4583,(R (R Z7677 u24 24) u64 64),(R u76 Z548 76)⟩,⟨(R u29 Z1566 29),(R (R Z5439 u56 56) u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u44 Z2440 44),Z6000,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3467,(R (R Z6882 u64 64) u122 122),Z3467,Z3467⟩⟩,⟨⟨Z959,(R Z4783 u72 72),Z959,Z959⟩,⟨Z1828,(R (R Z5573 u56 56) u120 120),Z1828,Z1828⟩,⟨(R u113 Z2613 113),Z6240,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3729,(R Z7122 u92 92),Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z148,(R Z4042 u72 72),(R Z7335 u24 24),Z148⟩,⟨Z1190,(R (R (R Z4899 u56 56) u72 72) u120 120),Z1190,Z1190⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z5705,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u123 Z3026 123),(R Z6514 u92 92),(R u123 Z3026 123),(R u123 Z3026 123)⟩⟩,⟨⟨Z357,Z4434,(R (R Z7572 u24 24) u83 83),Z357⟩,⟨(R Z1437 u12 12),Z5335,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u109 Z2315 109),Z5815,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3313 u96 96),(R Z6735 u83 83),(R Z3313 u96 96),(R Z3313 u96 96)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4652,(R Z7706 u92 92),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5463 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2496 49),(R Z6055 u24 24),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3536,(R Z6958 u64 64),Z3536,Z3536⟩⟩,⟨⟨Z1031,(R (R (R Z4809 u56 56) u72 72) u120 120),Z1031,Z1031⟩,⟨Z1854,Z5597,Z1854,Z1854⟩,⟨(R Z2675 u120 120),(R Z6350 u83 83),(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3767,(R Z7176 u24 24),Z3767,Z3767⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3794,(R Z7187 u64 64),(R u1 Z11 1)⟩,⟨(R (R Z1039 u83 83) u92 92),(R Z4814 u72 72),(R (R Z1039 u83 83) u92 92),(R (R Z1039 u83 83) u92 92)⟩,⟨(R Z1865 u108 108),(R Z5605 u96 96),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2680 u120 120),(R Z6359 u92 92),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z164,Z4190,(R Z7347 u92 92),Z164⟩,⟨Z1198,Z5196,Z1198,Z1198⟩,⟨(R u45 Z2095 45),(R Z5714 u96 96),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u123 Z3032 123),(R (R Z6530 u64 64) u92 92),(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4450,(R (R Z7579 u83 83) u92 92),(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 Z1472 29),Z5342,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2320 109),Z5844,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3318,(R Z6763 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R Z4660 u56 56) u120 120),(R (R Z7722 u64 64) u92 92),(R (R Z745 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5477 u56 56) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2506 113),Z6068,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3566,(R Z6977 u24 24),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3861,(R Z7230 u24 24),(R u65 Z32 65)⟩,⟨Z1091,(R Z4835 u72 72),Z1091,Z1091⟩,⟨Z1943,Z5638,Z1943,Z1943⟩,⟨Z2770,(R (R Z6408 u83 83) u92 92),Z2770,Z2770⟩⟩,⟨⟨(R u1 Z206 1),Z4244,(R (R Z7489 u24 24) u83 83),(R u1 Z206 1)⟩,⟨(R u93 Z1293 93),Z5240,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2180,(R (R (R Z5739 u56 56) u96 96) u120 120),Z2180,Z2180⟩,⟨(R u123 Z3051 123),Z6570,(R u123 Z3051 123),(R u123 Z3051 123)⟩⟩,⟨⟨(R u14 Z477 14),Z4506,(R Z7607 u83 83),(R u14 Z477 14)⟩,⟨(R u93 Z1495 93),(R (R Z5378 u56 56) u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2337 45),(R (R Z5864 u56 56) u120 120),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3357,(R (R Z6818 u24 24) u92 92),Z3357,Z3357⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4695 u56 56) u120 120),(R Z7762 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1755,Z5508,Z1755,Z1755⟩,⟨(R u49 Z2523 49),(R Z6124 u24 24),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3617,Z7039,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3895 u72 72),Z7266,(R u65 Z65 65)⟩,⟨Z1131,(R (R (R (R Z4855 u56 56) u72 72) u96 96) u120 120),Z1131,Z1131⟩,⟨Z1972,(R Z5660 u96 96),Z1972,Z1972⟩,⟨Z2828,(R (R Z6451 u24 24) u92 92),Z2828,Z2828⟩⟩,⟨⟨Z283,(R (R Z4297 u56 56) u120 120),(R Z7512 u92 92),Z283⟩,⟨Z1341,(R Z5266 u96 96),Z1341,Z1341⟩,⟨Z2233,Z5760,Z2233,Z2233⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6616,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z535 u12 12),(R Z4547 u96 96),(R Z7644 u24 24),(R Z535 u12 12)⟩,⟨(R u93 Z1531 93),(R (R Z5412 u56 56) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2395 45),(R Z5980 u83 83),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3451,Z6842,Z3451,Z3451⟩⟩,⟨⟨Z930,Z4730,(R Z7809 u122 122),Z930⟩,⟨Z1815,(R (R Z5547 u56 56) u120 120),Z1815,Z1815⟩,⟨Z2575,(R Z6187 u24 24),Z2575,Z2575⟩,⟨Z3672,(R Z7092 u122 122),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4015 u72 72),(R (R Z7321 u83 83) u92 92),(R u1 Z103 1)⟩,⟨Z1160,(R Z4884 u72 72),Z1160,Z1160⟩,⟨(R u39 Z2032 39),Z5693,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2952,(R (R Z6490 u24 24) u64 64),Z2952,Z2952⟩⟩,⟨⟨(R u39 Z320 39),Z4362,Z7540,(R u39 Z320 39)⟩,⟨(R (R Z1407 u83 83) u92 92),Z5306,(R (R Z1407 u83 83) u92 92),(R (R Z1407 u83 83) u92 92)⟩,⟨(R u44 (R Z2265 u12 12) 44),Z5801,(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨(R u123 Z3242 123),(R Z6700 u64 64),(R u123 Z3242 123),(R u123 Z3242 123)⟩⟩,⟨⟨Z557,Z4603,(R Z7688 u92 92),Z557⟩,⟨(R u93 Z1591 93),Z5447,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u80 Z2471 80),Z6016,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3495,(R Z6904 u83 83),Z3495,Z3495⟩⟩,⟨⟨Z992,(R Z4790 u72 72),Z992,Z992⟩,⟨(R u44 Z1833 44),(R (R Z5581 u56 56) u120 120),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2651 u56 56),(R Z6250 u92 92),(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3737,Z7137,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3810,Z7206,(R u65 Z20 65)⟩,⟨(R u29 Z1044 29),(R Z4819 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1869 u108 108),(R (R Z5613 u56 56) u120 120),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2713 113),Z6370,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u76 Z175 76),Z4206,(R Z7361 u64 64),(R u76 Z175 76)⟩,⟨(R (R Z1248 u72 72) u96 96),Z5213,(R (R Z1248 u72 72) u96 96),(R (R Z1248 u72 72) u96 96)⟩,⟨(R u109 Z2121 109),(R Z5720 u96 96),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u123 Z3037 123),Z6536,(R u123 Z3037 123),(R u123 Z3037 123)⟩⟩,⟨⟨(R u1 Z414 1),Z4462,(R (R (R Z7585 u83 83) u92 92) u122 122),(R u1 Z414 1)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5349,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2324 109),(R (R Z5848 u56 56) u120 120),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3323,(R Z6793 u83 83),Z3323,Z3323⟩⟩,⟨⟨(R u80 Z755 80),Z4670,Z7733,(R u80 Z755 80)⟩,⟨Z1723,Z5489,Z1723,Z1723⟩,⟨(R u113 Z2510 113),Z6082,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3581,(R Z6984 u92 92),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3874,(R Z7240 u92 92),(R u1 Z37 1)⟩,⟨Z1105,(R Z4840 u72 72),Z1105,Z1105⟩,⟨Z1953,Z5644,Z1953,Z1953⟩,⟨Z2780,(R Z6416 u83 83),Z2780,Z2780⟩⟩,⟨⟨(R u65 Z227 65),Z4252,(R Z7493 u83 83),(R u65 Z227 65)⟩,⟨Z1309,Z5245,Z1309,Z1309⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z5745 u96 96),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u44 Z3068 44),Z6582,(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4525 u96 96),(R (R Z7620 u83 83) u122 122),(R u76 Z489 76)⟩,⟨(R u93 Z1499 93),Z5385,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2357 109),Z5868,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3382,(R Z6823 u24 24),Z3382,Z3382⟩⟩,⟨⟨Z897,Z4701,Z7771,Z897⟩,⟨Z1761,(R (R Z5517 u56 56) u120 120),Z1761,Z1761⟩,⟨(R u49 Z2527 49),Z6132,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3632,Z7054,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3991 u72 72),(R Z7280 u122 122),(R u65 Z69 65)⟩,⟨Z1135,(R Z4859 u72 72),Z1135,Z1135⟩,⟨Z1976,Z5670,Z1976,Z1976⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6458 u24 24),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z296 u72 72),Z4314,(R (R Z7519 u92 92) u122 122),(R Z296 u72 72)⟩,⟨(R (R Z1356 u92 92) u122 122),(R (R Z5273 u56 56) u120 120),(R (R Z1356 u92 92) u122 122),(R (R Z1356 u92 92) u122 122)⟩,⟨(R u44 Z2243 44),Z5773,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R Z3181 u64 64),Z6654,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u76 Z541 76),Z4556,(R Z7654 u24 24),(R u76 Z541 76)⟩,⟨Z1553,Z5424,Z1553,Z1553⟩,⟨(R u109 Z2409 109),(R Z5987 u92 92),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3456,(R Z6855 u64 64),Z3456,Z3456⟩⟩,⟨⟨Z934,(R Z4772 u72 72),(R (R Z7841 u64 64) u122 122),Z934⟩,⟨Z1821,Z5556,Z1821,Z1821⟩,⟨(R u49 Z2587 49),Z6200,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3682,(R Z7101 u83 83),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4027 u72 72),(R Z7326 u83 83),(R u65 Z118 65)⟩,⟨(R Z1169 u24 24),(R Z4888 u72 72),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u39 Z2039 39),(R (R Z5698 u56 56) u120 120),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z2961,(R Z6498 u92 92),Z2961,Z2961⟩⟩,⟨⟨(R Z347 u72 72),(R Z4378 u96 96),(R Z7545 u64 64),(R Z347 u72 72)⟩,⟨Z1418,Z5310,Z1418,Z1418⟩,⟨(R u45 Z2297 45),Z5808,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3261,(R Z6718 u83 83),Z3261,Z3261⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z4608 u56 56) u120 120),(R (R Z7694 u92 92) u122 122),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1595 93),(R Z5454 u96 96),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u80 Z2481 80),(R Z6028 u64 64),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3503,Z6924,Z3503,Z3503⟩⟩,⟨⟨Z999,(R Z4797 u72 72),Z999,Z999⟩,⟨Z1837,Z5588,Z1837,Z1837⟩,⟨Z2662,Z6264,Z2662,Z2662⟩,⟨Z3758,Z7147,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3823,(R Z7217 u83 83),(R u65 Z24 65)⟩,⟨(R u29 Z1057 29),(R Z4825 u72 72),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u109 Z1905 109),Z5618,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2734,Z6382,Z2734,Z2734⟩⟩,⟨⟨(R u76 Z182 76),Z4220,(R Z7369 u64 64),(R u76 Z182 76)⟩,⟨(R (R (R Z1253 u72 72) u96 96) u120 120),Z5221,(R (R (R Z1253 u72 72) u96 96) u120 120),(R (R (R Z1253 u72 72) u96 96) u120 120)⟩,⟨Z2136,(R Z5724 u96 96),Z2136,Z2136⟩,⟨(R u123 Z3043 123),Z6548,(R u123 Z3043 123),(R u123 Z3043 123)⟩⟩,⟨⟨(R u65 Z441 65),Z4486,(R Z7592 u83 83),(R u65 Z441 65)⟩,⟨(R u93 Z1487 93),Z5358,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2329,Z5852,Z2329,Z2329⟩,⟨Z3333,Z6800,Z3333,Z3333⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z4680 u56 56) u120 120),Z7742,(R u80 (R u76 Z810 76) 80)⟩,⟨Z1735,(R (R Z5495 u56 56) u120 120),Z1735,Z1735⟩,⟨(R u113 Z2514 113),(R Z6098 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3589,Z6993,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3879,(R (R Z7247 u64 64) u92 92),(R u1 Z41 1)⟩,⟨(R Z1118 u24 24),(R (R (R Z4845 u56 56) u72 72) u120 120),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1961,(R (R Z5648 u56 56) u120 120),Z1961,Z1961⟩,⟨(R Z2784 u120 120),(R Z6430 u83 83),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z247,(R Z4269 u96 96),(R (R Z7501 u24 24) u92 92),Z247⟩,⟨Z1317,Z5252,Z1317,Z1317⟩,⟨(R u44 Z2193 44),(R (R (R Z5749 u56 56) u96 96) u120 120),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R (R (R Z3104 u92 92) u108 108) u122 122),(R Z6592 u122 122),(R (R (R Z3104 u92 92) u108 108) u122 122),(R (R (R Z3104 u92 92) u108 108) u122 122)⟩⟩,⟨⟨(R u76 Z501 76),(R Z4533 u96 96),(R (R Z7634 u24 24) u92 92),(R u76 Z501 76)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z5399 u56 56) u120 120),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2363 109),Z5954,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3397,(R Z6830 u92 92),Z3397,Z3397⟩⟩,⟨⟨Z908,(R (R Z4710 u56 56) u120 120),(R Z7786 u64 64),Z908⟩,⟨(R u39 Z1770 39),(R (R Z5528 u56 56) u120 120),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2531 49),Z6150,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3639,(R Z7082 u83 83),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4002 u72 72),(R Z7308 u24 24),(R u1 Z89 1)⟩,⟨Z1140,(R Z4865 u72 72),Z1140,Z1140⟩,⟨(R u39 Z1987 39),(R (R Z5676 u56 56) u120 120),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2893,(R Z6470 u24 24),Z2893,Z2893⟩⟩,⟨⟨Z300,Z4330,Z7525,Z300⟩,⟨Z1360,Z5283,Z1360,Z1360⟩,⟨(R u44 Z2248 44),(R (R Z5783 u56 56) u120 120),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R Z3205 u122 122),(R Z6670 u64 64),(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨(R u76 Z545 76),Z4565,(R Z7663 u24 24),(R u76 Z545 76)⟩,⟨(R u29 Z1557 29),Z5433,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2421 109),Z5994,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3463,(R Z6873 u64 64),Z3463,Z3463⟩⟩,⟨⟨Z954,(R (R (R Z4780 u56 56) u72 72) u120 120),Z954,Z954⟩,⟨Z1825,Z5570,Z1825,Z1825⟩,⟨(R u123 (R u113 Z2603 113) 123),(R Z6224 u122 122),(R u123 (R u113 Z2603 113) 123),(R u123 (R u113 Z2603 113) 123)⟩,⟨Z3719,(R Z7110 u24 24),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z139 u83 83),(R (R (R Z4034 u56 56) u72 72) u120 120),(R (R Z7331 u64 64) u83 83),(R Z139 u83 83)⟩,⟨Z1182,(R Z4895 u72 72),Z1182,Z1182⟩,⟨Z2067,(R (R Z5702 u56 56) u120 120),Z2067,Z2067⟩,⟨Z2969,(R Z6504 u92 92),Z2969,Z2969⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4422,(R (R (R Z7567 u24 24) u83 83) u92 92),(R (R Z351 u72 72) u103 103)⟩,⟨Z1426,(R (R Z5323 u56 56) u120 120),Z1426,Z1426⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z5812 u56 56) u120 120),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3302,Z6725,Z3302,Z3302⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4620,(R Z7700 u92 92),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z5460 u56 56) u96 96) u120 120),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2493 49),Z6046,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3525,Z6950,Z3525,Z3525⟩⟩,⟨⟨Z1009,(R Z4803 u72 72),Z1009,Z1009⟩,⟨Z1848,Z5593,Z1848,Z1848⟩,⟨Z2669,(R Z6284 u122 122),Z2669,Z2669⟩,⟨Z3763,(R (R Z7171 u64 64) u122 122),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3847,(R Z7222 u83 83),(R u65 Z28 65)⟩,⟨(R u93 Z1077 93),(R Z4829 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1924,Z5624,Z1924,Z1924⟩,⟨(R Z2756 u56 56),(R Z6400 u64 64),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z194,Z4232,(R Z7385 u122 122),Z194⟩,⟨(R u93 Z1281 93),(R (R Z5231 u56 56) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 Z2151 44),(R Z5735 u96 96),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u123 Z3047 123),(R Z6560 u122 122),(R u123 Z3047 123),(R u123 Z3047 123)⟩⟩,⟨⟨Z459,Z4494,(R Z7599 u83 83),Z459⟩,⟨(R u93 Z1491 93),(R (R (R Z5369 u56 56) u96 96) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z5858 u56 56) u120 120),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3341,(R Z6809 u83 83),Z3341,Z3341⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4687,(R Z7747 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1750,Z5502,Z1750,Z1750⟩,⟨(R u113 Z2518 113),Z6115,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3613,(R Z7013 u122 122),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3883,(R Z7256 u64 64),(R u1 Z45 1)⟩,⟨Z1124,(R (R Z4849 u72 72) u96 96),Z1124,Z1124⟩,⟨Z1967,(R Z5654 u96 96),Z1967,Z1967⟩,⟨(R u39 Z2801 39),(R (R Z6440 u83 83) u122 122),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u14 Z261 14),Z4278,(R Z7506 u24 24),(R u14 Z261 14)⟩,⟨Z1327,Z5257,Z1327,Z1327⟩,⟨(R u123 Z2229 123),Z5755,(R u123 Z2229 123),(R u123 Z2229 123)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6606,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z524,(R (R (R Z4538 u56 56) u96 96) u120 120),(R (R Z7639 u24 24) u92 92),Z524⟩,⟨(R u29 Z1507 29),(R (R Z5408 u56 56) u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2385 45),Z5968,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3417,(R (R Z6836 u92 92) u122 122),Z3417,Z3417⟩⟩,⟨⟨Z923,(R (R Z4716 u56 56) u120 120),Z7803,Z923⟩,⟨Z1801,(R Z5533 u96 96),Z1801,Z1801⟩,⟨(R u113 Z2552 113),(R Z6168 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3647,Z7086,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4010 u72 72),Z7312,(R u1 Z99 1)⟩,⟨Z1145,(R (R (R Z4872 u56 56) u72 72) u120 120),Z1145,Z1145⟩,⟨(R u39 Z1998 39),Z5688,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u123 (R u113 Z2934 113) 123),(R Z6478 u24 24),(R u123 (R u113 Z2934 113) 123),(R u123 (R u113 Z2934 113) 123)⟩⟩,⟨⟨(R u39 Z309 39),Z4342,Z7534,(R u39 Z309 39)⟩,⟨Z1368,Z5296,Z1368,Z1368⟩,⟨(R u44 Z2256 44),Z5788,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R Z3209 u122 122),(R Z6678 u122 122),(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨Z550,Z4596,(R (R Z7679 u24 24) u122 122),Z550⟩,⟨(R u29 Z1567 29),Z5441,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u44 Z2446 44),Z6006,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3488,Z6887,Z3488,Z3488⟩⟩,⟨⟨Z960,(R Z4784 u72 72),Z960,Z960⟩,⟨(R u44 Z1829 44),(R (R Z5577 u56 56) u120 120),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u123 (R u113 Z2615 113) 123),(R Z6242 u83 83),(R u123 (R u113 Z2615 113) 123),(R u123 (R u113 Z2615 113) 123)⟩,⟨Z3730,(R (R Z7125 u92 92) u122 122),Z3730,Z3730⟩⟩⟩,⟨⟨⟨Z154,(R Z4043 u72 72),(R Z7337 u24 24),Z154⟩,⟨Z1194,(R (R (R Z4900 u56 56) u72 72) u120 120),Z1194,Z1194⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z5708 u96 96),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u123 Z3028 123),(R Z6516 u92 92),(R u123 Z3028 123),(R u123 Z3028 123)⟩⟩,⟨⟨Z360,Z4435,(R (R Z7573 u24 24) u83 83),Z360⟩,⟨(R Z1438 u12 12),(R (R Z5336 u56 56) u120 120),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u109 Z2316 109),Z5816,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3314 u96 96) u120 120),(R Z6736 u24 24),(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4654,(R Z7707 u92 92),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5466,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2497 49),(R Z6056 u24 24),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3538,(R Z6961 u83 83),Z3538,Z3538⟩⟩,⟨⟨Z1034,(R Z4810 u72 72),Z1034,Z1034⟩,⟨Z1856,(R Z5598 u96 96),Z1856,Z1856⟩,⟨(R Z2676 u120 120),(R Z6352 u83 83),(R Z2676 u120 120),(R Z2676 u120 120)⟩,⟨Z3769,Z7178,Z3769,Z3769⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35047 ok35047)
