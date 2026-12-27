import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s42160 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424597) (lf 13153894448) (lf 57349)) (node (lf 30239724199943) (lf 1135030259721961539) (lf 30239724199943) (lf 30239724199943)) (node (lf 8412670172896167502018) (lf 9298059828740921819182) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369543845) (lf 1130538757407031332) (lf 15369543845) (lf 15369543845))) (node (node (lf 9740205138888510980100) (lf 819744752043212816) (lf 1153056755543883812) (lf 9740205138888510980100)) (node (lf 130303739076749) (lf 9298023783451228373008) (lf 130303739076749) (lf 130303739076749)) (node (lf 7315496973) (lf 7822338327135587500096) (lf 7315496973) (lf 7315496973)) (node (lf 17248936173) (lf 1130538759554515012) (lf 17248936173) (lf 17248936173))) (node (node (lf 96217938911371) (lf 94568939159596) (lf 8560262136579375169606) (lf 96217938911371)) (node (lf 34638441930791) (lf 9298023791147809767454) (lf 34638441930791) (lf 34638441930791)) (node (lf 8117540287063797563540) (lf 16845471756) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2056427) (lf 127552476479496) (lf 2056427) (lf 2056427))) (node (node (lf 118208171532435) (lf 963870386754863158) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094074925) (lf 7084333445201925619756) (lf 4094074925) (lf 4094074925)) (node (lf 2056403) (lf 1130538756333289492) (lf 2056403) (lf 2056403)) (node (lf 3408159) (lf 9076770938758344933388) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1335443) (lf 3490145) (lf 135252279214136) (lf 1335443)) (node (lf 8486322024707362447522) (lf 92368640835600) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1646665) (lf 1135007169977434164) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 1130534359494672422) (lf 15638257831) (lf 15638257831))) (node (node (lf 11342585993) (lf 1008885487811190800) (lf 891820483057057840) (lf 11342585993)) (node (lf 91276186993368266130636814) (lf 774711505488019486) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 909387) (lf 8265105225299742343240) (lf 909387) (lf 909387)) (node (lf 9224480056519836713138) (lf 140754334302278) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1140957193) (lf 1008913530458210348) (lf 9076843038133824847960) (lf 1140957193)) (node (lf 135802102669463) (lf 783720904437121068) (lf 135802102669463) (lf 135802102669463)) (node (lf 12618104419007622332438) (lf 1062934733606715404) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 25636487230) (lf 9076680864566774104072) (lf 25636487230) (lf 25636487230))) (node (node (lf 101165137297544) (lf 954868685058244672) (lf 101165137297544) (lf 101165137297544)) (node (lf 4228309023) (lf 7822239236948668891180) (lf 4228309023) (lf 4228309023)) (node (lf 141302345490649) (lf 1130537656955863062) (lf 141302345490649) (lf 141302345490649)) (node (lf 3326247) (lf 891790796242944014) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074084997) (lf 3482023) (lf 17181491270) (lf 11074084997)) (node (lf 1044928033423917192) (lf 7895981161854204739600) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57729259970569) (lf 963886874261880884) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449976939) (lf 138004547862576) (lf 7449976939) (lf 7449976939))) (node (node (lf 3020038157) (lf 900806791725080606) (lf 1108019656671526960) (lf 3020038157)) (node (lf 26941189365777) (lf 7822194193255813709854) (lf 26941189365777) (lf 26941189365777)) (node (lf 6510190609) (lf 1130485978969063432) (lf 6510190609) (lf 6510190609)) (node (lf 138554908639444) (lf 1130538761970434152) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 12013707411) (lf 954858784151855150) (lf 12013707411) (lf 12013707411)) (node (lf 12953526455) (lf 109962437656628) (lf 12953526455) (lf 12953526455)) (node (lf 53332287348821) (lf 1130494775464869902) (lf 53332287348821) (lf 53332287348821)) (node (lf 3482023) (lf 9003074032256896827400) (lf 3482023) (lf 3482023))) (node (node (lf 157232243326990) (lf 954873077803057187) (lf 157232243326990) (lf 157232243326990)) (node (lf 1441187619047702584) (lf 8265060173910305767468) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876163) (lf 15570526312) (lf 1876163) (lf 1876163)) (node (lf 3522869) (lf 9002893894868871446548) (lf 3522869) (lf 3522869)))) (node (node (node (lf 2617434119) (lf 3383707) (lf 17181884534) (lf 2617434119)) (node (lf 24741897609229) (lf 954842291477315600) (lf 24741897609229) (lf 24741897609229)) (node (lf 972888033719779464) (lf 9298059833138968330294) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15906676909) (lf 1130537659237564472) (lf 15906676909) (lf 15906676909))) (node (node (lf 918828891447050372) (lf 11275624500) (lf 1153049060304551992) (lf 918828891447050372)) (node (lf 29140480991253) (lf 954849988058710046) (lf 29140480991253) (lf 29140480991253)) (node (lf 48933972254741) (lf 1044920334828765192) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986913385) (lf 78074452492296) (lf 7986913385) (lf 7986913385))) (node (node (lf 30238650327047) (lf 116553870114851) (lf 30238650327047) (lf 30238650327047)) (node (lf 1564851) (lf 918844286421270600) (lf 1564851) (lf 1564851)) (node (lf 15101272277) (lf 738675560972320788) (lf 15101272277) (lf 15101272277)) (node (lf 3490065) (lf 6789140486433576091660) (lf 3490065) (lf 3490065))) (node (node (lf 1368227) (lf 1008918473160097859) (lf 1368227) (lf 1368227)) (node (lf 1614019) (lf 7084369475098456277038) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 1130504672546062372) (lf 7047258149) (lf 7047258149)) (node (lf 3178821) (lf 101166076067876) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1106053) (lf 3424599) (lf 15838576688) (lf 1106053)) (node (lf 10847144912192639614982) (lf 6420178585559972954128) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8412670172895966150788) (lf 7896161322331974303790) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986815079) (lf 1130504672680280102) (lf 7986815079) (lf 7986815079))) (node (node (lf 9731907719) (lf 864770297789153296) (lf 9076626837863919976486) (lf 9731907719)) (node (lf 1062944631225090188) (lf 8265042144118633463824) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 112713566560397) (lf 7896161332227578953792) (lf 112713566560397) (lf 112713566560397)) (node (lf 140753462198504) (lf 1130522267014070342) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 783705509597364358) (lf 878307491996762156) (lf 9076770970644182138950) (lf 783705509597364358)) (node (lf 65424633258023) (lf 8265042151815214858270) (lf 65424633258023) (lf 65424633258023)) (node (lf 9003002018649834291348) (lf 1130494775330652172) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1711436585663037500) (lf 17180983304) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 118209782145159) (lf 1008906383028650038) (lf 118209782145159) (lf 118209782145159)) (node (lf 8389107757) (lf 8264925065921484406828) (lf 8389107757) (lf 8389107757)) (node (lf 9224371956932425629850) (lf 85222217875478) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3522847) (lf 91268994875406) (lf 3522847) (lf 3522847)))) (node (node (node (lf 872488965) (lf 3228003) (lf 127556503011396) (lf 872488965)) (node (lf 101716168335525) (lf 918826692624613392) (lf 101716168335525) (lf 101716168335525)) (node (lf 40136939708425) (lf 963875879145439284) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781959) (lf 1130538757541249062) (lf 16577781959) (lf 16577781959))) (node (node (lf 7379454313395251101828) (lf 1135014318145765392) (lf 1107993268392067120) (lf 7379454313395251101828)) (node (lf 96218744414351) (lf 864783498035593246) (lf 96218744414351) (lf 96218744414351)) (node (lf 5033746447) (lf 8265096220299510841420) (lf 5033746447) (lf 5033746447)) (node (lf 8389566549) (lf 1071975468972752984) (lf 8389566549) (lf 8389566549))) (node (node (lf 79724190736521) (lf 95668450787374) (lf 9076897090125446414440) (lf 79724190736521)) (node (lf 9076653869361651925158) (lf 900814494748966956) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116164807) (lf 1098963530625744908) (lf 135804116164807) (lf 135804116164807)) (node (lf 141304224555201) (lf 9002902895471056437256) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 118759605059720) (lf 963875879145463872) (lf 118759605059720) (lf 118759605059720)) (node (lf 516127) (lf 7527136367765052981292) (lf 516127) (lf 516127)) (node (lf 1153045214564942040) (lf 11141341222) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3506477) (lf 7969885230639977381902) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13221601413) (lf 3424633) (lf 135254426697816) (lf 13221601413)) (node (lf 1400875) (lf 6715398548333900709904) (lf 1400875) (lf 1400875)) (node (lf 57730333745161) (lf 1135024762163740724) (lf 57730333745161) (lf 57730333745161)) (node (lf 9224444023324234301610) (lf 138005084799024) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 81000834017446539126980612) (lf 954852741804097566) (lf 7969876246530466807864) (lf 81000834017446539126980612)) (node (lf 1369121227842879504) (lf 783713200071098398) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 5839167571) (lf 1130493675550572552) (lf 5839167571) (lf 5839167571)) (node (lf 974935) (lf 1099009161364930670) (lf 974935) (lf 974935))) (node (node (lf 1220629) (lf 1008901980485435427) (lf 1220629) (lf 1220629)) (node (lf 516157) (lf 123156577386548) (lf 516157) (lf 516157)) (node (lf 53332287332425) (lf 891797947900542990) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178761) (lf 90169349013516) (lf 3178761) (lf 3178761))) (node (node (lf 122606218043535) (lf 963880277192015939) (lf 122606218043535) (lf 122606218043535)) (node (lf 141300197744825) (lf 9298113870836938735660) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892547) (lf 15973179502) (lf 1892547) (lf 1892547)) (node (lf 3277113) (lf 108861718052886) (lf 3277113) (lf 3277113)))) (node (node (node (lf 10134560903) (lf 3506559) (lf 891802890870849572) (lf 10134560903)) (node (lf 26941055082509) (lf 7084369458605781860368) (lf 26941055082509) (lf 26941055082509)) (node (lf 1044953874296242312) (lf 9298077847537477845046) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 139104127590573) (lf 1130512371275055172) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 2080514063) (lf 105564391891008) (lf 8560181070686570725444) (lf 2080514063)) (node (lf 64325255864357) (lf 7084369466302363254814) (lf 64325255864357) (lf 64325255864357)) (node (lf 12544182333624451366932) (lf 1071941932593037320) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 7986815033) (lf 8707502788712033533960) (lf 7986815033) (lf 7986815033))) (node (node (lf 10256777044238822162438) (lf 117653516083252) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1466539) (lf 1135017068535447624) (lf 1466539) (lf 1466539)) (node (lf 680011) (lf 137998641790996) (lf 680011) (lf 680011)) (node (lf 3277077) (lf 828739301008605196) (lf 3277077) (lf 3277077))) (node (node (lf 10773132750418740527108) (lf 963886874261880899) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1613893) (lf 8264961095818015064110) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 1130512369127571492) (lf 7852564549) (lf 7852564549)) (node (lf 3293509) (lf 129753378816036) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1597573) (lf 3359067) (lf 2097200) (lf 1597573)) (node (lf 127005338443943) (lf 7379409277394614468624) (lf 127005338443943) (lf 127005338443943)) (node (lf 127008023060679) (lf 9298122879135705120814) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449927751) (lf 1130512369261789222) (lf 7449927751) (lf 7449927751))) (node (node (lf 13490004103) (lf 918813493921341456) (lf 9076897053841562697766) (lf 13490004103)) (node (lf 1433647) (lf 8265060158517142978576) (lf 1433647) (lf 1433647)) (node (lf 130305886822541) (lf 9298122889031309770816) (lf 130305886822541) (lf 130305886822541)) (node (lf 17181802728) (lf 1130533262130511942) (lf 17181802728) (lf 17181802728))) (node (node (lf 1187857) (lf 918841537910636588) (lf 9076843028238220197958) (lf 1187857)) (node (lf 93696104730989123407855654) (lf 8265060166213724373022) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426915254343) (lf 1130504670935449612) (lf 65426915254343) (lf 65426915254343)) (node (lf 9445872513900345131228) (lf 972852292208689160) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14563860629) (lf 1135007169977540662) (lf 14563860629) (lf 14563860629)) (node (lf 16980091053) (lf 918828887084269612) (lf 16980091053) (lf 16980091053)) (node (lf 14832804045) (lf 1130511268676403222) (lf 14832804045) (lf 14832804045)) (node (lf 3260709) (lf 108861181181966) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1409392645) (lf 3211625) (lf 135253084520516) (lf 1409392645)) (node (lf 128105521160359) (lf 1134999474738790416) (lf 128105521160359) (lf 128105521160359)) (node (lf 57730333745223) (lf 954873077803057204) (lf 57730333745223) (lf 57730333745223)) (node (lf 1908841) (lf 138001863180336) (lf 1908841) (lf 1908841))) (node (node (lf 11476770955) (lf 89620801290270) (lf 1098987168514752560) (lf 11476770955)) (node (lf 131403384938639) (lf 963862689837924382) (lf 131403384938639) (lf 131403384938639)) (node (lf 630857) (lf 9298122900026426048596) (lf 630857) (lf 630857)) (node (lf 68727329169461) (lf 140751985139800) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9731948684) (lf 864786796906020910) (lf 9731948684) (lf 9731948684)) (node (lf 9076653868811560468630) (lf 1008900885806055468) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116066455) (lf 140754333827084) (lf 135804116066455) (lf 135804116066455)) (node (lf 3187075) (lf 8707836055084459556872) (lf 3187075) (lf 3187075))) (node (node (lf 1269899) (lf 1008913531800387648) (lf 1269899) (lf 1269899)) (node (lf 12819292335) (lf 9298023798844391161900) (lf 12819292335) (lf 12819292335)) (node (lf 843877) (lf 12349300792) (lf 843877) (lf 843877)) (node (lf 3178801) (lf 101165002326036) (lf 3178801) (lf 3178801)))) (node (node (node (lf 7231862348606289805445) (lf 3375485) (lf 135255500439656) (lf 7231862348606289805445)) (node (lf 15772000427) (lf 7822203192758487072784) (lf 15772000427) (lf 15772000427)) (node (lf 128107668906183) (lf 7822284278442500816950) (lf 128107668906183) (lf 128107668906183)) (node (lf 16980484331) (lf 1130511270958104632) (lf 16980484331) (lf 16980484331))) (node (node (lf 95117487743109) (lf 1008893184392585246) (lf 8560181064089500958776) (lf 95117487743109)) (node (lf 3691421747) (lf 7822203200455068467230) (lf 3691421747) (lf 3691421747)) (node (lf 14295916691) (lf 137997836484616) (lf 14295916691) (lf 14295916691)) (node (lf 135805995245751) (lf 140753461534830) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 5704687637) (lf 1135002771931029550) (lf 5704687637) (lf 5704687637)) (node (lf 516139) (lf 918834390816620598) (lf 516139) (lf 516139)) (node (lf 12691792317210438565960) (lf 1130531059349127182) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3293449) (lf 107761535320076) (lf 3293449) (lf 3293449))) (node (node (lf 999903581552459918) (lf 1008916280780783688) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1153027620231151800) (lf 819750793317351470) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925283) (lf 16510050422) (lf 1925283) (lf 1925283)) (node (lf 3522875) (lf 135249997512726) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11208351879) (lf 734173610343907344) (lf 9076626836764408348708) (lf 11208351879)) (node (lf 90671650296583557193433100) (lf 7896026197850478526480) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13758980235) (lf 8265105215404137693238) (lf 13758980235) (lf 13758980235)) (node (lf 1957999) (lf 1130531062973005892) (lf 1957999) (lf 1957999))) (node (node (lf 2080497671) (lf 116559508168788) (lf 8560262135479863541828) (lf 2080497671)) (node (lf 93091568025198314593337380) (lf 7896026205547059920926) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 117112149942421) (lf 1107970729612066824) (lf 117112149942421) (lf 117112149942421)) (node (lf 7852466233) (lf 82472499068936) (lf 7852466233) (lf 7852466233))) (node (node (lf 14429642899) (lf 123158389325876) (lf 14429642899) (lf 14429642899)) (node (lf 2056363) (lf 1135019267558703180) (lf 2056363) (lf 2056363)) (node (lf 1810635) (lf 891797948303196180) (lf 1810635) (lf 1810635)) (node (lf 3293463) (lf 140746883989516) (lf 3293463) (lf 3293463))) (node (node (lf 125905692598437) (lf 1135023662652096579) (lf 125905692598437) (lf 125905692598437)) (node (lf 97926681079912863791333380) (lf 7822284274044454305838) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443580645) (lf 1130531060825522212) (lf 16443580645) (lf 16443580645)) (node (lf 3342663) (lf 11140464678) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1597575) (lf 3539291) (lf 127555697705016) (lf 1597575)) (node (lf 100617059360903) (lf 8264852992934283558928) (lf 100617059360903) (lf 100617059360903)) (node (lf 963880284776317062) (lf 918834384642424884) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 6912794663) (lf 1130531060959739942) (lf 6912794663) (lf 6912794663))) (node (node (lf 110510650499205) (lf 954870333050617872) (lf 1044936275599491120) (lf 110510650499205)) (node (lf 61026184060967) (lf 9298113855443775946768) (lf 61026184060967) (lf 61026184060967)) (node (lf 1062970472097464460) (lf 8265060189303468556360) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16443662547) (lf 1130537660177088582) (lf 16443662547) (lf 16443662547))) (node (node (lf 26939175854089) (lf 963864889196724268) (lf 1153056757825585222) (lf 26939175854089)) (node (lf 101717107957927) (lf 9298113863140357341214) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426780905495) (lf 1130512367516958732) (lf 65426780905495) (lf 65426780905495)) (node (lf 9335178535360133824700) (lf 7969876220142187741192) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12416360585) (lf 900827140743299136) (lf 12416360585) (lf 12416360585)) (node (lf 4362592303) (lf 1135001672419278892) (lf 4362592303) (lf 4362592303)) (node (lf 15101321375) (lf 1044920335768289302) (lf 15101321375) (lf 15101321375)) (node (lf 3211559) (lf 134149948997646) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630683653) (lf 3195245) (lf 129755660517446) (lf 4630683653)) (node (lf 128104447385737) (lf 7084324422609508073488) (lf 128104447385737) (lf 128104447385737)) (node (lf 7047028805) (lf 954875276826345524) (lf 7047028805) (lf 7047028805)) (node (lf 15638241481) (lf 138003205521456) (lf 15638241481) (lf 15638241481))) (node (node (lf 7453250302387237781643) (lf 819741998096760862) (lf 1098997064119550000) (lf 7453250302387237781643)) (node (lf 1071961176664260750) (lf 774706000816341022) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 598033) (lf 1130480481410842632) (lf 598033) (lf 598033)) (node (lf 138554908754148) (lf 1130534363923857512) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 3422724115) (lf 900827139535339566) (lf 3422724115) (lf 3422724115)) (node (lf 4362543159) (lf 918829992770109486) (lf 4362543159) (lf 4362543159)) (node (lf 9076770979996205891734) (lf 16845488142) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3326211) (lf 8707908112678497615880) (lf 3326211) (lf 3326211))) (node (node (lf 156134677839884) (lf 918844280247222307) (lf 156134677839884) (lf 156134677839884)) (node (lf 1581121) (lf 8265042159511796252716) (lf 1581121) (lf 1581121)) (node (lf 106994141370981130044981282) (lf 13288824902) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195187) (lf 134150351650836) (lf 3195187) (lf 3195187)))) (node (node (node (lf 2617319431) (lf 3473789) (lf 17181802604) (lf 2617319431)) (node (lf 1417261) (lf 819734300642934800) (lf 1417261) (lf 1417261)) (node (lf 119310502109321) (lf 7527172402059630149686) (lf 119310502109321) (lf 119310502109321)) (node (lf 139104127639725) (lf 1130533261190987832) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 774698310208405636) (lf 94569275613228) (lf 9002983986652628320312) (lf 774698310208405636)) (node (lf 16308920467) (lf 819741997224329246) (lf 16308920467) (lf 16308920467)) (node (lf 1744981) (lf 891797947497889800) (lf 1744981) (lf 1744981)) (node (lf 135805928128694) (lf 140754334695542) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 116558232961156) (lf 109962102112308) (lf 116558232961156) (lf 116558232961156)) (node (lf 1548467) (lf 954868685393788992) (lf 1548467) (lf 1548467)) (node (lf 123709622509769) (lf 1130534357884059662) (lf 123709622509769) (lf 123709622509769)) (node (lf 3244301) (lf 129751768203276) (lf 3244301) (lf 3244301))) (node (node (lf 319523) (lf 954875276826345539) (lf 319523) (lf 319523)) (node (lf 565315) (lf 954858784151732270) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 747687708499165220) (lf 1876069) (lf 1876069)) (node (lf 3440961) (lf 8560181045397803286550) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13356032135) (lf 774708755769425936) (lf 8707836070477622345764) (lf 13356032135)) (node (lf 90673421238059478307602444) (lf 7527136352371890192400) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5167996997) (lf 7822320312737077985344) (lf 5167996997) (lf 5167996997)) (node (lf 16040943791) (lf 1130534361507938372) (lf 16040943791) (lf 16040943791))) (node (node (lf 96216999387275) (lf 123158389915744) (lf 1153040265016705092) (lf 96216999387275)) (node (lf 1499191) (lf 7527136360068471586846) (lf 1499191) (lf 1499191)) (node (lf 134704738771093) (lf 698139315498287116) (lf 134704738771093) (lf 134704738771093)) (node (lf 1693418338057388088) (lf 101164197019656) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 12282159239) (lf 900819985864507427) (lf 12282159239) (lf 12282159239)) (node (lf 4362575925) (lf 1008923975550238806) (lf 4362575925) (lf 4362575925)) (node (lf 1827019) (lf 1130533258775068692) (lf 1827019) (lf 1827019)) (node (lf 3473693) (lf 7969885229540465754124) (lf 3473693) (lf 3473693))) (node (node (lf 8412490009117514285188) (lf 1135024764781297750) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 112713432342661) (lf 7527172397661583638574) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676933) (lf 1130534359360454692) (lf 15906676933) (lf 15906676933)) (node (lf 3244369) (lf 134151559610406) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 90119) (lf 3539285) (lf 13288128560) (lf 90119)) (node (lf 10846928735012479320070) (lf 1135030264486920288) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7822338331541218279556) (lf 7822338317239982850094) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9003074085041038983332) (lf 140748495478820) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1188989884648439812) (lf 819734301515366416) (lf 1107976775717486630) (lf 1188989884648439812)) (node (lf 130304812884109) (lf 7527172381168909221904) (lf 130304812884109) (lf 130304812884109)) (node (lf 59928551661581) (lf 7896125303430559924288) (lf 59928551661581) (lf 59928551661581)) (node (lf 17248936169) (lf 140750642962500) (lf 17248936169) (lf 17248936169))) (node (node (lf 96217938911367) (lf 94562496708652) (lf 8707836089169320017990) (lf 96217938911367)) (node (lf 31339772698647) (lf 7527172388865490616350) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002018649834406036) (lf 738675560435449868) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2072701) (lf 129751499767816) (lf 2072701) (lf 2072701))) (node (node (lf 118209782145171) (lf 963870381587324982) (lf 118209782145171) (lf 118209782145171)) (node (lf 499765) (lf 7379481350381815316524) (lf 499765) (lf 499765)) (node (lf 1728667) (lf 140747891441684) (lf 1728667) (lf 1728667)) (node (lf 3440927) (lf 1153049057351761932) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1597587) (lf 3514795) (lf 17181376568) (lf 1597587)) (node (lf 8486285992611741450374) (lf 819747500822282256) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4899528773) (lf 900825483422728244) (lf 4899528773) (lf 4899528773)) (node (lf 16577847527) (lf 1098969578946330662) (lf 16577847527) (lf 16577847527))) (node (node (lf 13490069641) (lf 1008913528579162128) (lf 972885277557686320) (lf 13490069641)) (node (lf 91277957943850287122169894) (lf 783718704742776862) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 909383) (lf 9298122893429356281928) (lf 909383) (lf 909383)) (node (lf 2007157) (lf 1044953871208480856) (lf 2007157) (lf 2007157))) (node (node (lf 3288473613) (lf 1135001675037114412) (lf 8781713147352444665944) (lf 3288473613)) (node (lf 135801968418983) (lf 94569274703916) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804250415303) (lf 1130533258238197772) (lf 135804250415303) (lf 135804250415303)) (node (lf 210014640652350) (lf 1153029265873731592) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 118757323341960) (lf 954868679756505152) (lf 118757323341960) (lf 118757323341960)) (node (lf 516151) (lf 7896026213243641315372) (lf 516151) (lf 516151)) (node (lf 141302345474265) (lf 1130538756467507222) (lf 141302345474265) (lf 141302345474265)) (node (lf 3375405) (lf 972855590743572494) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221568645) (lf 3252619) (lf 127557845188696) (lf 13221568645)) (node (lf 8560118005452542083208) (lf 8264916043329066860560) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 7047159881) (lf 1008922871206674484) (lf 7047159881) (lf 7047159881)) (node (lf 16040960235) (lf 130852286480432) (lf 16040960235) (lf 16040960235))) (node (node (lf 5167521805) (lf 900827138461597726) (lf 140753863868464) (lf 5167521805)) (node (lf 35737416622097) (lf 7895981169550786134046) (lf 35737416622097) (lf 35737416622097)) (node (lf 6510157841) (lf 10402988040) (lf 6510157841) (lf 6510157841)) (node (lf 2023543) (lf 140753058881640) (lf 2023543) (lf 2023543))) (node (node (lf 14161191059) (lf 963865988708352046) (lf 14161191059) (lf 14161191059)) (node (lf 12416639145) (lf 112161460944948) (lf 12416639145) (lf 12416639145)) (node (lf 5973401685) (lf 85221681004558) (lf 5973401685) (lf 5973401685)) (node (lf 3514795) (lf 78074720927756) (lf 3514795) (lf 3514795))) (node (node (lf 157234323775510) (lf 954873077803057219) (lf 157234323775510) (lf 157234323775510)) (node (lf 1441187619047702576) (lf 9298077842039919706156) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1876131) (lf 16846225512) (lf 1876131) (lf 1876131)) (node (lf 3359031) (lf 9076689878363098628116) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4764917767) (lf 3408255) (lf 8781397866791225835556) (lf 4764917767)) (node (lf 59926403964965) (lf 963849490866274320) (lf 59926403964965) (lf 59926403964965)) (node (lf 1044945627757707400) (lf 7822338321638029361206) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16980484301) (lf 1130538758749208632) (lf 16980484301) (lf 16980484301))) (node (node (lf 918828891648401540) (lf 11274838068) (lf 9076897063737167347768) (lf 918828891648401540)) (node (lf 64324987412517) (lf 963857187447668766) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327403610133) (lf 1130531058946473992) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986913369) (lf 6789041405042750504968) (lf 7986913369) (lf 7986913369))) (node (node (lf 47832447049751) (lf 116559171977268) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564843) (lf 954873083440300104) (lf 1564843) (lf 1564843)) (node (lf 14564368585) (lf 1130493676355878932) (lf 14564368585) (lf 14564368585)) (node (lf 3490067) (lf 7305649320498383061004) (lf 3490067) (lf 3490067))) (node (node (lf 1400995) (lf 1008918479804039244) (lf 1400995) (lf 1400995)) (node (lf 1630403) (lf 7379517380278345973806) (lf 1630403) (lf 1630403)) (node (lf 7852630117) (lf 882795697320525860) (lf 7852630117) (lf 7852630117)) (node (lf 3195205) (lf 107763145932836) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138821) (lf 3490135) (lf 15972810800) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 711647909451644944) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630279) (lf 8265096203806836424750) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 882796796832153638) (lf 7047274567) (lf 7047274567))) (node (node (lf 92918464454791) (lf 878307490117713936) (lf 8560181054193896308774) (lf 92918464454791)) (node (lf 1062952877763674252) (lf 9298059812248247402512) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130305886871693) (lf 8265096213702441074752) (lf 130305886871693) (lf 130305886871693)) (node (lf 15973843176) (lf 1044943975603830854) (lf 15973843176) (lf 15973843176))) (node (node (lf 783713206245908618) (lf 900814494413422636) (lf 1153040265150922822) (lf 783713206245908618)) (node (lf 65424633258007) (lf 9298059819944828796958) (lf 65424633258007) (lf 65424633258007)) (node (lf 1761367) (lf 85221546786828) (lf 1761367) (lf 1761367)) (node (lf 141304224719085) (lf 8560036922513145774088) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 7896026205551422750854) (lf 1008906378532118582) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1024061) (lf 819749693805723692) (lf 1024061) (lf 1024061)) (node (lf 15101305045) (lf 137998776008726) (lf 15101305045) (lf 15101305045)) (node (lf 3178789) (lf 9529851918) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409359877) (lf 3309923) (lf 129755526299716) (lf 1409359877)) (node (lf 92919941079177) (lf 954855489643642896) (lf 92919941079177) (lf 92919941079177)) (node (lf 5973286983) (lf 1008911876090232884) (lf 5973286983) (lf 5973286983)) (node (lf 16577781927) (lf 140748629696550) (lf 16577781927) (lf 16577781927))) (node (node (lf 1138699) (lf 92369916772382) (lf 972886377069330480) (lf 1138699)) (node (lf 131403384971431) (lf 900812295054622750) (lf 131403384971431) (lf 131403384971431)) (node (lf 7449698319) (lf 9298113888429124780108) (lf 7449698319) (lf 7449698319)) (node (lf 8389566517) (lf 1130534362850115672) (lf 8389566517) (lf 8389566517))) (node (node (lf 79724123619464) (lf 819750800632234030) (lf 9076897093423981297774) (lf 79724123619464)) (node (lf 9076653869361651925142) (lf 918828893258481708) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 118211661586583) (lf 1130537656284774412) (lf 118211661586583) (lf 118211661586583)) (node (lf 17248821441) (lf 9076689871766028861448) (lf 17248821441) (lf 17248821441))) (node (node (lf 118759605043336) (lf 963877535526600768) (lf 118759605043336) (lf 118759605043336)) (node (lf 12953575607) (lf 7822284272944942678060) (lf 12953575607) (lf 12953575607)) (node (lf 140752589668572) (lf 16845684774) (lf 140752589668572) (lf 140752589668572)) (node (lf 3359023) (lf 8560181040999756775438) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11074183301) (lf 3449251) (lf 17181638744) (lf 11074183301)) (node (lf 3154485291) (lf 7084333429808762830864) (lf 3154485291) (lf 3154485291)) (node (lf 119310502125765) (lf 1135030259721961524) (lf 119310502125765) (lf 119310502125765)) (node (lf 1941613) (lf 135250333057072) (lf 1941613) (lf 1941613))) (node (node (lf 95117487743115) (lf 954849988058832926) (lf 9002893914660080746552) (lf 95117487743115)) (node (lf 1369129474381430800) (lf 7084333437505344225310) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 102158438002440724053245970) (lf 747682759421771784) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 974903) (lf 1130537662861443182) (lf 974903) (lf 974903))) (node (node (lf 3556941843) (lf 1008901984982138926) (lf 3556941843) (lf 3556941843)) (node (lf 499763) (lf 138549740404788) (lf 499763) (lf 499763)) (node (lf 6510288981) (lf 1130512367651176462) (lf 6510288981) (lf 6510288981)) (node (lf 3211529) (lf 91268860657676) (lf 3211529) (lf 3211529))) (node (node (lf 855771350710796430) (lf 963880284506996808) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 141300197728441) (lf 8265105209906579554348) (lf 141300197728441) (lf 141300197728441)) (node (lf 1892515) (lf 16846274670) (lf 1892515) (lf 1892515)) (node (lf 3359035) (lf 118757322850326) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208302727) (lf 3539327) (lf 972867685371478052) (lf 11208302727)) (node (lf 59926672416805) (lf 7379517363785671557136) (lf 59926672416805) (lf 59926672416805)) (node (lf 1663051) (lf 7896161326730020814902) (lf 1663051) (lf 1663051)) (node (lf 130307497500845) (lf 972885282054144068) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 3154255887) (lf 109964250382408) (lf 9002902928456405270596) (lf 3154255887)) (node (lf 64325255864341) (lf 7379517371482252951582) (lf 64325255864341) (lf 64325255864341)) (node (lf 12544308436063486623764) (lf 1130534357481406472) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7986683961) (lf 81372987424776) (lf 7986683961) (lf 7986683961))) (node (node (lf 10256777044239291965446) (lf 117660831105076) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1466523) (lf 954875282463555660) (lf 1466523) (lf 1466523)) (node (lf 23220338762) (lf 1130504671472320532) (lf 23220338762) (lf 23220338762)) (node (lf 3162391) (lf 891789696731316236) (lf 3162391) (lf 3162391))) (node (node (lf 10773348923200854310916) (lf 963886881576763476) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 46734412161093) (lf 9297978763947629002798) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564517) (lf 972867689868099620) (lf 7852564517) (lf 7852564517)) (node (lf 3342661) (lf 134151425392676) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138823) (lf 3391835) (lf 107764488110136) (lf 1138823)) (node (lf 100616656707719) (lf 7526983229984559317008) (lf 100616656707719) (lf 100616656707719)) (node (lf 118210990497927) (lf 9298167915131978907694) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449927719) (lf 972868789379727398) (lf 7449927719) (lf 7449927719))) (node (node (lf 110512261111943) (lf 918823943845543952) (lf 1153055656166457382) (lf 110512261111943)) (node (lf 26941189349415) (lf 9298077826646756917264) (lf 26941189349415) (lf 26941189349415)) (node (lf 1062970472097464516) (lf 9298167925027583557696) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1990771) (lf 1071965573368102982) (lf 1990771) (lf 1990771))) (node (node (lf 9346855575561) (lf 954857684640038947) (lf 1153049061244076102) (lf 9346855575561)) (node (lf 93696104730989123407855638) (lf 9298077834343338311710) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106488855) (lf 882790748511567884) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445872513900345131196) (lf 140746615554056) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12416376969) (lf 900825483422728227) (lf 12416376969) (lf 12416376969)) (node (lf 138551351550124) (lf 954857684640104492) (lf 138551351550124) (lf 138551351550124)) (node (lf 16980353237) (lf 891797948437413910) (lf 16980353237) (lf 16980353237)) (node (lf 3309861) (lf 118756785979406) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483134469) (lf 3228009) (lf 17181474884) (lf 2483134469)) (node (lf 128104447402121) (lf 6420241635954756255760) (lf 128104447402121) (lf 128104447402121)) (node (lf 48933166964745) (lf 963880277192015924) (lf 48933166964745) (lf 48933166964745)) (node (lf 1621353597059760200) (lf 108862053597232) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 13624254603) (lf 86865915314206) (lf 1044953867785797680) (lf 13624254603)) (node (lf 855780147877691534) (lf 1008898686111711262) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 794701) (lf 9298167936022699835476) (lf 794701) (lf 794701)) (node (lf 139104664576213) (lf 1062977065811017832) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 9731948680) (lf 864786790463569966) (lf 9731948680) (lf 9731948680)) (node (lf 1515577) (lf 819750800967778350) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571270) (lf 698140415144149006) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3195139) (lf 8781623031379431981064) (lf 3195139) (lf 3195139))) (node (node (lf 156134677839884) (lf 1135012670153392192) (lf 156134677839884) (lf 156134677839884)) (node (lf 12819292319) (lf 7527172396562072010796) (lf 12819292319) (lf 12819292319)) (node (lf 827427) (lf 16845832248) (lf 827427) (lf 827427)) (node (lf 3211569) (lf 107762072190996) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1105927) (lf 3391869) (lf 17181769832) (lf 1105927)) (node (lf 11745452171) (lf 7895990169053459496976) (lf 11745452171) (lf 11745452171)) (node (lf 119310502125705) (lf 7896071254737473241142) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906726093) (lf 1130512370469748792) (lf 15906726093) (lf 15906726093))) (node (node (lf 112709673787525) (lf 1134996726899245086) (lf 9076689898154307928120) (lf 112709673787525)) (node (lf 92487031301390908245950482) (lf 7895990176750040891422) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16309215443) (lf 1130504670667014152) (lf 16309215443) (lf 16309215443)) (node (lf 135805189939383) (lf 1130538762775740532) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10182981059645083369476) (lf 1135014320159031342) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 417835) (lf 963870387090407478) (lf 417835) (lf 417835)) (node (lf 123709622509781) (lf 1062934733740933134) (lf 123709622509781) (lf 123709622509781)) (node (lf 3326217) (lf 108861046964236) (lf 3326217) (lf 3326217))) (node (node (lf 8191210140077751713934) (lf 1135017068199903304) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140750441922748) (lf 864786790262145070) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990851) (lf 16846340214) (lf 1990851) (lf 1990851)) (node (lf 3350935) (lf 17181098006) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355835527) (lf 711647910458277904) (lf 9002893903664964468772) (lf 13355835527)) (node (lf 90673421184014633310388236) (lf 8264961079325340647440) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 15772246155) (lf 9298122883533751631926) (lf 15772246155) (lf 15772246155)) (node (lf 909419) (lf 1062957274601717828) (lf 909419) (lf 909419))) (node (node (lf 3154370575) (lf 116561320149076) (lf 8707836088069808390212) (lf 3154370575)) (node (lf 93091568025198314593337364) (lf 8264961087021922041886) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134705007239381) (lf 1130538755527983112) (lf 134705007239381) (lf 134705007239381)) (node (lf 7047159865) (lf 90169080578056) (lf 7047159865) (lf 7047159865))) (node (node (lf 10671546503) (lf 138549404860468) (lf 10671546503) (lf 10671546503)) (node (lf 2056347) (lf 963886879764824148) (lf 2056347) (lf 2056347)) (node (lf 2056413) (lf 1130512368053829652) (lf 2056413) (lf 2056413)) (node (lf 3375389) (lf 8707691942095406694412) (lf 3375389) (lf 3375389))) (node (node (lf 125905424130181) (lf 1135023667417153620) (lf 125905424130181) (lf 125905424130181)) (node (lf 97926681115941660810297348) (lf 7896071250339426730030) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241477) (lf 1062939682415673380) (lf 15638241477) (lf 15638241477)) (node (lf 3457357) (lf 101166210285606) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1204363) (lf 3318163) (lf 129754720993336) (lf 1204363)) (node (lf 127005875364007) (lf 9297870661063897497616) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035937878814244998) (lf 954863182198259764) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040927463) (lf 1062940781927301158) (lf 16040927463) (lf 16040927463))) (node (node (lf 11342520453) (lf 963849490866135056) (lf 1062950674377408560) (lf 11342520453)) (node (lf 61026184060943) (lf 8265105194513416765456) (lf 61026184060943) (lf 61026184060943)) (node (lf 8707854107422429315212) (lf 9298077857433082495048) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16443662515) (lf 1107994370387132486) (lf 16443662515) (lf 16443662515))) (node (node (lf 1140973577) (lf 1008900880973791267) (lf 8707908156658962727000) (lf 1140973577)) (node (lf 101717107957911) (lf 8265105202209998159902) (lf 101717107957911) (lf 101717107957911)) (node (lf 12618104419557713788998) (lf 972862741059141644) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 25636552814) (lf 8560172030501967134728) (lf 25636552814) (lf 25636552814))) (node (node (lf 14563844233) (lf 918839888039215168) (lf 14563844233) (lf 14563844233)) (node (lf 4362592287) (lf 7084369473998944649260) (lf 4362592287) (lf 4362592287)) (node (lf 14967038111) (lf 1130531059885998102) (lf 14967038111) (lf 14967038111)) (node (lf 3227943) (lf 135249460641806) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630814725) (lf 3244397) (lf 130855172161606) (lf 4630814725)) (node (lf 128105521160329) (lf 7379472327789397770256) (lf 128105521160329) (lf 128105521160329)) (node (lf 4899512329) (lf 963882476215304244) (lf 4899512329) (lf 4899512329)) (node (lf 15638241449) (lf 127553751547952) (lf 15638241449) (lf 15638241449))) (node (node (lf 1155085) (lf 864780749256523806) (lf 1108004263508508720) (lf 1155085)) (node (lf 1071961176664227982) (lf 7084324430306089467934) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 794641) (lf 698136016694919176) (lf 794641) (lf 794641)) (node (lf 138554908754132) (lf 1099005862830047336) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 3422740499) (lf 918829992434565166) (lf 3422740499) (lf 3422740499)) (node (lf 4362543157) (lf 963865989043896366) (lf 4362543157) (lf 4362543157)) (node (lf 9076798002144061472918) (lf 738675560569667598) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3350935) (lf 9003056017858387312648) (lf 3350935) (lf 3350935))) (node (node (lf 1302559) (lf 918844286085726280) (lf 1302559) (lf 1302559)) (node (lf 35738356228145) (lf 9298059827641410191404) (lf 35738356228145) (lf 35738356228145)) (node (lf 1892581) (lf 16845946950) (lf 1892581) (lf 1892581)) (node (lf 3375413) (lf 135249863294996) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4764803079) (lf 3506557) (lf 135255903092846) (lf 4764803079)) (node (lf 26941055131685) (lf 864770297587728400) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595131529) (lf 7822320307239519846454) (lf 128106595131529) (lf 128106595131529)) (node (lf 130307900154029) (lf 1071957876786708536) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 918813498284261508) (lf 107213927809068) (lf 9076770962947600744504) (lf 918813498284261508)) (node (lf 1089971177395601554) (lf 864777994169122846) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 48933972369477) (lf 1130512367248523272) (lf 48933972369477) (lf 48933972369477)) (node (lf 1112522164304265398) (lf 76974940848136) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1237015) (lf 109964249595956) (lf 1237015) (lf 1237015)) (node (lf 1548459) (lf 963875884648546368) (lf 1548459) (lf 1548459)) (node (lf 15101272279) (lf 1098963530759962638) (lf 15101272279) (lf 15101272279)) (node (lf 3162383) (lf 134149814779916) (lf 3162383) (lf 3162383))) (node (node (lf 352291) (lf 954875284275494988) (lf 352291) (lf 352291)) (node (lf 581699) (lf 963865983540690990) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 1130494776941264932) (lf 7315726437) (lf 7315726437)) (node (lf 3506497) (lf 8560262110191096102934) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1122313) (lf 878296495001272336) (lf 8781623046772594769956) (lf 1122313)) (node (lf 130303739125925) (lf 7822284257551779889168) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928551710733) (lf 7896107289032050409536) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040911023) (lf 1098986071620747332) (lf 16040911023) (lf 16040911023))) (node (node (lf 87420906365063) (lf 138549740724348) (lf 8707908145663846449220) (lf 87420906365063)) (node (lf 31339772796967) (lf 7822284265248361283614) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510330671253) (lf 1130484879725854732) (lf 121510330671253) (lf 121510330671253)) (node (lf 1693417238545760312) (lf 107761266884616) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 14429642887) (lf 900819985864613942) (lf 14429642887) (lf 14429642887)) (node (lf 4362575917) (lf 1135024765116842070) (lf 4362575917) (lf 4362575917)) (node (lf 2056415) (lf 1071941933398343700) (lf 2056415) (lf 2056415)) (node (lf 3490077) (lf 8707754992490189996044) (lf 3490077) (lf 3490077))) (node (node (lf 1026913085091496068) (lf 1135024762163740739) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 117111478853765) (lf 7822320302841473335342) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676901) (lf 1098968479434702884) (lf 15906676901) (lf 15906676901)) (node (lf 3277139) (lf 135251071254566) (lf 3277139) (lf 3277139)))))) (node (node (node (node (node (lf 155655) (lf 3359063) (lf 14496235568) (lf 155655)) (node (lf 10847144912193109418018) (lf 756691608480759824) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8412634141899923931268) (lf 7896125293534955274286) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 91269867372582) (lf 1892455) (lf 1892455))) (node (node (lf 1188989885118226438) (lf 878301992559493136) (lf 7305739406784581795878) (lf 1188989885118226438)) (node (lf 846771849111306380) (lf 7822320286348798918672) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12249124496039062568972) (lf 8265060184905422045248) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 17248919785) (lf 140754334285892) (lf 17248919785) (lf 17248919785))) (node (node (lf 6420178585566483398790) (lf 819749701120606252) (lf 8781623065464292442182) (lf 6420178585566483398790)) (node (lf 65424767508519) (lf 7822320294045380313118) (lf 65424767508519) (lf 65424767508519)) (node (lf 9002984002601856041108) (lf 1130493675819008012) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 208915598835772) (lf 134149546344456) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 100615985488007) (lf 963877534855512118) (lf 100615985488007) (lf 100615985488007)) (node (lf 8389107765) (lf 7527055302971760164908) (lf 8389107765) (lf 8389107765)) (node (lf 2056395) (lf 16845553686) (lf 2056395) (lf 2056395)) (node (lf 3473695) (lf 1153056753933271052) (lf 3473695) (lf 3473695)))) (node (node (node (lf 7158066364012550996100) (lf 3539297) (lf 108864805060676) (lf 7158066364012550996100)) (node (lf 8486322021408760414342) (lf 864783497096069136) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 48933166964805) (lf 918839882200645684) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911047) (lf 1130537658029604902) (lf 16040911047) (lf 16040911047))) (node (node (lf 110512261177481) (lf 1134996725959720976) (lf 1044942872669356080) (lf 110512261177481)) (node (lf 91277957943850287122169870) (lf 92369580359710) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 581647) (lf 9298167929425630068808) (lf 581647) (lf 581647)) (node (lf 68727329415221) (lf 1130531064315183192) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 3288473609) (lf 1135014320024813612) (lf 9076897081329353392216) (lf 3288473609)) (node (lf 135801968320663) (lf 819749701456150572) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441649815) (lf 1071941932861472780) (lf 119311441649815) (lf 119311441649815)) (node (lf 17249050849) (lf 7969885227341442498568) (lf 17249050849) (lf 17249050849))) (node (node (lf 118759605059732) (lf 954870336271843392) (lf 118759605059732) (lf 118759605059732)) (node (lf 4228243487) (lf 8264961094718503436332) (lf 4228243487) (lf 4228243487)) (node (lf 1153045214564942040) (lf 11007123492) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3391789) (lf 1098956382188994574) (lf 3391789) (lf 3391789)))) (node (node (node (lf 10000375941) (lf 3375481) (lf 130856380121176) (lf 10000375941)) (node (lf 1044936279962468488) (lf 9297933711458680799248) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 5973286921) (lf 1135023662652096564) (lf 5973286921) (lf 5973286921)) (node (lf 15906726091) (lf 138004682096688) (lf 15906726091) (lf 15906726091))) (node (node (lf 5167489029) (lf 918821190502998046) (lf 140753998102576) (lf 5167489029)) (node (lf 35737416605713) (lf 8264916051025648255006) (lf 35737416605713) (lf 35737416605713)) (node (lf 1513262256455483408) (lf 16845438984) (lf 1513262256455483408) (lf 1513262256455483408)) (node (lf 974963) (lf 1130534364192292972) (lf 974963) (lf 974963))) (node (node (lf 12013723795) (lf 963865983540813870) (lf 12013723795) (lf 12013723795)) (node (lf 12953526441) (lf 116559507521588) (lf 12953526441) (lf 12953526441)) (node (lf 6510288983) (lf 137998239137806) (lf 6510288983) (lf 6510288983)) (node (lf 3547567) (lf 81373255860236) (lf 3547567) (lf 3547567))) (node (node (lf 157234323775502) (lf 954873085252239432) (lf 157234323775502) (lf 157234323775502)) (node (lf 1441187619047669808) (lf 7896161321232462676012) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1925351) (lf 15838961772) (lf 1925351) (lf 1925351)) (node (lf 3408183) (lf 9076843000750429503508) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4765048839) (lf 3441023) (lf 1153012775078117412) (lf 4765048839)) (node (lf 59926403964941) (lf 1008885487811067920) (lf 59926403964941) (lf 59926403964941)) (node (lf 8560262138234951729288) (lf 7896125297933001785398) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16980484269) (lf 140754334187576) (lf 16980484269) (lf 16980484269))) (node (node (lf 1171471) (lf 13087604788) (lf 1153055657374416952) (lf 1171471)) (node (lf 64324987412501) (lf 1008893184392462366) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327135043605) (lf 1062934733338279944) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986913337) (lf 7305550239107557474312) (lf 7986913337) (lf 7986913337))) (node (node (lf 10256632915856606773254) (lf 116561319460916) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1564827) (lf 963880282695057480) (lf 1564827) (lf 1564827)) (node (lf 15101272265) (lf 747682760227078164) (lf 15101272265) (lf 15101272265)) (node (lf 3178773) (lf 7969732107153134878732) (lf 3178773) (lf 3178773))) (node (node (lf 1466531) (lf 1135019267223158860) (lf 1466531) (lf 1466531)) (node (lf 1663171) (lf 7822239238048180518958) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 1130511269615927332) (lf 7315693637) (lf 7315693637)) (node (lf 3227973) (lf 108862657576996) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204357) (lf 3211609) (lf 16375513136) (lf 1204357)) (node (lf 100617059377319) (lf 6715326490739862650896) (lf 100617059377319) (lf 100617059377319)) (node (lf 5839069255) (lf 9298113871936450363438) (lf 5839069255) (lf 5839069255)) (node (lf 7047274535) (lf 1130511269750145062) (lf 7047274535) (lf 7047274535))) (node (node (lf 110510650499207) (lf 900799095143424016) (lf 9076689888258703278118) (lf 110510650499207)) (node (lf 8707709974640019669132) (lf 7822338300747308433424) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306960629957) (lf 9298113881832055013440) (lf 130306960629957) (lf 130306960629957)) (node (lf 17181819116) (lf 1130531063107223622) (lf 17181819116) (lf 17181819116))) (node (node (lf 783713206245908614) (lf 900827139401121836) (lf 8781695123058330501190) (lf 783713206245908614)) (node (lf 65424633159703) (lf 7822338308443889827870) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106587207) (lf 137998104920076) (lf 48934106587207) (lf 48934106587207)) (node (lf 141304224719037) (lf 882780298319101960) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10134659209) (lf 1008913531129298998) (lf 10134659209) (lf 10134659209)) (node (lf 12953559213) (lf 864785690750517292) (lf 12953559213) (lf 12953559213)) (node (lf 15101305037) (lf 1130504671606538262) (lf 15101305037) (lf 15101305037)) (node (lf 3195173) (lf 101164599672846) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483101701) (lf 3342691) (lf 130855037943876) (lf 2483101701)) (node (lf 128104447402149) (lf 963862688898400272) (lf 128104447402149) (lf 128104447402149)) (node (lf 7047028807) (lf 1135012667535654964) (lf 7047028807) (lf 7047028807)) (node (lf 15503777959) (lf 138001057775664) (lf 15503777959) (lf 15503777959))) (node (node (lf 1006739467) (lf 774708756708950046) (lf 1044943972181000240) (lf 1006739467)) (node (lf 105015105872015) (lf 918826693564137502) (lf 105015105872015) (lf 105015105872015)) (node (lf 7449665551) (lf 8265105227498765598796) (lf 7449665551) (lf 7449665551)) (node (lf 7852433461) (lf 1130537661385048152) (lf 7852433461) (lf 7852433461))) (node (node (lf 79724123619464) (lf 819750794189783086) (lf 1153056760509939822) (lf 79724123619464)) (node (lf 9076626847213796245654) (lf 954857690277511212) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804653068487) (lf 1107970729880502284) (lf 135804653068487) (lf 135804653068487)) (node (lf 141304157438144) (lf 1153030365385375752) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1302683) (lf 1008911880586788928) (lf 1302683) (lf 1302683)) (node (lf 12953575599) (lf 7896071249239915102252) (lf 12953575599) (lf 12953575599)) (node (lf 140752589668568) (lf 1269808) (lf 140752589668568) (lf 140752589668568)) (node (lf 3408175) (lf 8560262105793049591822) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13221666949) (lf 3187075) (lf 129757942218856) (lf 13221666949)) (node (lf 11745468587) (lf 7379481334988652527632) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147973) (lf 7379562420672666271798) (lf 128106595147973) (lf 128106595147973)) (node (lf 68726792233005) (lf 138005219033136) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112709673787531) (lf 963857187447791646) (lf 1153029269094957112) (lf 112709673787531)) (node (lf 1369129474381414416) (lf 7379481342685233922078) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 14430150867) (lf 1130494775062216712) (lf 14430150867) (lf 14430150867)) (node (lf 7986667575) (lf 1108016360619688046) (lf 7986667575) (lf 7986667575))) (node (node (lf 5704425491) (lf 1008901980485607470) (lf 5704425491) (lf 5704425491)) (node (lf 499755) (lf 864791195288076342) (lf 499755) (lf 499755)) (node (lf 5973385289) (lf 972862741193359374) (lf 5973385289) (lf 5973385289)) (node (lf 3227913) (lf 9395634188) (lf 3227913) (lf 3227913))) (node (node (lf 999886538786652302) (lf 1008916274136809507) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 106115624304824) (lf 9298122878036193493036) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990891) (lf 16375832692) (lf 1990891) (lf 1990891)) (node (lf 3391803) (lf 127553416003606) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355786375) (lf 10939293748) (lf 1098968476816900132) (lf 13355786375)) (node (lf 59926672416781) (lf 7527091316375616405520) (lf 59926672416781) (lf 59926672416781)) (node (lf 630859) (lf 8265096208204882935862) (lf 630859) (lf 630859)) (node (lf 139104127393965) (lf 1130522266879852612) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 2080497675) (lf 112161461657676) (lf 9076689904751377694788) (lf 2080497675)) (node (lf 64324987297813) (lf 7527091324072197799966) (lf 64324987297813) (lf 64324987297813)) (node (lf 12544308434414017740820) (lf 1098963530357309448) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7852597337) (lf 7231790284410349322248) (lf 7852597337) (lf 7852597337))) (node (node (lf 10671546515) (lf 123156241842228) (lf 10671546515) (lf 10671546515)) (node (lf 2056371) (lf 963882481718313036) (lf 2056371) (lf 2056371)) (node (lf 1827037) (lf 882790749048438804) (lf 1827037) (lf 1827037)) (node (lf 3211543) (lf 972854491231944716) (lf 3211543) (lf 3211543))) (node (node (lf 10773348927598900822020) (lf 1008922877850550356) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 97926681115943860034904130) (lf 7379562416274619760686) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6778560549) (lf 1130522264732368932) (lf 6778560549) (lf 6778560549)) (node (lf 3162439) (lf 135250937036836) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204359) (lf 3440987) (lf 108863999754296) (lf 1204359)) (node (lf 127005875314855) (lf 7822131135164449013776) (lf 127005875314855) (lf 127005875314855)) (node (lf 127008023044231) (lf 864791188308672564) (lf 127008023044231) (lf 127008023044231)) (node (lf 7986798663) (lf 1130522264866586662) (lf 7986798663) (lf 7986798663))) (node (node (lf 9731907717) (lf 918841536031588368) (lf 882806686598234160) (lf 9731907717)) (node (lf 61026184060971) (lf 7896161305839299887120) (lf 61026184060971) (lf 61026184060971)) (node (lf 990904631520952460) (lf 7822338331533634011208) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7986913395) (lf 1130534361642156102) (lf 7986913395) (lf 7986913395))) (node (node (lf 26939175854093) (lf 954857689941966892) (lf 9076870049835984470086) (lf 26939175854093)) (node (lf 93696104703966975552176150) (lf 7896161313535881281566) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 65426915254295) (lf 1130511268005314572) (lf 65426915254295) (lf 65426915254295)) (node (lf 9445872513900345000124) (lf 1153022668803866632) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14563860617) (lf 900825489529700416) (lf 14563860617) (lf 14563860617)) (node (lf 1564735) (lf 963864884029063212) (lf 1564735) (lf 1564735)) (node (lf 16980353229) (lf 1130512368188047382) (lf 16980353229) (lf 16980353229)) (node (lf 3326245) (lf 129751902421006) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630618117) (lf 3309929) (lf 118760544075846) (lf 4630618117)) (node (lf 101716168319113) (lf 774698304234946576) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729259986953) (lf 1008916274136809524) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257865) (lf 138001997414448) (lf 15638257865) (lf 15638257865))) (node (node (lf 11476787339) (lf 107212987334686) (lf 1062968266563715120) (lf 11476787339)) (node (lf 1071961176664260774) (lf 1134999475678314526) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 630801) (lf 9298167937122211463254) (lf 630801) (lf 630801)) (node (lf 139104664461525) (lf 1130533264412213352) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 9731932296) (lf 878307492130979886) (lf 9731932296) (lf 9731932296)) (node (lf 35737953558581) (lf 864786797241565230) (lf 35737953558581) (lf 35737953558581)) (node (lf 8191327264458147414166) (lf 1130485979371716622) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3219847) (lf 9002983960264349253640) (lf 3219847) (lf 3219847))) (node (node (lf 19059408916) (lf 1135012667535679552) (lf 19059408916) (lf 19059408916)) (node (lf 12819226783) (lf 7822320301741961707564) (lf 12819226783) (lf 12819226783)) (node (lf 876647) (lf 13154607172) (lf 876647) (lf 876647)) (node (lf 3244337) (lf 108861583835156) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1006706695) (lf 3416479) (lf 134156257230956) (lf 1006706695)) (node (lf 15772016811) (lf 8264925050528321617936) (lf 15772016811) (lf 15772016811)) (node (lf 128106595147913) (lf 8265006136212335362102) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726061) (lf 1130522266074546232) (lf 15906726061) (lf 15906726061))) (node (node (lf 112711552868493) (lf 1134993975838007326) (lf 1153030368606601272) (lf 112711552868493)) (node (lf 12282388627) (lf 8264925058224903012382) (lf 12282388627) (lf 12282388627)) (node (lf 14430134419) (lf 882790748243132424) (lf 14430134419) (lf 14430134419)) (node (lf 135805928259798) (lf 140753864188020) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 14295408787) (lf 100066497314868) (lf 14295408787) (lf 14295408787)) (node (lf 1414164371881738282) (lf 1008906383364194358) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 119311441764553) (lf 1130533258372415502) (lf 119311441764553) (lf 119311441764553)) (node (lf 3178765) (lf 118756651761676) (lf 3178765) (lf 3178765))) (node (node (lf 1335331) (lf 1135017065582231619) (lf 1335331) (lf 1335331)) (node (lf 140750441922744) (lf 900815587817979950) (lf 140750441922744) (lf 140750441922744)) (node (lf 1990819) (lf 2097307) (lf 1990819) (lf 1990819)) (node (lf 3375425) (lf 1098960780235505686) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208417415) (lf 92369916657680) (lf 7969885242734605287460) (lf 11208417415)) (node (lf 90673421238059478307651596) (lf 9297978747454954586128) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1053954476615417994) (lf 9298167919530025418806) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449927727) (lf 1130533261996294212) (lf 7449927727) (lf 7449927727))) (node (node (lf 81604190059559036492267526) (lf 123156577935456) (lf 8781623064364780814404) (lf 81604190059559036492267526)) (node (lf 93091568025196665124454420) (lf 9297978755151535980574) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 134704738771141) (lf 140747891343368) (lf 134704738771141) (lf 134704738771141)) (node (lf 1693418338862825560) (lf 91268592222216) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 12282224791) (lf 138551552344116) (lf 12282224791) (lf 12282224791)) (node (lf 9224227824150015983770) (lf 1008922876038611028) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810587) (lf 1044920335634071572) (lf 1810587) (lf 1810587)) (node (lf 3391773) (lf 7969876222341210996748) (lf 3391773) (lf 3391773))) (node (node (lf 774711505958748292) (lf 1008923970718318659) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 97926681115943859833552900) (lf 8265006131814288850990) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241445) (lf 1130533259848810532) (lf 15638241445) (lf 15638241445)) (node (lf 3408207) (lf 129753513033766) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1335435) (lf 3375457) (lf 130854232637496) (lf 1335435)) (node (lf 127005338427527) (lf 774711504548495376) (lf 127005338427527) (lf 127005338427527)) (node (lf 8486466154191170060422) (lf 963870381587218484) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577798375) (lf 1130533259983028262) (lf 16577798375) (lf 16577798375))) (node (node (lf 13490004101) (lf 963849490866397200) (lf 1071957873766367280) (lf 13490004101)) (node (lf 61026049810471) (lf 9298122862643030704144) (lf 61026049810471) (lf 61026049810471)) (node (lf 1062970472097415308) (lf 8265096218100487585864) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16577880275) (lf 1130538759688732742) (lf 16577880275) (lf 16577880275))) (node (node (lf 3288473615) (lf 1008900885470511148) (lf 8781695132953935151192) (lf 3288473615)) (node (lf 101717107859607) (lf 9298122870339612098590) (lf 101717107859607) (lf 101717107859607)) (node (lf 12618104419557713788950) (lf 1044920335097200652) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 210014640652350) (lf 8707745983091911983112) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 14564139157) (lf 918839882200670272) (lf 14564139157) (lf 14564139157)) (node (lf 532543) (lf 7379517379178834346028) (lf 532543) (lf 532543)) (node (lf 1843297) (lf 1130533258909286422) (lf 1843297) (lf 1843297)) (node (lf 3260711) (lf 8781388847497343172622) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9463472261) (lf 3309933) (lf 134153707094086) (lf 9463472261)) (node (lf 828755251310133384) (lf 7527046280379342618640) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57730333745221) (lf 1008918473160097844) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638012073) (lf 138004279394352) (lf 15638012073) (lf 15638012073))) (node (node (lf 3020005387) (lf 864777994370547742) (lf 1108013059601662000) (lf 3020005387)) (node (lf 8781505959233624260750) (lf 7379472335485979164702) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510190665) (lf 1130481580922486792) (lf 6510190665) (lf 6510190665)) (node (lf 134706416615636) (lf 1130537662458789992) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10109185075051545919507) (lf 918841538044854318) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 1405158271937331252) (lf 1008901985317683246) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 9076798001593970114710) (lf 1130493675953225742) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3416479) (lf 9076842994153359736840) (lf 3416479) (lf 3416479))) (node (node (lf 34636696838159) (lf 918844280247222339) (lf 34636696838159) (lf 34636696838159)) (node (lf 11806208975238779568176) (lf 7822338316140471222316) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925349) (lf 14496784472) (lf 1925349) (lf 1925349)) (node (lf 3391797) (lf 17181081620) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1543626759) (lf 3539325) (lf 135256305746036) (lf 1543626759)) (node (lf 26941055131661) (lf 900799095143563280) (lf 26941055131661) (lf 26941055131661)) (node (lf 128107668906121) (lf 7896107283534492270646) (lf 128107668906121) (lf 128107668906121)) (node (lf 16980484325) (lf 1130534360702631992) (lf 16980484325) (lf 16980484325))) (node (node (lf 7527046280383705464964) (lf 95668787241006) (lf 9003056044246666379320) (lf 7527046280383705464964)) (node (lf 31339638579237) (lf 900806791724957726) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135158293) (lf 972862740790706184) (lf 64327135158293) (lf 64327135158293)) (node (lf 135805122822326) (lf 9076428662987640897544) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 30238650327059) (lf 112161125400628) (lf 30238650327059) (lf 30238650327059)) (node (lf 1548443) (lf 1008911880922333248) (lf 1548443) (lf 1548443)) (node (lf 14564384969) (lf 1107970730014720014) (lf 14564384969) (lf 14564384969)) (node (lf 3375377) (lf 135249326424076) (lf 3375377) (lf 3375377))) (node (node (lf 417827) (lf 963882476215304259) (lf 417827) (lf 417827)) (node (lf 614467) (lf 1008901980485484590) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 90170355744804) (lf 7852597349) (lf 7852597349)) (node (lf 3522881) (lf 9076843001849941131286) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1188959098322862084) (lf 783715955024183312) (lf 9076843009546522525732) (lf 1188959098322862084)) (node (lf 103915460010125) (lf 7896071233846752313360) (lf 103915460010125) (lf 103915460010125)) (node (lf 7315497029) (lf 8265042170506912530496) (lf 7315497029) (lf 7315497029)) (node (lf 131407344877742) (lf 1130537660042870852) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 96216999387271) (lf 138551552704636) (lf 9003056050843736145988) (lf 96216999387271)) (node (lf 31339772796951) (lf 7896071241543333707806) (lf 31339772796951) (lf 31339772796951)) (node (lf 134704470204565) (lf 698140415009931276) (lf 134704470204565) (lf 134704470204565)) (node (lf 2072827) (lf 108860778528776) (lf 2072827) (lf 2072827))) (node (node (lf 14429905047) (lf 900827140072210486) (lf 14429905047) (lf 14429905047)) (node (lf 532541) (lf 1135030262674980960) (lf 532541) (lf 532541)) (node (lf 1826971) (lf 1130534358286712852) (lf 1826971) (lf 1826971)) (node (lf 3522845) (lf 9002902897670079692812) (lf 3522845) (lf 3522845))) (node (node (lf 1026915284114751620) (lf 1135024766928781398) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125908377247941) (lf 7896107279136445759534) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547845) (lf 1130537657895387172) (lf 16443547845) (lf 16443547845)) (node (lf 3375445) (lf 17181229094) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408215) (lf 15570108464) (lf 77978150488493595035746308)) (node (lf 10847144907794593103878) (lf 6346391609265000529936) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8412670170696942895236) (lf 8265060175009817395246) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449944167) (lf 137999849750566) (lf 7449944167) (lf 7449944167))) (node (node (lf 1188989885118226436) (lf 864780748316999696) (lf 7969822193439333613606) (lf 1188989885118226436)) (node (lf 1062952877763674276) (lf 7896107262643771342864) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130305886871749) (lf 9298077853035035983936) (lf 130305886871749) (lf 130305886871749)) (node (lf 140753462198504) (lf 972886381565771846) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 711647915559436422) (lf 864785697394393132) (lf 9002983994349209714758) (lf 711647915559436422)) (node (lf 65424767508503) (lf 7896107270340352737310) (lf 65424767508503) (lf 65424767508503)) (node (lf 9003002017000365523092) (lf 747682759690207244) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 208915598770236) (lf 135249057988616) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 118209782210711) (lf 1008906378532012067) (lf 118209782210711) (lf 118209782210711)) (node (lf 499757) (lf 7895990184446622285868) (lf 499757) (lf 499757)) (node (lf 1663131) (lf 1130493676490096662) (lf 1663131) (lf 1663131)) (node (lf 3490079) (lf 90169483231246) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1089541) (lf 3162467) (lf 118760409858116) (lf 1089541)) (node (lf 8486322024707295297670) (lf 900812294115098640) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259987013) (lf 954868679756480564) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911015) (lf 1107976778201088038) (lf 16040911015) (lf 16040911015))) (node (node (lf 13490266249) (lf 1134986279256612880) (lf 1098986069003108400) (lf 13490266249)) (node (lf 91277957943849737030778894) (lf 819747501761806366) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 909327) (lf 7896161338824648720460) (lf 909327) (lf 909327)) (node (lf 64329148440629) (lf 1130533263338471512) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 10035244958226898321416) (lf 95661001654307) (lf 1153056759033544792) (lf 10035244958226898321416)) (node (lf 7010591510958326464662) (lf 864785697729937452) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415255) (lf 1130534357749841932) (lf 135804250415255) (lf 135804250415255)) (node (lf 17249050817) (lf 8560181037701221892104) (lf 17249050817) (lf 17249050817))) (node (node (lf 972878684649324680) (lf 963875884313002048) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 516143) (lf 7379562415175108132908) (lf 516143) (lf 516143)) (node (lf 123709958095064) (lf 16845668388) (lf 123709958095064) (lf 123709958095064)) (node (lf 3457325) (lf 1107963581577953294) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11074117765) (lf 3408249) (lf 134154915053656) (lf 11074117765)) (node (lf 1044936279962452104) (lf 783705503489703952) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 7047028745) (lf 1008923970718318644) (lf 7047028745) (lf 7047028745)) (node (lf 16040943819) (lf 134150821412912) (lf 16040943819) (lf 16040943819))) (node (node (lf 5167751181) (lf 918841536971112478) (lf 7305793459875714990136) (lf 5167751181)) (node (lf 1369129474381430828) (lf 9297933719155262193694) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1728595) (lf 738675560167014408) (lf 1728595) (lf 1728595)) (node (lf 974951) (lf 1130537662727225452) (lf 974951) (lf 974951))) (node (node (lf 7748434236364146507923) (lf 963877534318641198) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105565532897448) (lf 117659019165748) (lf 105565532897448) (lf 105565532897448)) (node (lf 5973401673) (lf 882790748645785614) (lf 5973401673) (lf 5973401673)) (node (lf 3383707) (lf 7231790286609372577804) (lf 3383707) (lf 3383707))) (node (node (lf 1288063580368977934) (lf 963880282359513160) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1441187618913452080) (lf 8265096202707324796972) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1990887) (lf 16846258284) (lf 1990887) (lf 1990887)) (node (lf 3424567) (lf 101165136543766) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9597689991) (lf 3473791) (lf 828752495148138532) (lf 9597689991)) (node (lf 33538393350181) (lf 1134986279256490000) (lf 33538393350181) (lf 33538393350181)) (node (lf 1044953874296258696) (lf 8265060179407863906358) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15906480301) (lf 891820488761327684) (lf 15906480301) (lf 15906480301))) (node (node (lf 25840603766799) (lf 100066833752118) (lf 7969885260326791331908) (lf 25840603766799)) (node (lf 31339638464533) (lf 1134993975837884446) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308436063486623812) (lf 1130533257969762312) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 7986815065) (lf 7969633025762309292040) (lf 7986815065) (lf 7986815065))) (node (node (lf 10256777044239291965458) (lf 117658683621428) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 2056383) (lf 1008916278968844360) (lf 2056383) (lf 2056383)) (node (lf 1008925627905638600) (lf 1130494775867523092) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3195157) (lf 9002749775282748817420) (lf 3195157) (lf 3195157))) (node (node (lf 1351717) (lf 1135019264605519939) (lf 1351717) (lf 1351717)) (node (lf 1728707) (lf 7896026214343152943150) (lf 1728707) (lf 1728707)) (node (lf 7315693605) (lf 891802896575283236) (lf 7315693605) (lf 7315693605)) (node (lf 3260741) (lf 118758262374436) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1335429) (lf 3277145) (lf 16509747248) (lf 1335429)) (node (lf 96218610196615) (lf 7084261372214724771856) (lf 96218610196615) (lf 96218610196615)) (node (lf 98531217821732469624815622) (lf 8265105211006091182126) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986864231) (lf 891803996086911014) (lf 7986864231) (lf 7986864231))) (node (node (lf 11342520455) (lf 900799095143686160) (lf 9076770953051996094502) (lf 11342520455)) (node (lf 1062952877763625100) (lf 7896125277042280857616) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 121509793800333) (lf 8265105220901695832128) (lf 121509793800333) (lf 121509793800333)) (node (lf 17181819112) (lf 1062958374113345606) (lf 17181819112) (lf 17181819112))) (node (node (lf 783713206178758790) (lf 918828892922937388) (lf 9003056051943247773766) (lf 783713206178758790)) (node (lf 93694038668630720082395158) (lf 7896125284738862252062) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426915254355) (lf 828747552983023628) (lf 65426915254355) (lf 65426915254355)) (node (lf 139104664527037) (lf 891787497708060680) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 12416376981) (lf 1135007172595253302) (lf 12416376981) (lf 12416376981)) (node (lf 16980123837) (lf 900814488306352172) (lf 16980123837) (lf 16980123837)) (node (lf 16980386013) (lf 882790749182656534) (lf 16980386013) (lf 16980386013)) (node (lf 3227941) (lf 107761669537806) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630585349) (lf 3178857) (lf 134153572876356) (lf 4630585349)) (node (lf 101716168335497) (lf 1008898685172187152) (lf 101716168335497) (lf 101716168335497)) (node (lf 4899528713) (lf 918844280247222324) (lf 4899528713) (lf 4899528713)) (node (lf 9076870068535266164902) (lf 107762541953072) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9597722763) (lf 783715955963707422) (lf 1062958370958917680) (lf 9597722763)) (node (lf 131404458746023) (lf 954855490583167006) (lf 131404458746023) (lf 131404458746023)) (node (lf 1504262753647902734) (lf 9298167931624653324364) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 68727329300533) (lf 1130538760896692312) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 79724123619464) (lf 864786790262095907) (lf 1153056760912593012) (lf 79724123619464)) (node (lf 9076653869361651826838) (lf 963864889532268588) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122609976533143) (lf 140747891376140) (lf 122609976533143) (lf 122609976533143)) (node (lf 3162371) (lf 8560262102494514708488) (lf 3162371) (lf 3162371))) (node (node (lf 1269907) (lf 1008911876090257472) (lf 1269907) (lf 1269907)) (node (lf 12953575583) (lf 8265006130714777223212) (lf 12953575583) (lf 12953575583)) (node (lf 140752589652184) (lf 2056240) (lf 140752589652184) (lf 140752589652184)) (node (lf 3457327) (lf 9932505108) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13221798021) (lf 3219847) (lf 134155988795496) (lf 13221798021)) (node (lf 11611234443) (lf 7527055287578597376016) (lf 11611234443) (lf 11611234443)) (node (lf 110514274869385) (lf 7527136373262611120182) (lf 110514274869385) (lf 110514274869385)) (node (lf 13429720636300764741676) (lf 882806692436803640) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 112711552835723) (lf 963877533244899358) (lf 7969885253729721565240) (lf 112711552835723)) (node (lf 1466419) (lf 7527055295275178770462) (lf 1466419) (lf 1466419)) (node (lf 16309199059) (lf 85221278351368) (lf 16309199059) (lf 16309199059)) (node (lf 7986667575) (lf 1130538762373087342) (lf 7986667575) (lf 7986667575))) (node (node (lf 3556941829) (lf 1135002774548742190) (lf 3556941829) (lf 3556941829)) (node (lf 516147) (lf 900819992307105846) (lf 516147) (lf 516147)) (node (lf 6510288969) (lf 1044920335231418382) (lf 6510288969) (lf 6510288969)) (node (lf 3260681) (lf 101164465455116) (lf 3260681) (lf 3260681))) (node (node (lf 999903581552459926) (lf 1008916274136809539) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1153027620231151800) (lf 9298167914032467279916) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925315) (lf 16846323828) (lf 1925315) (lf 1925315)) (node (lf 3506491) (lf 134150485868566) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10134610055) (lf 105564055560256) (lf 8707691955289546227748) (lf 10134610055)) (node (lf 59926403915789) (lf 7822239221555506102288) (lf 59926403915789) (lf 59926403915789)) (node (lf 15772262603) (lf 9298113876334496874550) (lf 15772262603) (lf 15772262603)) (node (lf 9298226494919463764140) (lf 1044942876092203076) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 25840603750407) (lf 112163273637964) (lf 1153030369411907652) (lf 25840603750407)) (node (lf 93089501971846011145191444) (lf 7822239229252087496734) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12544308436063486509076) (lf 1130537656016338952) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 7852597305) (lf 7305577260705321746440) (lf 7852597305) (lf 7852597305))) (node (node (lf 12282159251) (lf 123151745310772) (lf 12282159251) (lf 12282159251)) (node (lf 1400987) (lf 1008918477992099916) (lf 1400987) (lf 1400987)) (node (lf 1810643) (lf 1130511268542185492) (lf 1810643) (lf 1810643)) (node (lf 3277079) (lf 1098955282677366796) (lf 3277079) (lf 3277079))) (node (node (lf 95119098552453) (lf 1135023665269669972) (lf 95119098552453) (lf 95119098552453)) (node (lf 97926090784102505085681668) (lf 7527136368864564609070) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906709733) (lf 1044925283906158628) (lf 15906709733) (lf 15906709733)) (node (lf 3293511) (lf 17181212708) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335431) (lf 3490139) (lf 118759604551736) (lf 1335431)) (node (lf 127004935774343) (lf 7895918111459421437968) (lf 127004935774343) (lf 127004935774343)) (node (lf 1035945575462789314) (lf 900819985864507444) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7986798631) (lf 1044926383417786406) (lf 7986798631) (lf 7986798631))) (node (node (lf 92918464454789) (lf 954842291477438480) (lf 972878680487821360) (lf 92918464454789)) (node (lf 26941189316623) (lf 8265096187314162008080) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062962225558880396) (lf 7896125307828606435400) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16577896691) (lf 1098987171132375110) (lf 16577896691) (lf 16577896691))) (node (node (lf 1140973581) (lf 954857684640227372) (lf 9076897071433748742214) (lf 1140973581)) (node (lf 93696104730989123407757334) (lf 8265096195010743402526) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 47834326425623) (lf 891797947766325260) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445872513899808129212) (lf 7305793433487435923464) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14564139159) (lf 900825483422752832) (lf 14564139159) (lf 14564139159)) (node (lf 4362592311) (lf 1008900880973856812) (lf 4362592311) (lf 4362592311)) (node (lf 15101321431) (lf 1130522263792844822) (lf 15101321431) (lf 15101321431)) (node (lf 3162407) (lf 130851414065166) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483200005) (lf 3342697) (lf 127556637229126) (lf 2483200005)) (node (lf 128105521160357) (lf 6715389541134645952528) (lf 128105521160357) (lf 128105521160357)) (node (lf 5973286981) (lf 1135017065582231604) (lf 5973286981) (lf 5973286981)) (node (lf 15638257833) (lf 118757658394672) (lf 15638257833) (lf 15638257833))) (node (node (lf 13624270987) (lf 819744752982736926) (lf 1071975465952673840) (lf 13624270987)) (node (lf 1071952929991475342) (lf 6420241643651337650206) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 794697) (lf 698134917183275016) (lf 794697) (lf 794697)) (node (lf 1135041812513980628) (lf 1071984265065775208) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1543675923) (lf 900815593925050414) (lf 1543675923) (lf 1543675923)) (node (lf 3825655861) (lf 900815594260594734) (lf 3825655861) (lf 3825655861)) (node (lf 9076798002144061571222) (lf 10403037198) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3260675) (lf 1153040260990173192) (lf 3260675) (lf 3260675))) (node (node (lf 19059408908) (lf 1135014321366990912) (lf 19059408908) (lf 19059408908)) (node (lf 864796144030826654) (lf 7896107278036934131756) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 843843) (lf 16845930564) (lf 843843) (lf 843843)) (node (lf 3309873) (lf 118757188632596) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1543577607) (lf 3441021) (lf 135255768875116) (lf 1543577607)) (node (lf 15771984011) (lf 9297942718657935556624) (lf 15771984011) (lf 15771984011)) (node (lf 128107668906181) (lf 9298023804341949300790) (lf 128107668906181) (lf 128107668906181)) (node (lf 139104127639757) (lf 1130531062167699512) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 112711552835717) (lf 1135014319085289502) (lf 8560262128882793775160) (lf 112711552835717)) (node (lf 16308953267) (lf 9297942726354516951070) (lf 16308953267) (lf 16308953267)) (node (lf 16309182611) (lf 1130511267736879112) (lf 16309182611) (lf 16309182611)) (node (lf 135805928259766) (lf 140753998405750) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 14295408773) (lf 105564055535668) (lf 14295408773) (lf 14295408773)) (node (lf 1564861) (lf 918839888374759488) (lf 1564861) (lf 1564861)) (node (lf 14564384981) (lf 1071941932995690510) (lf 14564384981) (lf 14564384981)) (node (lf 3195149) (lf 127552744914956) (lf 3195149) (lf 3195149))) (node (node (lf 303139) (lf 1135017070347386952) (lf 303139) (lf 303139)) (node (lf 140750441906360) (lf 918829986595897390) (lf 140750441906360) (lf 140750441906360)) (node (lf 8929278100447367282850) (lf 2097403) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408193) (lf 7231952421693516349462) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13355901063) (lf 92368640958480) (lf 8707755005684329529380) (lf 13355901063)) (node (lf 90673421238057828838834188) (lf 7379562399781945344016) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1679437) (lf 7527172407557188288576) (lf 1679437) (lf 1679437)) (node (lf 909359) (lf 1071964473856475204) (lf 909359) (lf 909359))) (node (node (lf 87420906365067) (lf 123156577386563) (lf 9002983993249698086980) (lf 87420906365067)) (node (lf 93091568025198314593222676) (lf 7379562407478526738462) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311307415701) (lf 698136016963354636) (lf 119311307415701) (lf 119311307415701)) (node (lf 1693418338862694456) (lf 9127198728) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 14429708439) (lf 864791194952532022) (lf 14429708439) (lf 14429708439)) (node (lf 1548349) (lf 1135023665605214292) (lf 1548349) (lf 1548349)) (node (lf 1827027) (lf 1130531059751780372) (lf 1827027) (lf 1827027)) (node (lf 3440925) (lf 9002893890470824935436) (lf 3440925) (lf 3440925))) (node (node (lf 1026915284316102818) (lf 1008923977362178134) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 117111747322053) (lf 9298023799943902789678) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443613413) (lf 1071946881670430756) (lf 16443613413) (lf 16443613413)) (node (lf 3457359) (lf 130853024677926) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1597579) (lf 3408225) (lf 134152767569976) (lf 1597579)) (node (lf 6715398561535624495238) (lf 783718703803252752) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1035945575395639430) (lf 1008906378532012084) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257863) (lf 1071947981182058534) (lf 15638257863) (lf 15638257863))) (node (node (lf 110512261111941) (lf 1008885487810928656) (lf 1107986671322202160) (lf 110512261111941)) (node (lf 61026049777679) (lf 9298167898639304491024) (lf 61026049777679) (lf 61026049777679)) (node (lf 614471) (lf 9298113886230101524552) (lf 614471) (lf 614471)) (node (lf 16577880243) (lf 140750777180230) (lf 16577880243) (lf 16577880243))) (node (node (lf 26939175837705) (lf 1008900880973979692) (lf 9003056061838852423768) (lf 26939175837705)) (node (lf 135802102669479) (lf 9298167906335885885470) (lf 135802102669479) (lf 135802102669479)) (node (lf 12618104419557713690646) (lf 1130531059214909452) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 25636552766) (lf 9002893888271801679880) (lf 25636552766) (lf 25636552766))) (node (node (lf 14564139145) (lf 918841539252813888) (lf 14564139145) (lf 14564139145)) (node (lf 4228309039) (lf 7527091331768779194412) (lf 4228309039) (lf 4228309039)) (node (lf 23623114840) (lf 1130534358420930582) (lf 23623114840) (lf 23623114840)) (node (lf 3309863) (lf 828740400520232974) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000343173) (lf 3285391) (lf 135253218738246) (lf 10000343173)) (node (lf 1044936279962468516) (lf 7822194185559232315408) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 48933166948361) (lf 1135019264605519924) (lf 48933166948361) (lf 48933166948361)) (node (lf 1049465172316979368) (lf 129752774836272) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5167489035) (lf 878307491057238046) (lf 1108016358136594480) (lf 5167489035)) (node (lf 35737416622125) (lf 7527046288075924013086) (lf 35737416622125) (lf 35737416622125)) (node (lf 5167980561) (lf 698139315229851656) (lf 5167980561) (lf 5167980561)) (node (lf 1135041812513980628) (lf 1108013062084804712) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10134659219) (lf 954858789453594670) (lf 10134659219) (lf 10134659219)) (node (lf 106115288719529) (lf 105564391079988) (lf 106115288719529) (lf 106115288719529)) (node (lf 1777753) (lf 747682759824424974) (lf 1777753) (lf 1777753)) (node (lf 3449251) (lf 8781713103371979554824) (lf 3449251) (lf 3449251))) (node (node (lf 1288063580368977934) (lf 918844288233209928) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 11806208975238779568176) (lf 7896125292435443646508) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990885) (lf 16846094424) (lf 1990885) (lf 1990885)) (node (lf 3424565) (lf 7305793440084505690132) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2617368583) (lf 3359103) (lf 17181868148) (lf 2617368583)) (node (lf 59926672416811) (lf 918813493921480720) (lf 59926672416811) (lf 59926672416811)) (node (lf 1044953874296258756) (lf 8265042165009354391606) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15906676941) (lf 1098979474550980664) (lf 15906676941) (lf 15906676941))) (node (node (lf 918828891648401546) (lf 11274715171) (lf 9076843020541638803512) (lf 918828891648401546)) (node (lf 31339638579221) (lf 918821190502875166) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327403610181) (lf 1130522262853320712) (lf 64327403610181) (lf 64327403610181)) (node (lf 1112522164304265398) (lf 1152998479547695112) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 47830836371475) (lf 112155286855732) (lf 47830836371475) (lf 47830836371475)) (node (lf 2056381) (lf 1135012670488936512) (lf 2056381) (lf 2056381)) (node (lf 123709622493385) (lf 140747891392526) (lf 123709622493385) (lf 123709622493385)) (node (lf 3457297) (lf 17181016076) (lf 3457297) (lf 3457297))) (node (node (lf 1351843) (lf 1008918477656555596) (lf 1351843) (lf 1351843)) (node (lf 680003) (lf 1135002771930906670) (lf 680003) (lf 680003)) (node (lf 7047258181) (lf 137999715532836) (lf 7047258181) (lf 7047258181)) (node (lf 3547567) (lf 11006246948) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740205138888510980100) (lf 89619861766160) (lf 1153055656032239652) (lf 9740205138888510980100)) (node (lf 130304812884133) (lf 8265006115321614434320) (lf 130304812884133) (lf 130304812884133)) (node (lf 5167947789) (lf 9298059838636526469184) (lf 5167947789) (lf 5167947789)) (node (lf 16040960233) (lf 1107993270875504708) (lf 16040960233) (lf 16040960233))) (node (node (lf 96217938927759) (lf 783720904101576748) (lf 9076843027138708570180) (lf 96217938927759)) (node (lf 65424767508531) (lf 8265006123018195828766) (lf 65424767508531) (lf 65424767508531)) (node (lf 9003002018649834406084) (lf 10403020812) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056435) (lf 118756383326216) (lf 2056435) (lf 2056435))) (node (node (lf 100615985488019) (lf 954863187500105782) (lf 100615985488019) (lf 100615985488019)) (node (lf 8389140541) (lf 783720896652492844) (lf 8389140541) (lf 8389140541)) (node (lf 1728715) (lf 1130537656821645332) (lf 1728715) (lf 1728715)) (node (lf 3359007) (lf 8707836057283482812428) (lf 3359007) (lf 3359007))) (node (node (lf 1368103) (lf 1135030262339436640) (lf 1368103) (lf 1368103)) (node (lf 117111747289221) (lf 8265042160611307880494) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547813) (lf 1107975678689460260) (lf 16443547813) (lf 16443547813)) (node (lf 3391829) (lf 12348489776) (lf 3391829) (lf 3391829)))))))
set_option maxRecDepth 524288 in
private def p42160 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a7a957c6150a32103a956c8352557020c954c81b0ea10cbe314806d08390cb61968361065d037601e812901b94a9e2f8863ea43b075c90e529f83b24a7a952c52508394a8e0ec820725434944041529f8c1a0184104441787c6105a94ec1d9026e0c0c104929b82d21e743b7c83f0edd4a66039841aa52f0ea494ac71f252745040e152918b164a3e2cb85a6a37701e48dd528d82ee166c29b528b8a46105a7ded05f1fde0bb47de528983be011c0fa52878736483a360c58b0abe169a35dc6c10b7e1aea942c58f0e4a16aa941c58d09391e9e42087a6a5031aac3568c8ca4ff092c152527d8c0207f293dc4f10b1149e605780d8a4ef1a5c35c52758d2e17f435c422787660ed4113527387620c9a41bc7d3106d07ae0eb803304de07aa938c0af021149be057810481bb02bc06e46dd8dfa1cb236cc6d90b8e1b72936c62b044d49ae1d691cc8b5f0f842c5858d081116b62d7856d0b591f4643583550fbe1f42934c31324cf21943e3c84b0f8d499636b86d5064a14d2931c3210a6949862cc85a6a4bf02bc06d525d8362036a84cc0af020d425e84b9098a4b7078c1278024a4b30c141045257875a0f32892c0170bad436e89286ef0dda436a892d0e30de6449292ac3db00ca103a86bc6e50dc6435a845c1e10c4e175a785d08b1e4e0194785508b80b2016c8455253841249468aa8748a49f08bc313806b0445493611a82849dbb048c0928edca497492c53386a914c1492e35586ad15314926040878d8f1a491e427874a8f6b210c3da52458c66081c921d155105d1ec642687b0a48302043f6c7ed109a1d2242fc85f10c21ff291fc0150036041a91ec447085a336a91dc24d056548e673082e71afd48de0a886a91afd48d635586a9168948ce273923190ae20064258800a45f0f8422c922d8086101a34ec5d70dfe1a742c4485387320efa39ec8530e7a48ae40f859e9093215c37b873f8e7e21221f8c3d907e13d1e019803b1e8d48a642687eca44f15d42c38494a44b0c145a7522383ae07aa34cc6ff0d3148861ec85df08720fc290fc7590f1d1a6634c8588a43b0b9c2f0803703d902d612680b50209486e091811d1e85038e0bb859b03a5037e06f800b01c5456e1d9915aa41f483c2cf52198b220fdc24a5217874a03cc0e251f1873247c290ac6b50d66175a909c6c90e3548461c4864d0e0d483e1e1920d9042208c3ed41cf835a073a905c51d241346dc3c152078b3e138c0da47178b2a1c5a902c6fd0e2a1c5c34b85f70bad0f5e0ef80410bfe08d40fd43d587ae0d5c1ea5203809a100a900c01b002a166c08347358e961cce00387350e65107e03b841ea3ff1c848fed13f1039107e1f185310c52107a84cd0b321321bac85e5097a3fa425c37490baa3fb1bcc373909ea3f717cc20051f983c20c741188224a3ef17840f551f585ae0dd2844c5910931421e84386e7211147ce37986e9211d47c61bf83c28f9320fc3e451ef87c2077c0278024a3db11348f051eb8bf212342044767909e1d9a6accd591aae16228f4d1e51061479e300804f08091fa640d87e8a3cb213c3c651e38d2e1b6a8f0c61f23b9477e0a083748f2b148c36d473b8e761e5205cc1b10171203e41f880e88330f8c20c51dd87c6106a8ebc3e323ad476e8d58d42a3a307bc012477fa3a21dfa8ecc6710571475e316841aa3ab18ac11251d383c2089a8e8c8611039473e0aa81570049473612682b8a397164428051c987c6107a8e3c3e30c5a107a8e2c1e10c5a089a3acc8430eb1470e1c783d28fcf1f9c3b4c83f0ed120ee421883aa3831a5c35b47c18b1a12523a2c7450f8146fe37e8716a37b213c3f151bb8c5a0892402c81d10c220123fbc775103d1d063a087f68f4b21543d251b9a292207a405c823101546de39f8808a36b1fa440d8792a3670e348c0480d8fc6213c40651b18f7e212c3bb51af82ee06a28d6c7e3109e20c28d5c1ad0362041a8d4c6fb060a1bd28d3c39d074e2fb28d2c85f10c21eea8d1c24d05694686126866b03e20a1a8cfc5bb0dad46768ce86ed0dde405a8ced0190de2410a8cdd01f208e1bcc8275199878a216a8cbc1b70e0e02ec3259180a32b188c36b47478e8e217c390519387522baa8c8c71f231f44fc428518d90c6462e8a49172a3130e341e65173870645ca8c3c3450799461619883690579460e0f181e506e945f68be83c0a3030934145517f82fa068a8bed13b0e4145ee37e83910cda1c628bcc6e30dc2410a8bbc0670152002c083517580de041a8b9c6ab0e0945c68b083c0a2df1f5c3bac8550ee91d868b083be8e871d0c3b0516d86fe0dec5dd516b8fae1ef642a87bca2d30f941f38588a2cf150c26484eaa2cb132428e5163836a1c140a486a30a0545868a487d6a2bf03cc508515d868606a28adc1ad02ea073a8acc5fd080d455e3c59155909a1e5a086c0e71f15042e08580130219209e43583bf0fbb1d143ee47318e62209c2dc51538686023c0bc81a8a2a31c848a7c2a510ce1ebe42087ae8f5721843d5514d827e00920e8c1ad03a1452e2668502a293215442951478faa4516430877ea28707148a0c8690f0f208c3c3513f90c2217a89ec3c32277217c43087d48ef70f0c06087db078f06dc1e2c7430ef50d261e38349078944e61be81b4a26f0e6c0e15135814e06aa899c46f092544c6324836f0b11) (q (ReplayFast.packedGroup 6 0x4de62f98404a6ef187431f5375875e072a97fc61d25fd4dce119806b01514dc630e92d8a6df0b540a34fe589ca32527f1cfe508463f8a9b6c59126d714042bf8494a6d315e42d347f98ff21f929b3c7890ad54d9620284030bfa140a9b1c59903994d860568732a6bf13f48ac535d80da10629adc06d10c14b9e30d92e6a6b311c405c53579bce37a42c451858762461299cc36906614ca623f83f0a60746b49515243a4864a8a95bd2a30bbe00e441891bd07e54ad602f9328a55f183410352a38bbe18ca94dc6250839499696492d6a48b0b7c39b51f788fe48828f9c5f90809467639583d4a33716640e84f9d894a128c7ce51318c4e088a86bc769000d421e316841c90c3187c20e48558c564992427c06723b9213602c92a29097183492248438bb618ca420c1ad267120fe032929a905b47cc843482b8e0244c2414d19d2335208e02a932890430164969481b87c24ada40cc3db255d205e0329302902b1b8486b481383ae47da0f4c1d703d107b60eb81ec87db0f641f643ef87b20fba1fac3d907e9082e0ec820a84070764101440f87b6103a103c1d9040d08160ec82048fbf10f495a47898fbe1e223bec7df0ef91ee641187b8827b208c09e47d39046208239cc7d30e711d4e3e987528fdf206c3f7477190361dc23f9c8410fe51d7e420875e8f7f212c3df476390aa1d8a39bc8550e6d1f3643087cc8f8721843e144cb907e132a3fcc8430ff10b4e42782d28eaf213c3ab472f909a1cba2dcc82d0b71204641585b88ff720a42dc456b903215aa3e7c8150ad51f36408856a8f73205c2b54763902615aa265c7fb09950d563e783548e6f1f341aa42d38f720b4a09ec7630279001e39b80068e5f1cbc00347398e72001a9aac625082d4a462a99290a5af019496b432f87c60cba94cc3e32531089e0f08226a4fb077c93e41eb8bce07aa7a3c0371e8d038e0d680e28e2f1bf438b520387c2480a9a9c3ad231147ae1f091eaa3f70f848fd4147835e051a350c6ff0d41088e0f0822284430784110447587ca11d20fec1df03f907ee0ef81fa83ef077c0fb41f983be07e210fc1e1043d100e1f0840288130f8420446498e02192238ac6fd0e291c4e37e87128e231bf4388441d87c6107216dc1e505b507d60ef81f4839b06b40e641d3835a074a0e5c1ad03951c6637e8718a6a30e2c382440587c21012200c3e10801475603a91d4a62b18a498a51f980ea47e28e2c0792389479e1f091e6a2f716548bd534f86d20d8c194534d804a1724111534b8d96288a147c16d00490a26144835b051d4d2622791dca68f01b48e442ab8ad60d541558816a68b18a48ee52b580724ad29a1c62523b94bb622983e30a460cba927c5f925d90aae41187ce844b08bc03581e1249e189c15582af04494b96035822f25c91e863e987a0863311c424c4225844a0c641ba53418baa172c36a533f8c461b52922c1d90532491299ed2430c654cee00d8108a3ab078419291d4a673078411381caa66f1dac417533583c20c7c3158220a5cb0784972528b8c524a2a3ffc8550ffd4ad61ec85df25694cce8b783bca65f0f6c99751e38c560c7c8f151c780f2471a0a1c1430b1149ee27d927a87e70f641f9420983b2082297bc1d90c1a4bda089c113010149b603a81e1064a49b2970c5f725c14cc60158082a65f144c20752c183b24b02996d1d706594cae3169326901315ac404884b10294ca630692d2a64f01cc8e453258bbe4c8e3038632a643047c04052e58c564b9298fc62b0da920de3a988370c654c7641b8752a6371f8c0415319a4a201f2294c52d0a511d463a882c910361eda98bc61f08424772952c07725494c561f180770a62107294ec06125394c4e2c88502a623187c20dc3e300da106a41cc84f10711d6e426875aa61f09b42f2848325e94c363cb82c8a617043c984c29105914a6e186851925364b5a165c1d905954b562f984f725a91f2e43087cb06a94c1e30e863f0b7e1b5a969c1d925a54c1617584e502a54c0e18192d6a6031a5c36b51bb87c6187c22a841a8a1307848dd45058a0a15bc28452cf80ca4b3a203c3e1080d1ec62bf85790a650b2e10382cb0f2f1ec43cb52ff8c7e16fc36a52fd87560c9c1ac83cca5f7188411992e788b64b9a97cc03909c204dc1f981690fc21dae426876aa5ef0c0c10452ed87c2012497652cfa59e4b24043c1d9010d4bd6320864ea5e704dc0b452a58c3e0f8c22892a4a5e317242e5802486370c6c1ba52ef85220422964d2c90fdd4bb624884048913123c24485888a5314a42c452eb83c20892974c61f089a4b9e2f9863ea4b3006c070461783b20164043c61724b102160428001010d4b9618f8224a5c70f6401783f2a5ab0f8496a52e18d2e1c2c35b52478eea1e023f1d2470fc54b7e017922ca5bb187c96dc3e308a2106a96cc6970da94b5602692d4a5af076430c8208a3f318848fc52d588ae101a929c1d90606494c04252d3852e081a968c291021d4b3e1ed86150a22103a966c50b0db14b2e00480190bfa13d420352c990361e7a963c57909254b1631186df2587173433e52c18532081a95fc5cd0d6d48b61ec85e909be0fca29dc3e3089e48b229cc5390aee14ea95ec04d0341475e03c91d6a577155c95cc4cd0a6d4ade34b85fd0bad4ad627083f2a56717f427a922ea2b30f848ac52b1861a) (ReplayFast.packedGroup 6 0x55be3318492aadb13243e6556b841a0cb2ab4c6c30651559e19d8339182d559610694d9a69e0ad2a55c71f29560ceca6c55298d9254a2ab1d1492965558636484c908da529c38f42a58cee0a92aafc3bf2abb44ec38f555b8b2e55662ad85a6aaaf1aac3568c9ea29f19dc8a78722aaab19c40ff83ad0569554e0c581a8aaa318ac110554f89aa051aaa6c3ad230d552e01f80a8aa930e3c3948784aa8f0e3c8df5545871e550e39483d2aa834c548438328aa4f549c42b553f87521c823e8c6cb05a21f4438f553d84b60bbaa9dc6c92a7321249a855378dee52ac38f5535a282071a8ecc0e523b107de2fd81f6aa67463ca5a5531a33206e2a43c58b290d54be10682b4aa5b1c9c1ea552b86a6096c17855298992150c28e5527900213aa32ac6610caa175aa92c0950269548e3519350aa431b24a8fc39d0e3d4e9e1d593a6aa3b2174a59551b867e0f32a8cc6cb0ded217e26485430d9213ac42f871eaa2f44fca8ac3a929cd46461d486c9232252caa76c39129d9544e2c685a6aa1f0344a875511a75a0cb2a87c0cb004954362bc8498aa1717e420355098ec21c12a83c74510055416361815b0659538635894e0aa07525c4285501a2c21c1aa7fc57f093153f606a8134a9f705240ad81a2a9f307fc18854e1870a5382a7bc3a102c61b340e383130f071f1c3c154f58ab616b2a76c58f29d953ce2fe8404a973079ca5c54f189a2051aa77c77d100553b639294c8a9d71c942d654e9a2921c12a73c6c90e3d53964289172a9c703cc0e354e185e61efc42b8704a9bf0d1404781a8a9bb0e34a5054db899a14d2a6cc6ad0ded535e36486cb18b953562cb855b0b51534e9b48498a9a30e2c38354cf80e20092a66c6a90d5630c2a65c2930621532633291bea98f199ca62c0d50515530e2cc915aa9471b3c16894a2a9830e9c1d48acca9170ed4a4554bf8752450c38f54bd8c52105aa5dc6770e4152e605d8288a96f02ec0dc54b58d521c12a59c6a926a152c61f481490a0152be8c78704a95b1bdca55c73f10c952a62648723294f1ee443454a59002139aa51c7d10e4552861d683d2a93f151c884549d875a0ae2a4dc4c90a355266367871ea92f44fca4ac3a329271b2c38f54918aee13fa171c2e304ed521e2cb9486a91f0e04063948d82a206e2a45c0ff233552261a283d4a90f154c2d4548581fe0ae2a41c0a1025552064058868a8ff18a420d547d8d861c7aa3dc5ff03ed51e602581f4a8ef056ca3ac6c3065551ce10682b2a8e301dc20c478587560d041e8475f8ebe1e12a37c059086618643f6c0830fda103aa36c5ed27dd51ae2fa804103f151a60be935b88aa4d6aa33c055023201f2a05d3ed0f1a0212916c03b281646d4916514d80de4532a32c1250109518e30c8206a8c34fbc08f9248a8bf02bc070545da5520212a2dc14105b5516603893aea8af00b408f9249286551562cd81cea8a7048404254518c1a513e2f08632a89b01cc9a1544b805e4c6c9165449826a28a29c2c4e527094e0628582f927014eb603893aca88f0b9c0f454218c025082a22c5eb05da01f4a21c78d03d951060259412a4b349640ac543f808a0562a1ec601009e07eaa1dc075063a4baaa1cc04b27cd50de0248402a6ff112c9bf54358a5e4722a19c5e127dd50c6300804f081150be3eb83c0a85b182c21a802d2857178441b5429805e020aa13c5cd0b7a1af2a12c5e10c0e4f6c9f741138052015408954238a4a112c8435421809e101aa0fc0290c0e048441bc83701011da63b481eca83b11dc1f8541b809e505a9afc04d26bd506613482c8a82f08b49e253f98be64fe2960c6132581505613480c8a82708dc9e2541180f247b2a05c2e92815503e03b91e0a81b17b41f8540b8bd607b2994c5ed265150262378648a80f187c94c47698ed2054aa02c5f308ae18faa01c303169d5006309805902360a7c9ffc08127fb494410353fb8c4218fa9fcc44d08094fde3168222a7eb10b431953f388fe2d829f8c3f1235a18ca9d9c067025202bc9d953ef806609a491153ed80720b9c0f653eb80c20c0c10453e98a4a4d729f3c5ff03f54f9627f93e38ada14da9f0c5bb23b94f7e06a8496a7bb08e402093c4a7b747944188632a7b318b49a453d78b1614049eac5770b4d4f4e01d85ed279a0b9c9e8c7eb0e7607b29e7c0650c324b029e6c4e107e54f1e21e93c6a797017c14b860d05954f2613e81f4a78f17b491191b507e54f162fa81faa7870e341e693c186c60a2a9dfc60103f14ef602081f4a77701b422a80a88f2301b48dd47698ed21e429dcc33303494ede199832d06062d4a9dac03b0bc218cc41891bd23ca0fc4911847704b20372921c60d248512763e28312892f125c2b8849ca72f00e49cb53b38c3201948aa92ef040d4ec6333868aa75f0ac431391d2a75b0ac48985303a60647da9d5c4d70d3e051a9d4c831237a12d49104165826e0592997c063265d4e9e1a083cca74b1a5c38786b8a747167c3b1881ea74318ac111539f84aa175a9cec4fd08114e6e1d783d2a73311f4910539789c20fba9cac58f0e214e4e2fc8408a5ef018497b53918f9a1dca9c7c3ad07a14e3631291c8a717162c2805243a4864ad29c4c58d09254e1e321881aa3ef00d48fb53858bd20fca9c1d1ad07d94e0610492c9081d4dfe27b8406a6fb0d5c198537b8086))) (q (ReplayFast.packedGroup 6 0x9b4021849b1cee120c595809714791a4e1b783650cea0ad415c829103e6009c3b58d210d26179c911878f0f6a0b241b783652b760ae23b5c36f06ca19d415a82b903e606c40d6876b10570444083476b836206bc8f78291004e1dac415883d04da0b243db92a900f920f66898429107920ae0d881af23de20ac040476b836206bc8f7876b010a20ae3a5874d237a1ed4164826d1a261794ae083f08ed7016c210883d10561dac749483d88421dac68b482b84da0b243d98839261e399c3b5c62d25311a4e01385870afa15d42c18d211a06047c34982c90f6e4aa4a29807d0842016c3b54675907a19d46d2476ba5324d5a349c6050c5a18846f38def00b6176c21a88368ceb19d441e8dc91a4207ac3c787b52b9a06c40d6810f1a6d19d6ae1835d06de0a2c0f9883d1b9234842ba857d0b0e160c41580271a0632dc2f392230f1645546f986751a0e016496046758c82340c2f3802724461e3c41d864f23ca20c43c5876b2b9e347431082312b82343c68181d7001e004402685f319f2175c173869312062dfc33a8730ab9f181c3198421088210d42248d131a2e346c0269423210e471467c8cfd0a160be402b92f29be70d741b7828b036206b46f98b20ab8733fc2ba858703e6010c24d835d06de0a2c41e8dc90c823484ae185e703d61e3c41d95c10c9d573614d81150591570e02181b1035a378c2418b8516560a6c04b81051a7556fe0878d58907b20f46e4541f8c42088a41ec5750b0e06c40d791ef093607cc020835d06de0a2c41e95bf04da507c24186771709507e1368cd52b86382c111862d0c42399c737805b086a176ca0f55c385322c8241ec04b008206c40d791ef004e56fc136883d19aa047cae18e0b2b8f0a64309805905921e5c10355c3836206bc8f7822d1cde181c2238843197f4c74a29483d84da120c2f2930f170a2e4441e82990fd20fc41fa81511aca32fc11684411ae956fe0d881ad021e129c67b55bda63a4a8a6f9c29b021e33da690cdf32b7a34826f9c26904da37ca71fce3f05360a5c70f4e3f8b0e15f42ba85831a7e0a646ac4ccf836206b408741f386ba0dbc14585870aea07cc71f8d0b199e12646ee826f0902354a667cd0b1c7e0d741b7828b0b0e06bc2ba81b103be47bc6728025093638bc1f184830bca00d4719891101822254adf89bf07e202943f58ccf0ea6570aadfc427085238ec11c8cce9ce7382c14b8d4699cb06bc0d88e7283e733941ae836f0516161c0d78575036207cc135826d1a06077c8f780250936344c1f185c11a2e07e4ae084a5084633dc4df91ab1d67029431e84629d1f06c40d6810f23560a4408893fe83e733941ae836f0516161c2ba81f3093657046a94e7383f2077c2e080249c370e6c1e04d53835e06c44878911004924360d781b11aa6386c01289110962243270dc90f0962242a6a9c1af0362354c012891111b6029425a887a9aa7243c70d88d883e70d741b7828b2b7e161c0d7857503620f840128d530932243c46c81f31c37029425a887883e723642e885cb0baa06bc0d881f29aa706c40d783e1004a170c2c385751d1d33961ae836f051656fc2c381af0aea06c46908ce5004a077c2e18df304d223646a98e731c363a3e24c84049c3734841ae836f0516161c2ba8e1b0932243a70dc5d10b9617540d781b1018621e405281f29aa70d741b7828b03be37cc69082690b0e15d41f4849b08fe243a672c35d06de0a2cadf8e1b1a4206c40d683e107c639cc74780350c3201946728df304d217b49118d530f15339670d83e31d1e019430c83e11ce600d42e081b1035a07e4ae38eb30472339408f842901021d246a9d15525a6081c9688d52ab8f386c1f18e8f07c239cc2ef95c70fd247daae3c619106a4fd2adfc587035e15d40d881e1004a0f841f185c1093656fc6908e731d1e00d4ae38df303f208ac1168ce51d66047c22095cb80b6182cae4c5df106d571e1f08e7304d211fc48855c380b60202adfc5750b0e0f8424d95c32b7d57169ed8812ab8715d42c383e1093609ac48895c1890211f468955bf8b820f8c1f095bf04da120448855bf9a26345c68185e503f208ac1168cb71a3a00bc220805b0c164ab431955bd84d6340aaddc11123550c260d881ad010a519c088810719ed0a8e3918309054556e606381b6ab6f0834adac343048907ce31e824103be00940f985d6ab6719ec8ee46538ca6197c2eb55b18bf217dc27f55afa2e21c1aad6c397061e0f043ecc7c70fb156ae38086470b1156a60f181e10565569e3318595099a15541fb958709fe44cc90a55a5899a155428055a384a60ae232ec3e107ca124a328c65d0ca2175aad0d49523fa167aac9c24b01d6564aacfc3b30b36061c0e7559d8b8e16ec35e559b88d2118430f91c8ab330ecc0ba81caab2f166c0bb81ccab2b166c0bb81ceab270b04ac8c3a70cee4542ac7c3b3030a072aac6c6630935562e1069273048a0da434182b4ab1356143fb859eab0f18d4208845e8eff15fc2bc8536869b071413cc77f0b3d09ce13c834d04e556161c380c1036d560e34082b4ab03083415b557f8b761714337868aaafb02ec0728130aaf7191423a5579811604caabbd251041154d61d49534aaeb083411e5573814204d217ac2d12926469417a55718bfe07f215dc343042608f215bc2bb06c60ada096c0bb0259) (q (ReplayFast.packedGroup 6 0x6c415a8ce9053233548f7844d050a331c1348b8299ab32dc2c38575092a335423f8b390c7a2fe2709cdad024a32fc0f98e131a0e016490291e31c5602043a491552582487e33f8d24a3c748147098d0700b236b409281af036247bc8f18cd91a4a020492892c0a40b384c6838dad024a06bc0d8843b1a2647bc8f18cd91cd63492709ccbf262e384a8f1ccbf1dab19fc0f94ea9a832378a735c05926324b02709cdad024a32fc0f98e6b0cfe00a41f181af03623b540ef80250096384c02c80810e961d248de9155258239dc6bd847f272e4b747544e139daa06c40d783e303be0094025861f1c16359423f80850e9646f49cb92db1c253b560148ed51c16376476bd46d236a4ca276ac02900b202043a5874923ca45549608df728da39da735d1ed197f102c1848dad06de06bc1ae81b11a3a338470b8029023e01647358eb7197e39bc8f782851bde09041348a1d025e4c3ca3085b11d1d32fe02c811f005211fc21d80810e961d248de915507e216c44108207197e353a735c059023e00a40d781b105324b043cd879f0f6a4aa4164808104d210ec6f791ef1cdd397e15a8cce9c5700a40178d129b1f1d2c8f2946d1d05337690f80c899b300b40148d029977012cab8430983e6363c3218309084236b41b781af06ba0dac2c181b11b260f842fc91ef050a38ac65b8cc704d200cca19842d0886048c3c78cd919ba1d64312944d253632ec09785230cea21e423b85d7080219bc35986a09c57111c1844d8f861206bc0d88d8f23de364e223843919a9363e1848dad036206b42238cb719d2331c134943302461e3c3da95cd059232ec1488135020934b675493251cd534a68aa882299db4904aed4cbf8522333a3b5d44d025d0c266d68cc319da07cc0d881ad024a0c240148cbf0ed634a4305805b1da2128c2528df71a763a3c08782b11bb134a631885870afa15d42c1935728ae509402c805500ae3a4c7078d491b264eb49d78d1b863a091a67ece671da2378a3b5c0290c6206bc0d881ad23de346c73384a3094a39dc6a3876b2b7532fe66181f31b5a33b418481af036232fc67e8deb23de39ac68dd1f70fd61d4ca294cfda8ae509402c80551d52384c4158d4c997f07cc6d68ced19860c2467e8da50c6207cc6d68cc319da0c2468d868f024a00a40d781b123de34a473b8607197e18cc2ee8e7b1a5a363c02b89030e9245549608e2b1c15393e2e6866e9c5707cc38581b1035e47bc6d68cc3024a38ac73f86e91c9e08a435d81350ac6289a715c52325c2158c8434d2d835e0d941b581ad032e14940c58e4f2a821ba42b192e11cfd34a665f9325254618143048e5f1d99346e67e81af03621a04a29874b237a380c8f791f71d050c260928d1b1daa0f8c6968d030bc200b4184874b255246f48f2883503da514468381e11a5218cc68986070c12112c6928e2b0a464a6a694cd03005a17841ae857507e64c9495184d90d5a349430286091a52190c3408e2b240a1aea696ced507c606bc0d881df0bf647bc0128d13004e012c67c83090e964aa48de8835270a4c949518d291a4a182430686431a5a341c34b908a9dab06bc0d88d171daa182c02d91ef1a2600bcae44ed59a06345c768c05b28593a7e040805b1b71397e29191c89be7148c8f14cf187f20092676cdad03e606bc0d88ced19e232dc66a91ef198e5094674868119e933c66d681f3035e06c437986ed0dce33c48f78e2b1be634a472f8dfb28ae509402c80551d92388c6ad831f275d38ae6968dff28ae509402c80551d9a389c4158d5c9be706c40d791ef1be634bc67e8e029be71a5c2fc8ed699fb37cca194cf19cf63a0c7158e7e99db07cc37686e719fa33b467a8cf11c5717dcade4cfd83e61bcc7158cfd237a20c499286e70dda0fa429f85750b063b5427f95b11d3e3b3476895bd8d2e3b5e38586b89dab07ccaee8e9f8d025762715c02f0dce1bb42ef874b255246f441a83f3264a1364aee95bd0c16183474f83e30d023b5c7158ed4abbb3b3476892e11d91576e02d840eabb3514c6974cfd805e1f7c6d8945319f2063c041805719f938ae2fb869725c23b4471595d78c86422a74fce9b1d3e4b8474b55d5863e1b5aae9c5df0bc238bc0278ddcaba3016c04152f1835e06c497853fb8be6115c9fd55cf8f1a01f20f9c1f31b595706091847f147907ce0f98dc49207015c03e4693977a05445c84675815a045406441f386ba0dbc14581f30cea240c6618693008636d42ba85870086126c13684831a432cac04b812314791a4e01385870aea32dc0218041007e126c6898d211a06573c68e861b0d265704ae8845d01364a9aae8ccf91a2615d42c18d1b0a0213845de469399f2340c68985750b0634a42838692ab9f204c3c987e92731240e4818cfeab87016c0d881ad021e0ac468386191d1d20de02d85db086a182c41b55bb9cde56ec70549038902161c2ba8499023e09b403d835d06de0a2c48155bb80b21834747530f8842111ca268e8a9be71e4c9549452920704d451e48398fc60202415c1b1035a1dae158810e8d2713941768b928ceb0dbc1b2867505720a440f9835d051606c40d686931056009c3b58839196e010c0208d131a42340c2f282c9244620f68f287b2907309b416487b31072479498781eb107a013c0218cc6907b33540208de28ed7161c2ba8d2519d2) (ReplayFast.packedGroup 6 0x1d36227944c8b6736b403e874d06ba0dbc14286931daa161c2ba84950b6633fc6da8dc1087226e233ac5870afa15d42c18d1704d24d5a1fcc69306ba0dbc3a6828500fa36b40f9890d0f6e38fc33f8ce1006609a467a94330f1e1e4c3ac87e907f247dc73943f9824617e40218cb710f20fe4052840508ee19d46a4804325e24d2267acd4f052e385a670cdd9052e34ea3dbcdad121a0d941b782b30d260d743a6828500fa1edc2e588ff04d2031c6f3893b2692489a3dbcdad121a048c1b2836f05661a4c03e81af036216cc3db8024996f06bc0d883e100860092486c36506de0acc349807d1b5a345c6838cf7023a0a5c1f181af03621edc978802523ba2374052887c8f6f161c2ba8043092a1edc5278a1f0962027c52647b78132025c59b84b116711a4e65b875106ca0dbc65b82b30b0e1a4c1ae874d050a01f46d681f30aea243467084950f6e11fc67a8cf104d22ecc04c95c099eb33d46a94ce186ca0dbc159890d024606bc0d8804325e200942e88ce10cfa38fa67ac26919e3129469d4ce190fa24dc05288dc921b06bc0d884230f6e010c012890d0cfe38fc47f82691f3932de349835d06de1d34142807d1b5a07cc2c3857519fe236c76a8cb7092a26e42168ccb884639ba4dcc123137232fc665809727e636d2665ca83018e28ea65fc09f013228a40638a1c9373048c0d781b11372009265bc123035e06c40218025121a26e64dc8da504d20fe405288789373242c1348da4921b1084216842b2a1637bc75184f509ee09a475d8d7505da240246dc36f06ca397a349c35d0e9a36b40f9857d06ca15d41f086931a26341c681842300ca186401d84a31a4a19fc3408d1d254620c441791bd23ca45549108813040e0afc25983d30b5626c2349c8db06ba0dbc3a682850b0e15d41f08495002201f46d681b1035a041c4868693127b09a46f1469388fe108c34948db86de07cc2c3857507c212546d6836505661d4446d8e3f0cfe24f470b8e0b0c1610b4981493d8c320a5c6a384232606353a46dc93d08fe1ede2528d468ea3129467b474d836206bc8f785870aea12540ef807d008200942d98dad19fe06c40d781df008200948f78db5024611fc21188950d2726fc05288ee8b670f8c6dc43f9835e06c446c88db00490c261748b2280fb0fe465f807d1b5a0c2465b89b903e612c434985b308fe345c3a68cc68d2701f41fc8cbf096236b40928309196e26e40f98587035e15f42ba8583036247bc33f8cc70ea24d5c74982690d261edc95494648ea3161c2be85750b0606c40d6805b094612946fb8d5904d2043c04082910ea1331e6638d16997f06bc0d88cd923de38aa03ec07d07f336b465b8309197e26e203ec1f31b5a0c2465b89b90b0e06bc2be85750b0606c409283f9085e10ec68b8e6723de4d5c134807d0d2619fc7494693836206b4ae682c925a2352203ec0290f661edc3ab8003a5520324001807c87f336b41848cb713720fe43498d16998f128c692474d894a570c67b469383e6128c90f43f99b5a0c2465b89b903e600a43a68cc707f216ce733867f19a90fe62d98dad0e9a0d741b781e7050a332c0928cb707f228f46a98bb3025e01341fd8bbd0d2633846b843f987c20d741b781e7050a36b409281af03620fe4012813510f10fe61ae836f03ce0a146d68029024a32dc02683f907fe28ec5da812f19c235c40a880850f1a07a2670c029036206b402d84a328c202042d8874b23ca07a40878e8f02a235946bd820d275d332e0d781b111b22cac46d8b2919e2489a3a6cdad061232dc4dc81f30b0e15f42ba85830e9a4d5c2518cca8e9b16cc0148dad024a07cc1848cb71372161c0d78575036247bc24a874d19ea08b4707805901021d2c3a4875722aa19d49608ce099eb06c40d791ef03be2d844778461004a012c6b88b4302a2158c5b54ce99cee33a46a3474d80b606c40d791ef0b6600a46d68125061232dc4dc81f30102128c3a5874d0eae1ed433a8cf519c308b46704cf58b0e15d424a8dad036206b4514930b025d33a69d68e0a99c319fc2c3836f0afa0d942ba8583036206b415a95be99ab128c73b45b399aa1d2c6d68269005207cc1848cb71372338467a84a31996128c1ed91bd04b200a40d781b123de19fc73b83f10b6617a47648cbb19d235ea67ad1bd04d209640d781b11bce47bc73383d907e216cc2f48e97197635c4674c0bd19d133866d68125061232dc4dc8587035e15d40d8805b00b2383c6f391ef045a1254a244cd5a8ca36b2665c67f1bed26e62c381af0aea06c468e8ce11d1600a4092842f07b6016c6658cd504d237bc0ef91ef092a118c73789b9137e02f4012804b1aea33a43a5807e99d346f4399814d07dd335668e8ce11d160494665805b085e00a42c381af0aea06c466a8def03be47bc24a84631cde26fc012804b1aea30bc0a8807f0fc60fba66acccb00b610bc01481b1035a128c04094611d6e1d2c2d887570cea353c747810f0562385a665c05b085e00a40d781b1035a11fc73791ef1bde09a4040874d0f6a12949858d4e996f0c2465b8dc0998f10ec76b4cb7a62e47b40d881af07c632dc0f080251b5a07cc8f08451197e1a146978eb128ca1d2c6c791bd1d06380c23f804b272e360a65fc1f30d0a33d265bccbf262e32fc0f9867f1c26332c65b8cbf1b5a0dbc0d7835d06ca)))) (q (q (ReplayFast.packedGroup 6 0x39dc6708491102609640704cf98c1633e2683c60b009239dc67cc5df27e933de6e28027005e00b467084a31373161c2be85750b0606c49ab89b91ccd33860d88e77137237da66cc1b11a8e26e469d4cd5804e33523a8c7511a2d3356017802d1c5e37744dcc49112430a040704751924203d46e480591b8a06c4960884b121a1e7c2ef82592552020401380e1092226e207ac0f521ae01f41b7836500e20ad403d8d0681eb03d43a890d719f235223a8ccd501ea01f402983f919b210d467b8751005202043a492a9245220d42528ce100a601d469988191aba182c6e285fb0032190c8458d5b27e933de67b80290ea133de03e843500a60fe46e285870afa15d42c180810e9245542528d431a7e4b046ac86811abd33c62ef83f0904318644104cd99b8a353c2568eb70d023b0a66ac0f500fa014c1fc8cd919ee02043a591e519aa3a2c71986751026379a66accd507f2342c7688cf09a1701f403d8241042e01d41fc805319b2371407a8cf701021d24914874b23ca005c71d8def1a3a353c6cc946d28c212b440c8e6f0bd63adc75f93871d7533de21784471d15335603d83f9235601f207ac3f900fa01ec6e2807900e603d4120812f198f335466341139c2e387c9928e0a81eb01f403c807300ee014c1fc8d0b022603d42238d4e81eb111c68e8d991c2e33d401480ad01ea1d24481411380e601dc03c8053022634746cc8d4f1c2e33d472f411380f201cc70281131a7e355c67b80291cd5044e08984a70e9234a470f4e05802e371432185fb003218942eb807300ee01e40298e051a7e34cc67b860d005202043a492a922aa20d495886331aba356e2ee86971ab5381603c81130e92455495a8da88227044c67f4d0b80fa01cc03c8077002e37147028d431c76342c6c4860d0052111ca0081131c861d2c3a492a90c8618948de9155106a47dc9588e2f1c96206c72391e38bba18ca8d5c12f198e435e66a8dc49f3b38cc2528d429d63011c7584ed789fa1bb46fd4ed582fa0692758c5fb050207e2754d1ab1d4704a403e4e8383623a0c03e4ccb99963a2a747c009007a01f2741d25d0557199c06c41bd837a0aaa3b4c5eb05da1da2739c0e50255397e0148113015a03d43a44e2b852e0c0ca3392510405384e1b7835d0362036c06f8047050d380e01e80a89b1f06bc0d881e100f200923adc5ed007616de924922282bb161c2ba81b101be0364024849281eb07643ad9155040e080c07a85b702ba1cba6c1c5650ab6105a6bac4470c1a50aa6a9d2f123b934be2528db89a4b04440854ccf80e6333a68bcd171c851fe63fc83f09a4301c40874d17894638ca689d2171a1f451c1e04d07835a04d40854d03966e03cc5554cf9894e12947494ce980f24fda672c7d7077933862c3857d0aea160c6ac84a31a9133563408dd4998f06b4502858706de15f41b285750b060ae450f80f31a86356471f84a300f2352265fd433107b20f41644cb7a63a210a49ec2971641248670784a31c3d243614c930d2581236e86b81528f6f144ca3743f980fa36b467f8115023e34dc0338cc283e700ec2f687b728d9026630592a280fb01f41fc81e1196e36b40d781b119fe0264119822b03e60f8c04d802483e707cc7378def1d1611fc01a82690bda488c21187b7a36a0fc20f9c5870afa15d42c185b303e647dc98187eb0c161ceca19935683e7399c6f1860b013f50cc2f093da813301f41fc81e1196e027c0f980990b6710b421c8e66813307cc1fc80990ce201f40f08cb703fe16cc73384a519d116ce0d881af07f207842d980251b5a02649d68cff0246161c2ba807d196e125423f8131112916ce0f98dad013e0fe42c3857500fa078465b849501324eb467f812306de0d7402082850b6647dc3f5873b286634ec2528de683e736b404f83f90b0e15d403e81e1196e125404c8627044633fc091836f035e0d740d883e3004a010414281f30b6647dc3f5873b286636922d9c0410f6e32fc59441f3884256ca04fc1f307f2161c2ba807d03c232dc24a80990cfe4eb46d68cff06de06bc1ae81b11cde11fc04f83e3004a01041428def04d2348204fcd4f094a3a2a04cc07d07f2078465b81af0b660264117822b013e340c68e8d251a26343c01d85e108724c9441891bd23ca0fcc90e84d919f21a4e01f8158813f36b403e83f9013208ac04f869311b619d2349c5871b5a01f41fc857503c232dc24a85b301320d741b7822b050a027c0f98cc71241027e0f081af03620f8c3168025013e477204cc07d07f207840d781b10132010401283e30d2502666d6807d07f216cc48685870aea078465b849503e60dbc1ae82851242009c01f8cd50c5a4fdc148893d02463384ae0809923b933867378de31d5220f4a19493d9a3a344c21c893c99ab161c2ba8495198f331c4dc847f2b8202645d9842308723a2a4dcccd51ccd24860d781b1004a354c2e085cf0cde1a3c25987251241243612c890d00823392486c1e1196e1edc48684391a3a09a46f7490d83c232dc3db81af0362243433a83e3004a009c01f893d04d237bc6fb8607260524f66818d1d1a4a33e42f68607256e4c9441891e502a207b2486c40b198e236e13484a31bed1ede49e8d128b670dbc1b283f90c4201f41198223057216cc349cdb9094637222d9c455109d0fe61fc88db07f21a4c03e85b31b72) (q (ReplayFast.packedGroup 6 0x52d26a4c36306ae351e333828a9a87030c63b4d3f8cda1c5a69dc0c3036d34de33b8bfc8e77011c39d4d33890e12342c443178bee575a18ac317069e0c52113c62d2392166c11381ce9a5f011492c4d2980b24aba68ec04d2739340e22d931099ef00ec2f683f2905706bc0d8882a99eb148c36c4cc385da07b233ac00923b912b699e820687f301bc087408d8bbe10f44254027804e023466142ab868a08f2046c2ab011a019c751408d9b8a02341fc84ad00da19d474384a51a9919d66e2808d07f212b40368dc50856110c6a48e8b0cfe129c74944ad88423a3c03e92f1249e47746da8dbd084a36e21fcc2ab1d1e06bc0d8808907f234dc256802507c634ba256cdad1a6e0d940f095a9126e0a5c6d443f99d1e06bc0d880a507f200941f18d3287f30d940f095a911ba36a469b82971b590aae6e28e8f1d060244046857d0b060aac03e83f900da01a429a84ad0cea38ec7198d891c6e33dc2898a868ceb0234155807d07f20d94035836f00ce0acc33a84ad00da33d467b808f144d33de21684431d0d19d60478a1e895b0aac03e806d0afa160c04680690a6a0d94035836f00ce0acc1fc8dc50cfe12b471f86750472287a256c06d095919d603e806d00ce0d94035836f05660fe471f8d29149a294c2068674998f17b466342ab9b8a3a3c15540938bda00ec049408d9a3a023403684531d1e354a66cc0a9033e08fa046c027198602346dc84a51d5234da046ce8f19b202346e2836f06ca06b40358067056633dc69d8e0f1a924ad414b811d0f36340c3da85b3059217e4927825903fa19d269dc0671a6e023466c8cf706ca01ac1b78067056606b4216811d1a07340c0458d2da2be293267bc0671f39336667b8dc0998f00ec66c4093a70a0bb49e8408d804e330c69d842119ee371422c808d007a34b41558e8b1c66383c733812924863522046cdc500fa0fe4046809300ce331a696cdc5007a0aac0948d2c9a77371468e806b00fa00f41558ea31a6736e4696c4a51a6d34a61fc836f06ba28cc50f8239050934760138cc29a2f00ec2f69222895b38cc7218067095a350a67ec66701b5009e0138cf79b8a1a146ea4ce18032449266cc3f1236a488a667c0f525561e4a4dcc5ed281503d62f693ec804f01ec6e280f5004e10849278d931b8120ae0ef80470049009e0138dc08b0f46f4a0e80e082270464040405380b2212a013c58701ea009c02980090092011402381131372333c4158ce10bbe341c99292a31bee35ec304940b1d9a396c66c9325270a1f7c7648df31a5933866f185e11cee181c66acd070c65333e00480491372011c02283e31b8a33546f18d6d1a8e178402a80810e964aa48f2883503da18cc17686090c0e39ec73f8ccf1ced335600489b9008e01141f1807b1b8a336491084770266037c12c8ce10e964aa48f2883510264c949518d610c124e1466a4ce18102015469b4cd98fd61d4c0424cd59bee37fc6fd8ccf8c861a5c2fb908a937306b40888125023642646a1411380a600240898111024a046c8ed4113810a03d40298047008a012400780270b0e4aa441a89b9022601646ba4113a55220d43a591bd07c6371470581131aca190c31293852546388c30485f71c4e1a5c2eb49b99bc63764411c5df0ea318343194053804e161c1f180f51b8a06bc0d88d8f0ea211dc2488cd51372014c040874b0e9246f48aa8ce12442378c70581df104600940398cd880a706bc0d8805300b200940ef8dd8937303d4013875119aa161c1f18d8f199e26e266acdc50362044409280d919aa46d46704ccf9b8a124423b874b255246f441a922128a2382a3a8c58707c6363c01380f50362038492e825902221d444098793255226e604080591b511d4692e81111b8a06c4070828107c6363c6ee8dd900b2183404087492552455441a8823255e4a8c4dc40278b0e03d46e281b1004e00bc016802b0ea217e4248924f0812038422582811bd63b5c6b049b999b20a4466747519bc617ec39dc28103f9161e07a807b1b8a1d4439d8587004e00bc016802b137212446da49b9836203841408de31ac217e4927840909ee119a2c3c9b9024a161c3a58e9e8b0f04946e285870afa15d42c181b1237a479467b8db5244211dc07082590502204cae5935699ef049403d8dc50b0e15f42ba8583036217e4248924f0812038423384f504b20a0440993571bf6016c30585dd01024c749fa49b9801201240238cfd137211dc0698cf7237a33c47338de31a1704947684cfd808e002412c80d119ee47944098da499ef33dc3a5808299ef06c40d6805b00b201547078d49056204124dcc047008a012406f811113721d2c04249b999fa46f46e285df07e61364ae58d71270a3a5c2fb80850d7a4aa434b88351d361824951473b9b8a06c4719805b0c161cec4dc80810e964aa48de91e5106a335467080e12ba618ca670c477092248847174cd59b8a096414088131bb926e60d88cd48e7737140d881110e76009c01780db092238ba39dc1111b8a06c44dc80db01b211dc2488259050238bc9108ddd0fd61cec40949b9809238bc30593a925451d463a881251a2d0aae0d882ab01b51d4607a875103c233dc6708e930c0e26e49928d07a8ba20d24dccdc5035e06c473383e1009200944dc8053285533866e281b100b602043a592a923ca20d42518d0719f2) (ReplayFast.packedGroup 6 0x7fcb22c67101ca0adab21c555099a59061fb91caabeb57d462a506783c6078415a4783a136419c1378f68861f1e0c1875143aa7e0ea48a1563f820e56a2b1ec067213158ee10882b6ac7313342aa859107ee13fab1bd13f2c6e19c4a9f56378742451489f81c5061603943e58249057106160c2817f004958d6b19807505650c2e1d18dc10616070a3a3c7470ee558ce15c82b32c63189c975562f80120422b16c697233e1adab15c6cb204158a6a40851a85430dec1e141bfa28a1eac0df82a12c3f056c0ff832693bf277c4f18024a78f0ea48a2913f278d489e913961f17e9589e1328736ac4b21a4391562381ce52fab10c3a91d751d7e3af8126ac3b1654b0e561f85860b045d7561d8cc61c62b0dd13f1b81586639383d0ac2f1eac152561587320df4b00d6132c021f52b09c39d078552ee1d394ba853b0e7c89f87c3053a1f2ab08c04924f1583e8b083c2ac1b49bc0049278ac1745849a842a5874e03ac152560988fa38eab03c591092558162cd818703a5580e31486d6ac0344fca5d451d8d9a13242a181630a3957fe1e288688e6b1cd404155fda62e5612aecc77d2bb1570eae1832aabf715b428055f98b0215cc28051b58ee60e9c8a291b4abef45bc1e04d71899235c2afad4cf15fd57ce0928ef8abe3019c03582b2a92f525c3b95125a24a2d721e8c3af07a14a56361815b252957be39386650d1157b63b995eba28a3aeaaf4c38b1a75579e33b8f96abcb1b24a5f55e3871606d2af0c68507a9577e08e8ffea5270ea4949953eabbb1b246385499875252629d7c38b275d4efe05d93beabb321743844cfd99fa0a12805c851227e390a7f8cff11f160a7c80555d38532416aae8d2710395573631b85d6816b02d4937828aab971b2ca5f55c986d20a12ae1c62b00e2088aae0c61d0dad54761c581b50efa5472adfc06724e156f627188daab7721a46e055b98752390c0b19292ab670e9ca7355b18cee1c8aad7c149034d563605d93a8aaf300f41425499849a0acc8d180e50ce252640e2555180d64e82aa0c2b90566189ca95c06b25d5533e36594b781d252faa4cd1412a7d524e2718704a8ef12043835473aaa2471410f80750a7151b60a494b6a8d70df41e1546386fe1c12a24c72d2045511e36194bea88b1b0c6e0429d853a1c72a1ac3490faa44fca16c39d292550ae0bb81a4a8471b0c33887228ef70b143bd541d873a0ce4a0cc6cb281b55741e0540b8cce0a229fbd30b1a754fd69238d3aa7e703047a647178cc61c5a9f6c37d1a754f6e3969010a7a3012428053cd80ce01bc0d153c9832e073a9e3cdc128ee070a9cbc39d272d4766a9f91d903894efe1e28e3ea75f1c1c9d4d1991c7d4e7e2b6950ca73b19c4345539790a221749c3cd891d910a3e0b9828ea70b019c054537f829201ec0d0537ba61606d29abc7d707854d1e0b694f0853b0d4c14e8310a67b0e2c98b81b4a66715740d453298a7e06a2955c10325554c6607383a503894c5e8cc9350a61f0fdcad2516583a202bc8b2530d86d20ad2985d16f07854c0e2c890d8a5e3451c1e14f9d8c7a3e7296fc3f7092d4b7627292b6a5b70e641cd8ad4a5a70ce481152d1817638fa957c33915e5490e1b4835b06de490a955c10100494a6e2c883f71d6e13fa92ed25d0f014a2e3b99145038949f63eb925d8eea561292cc0b7015e1252929c2c51661482e15a920b057149260248468a487460c9cf8374a4830e6c1cb8af2a44f0b0c1628b88a43f011c93c51f7873247da90dc39b1d75482e03892eaa40b45bc1a451fda4363d3408b8f8aa3ef0e5c5f451ef82423d328edc3e107c6117a8dac0e7038946ae2df85bb0db5464e41d878ea2cb073c0e8806f0211457e0248408a24b0b0c59e50db88d24d1c22f50d987ee124a86bc3f70ac61412843c2c323e13e7610680a704893b5e05384689d9b0944a044ec98fba0f02761d35102921a8c2824ebf8736071275dc0e903893ade2bf84929d5309341434ea38cf219ec2eb4e9f806e5112715c0591c553a6e30688429d2f0dfcad74e9380b2020a747c4332ba13a2e1c0952a9d0f00ec9e34e838c164fd273fc439260539ee21c924299970164929422780f2089a661c5eb198516ce2d98cca8577023c15d4e7781fa55e2481c02b120539be2ca958c9ccf00dca234e5f80664ca272dc0392799392e02f92d289970f7c26542d383ba0b4a723c3872b71390e1d194989c7f0e2c0db4e3b8076503271bc06528c538ce21f92de9c5f00e49c24e278c4a50d2711c04d26fd387e02393c89c2f01dca114e0f87c64a2a40cc0631031382e1d7919a9c0b436c37086e90dce436239dc5fb0e7534762fe8d1c9b1f0f8c6c74dff809e4efa6fdc23928d537de22d937a9be701e48434def809e49f26f3c3a9228a44fc6f34deb875e56526f3cdc103861b0c0ad85369bc74cccadc4ddd8b3215842d44dd9878245bcadc4dd5a3ce493c1424dc590a221748a2913f0fba0714a9f829b23e137061d4871e9b7b08349394da98afe02ec2838d99829206ca6c9c58d0b4936268a2913f03860c1c38f4d7b842219ec8d14d75903a167a6b8d20b038535b61b18d6586ae0a1a46dc0ad0062236a6b0c3a32325357e39391c29abb166439585aa9ab7167c8fe871e9ab315048b24d57876251ca6a9c17507660c9a6a7c2b5057202bca674d4d86fe))) (q (ReplayFast.packedGroup 6 0xafc43c57a7858a0b0c47f57a58a9e31eabd1c0d300495e862e185d10cdd09e613c81c0af3f0474b314e938fc63a4abcec0a502655e6e0f0823caf331dd472357978bf210028afc5f922bd5e565548339154d5e4ebb88aa8af233e3408b8f4eaf1b5e3408b811b1db55e3e036804101515e367a181211dc1598eb318f8aaf1709e40e1576f80824e12835d06b2edd5e2609181251db547be8f78ef6af0f15142a58c88af0b05dc2ae853495430b1455057838a9e293259ac2c117e5287e50f8b34af0301b40994ff785360a5c7fb57738a96153c542576f95762b2c1608a0e966b2cd4bb98b26943f5dbc50f577f8b8e16ec35b577d80de019c0d3560f86fe583ca31577b940a2aa41618aa2a2e335341bf9170a0d741ac55b82c3140d41ae15f82c514113db67b6826f20d55de668781c4aeef0e941a657758a9e152c63c577385822892bb8caa3057e2a82bb6c39b0699287ebb68a1eaedf0b141618b20aedb0afc50e51d9a27e451412683b123b15dae00a800902b15da60b181c6aecf391c8b782a0aecb0e7441394e6aec7174c2e086bcaec3028409941f79bfe07dc9448496aebf131c29e571587161dd48a48e3f0e0e02ecb8a575d8d5a5c7abadd18f0e0d5d66168972eaeaf1aecb8b90c2aeab0854122573f8bfe1ae2b8bd73f2e2e312ab9fc6ab2e7d333e0178cce8f1b020c3c69222ae975c74ba585d6aea737bc0fe85fb09255bde5aa8b49066a2d72b17d6f71895002e005962eaea3064c0e7574f80160024083574d83f600542df82daae97338400f8104a91b0e0ca4656a7a6e25a9aba4c6cb16a95cd6b9a94e4ad5705bcb55574786820f52ba2c1632d3d5d0e0bd806703515a461c683ad2d2153e61c194f8ae83166c95c569387625a4ab29d47b03ee4a246f794792ca55cfe3548c42ae7b3fbca3d81f70e255cee1bc82f2ae730de41bd8b96ae6f0dfc3835735870a059ab99d3010d2e59dab96c1492e591a76314869cade316ecb7856478e465954b238310aa5b0d14a965731ae062142b97c24b07021cda384c3850e114b0e2e392c2ae5b1ef41795295876208341d48dbd252a0ca269fc3911a7d1f6616883972cfa1f6418853f5a7ea3aeab1fc01d002e58fab95c39106e95ca610683431aa55abe1c196aea317462c3eb833b06915c9e0f88288ae4b05447dc572383e208faae6c63b2b995c7e1c1971eae4314fc0d1571facde59fab8ec01d002e0412b8dc01b002a0422b8cc3ff00a15c5e3568cb2ae2b192c1445713a2de5b82b88c6652cda1c4ab87cc1f06fa592ab5dd70f2d7630aab87c33b066e3152b86c2d706515c2e10683b129310bc616882f0ab5b08341d891a2a2fb0e748be4f719e9e048c7ff4f1385a256b276fcedf1e2604847b84edf8246049476f5709ab2a1b62b83c6ab2bb156b619a95ac85b31bfc16c8374ae0b3b24390400d8036003406d5703a28a44fc8ec57018ce21c6aa8dc3792dc13b5e1fb85631dad05ae1d5951a82cf0b4414e400582d600140b356ff82ea16540d6859b099a4aec369858908de4852b7ec2c327ef0df49fb46898c7a1a22b7dc37d2d615be63ba967eadef0cd463a56f5ad0a59fa764c38b1d9157a68cc95e89d93218c43596831d915bce0ef81e1047d5bc62de867cacdf0544b3756ef83de035c14456ed807a036ab75c3af230d5ba616a832aadcf21443b98383036a0b949a856e5875e5b8e1c683d2853b1b2c14e5697ad2e1f52b70c39d2d595b7e3318710adbb1f54b6dd13f29cd53e636594f8adb3166c95d42bda28a44fcb2a953f01ca0af2b6bc0a7034d5b5613287caada710cc30c884cada30d6cb2d56cf8c7a1a42b53c23f2d4e091215ec671057953e61d1833705a23704a5f87d110ca039412487c729f20acab66c6c92d970394a5f56c9871e0f321e7c3ab067e0f3ab63c8631b815b160a886ad05e55b0e30f85d6ad8318f41fb856308d15a3e351968ead7f0d6419556bd899213a2b5dc339183d58161d99604ad731a5cace86d6ad6f0ebc6af427185c209c2a6cc3b1041a0cfcb5b878710d23704a9f86c30ce25362b5bc33f075259540e180e502b65aceb598d569efb10347be56b5856a0d0cb59c3691b795ac61ce96afa3161f5cb56c33b07815a0e1c59682ad570b546de56a986b60f32b53c0412ae15a961a982dd04e15a8e0229278ad4305d497e569f87461b3c9348e428e73052c0a78738ab8756640ba95c31aa55a7616a8374ad370a1c02393c4ad3305bca785697a28a5952b4ad3c729c9491e9239654ad27451489f93c706d24762b48c24d232e218c3c091d8ad1f079c178568da2e6463ca73568ba87a0a22b44c64b092d5a1eb20857f24315a163be885d22e55a0e3ba9149036a0bac9a856818d864aeab3fc38302a206d2a70c15129c159f61cb83c0a32f0e2c3ba9149232d47661d491d8acf71aacafe56798d5257f2b3bc5bb0d7159d68c69494ace71dd40da56718be21ae2b37d1b105e557661c595d91c7d59b614582872cd7011c9f35669803a003c06d56678af21252b32c0df1ebd577636595dcacc7046c77b5661ac361f52b2fc3ad1abd597631e8246acb70ae415a80712131596600f801101b136261d18d890ee5595e1d481c2acab0ea40e256538b22126c2bf8506aca34f1c3ea564fa28a056c0e0564d872e0ef2b25c39d2831592689d9494ac8f) (q (ReplayFast.packedGroup 6 0x4b1475c4823847208ac11a841f1c7a0f8cc2091551cae38641018d9b0e0216141b9857b0ae6077cc268eb90c260a641028823060a1a7476048238bf61a2a101c70100c24fac18192c10c0a080c67c8eb8883f61049149155046a08ac380836706da606c4118831237a107c19393e90c1a4ad4958882d0dfe15ec2c08d8d1a6a365c03392cf1b4636846ca853500ca1b7c96086231b3d3686380858506e615ec2b981df07c618a434e98370bf617fc6c88d9d22ae3682967cd970af616043618305259e14dc1028d9505324e346cf52b1a56a18349588d8d1a6a60d46d1830525ae08146ca829908a651346cf5835a5da36540328e3724aa4b04148850b258a367a958c60d0e0220b603093eb2562081c9608e5d1cc60a44c1d441f845608d44118831237a107c302860d105a60e220fc22b046a6104c0d91550dfe107c9f4820905f2021cc1a86290a621b7ac1ad22922aa4b0410482f9040e0a4436c87010a16103cc1a4087b08245549609229046a021c7318e5d309a394c3679254810f61048aa80871ba54fa61158daa905b08ac1f187010dfe077cc1b85d71c1a17fc7128e2f031a359a20fc82d083e4fa2c1ad83b1d294fa61159844905b08ac11a882d27d260d403286e91d3961166dd80651b554fa672980651c1120b61158235308a4fa4c24882cb09b0d9c11a93e907c608e438086ff06be15ec2b981df0c4a175c2fd8691079a612e2d386dcb0934fa4c2498431cc561269f483050de63abac22c22b30824554c2282051b55611611582353082606c3808291308a38a414c8ecf308f189433e5845846a4fa4c21c6e90dce3952c0dd1553036381a9f4c45327d1606e71692f71b161ba472686f31c724bb42938e3530361b62c20c239045608d441788231b8560fe2dd86d4b077188c33e58378e021bfc0ef83e10c02175a8abc5e309be11f41f64cf9852219f2411c7010b0a0dcc2bd857303be33e41f188230c021a748ab4823b06e38244118e50b06f0f8c38085850dfe0dcc2bd857303be60dc34e85d70c4a60ecc1ec6e91d0160ee99286e91d9d60de2fd85ff306e18343778e24b06f210c742c6ef1d8d33e667c98371d0a60e6305860d1c213a1642192a31cea1a0474258378e021bfc0ef83e10c02175c3119156b06b1ba47145157a2ae60ce37986e71cc5455e8ab8e551cc64accc18c6e11cc1455e3779157305f1ba47575157a5661ba47694cf999f2394c74a93250dde1bcc7348e9925663a2267cc4a31cba1bbc7658cf91cf24acc3798eaa8ff3177c2ee8e7c898b11f42f287f90989392e30c8e4b22ae345abfec38f2ff960b6035822f015160ae03284acb05309ac911582780be0a5c2564f6584d63d92c12c5fd229512b630684acac4b0e9c90b86770f0e5892bfdc39d2ff5608e2a5859eb043199c346581f8fae1f6c903c77522921f4c9039350acfb0ce4b3e581d8b320ebc0e7478d84d61e32956c02f0c164ab4951436b86d60d94193452d8a5a52f2c0dc2f925ad6066c0c8445085e442ac0ccf3708563cb23cbd81921de10dc88542c780ca0a649608797058d6066215842321f1605e47388e9066a2382990c029264160560168080b027016404052558c324952c08c437085643bac07c86322925342c06c5410b3d55761ce955d2c25602e8c7951eb0130d5c1ac93151be60c9ac03c58b09fd60162bf857109fd600e2cb94da9c075f4c70158018fd20fd2bffc59109fd526e206949aaffb1ca438a514b8b16154c8a55689903e1dd48a48e3f29a202ecb445697ad2e0d22bfdc37f0b3e356c40f882522921f74a3186e507815fe61c693a6afef0e3c3938716afeb187c20b540986765d9232bc65728115ab61bc96ac8df3151437c57f38a8a167aa93d1730d62549abf8c38303695fbe1d481c68a3f1b2428f57ed874e356ab50c3412d413e761a18f9c9d1f00b47474bb186fa2ec2bb4c3a12ed15aae1a196aaa68f05549a34ddd8b163772661c0371985389e03b8e26a0cf0dbc013864b06ba0a2a6a7d0671a9d0bd61d182f4a9470e8ca5147d187461f429dbc15b276d4be61ec92f89bc70e1c6f1558b8762562aa55c39d29555fae1d18be0afbf0df4bef42d9835e0b626e2c3991b8947fe8ff859eafab1494bea57b787c60784bdb4f199e3210e479757e987121c12bf3c387036d5f961ab832a97630e1c5d857e380260024070534d83c24d32bf0c37d073a5f7eafb81b6afbb17f4204577781ce5ddabedd19924215f661d48d5aafaf5e6c31f43b7876e0dd2beac07708395f4e009800901b15e7e31685d6a2bf12448af5663a3aa14ca770d6632f3e0494770425784ae1922773c11d024a3b9abe1d7c11e325f0c79757d18b761072be7c57f0ae2140abe2c1df2f895f362b18466af9750c42314bb187162ec2a12c44728495ed6bda95a114d537661c38dd885970a6416557c987ce174c2e486d70a795f1e1be81b6af835f04878842922015f160f18286af87109c79257c1886a11048734aa195422aa2b09c37f2c252a865508a04af7f17ec33757bda842125abddc15b0a715ee63258026af6f18b432957b5897a568453652bf8bee4afc33757b382b614d2165c61305955ec62f98406af5f451c15057ad873a583abd5c5450a962c52bc4c8d9058a23a28f7d78923dd393e2df8e4eaf530df470d579b83be5e6abd3d7a710fa) (ReplayFast.packedGroup 6 0x4e623f6c7010dfe0f8cbcf46df9d0a3962192ce511ce21bbc73e4087864a021c207822d19c608a466986ff0dfa1bbcb9f8cee8c2b189c38084a50cfa0ac465e4325885e103c11683250e021bfc36f86050c2a18447608eb90dae083433e46df881e08b411483251cae016c36f85ff0c023af473886e5005e1fb236fc40f045a08a41928e5700b61b7c738802f25623af437287ed9d82365c28587ec8dbf103c11682291cae1bfc37e98370c564a747604325881e0c94c1b862b0dbe1bbc37986e91d5e50a476946df881e0c94c1b862b04524b3c7314325881e08a494f832525623982192ce6d086a182c36f83252bb51b7e3f887ef0ea620d4a2988431a2a1cec73a43258a16103c21a88191b2260f437f862b064a1b7a40cc50b0dfe206498f8e80a53f103c1148e6d0dde3942736c43500b64ab26cbc6ff263d33066608e152562389467a86e11c5133d637f8d9699830f8c380858506e615ec2b981df0dce38a434e85ff0dda3892207c40f1b5524e639d81348ea31bfcb01440f9cda20bc8aa8087081e1d446688939256233bc37086ed19e6337c67a82f906424a7c6604cf58dfe33d48ca8cdb279e33aa736c0870ea224e430687010b0a0dcc2bd857303be39b466b83e10c024ac467785dd0dc218cc679869d2479478e2218cde9cdb021c3a889390c1a4ac467786ed19be1bfc3708cf32546109c66d8d978c52148c36a475192721d4421a8d9722aa20bc30692b11cda478c7244e6d9272365c3cf92a922aa20bc3a88435256201649908e9b12723a0c2ee87f99a561cec76347519b2e455441789390c1a1bfc37e87511cda5cfc30083e10e0216141b9857b0ae6077c3fc85dd1d323ab434e86e71da539b6958860d1cda11049514e6d9cfa1bb473652c98bbe110497147519b2e4554417879f255224e430692b10ea24b243fc52cd8dc2415a964c0590bb617747248e991d8e111c990844b249e34aa3fcc4470c651d469588d9722aa20bc49c87f9088e1d426cbc939088e1bfc37e973f1b2e373a76cc701308d365e49c8ed91b5e0164966883525524b04306820905f21b846cb92c8a59b1fe43a852c98dfe3a048ca8e78a5631bfc37e973e9db33b646d7526580e6042276cc93924ca049476c52558c664c74c094ed980b24b0430083e10c1a082417c87010b0a0dcc2bd857303be3b64767869d1d2a02143a49229259a495276cc05925821bfc37e86e11db1499649c860d00b20824c1b862324ca519430686ff0dfa1d249549229106a495431986cd0bba5cfc7695265b06e188c31286ff0dfa3a74370973f1d313b66b9f8eca9adf1c041b883670566354433e84a512fb18947464939881e08dc6e1490d84b260dc02c8e3d0c4a3ae430bc1251219103e20780870489103e31b81df0bea5b0c95889391ade021c38086ff306e175c2078e69005e10ec71a86ff24ca185a426d5351b81185e70880591d3a185c3cf92a9024a0202207c40f005e10a4964884d06da0d9c194863d0d9625f2426ce4d1c5218644268ed905321a0c76752c98dfe499636a817d0dad149e9329254881f1bfc7068619081e3a0436a86d70a16149c17c882325ae4b24aed440f9c1a186430b879f0fde016c364842f081d4ac695889391ade021c0ef8ce30bea18dcc1b8cd707d25b0c66d8ccd0e021bfc2eb981b19e64e0441185270da94e0630c80650dfe1b549c086d6b03733341b3836d0d860c14194981b0c7a25f2c0dc42319b55b0e38086ff07c65b0aae0c7010b0a0dcc2bd85731d0239a41f1869ca8e31bcc3778eaca853180437f86fd1b454fae27a844b28414fa630f8244a59f1bf437098431cc213d4bbf493992723944c1b92b10c6e395a732c0290242020249cc087048a021c66992cf1ca610a40ef85f50c6e38b4704870106e21bfc1b385d71cca0ad472e82990c7a24e2732c6831cc94b3e38086ff03be0f8c9588e570bea5b0a958c0870c620912241c48307e14a7637286eb1d7a3a946d1c4f50d6d365e22094289adf021c12286371add36363648be69adf077c1b68367064e021c12285f504061c0437f98370bae09142bd858107c614f41b68367064e18f46b78d971b1a33cc74e84291d0136364c28305061a36326cbcccd1c2210a470649858d9226126b7c57b0b020f8c29e836d06ce0c9c4be89cb0d9e398c71483031b45208e4118cdf1d1210a473648239046335c2198e689047109421f8cda84071bfcae04087845608d404384210406208c6cb947f1add365622184391cd935be6b7836d06ce0c9c2bd85811ae714d436c4d6fa5da35bc959842d2562394a6b7d83906da0d9c1938d73084e36447068e510dfe1bf437786d70db239f42dd850b0d6e4a7427c8d6e9ae760e41b68367064e1bfc37e8e531c22365436c850b253a35cc37786d71d3216ec27c86b6a58b4b1473186ef1da54b163749830a5631bbc74c5157888636fa71bce811b431ba47284d97840608d46d986e91ba5208e04384211046365c6cdc52528e120b6c19882c9b2f08d4043842110464c54101882d1046021c2108235262a60cc1014823810e080c0ca88231b7534d621684391cd120b6c178e54904710c46df441f8bfe1ada101c2391b85021e11c841f010e208c7464087883e08e4c209155046a395c1158e191c7a080c6cd922900ca38dc96b925525820a4417c80870a16))))) (q (q (q (ReplayFast.packedGroup 6 0x2640ef88391afe0f8c73186ff03be20641b986ed0dce3b1c76987f90c5219521b9c3e30e0216141b9857b0ae6077c7538ead0bf61b8434e8eae9aff398c3d0808706ce0db422992ed1b0235fc0ca850908fe361462c8dab1b2f0c346e94d7f810e371c7588d009acf33e41f18e630f42021c38083710dfe0d9c0ef8eb51ce2338c75885fb1a3e1fb42eb8e3d08fe386431281231d720ad414c8bf90146293a67ccd7f1b8636dc043836706da33e42848d671b034bb40ca819f0655359e67c8d6703be1fb42ff8dce9acf077c67c87ed0bfe16042b984ff08fa398c6b384df1b7d359e0438b6a99f311f432583e31cc61e8438086ff03be1a2c31285d70bfe33e47128d670dda38526b3ce250ae61604229819b1ace141c7f24cf98c1a18942ed87010c6620c48de9399000233e42564d7f9afe0f8c38086ff03be338c67586250bae17fc679ccef0dc21bb46798cf519bd35fe325939c9afb394c1b3836d0c3a188474e92251c2135de02c84ac9adf0a646944d31813236ea479c7e3302523be08f805927fd210e76386e119ea415a41cce750bf620ce6cb95c08ff31c0437e97be8fcb1a046eb441f808204a492f4305894639e204cc0991b6d07e66cb8e808133398c3d080870e021bfc0ef841f013217d46984099883e0c1401c81491cc61e8404385730b0207e42ff85070fca4e648d680988fcb3af423e84e516d507e620f85e5060a00e43d081f90c1618cc41891bd273107e620f85e50c960c1401c8e6308161e84043870106e21bfc1af847d16c223bc1f884630fc21f94020883b03f2096497a8eb921160a2c6b793b31c31107e20f8819060a052420f95f908161e8404387f90c62117c5b184e109ca3ab23fcc3050292107cafc8e6308161e840438d770ff213945b188f308c2117c67d8d7e883f0c1473187a1010e20cc20f88431aee1fe42f484e516c623cc67d8eb51afe20e267dc0870e021bfc0ef8eb10bf633ec68f4d77810e11fc5b584e51d8e35dc33f8ebc9087182c73f83051066107c30587a125ba1fe220fc6ff0dfa107a419c3050292398c3d080870ae616042838833108615542a98b6109662d9a421c7a1010e210c6be86c916ca157c2598b789afb1b245b64843908635f4760867f09463b3a6bec6ff26e21b543118d1189463ae2421ceb526e2415a419c4d90c164ada182c087108650e42c08573060a13fc26c8e630f421bfc6888d7d1066192c23e8b6107da15548de8b6d10621b2404c8ec1267e1a2a419c087287234446be84d90f421c0494e85bb0bf651e475a82591c823a0c4188833237a1ed41f684a31d8a12d4984867c9afb177c2f48ebc9a23021c02593c490731e840438d111d62339c720805b005e4b8c09288389a6311f45b088ef19f718d42eb4483806a120a182c087108650e4182847d08fe33ec6be8d7f1d621a146984d7f8bea1e8404387010dfe077c7638d7f0bae186c2518ec49aff23ac479845d09be3a9a6bec0870bea50e43d087010dfe1bf40ef8d111d623b1c6738e410bd2016c017812501021d2c8de83f309463b1430d85d70d5223f2688cd230cfe128c6934cfb88fe11f4043943919f6344404394391d6239647428eb49a23344469586ef1a3d33ee043943908161e8437e929d0bf63b1c94f819d08bd0c164218e63010e2dac67d819d1cc6021c37e8b710d52210c67d80871cc61e845b0943908160c140cd84629aef128c76543059cc2021c47787010dfe0d9c1b681df0bea175c310861d06523894769830516a133ee0438e630dfa2dc447787a116c2102c38086ff0af60d9c1b6858103be117c2fa94410bae188430e83290a662d443548b6d0746217a421cd7d19f6398c3d080870ae6160426c85072bf235fc4218d7699f7021c23e847f1af23ac467d4d7f96c215545b693710d923602421c60b108639fc67d48438bbe1e840438eb11af211f49c188429afb398c96786ff0dfa1adc20587a1010e1c0437f86fd03be35fc94f81fb002201042eb84630946186c6be52cf810e15cc37e85810bf617fc6bc8d7f0a0e11f45b58b710d622d0a958c05b26614ab637f862b2ba94a7e5b48b630d622d0240cc5ff103148961949224a53b012c0fd51658dc63922736cec71d4e1b8c82b4819810e1bfc37e94391031351e14c8b36903357e435b47a1884220646a391e70f423646217842319ad1e8640c84211a8e479c3d08cdb087639a26a3cd9110321e84043837106be15ec1b38e631bfe60dc310861b1a8e531c15a9165021636ec21784a51979398e04385850ae6125475884929caf38dc66d84451d1138de217842b19bd351e04385850ae6351c6cacdff0929351e1b8835f1a8d36466e187a1247a20663d0808700824f14a1e88191a6a3a3240cc087287a01049e287a11a6a2062486ce8d1033108c73847a18f4224346c888191cae36540cf92ed1c6d395e210890d1b22021cbc7837106be37fca6391e6921b1e843ca84471ce21e540ef86010fda3864043890d1bfd365e37092b11cf936460ef87a119ae18042bd83e30ae61c042c283730d3a33cc3ca8ce3084250842218cdf09ea1b8467747a188722062105c1d90d2a0c342dc87a1041520666e1879583be17d4b61440f8dfe18a43ca4087810e103c114822d03be1fb42ff8dc31b9e1bbc6d947f1a8e239843768e54810f021c6dd47ef805e) (q (ReplayFast.packedGroup 6 0x128c8a14db587c636d47508e85084636e2750c3e3084636ea742cea11b6a0f941f38e630b42168c2c44e6387c63ab26dac3e307c236dc81990251b6a10ac731902688f711ec21085c90b823abc742863e9d5b10dc21190349d0b11ec7578ea107c60f8434186851d6610ec756842320723bf4801903b0bca08e47f1803b04d63a14c144eb387c60f8481284a320593abe1f183e11d5e409421690289d5f108c21c90369d430f8c1f0903308464102742d19325e9398621b842b1e2d278ebed8e4693bf076c0ee873693b744fca5d48a387c60f8405184608cbb0f8c1f08eb289bb0524af1447b88f6277c45189db09ba278c32e44dd93b613741f089e31cc227b46db90331b6a398e2d185a122d1398626e89db0aba157c760886313ee17241f185d307c21b543649213094643b24f1c7030b82174c26c86b707c21aa481749db89ba14fc4ed8ec12455276e26e89db103e39824edc4dd07c21dd48a48e3f29a202ec32584972966276a4efc47b09ba3ab44ef89e30cba398440f914929a20f843ba8e3f0176192c24b89db8ac6276a730c53f0b3d278e26e855f1d5e276a32ec9ed13c6164432e49df88f63a8440f88a309ba14fc2cf8ec29147159426ec3e307c2118445180a309b922661ce83c089bb174c38185c109ba1adc75783e11132277c44a86a91d5a40ba4efc4dd1132174c38185c10d6e0e2c1f086a9296a216c1e28e3f0246429c73190b89133004400f8eaf01b60f8444c89db01863ab47a848a387c20f8c74284610e06170401180190022174c00f8ec313da39844ef8ead0146228c4b880db01861aac35c8f769d875bd44b84eaf8b1a197274dc48120553a161f08e85103e1dd48a48e9b1d8238fc9a894d10176192c24b86a913b527ae2a289ea9d0b167c1f083e308c23abc2a580a31d093b061c5877522923ac6a3b8e3e9d5f39841f183e108c212ec25980a311293a6e3ba91491d86578a742c4bb113111ee74289d108f63a6c4e28e61096626fa756c47f08fa4eba74dce8513a211ec1f08e9b204e48ac750c7752292578c27293509d373a142a589d09d0b11ec26e89c50d5211ec26e89c50e0617042e983e126a2216c1e295e30d6e138c82344dd87c20f9c2c584dd0a02256e3518149267913761f083e7300d11ee23d84dd138a142c38185c90b82174c35b86d50d521b2482e44dd8ac214fc4e8859f103e45249a886ab12b511ee29f8e85137e272c2ad89d10b3e207c3ba91492bc638fc9a894d108f61d8c26e855713893a161f0865d0b1a2744b44859e8cbb0f941f0865d092a192c738c0bb275d398e26f84e1267939861f283e107ce164427f9607092a1a8c32580bb2bb10fd627283f49cb300f4924478d8bce1e3271ec0550236111c0404e3380ae38ca2dbc05b005a16da719c02d010536fe26695fb29b536062cc85a89aff3b9c8024d79a9865c226bbc0c1144107ce23f81f28907179424148399072410c21690349acf151c2a68b14903304a40c9819f0146475c9728539103234c65b28cfb99f63f2428a903e99f7144c2888fd099f3138c7d984df1f71138e27184e1205d332e2528f9a99831404a7985029673179cc1448f3a1a21bac88848438c4e1a2a41cc443085640da419c58b0b4d206681a84a51f251fe62f08e828fc31864217812519951e8601d83f28f2b163cbfe40878c52206a029c053010e50f236fcea70de6396234ece951d9e14447554617894639121b9c4a31c410c962518cea863f15ec2b9984a83f3016430b40539a621e546e181df1a621a743f685ff010e014c3ca837300f6398c3d081f908fa0c7c7248b610dc211a467a8e4c863f1fbc3f5875328c907e60ef8d310d3a1fb42ff8795064a34c434e80870a120c7c0fc469d80a634c43ca83730f421a742ed86df1c62383402c8d7710960a4476c8e788dbf014c3d083731a621e5434e87ef237a20c474d8cc08d3b39c471e8e19005e179423e8125013323cc1f840539a621e541b987a100a639d475a802f0bbe026470e8e410413183409292548133014c0ef86ff0e0234c41f180991d8a18942eb85ff1d8e0dcc73a802f0f2a3ad43d08087275a39046aa812500aa02043a591bd1c6638bc7538d79033a1b7a04cc0531a621e5475a81df013238743f685ff1d8e1bb475380790c5a472429192cc8133014c73a8d310f2a3ad42ef83730f4201644258e4080a70824698879507c60dcc73187a1010e1bfc0ef8eb10bf61fe432a87ed0c4a026423f8d1f1a4e343468485df00a502660ef8d310bf61e5404c88331ce108266988e63010e0dc41b381df041239d434e85fb0ce21fb471882b51c1a0a6459c4209907234c43ca83e306e6398c3d086ff03be00bc1048eb50bf61fe432a8cfb0fda38f430286251c323ae414c88ee84130dcc017807b1a621e5441c84690f42177c91087e1237a4554418820926462062104cd3106e6210c70e860d00b2082417c86cb081e415a421cd3103be1fb42ff88429073398c3d0808716c1107e8eb8e1c86e7398c04c837106be0dcc3ca8cdb1bf633e41458d671d2a107c41c4d678d063a8267cc0990f2a1a14750437386e634c241cc4a71a950dce0438cf91ace0dcc6738cd71d62206465c86071cfd20661f180870e021bfc0ef8eb10bf6175c30286251cfe349a34ec3e30e021bfc0ef8e751cf217ec31285d686e7) (ReplayFast.packedGroup 6 0xe3446385c900320eb48d18925274e4baa492c01111d70e34aa643e180220e3446385c9274e0f841d6824d2a9a482a1f0c5c90ba600441c693a70dae22a400c83e107ce474c49283af1bd65bac1e68985266223ac2b689bf12ca27aeaea84fe937f004412c83b9118e0f8c88b912b21220b1c86048eba7921e5c45188ea924b0044454838d274e249400c801f021e231c7cb867729c1249600c85c923a623f607288c729c223967fb8ff09153004446386650e4e1a3244ac8e50d5623f2442c5c10ba60f8495b487b8a9627aa32ec5452b110f961c7954c84f326146ad4023833e064c29c40118b9217041f18023003200442e983e1003e225445483e50146118429f855d0ac65fdc32e86b70daa04cc0728279137e4d34b50898512ca231c1f1912b0946445a13cc8850db6008c008815910f60d0413c81a090f72614a5f938287cb221436d83e1112a596424b864b07ca22a490c97f710f62254bfb847b124926fe07f979d075e231c2e480ff05724dd415b835b28760f3243dc9f30a96562443d427982b609e49c14911ad7e4e9a454c911110a12dc36d487b90f65c244544911912a5fdc8344895910a1b6c44a89be91af3acc43d4895910a1b6c44a89111bf6117446b81349bf7231c2e785c10d1e1a2c393866e9223221436d8011003e24441c788950e4e03840988019003e52841e983af021d24462e785c10cde0f841f1846108be37ec44286db118e2254b4491030966244483d84a3215609ac83a507ba16e09ac83d5103918e0f8c89184a322055d6e0298ded1bca137c6fe570987121cf438355358c2e38d2442c72b110943b61b89534910b42bc00c801f110a43b4a6e96e5021e0f540cf8132a1db43b42c785c1118e16342e79708910b43b42c6801f0022036c2c7975b0b9200642e9801f071a53741e98109075647f436b88850d964462badc8c70b9e1704b84c66f0d1943b62d5859721da55242e485d30daa2614830512d8682467288cc8c707c644b42519118a5a34b4446383e31f22129c81d55e581d25792968c8c7094a128c7cb50ed918e17242e985ab0b2e166436a90eca1a3463c9084e85a5a204c2463c8c70db642bc2b28e850e4a36d48344e85918e1b6c86890af0aca16ac1f18db51d0a4102868d0af0aca36d4868560386824d4a46bc011003e0382463c8d70b9e1724b0188c70cfa26fcb6ec0ff27fd231e46b88c7137f12cc25b89be918f580c46b86712d12231c1d491fe918f12cc46356898a7e228ab01c8d7112b12ec2598894abf30e34b754cc784d6331a9e7c5df00764fc246bc3e507c225c446b8493092e4f3c9ef95f8abf703948a155f9a79e02ec2b686710b9e1724afc867d1d4303fc75053cf88f64f3a4a9d75b2a7d235e33f866712e2235c23d8671124a0e1c1f183e1096e275c22f853f0b3e56248ff881f11520e9c3ba8953036e03fc8edc0bb0261235e33f868112e219c41f183e108f6235c1d491ff0a7e60448ed89d6abf34e0ca9f847b10c62494aedc7752fcd3b0e23f847d1eb125964b28ec292132424723899eabab067428355c181ca04b2ab7c399078526163658984aa6b014c1435509870e09b40db54f380a60dc41af8286a99353244d554e188f6254aa64c40d133151e690683c0a8e35e6440f5429818e3d7a9ffc0a3026526de23d89b6a79f12ec454539d8b22141a9c1c47b11ad4e06259899ea2cf0f8c2cd81772b3e5f22874c6ad22cd280e1c894c8936306d43ba87d7113125c62ca90e88db7280c4d8837d0db606d43ba87d72dc225c29b8d67f29de13aa7dbccf91f6d4cc62e085d30d721af4991c59326431c9c3329546a59f276c42851618cca3aa2869d1611c3527de1ce932093db52b4a8f49d1861a434a4c6d0151df210d480c48f988523c0236dd2cf0b82174c998819f12e223e41a1937113a21b6c2ab89ed0d7a1ab499146db931a17241f185d307c227dc36d86cd1e0e40c4214903ea6470f8c1f08f05264640f29b8c98d0b9217042e9855d0ac627dc36d89ed0d7a1b34356905ca66325c450189b1259e0f8c19d901502a227b42b1855713a210344fb5323885240ba990c3792dba5b82984c2d1066e5d12501d30914054c7e364931da31a3702984c727291223e2972c37f2a111d861c2876122e54b762cd9784a59f05242e085d307c225c40a889ed256f141492a86b8a53f028c0d5525587c20f9c2c9850092cb1aa44b25249881a410291dc3910cca1c4a910c3a723fd27ce23d89f292cb1aac4b251ad82b6464e3618538a1eb0eacb7150e987ca0f84ab74947a9ce1c8433b8946a15f43a4857863d0b5a1c9423d88fca1db11ec46b89fd0d92416c25394bea1d31e5c2d6872520d13f962c786fd07ca0f9c7f250d18b1e41a27f2c1ad1fc942be2d6872523b642ba85cd4bb231e3532857c79720d311ec4eb4fcb85a253827dcccfb1f953dde16897449ed7165c29a4ed9a15e41a41378f6a9cc70eb491d47978f2e10ac1f08e6307c64092501c47b14051e5e1f183e11f721e5c7bb868309463b62853c58f0b2e1692815c2692bb13f962cc85889fc70ed4aca4fb987c640d27d9c2691efd3dde216842321e13b6621190f49d9f5f042198449087e43a2765c42508623c6a761c9f30d5a25d2759c0c312213abe21e8f269d5b409c81a84291dfd3a861da81d09d0b16646dcc8c3094a))) (q (ReplayFast.packedGroup 6 0x7e49748685254e13fc24983251c7239047188e4908fa10dc26f8c94864b4ba4988830d86e20d9c15a805306be0a1c192830d126e10dc21d8cde926f2ca449b826b1a8e387249bc5810ae613fc0298ddb2eb60a645fd430d80a60dc41af828719d63aac4c28445165107e6105805306e20d7c1b3823b0d0a0ad4143830d03f233ac7558985088a242c4cc41f980a624dc6f68e1519be07e4753493780a624dc6668cc919ce0a6413588ff133124de0298445024a24dc70e8df5133f0a64309805927fa605249bc99900a6242c49b826b0532376a186c23b00a638e47038ddf1c8a33443098445005a50046a2807310c20c3498a8e4d0dfe1bf4b389164861b014c6ef802d00b215ec2c0853704060be4abb808284170dc41b38cf504160ad46d7836d06ce4a941988dab133e0c346e9499fa54a3612186cdcb05320c3449589998c765b0a105ccf506da0d9c95283310c3e014c1b8835f25d21a14953863f24160a1c2ec869d064237e46ed8df51c02361c6f28dfd0532184c320806107b2082a190c5730b0a124c1b6836706620c847148e1d1c1a09ac23e86cb173d0c864cc8d971b3e0c846ce499996662c9414c89848d3b15cc2c2849306da0d9c19880530dfa381c7208ddf1c8a39347188d8b1c920764309864108fa00ec1ec830d0d2a31a440886a930010c960298e0d1cea335c6f28e7903f309ac0fc43059bae36ec182869d0d061a140cf832492eb014c30bc4a31bf10c96029837106be0a1c1b382b5064a10bc59b861716511a760088dbb00a61c041b886ff06be0d9c11d86830d0a18dc31d82b5050e175c192842f121624dc30bc677130a3912182cdd70d06375c1828dbb06e608ec1b88367056a00442c0857b0a661c0437f86370c7638dc2eb89c7126e19dc34e43738b0215ec299805306e20d7c1b386830d0a0ad4143861706e625d44c28299166e103459d498580a637e41358ec492eb2ca42068b2e92e338440298de906e20d7c1b38e350d061a1415a8e95050e3a44190c29904d62c82182c57b0b02080c4b883210a6a36ec00889710a16080c17c861d0e021bfc4ba830504760cfc6c886dd0be6154c2eb800f080d0c16a02868308460c124bac5271b5525c637f896b8c3a1b524a3c115111524d61b3836d0d864892484c6fd0d76373c463d557299a30da461c4cd0aa613fa45ac01105160a1c05791d0911709a465f488580220334bd145fb802217ecaeb482b802220ac03e4797990a30f44fb8cac8db71a5cb8643e787ce120423e8f7487cf3dfc23f90f287c759fc560401986960f02008c3e70db6004444583e3003222d4463853f0f2e230c2a589bf138a1dcc44281492271235ea5d9141242d231e463888b073a0f9c36d91ff094e5db2467c33b11f9231e00c83e70db6004425b88c2916b004444588c7119e27dc45a48c791160f9c36d88c72a3e21a43e988d70b3e0f9c2a286da91af0f9c36d888b00320e744e5854f1ab5231e36483e70db6222c00c89cb0a9e5fec4fe8985073a167cbb6978b103a03940ad913f128e0ec4484401f86665a4a00cc88b073a0f9c36d893500325a246ad88c72eda03949684019803e006400888d6926b004400c801f134a235e08392d0918f004436488ce917f44e447285d382924ee22e4c519206911ee16282a087cf17242e990af0ab61b544cf8011118e0f8c6da88c313961b24a5f8db9094e4452008c01107ce1b6c2b090ae87cf222c23d837d07ce167c41287dd117e5b844ba48bf91160f9c008859f103e1dd489c814924aa158c2ab88bf096e272a45fc88b07ce228e2cf887b903a170689f952087cf14fc3cb8011035a222c1be847b0a8a0f9c37e859324aa45a40a4859b12d65c4c89c43e787c60f9c4fe92dd20d109e61be967c8023228c36d9167002209e41d9915b02ea15b436d827911160e7443d859f104a1f7440f8775103a17242e986d506fa23f489c81b707860ccc0a4832b034a068416783592ec6159c05187cb0e320974331866511ad004645186db22ce222c00885c10ba60e7443d872d0d6e356c82f86e511f909e6445839d10f609e2451c99f08f63f946da89d6911700441f183e7126a222c96e89ab133e1b6c2e485d30daa1b249c0911912e21cb2445c011117e24d44458999103a44fc6e088a30aba1b244d54999926a222c4cc89a58aba228a4ccc935133e00444d597f30db524d600889990f2e14fc6fd86db0ab615844d589a50d92132449a88bf1b8221948db94c90a3524d600889990f2e37ec36d855b13561b242e485d30daa222c46383e3291624d4a648677222937ee00884b7133126de07f9598933f1594857488b933e222c36d499f802242bc2b28db51331222e4db8011111600442608971133d26de00889b6921320943ee881f0eea207489f88c7239a17242e986d5002225c448482b92a3e0da44c2832b13e70ccc47249bfa28a44fc89b91ad2a3d25961da9484924b166c75048fd8b3e20943ee88e586fa2262454c38b0371225607288e48b9f0eb48d1429f853e3e9a163d12b21220a64860401180220e342e480190ba622a449289650dae474c1638deb2dd626149988895137d0a7e841829f217d0f862a595a0858f0f842e485cf124a174c2e0974b003225948e988a9002209641dc88c707c653847f888fd1f223e241638f9692cb5fe400849258022) (q (ReplayFast.packedGroup 6 0x1b52101c0110dfe1c0434285730b0a124c35385d70c76080ca95832180220dc41b38683056a1a142b985850926014c1af82870dfa1bfcb3887010d4e17642eb863712e225d419095348bb31a0c1b88367056a014c1af8685050e176431d869d12e20c844ba46a792b212c44ae46178dfe1bf4b3882ed033618561b3835f079a0c7a304c0531c5a377c1748e4885db014c1768de11bfa0bac6b142eda4720ba41768d6a8c0b014c3988ddf1a1a09bc720441f8c4208cca954325864e500a110ce5f0fc63992105c059302907e637f86fd0bfa368a0ebc44723c501960328dae83a734d448640658dfe15cc37e858103ae107c02180650bf2542c0cc819f0d72140a045d43323d25142032c1d7083e010c2c285730c2a022c032822f305a06640cf881909321822045c57b06ce5d42032c61503f2075c49b822106e20d9c0328291056a0acc33880e5289a022c1358eb51d2238742f0982a8117450c55e406583f2075c20f89370116185411081d300ca18141058297094a2e0c1358e908417129470840658c0a01920e9c5850ae60c9424c87311766371c2408d0080cb35446a08d551a9617841358065095a235c55e408b8c2a107c1b8857b06ce01ac034806703a60acc105808b1a720474696461583f2075c20f893704420dc42bd83670c2a01ac036806900ce185c0e982b301121a9c14b86c704d6129474846c7946603a455b46a78d4e354230ac1f9083e067c30a46a7885a352a30bce19085a384230ac605107118262b9858126c918169a1868a864b15ec1b381290649107e0eb822103f2375c029841f0d4e181430a8df1199237a42238b290d16090425286091a7918560298617247a2ca412086c710624794409802d19b6128c30a8cea8fdb182ca2746c78ff2513c36392ad1d39185e75a8ce31d1a04942f385b7885e16da302c6a704421c0437e85f9249e19bc34086051a223a32302c0110c2e014c37f923d12162ca432982410c0a0844a278b83106219dc8f294331a4d185e02986168d4f014c353924f0d021fb430bc6171bd11fb61348d1f1972342c68c46a780a61dac09286a71bea3ad47688e908d4f1dac092805304d637c46f484470bb6341c74146098e02189c158867c883f075c0fc8dd700a61824353876b083e37c41358eb48ed7014c664826b19cd107e6eb81f903ae18243538053088e1dac6fa85e1005a082420f476b888e014c2ed826b23ae376cc13868b289a34f2353c6090d4e513434546a78d4e0884304876b23ae32f4029837106ce0904159893d19991dae223812514761a2ca2681328d4f1a9c30480530e0237c475a8ce30bce049401692230f1e1e4c41d87b525520b3416483b905221dac23b92f5308e3ae23b5c0490442100c3b5945f1aa11dae0298df1005a049402a8297010238642228df31d4a154c36e46a78c1208842c2857309321cc43538eb519c6347c2408125147a1dac34546a78c121cc42b985850932088402986a719ce32e424088111656243c2fe87ed04811a9e22381250d4d204639881230d4e111c679473180a61cc44088df48e6309ac1348d228d4f1a2c3b58a3a8c13088402987010dfe1bf42fc924f0cde1a04bdb82410d4e0dc41b382b50c12014c6668ddb1c425094684460980a618343988609199237e46828447053200a447746098bc209a43048cb88e632ca45908447053233aa353c0531be2338c68f8eb91c32049413495c68443014c1b8835f050a493c87641d783f2370c1108dd71b6e1a046e589370c0e10e42ef87010dfa4f3ca278477106220bc8f28d1704b219bc2fb8dcf007647940f691bd0f42075c1ec86a70ce61cc249bc0531b4d182622383ed805a0822192d75124dd08866db85730b0a124c0fc805304420c9430183ed0022182402987010dfe11f421c830513761a2c6fe85d70c461b8470046098022014c1b8835f050e1c0437f8df104d611f45d9890f08461a2c4be85d687db00442b985850926014c1b8835f050e1c0437f86050bae0fb46f8826b08fa243a1f6c43908fa26ea192c1f9044215cc2c2849300a60dc41af828707da0c94304860d087211f45d9826b1c024ab46ed43ed8d46014c1b8835f050e07e4199857b06ce37c4135847d1766108c21b868b0df63a34338944d108a074489f953f157d0c9621c85e508fa1bf43198831237a0c941f643058bca00ec13595c48443014c37e8df51d6a17b421c8221060a4a8c41891bd0f420c9626c86ba860b18243069057255a3872110c0111d6a014c38086ff0c063b1c11086050c1a175c0f08e1c8443014c6fa85ed00764a8c41891bd23ca1e8435681ec83f300446eb80530e020dc437f835f03f207843108231255a175c34292a70bb217cc341828704420c141928dc700a6369c427c26b16510c962b985850926213c73a893701ba0c942408d14926f36448eb8e68909f15cc2c28493084610ec49b8ce7109e3a4249bc47d064a475c66d432580a615cc2c0819901ba141c192826b102309b468243258dfa2ef45e1923717210c160298ddf1c8a39047188e491c9a075c01d864108fa0f64307869510221fa4b0483f5087635a40cc8cd08443375c0fc868323ae54d40fc86210462375c1b8868306ce0ae4110941f00d6014c1af8685050e04cc9d38a1e84172aac46b8b3683f3375c18286830c3e16142b985810416) (ReplayFast.packedGroup 6 0x339e0f5891919c70b147a64cdb91c223ec2e185d50d721aac7ad49198222003c00e80d8840b238435588fa83d7030466d811111b207ac19f8901120e081467189192c7d338e66d88d903d60cfc483890106f2044447f97a707320ef43ea914519c62466acf89f71231338e48388ff07323aec456420582220ecc1d888ad11fe5e9c073969683d7336c088820511fe07ac1d988ad2e3a039c7c641eb83c2336c7f981df1fc236c46d988d90b86079417c8329064e460c0f5878b23ca455441892d7202a4c54210863d28a240620f5c03303d6488c80d85eb274a407a102c1df19b63f840f08ff311b2079417c8291076236f419482050f3247940f58ce32035081696b8205202a183409093152032115477c4ce383c2078cb79867f0569337eaf096f299b70304199811103c207946a988ad19b60ca41d583b1120e23fcb8e97a70219336e06083330b96175436a86c303c207946a988ad02fa49ccb1188fe99af334c7f482692011334e137826d1fbd334631e96f2999b25cc35689ee99930d5c1934cc58d52258a65fc1750daa0cc265ec0c111b132e604d81ef04792fee30f932696c31b2c5394b3b8966284a59bcecb1e2d2cce11f88d89657014c1b890ed050a1a0432840138026002406d4b29875e5512590cd0f038527f6115952a92e3004c004897093af030cbef49cb881a527a4e3d021202e1b9c80c49c587320afcbb349bb87360b0c978931893630ed48cd485590aa1dca32bc39b06fa218c434886b0eea1e1c3ee81b72caa04541e1425584aa195a10ec21d056d26ae1da80ff039526962a683eb09dd26668a39216930b0de4a04497d857e214a4bac6ad10bd25c62cc828f01f6073249ec5f1238124dea73913b11c924d624f84a30ec6218c38d490d86fe54041e1477b86fa1dea39ec73d22e517ee12691cd056646042fd828492170df44d8490981d25a5a477c67124d5236e3ba914922c521568a29216909f0e746ad482d82a24dc213dc27b04fe0dd2411c02d024a10bc6764819813a02440124099805e10ec04c4811815e011400847f1887e02123f1c2c5240a5612337c24d1aca468a02fc05f25810c5e18b86430d6619ba3d0c5ed09c21e82089c05502251dae039841885fb4ad4928946685a73e6c08d8f06827704ec17e82d30eda05a2398c86310d21dd43c387308ea3214442d9145078a1cc60e286dfabc6236c71f46dd8b1a16aa363c16f02f22212322c645016611d2353c42f28c90046008914c830b00440c2469d80225bfa147c011051d195600892aa8ca7004492146518022353a30bc0112bad0c5e00883168c2b004432a460980223a8a302c011239d176600886508baf0044ad344df8022194a207c0112a1d0db6008925a864b0044845430d80224852176c0110bad00960088024840710ecb0441f980da4d220e9c04b282d02362228e6080cb375c0328203011a0c3417681d31b36074c1b3836d064e103c19281f909be10e474044df887207e46d0432583a60d9c1b68327081e4b120e9c36d06be48f431881d325661bfc1b383cd032a1b7419392c50dae1b642dd9291245d0bb618682030c620194029823f05da0194186857b06ce0db46d58db303a2137c555886907521e1c0e1815b0649137e032830d05da15ec1b38dab1b66074449a8dc115550bb60328203061a023429f863100a60bb412184df16ce36ac6628da71b6601642f089352fda12b226fc06504060c34318805305da090c07283671b5636cc49a94bf1ba635e455542ed80ca080c186808d0c62014c1b885850dfe0d7c2b986fd047e066c5a082ed25661ae42fb82871652181424980dc861b375c032808d04060d7c1b3830d079a1b742b08908861b475c2168dba843f010c20141d7a7420cac10f408d811a080c03281d70dfe15ec2c088551059075e8eb808d84060c340eb820300ca0c3437e8dd7105a1fc493a8053011a1bcc66f8e391bda38542f083ec811b014c72a8de11c5a334c7048e510c1a016404683051cba1a0436f430d8406455c1b3806500a6080c318823f06da0c340c68327169e36146d583031b650c360328b41061a0bb21b9d47f0a690c7e2bd85810ea235ca186c6ff0ae61bf42c086b90d7617f428043098d7649d428042039b8601946eb80530e020dc42c286ff06be15cc37e82032ce20c34342828706420c7c184837305da4b5424984df0bb210ec72882e91cf9176637e8b6916521aac1358ec689bf014c6f28df5087611f45b0437380a60dc41af828716822c8c21d842f06e609ac6f292e91bd10dce73a92e91d210c7e304831f19a10c86008979b2b990c7e5a0843b085e38c49748e348613014c6698cc90ed60c24677430d9bae019418f863b0b021bf437f96710ae60c7c2f984ff0bde1a0c1868e391c9218247188cd109be1114618430d8642475c186432180a60dc41af82870dfe15ec2c0882306422154a9a83731ca63a246f48e69245a3a621b9c0531cda213c6648ded1bfa379402d944a86430c34a9a431f80221c0437f831f2d86175c310861d1cae18dc1b98d7c863f172cbeb42039bae01946e18203032a1852101cdd700ca0d9c1af83cd063e0d9c37e8dd700ca0d7c1e6872d040617cc0218561080d080e6eb80650c2e4c44101861d0c420c82101cdd700ca185c1b3835f079a4c4437e86ff0e5a0db4101832b0ab6)))) (q (q (ReplayFast.packedGroup 6 0x172c36b81e10d9644bc16383c90d065bca086c1050e061e7409183ad07560ebc45688af021a22dc2e585c30baa1b5c35c86cb2181043616082ab10e1041609183af020a234ca9688aa820b245449f8123075a005c00e83af020a0eac0b0890511020b0408641618baa048c1d585cb0dae245449f83ad002e00741d78105072a0ee40f0892310fe21e4365833705a25cbc43187c50e460c4c188867102c20b2c14f49238baa048c1d585cb0dae245449f83ad002e00741d781050f3a039c4918959058254b446c49598d963e9a491c5c30baa248c35c86cb0582430249fc123075a253c1d6952d11b9245609183ad122a0aac46e4915855624fc09183ab122a239a155c0a1055524560918395122a238249fc123072a1e040e283ad0ba2172c0f0867d11292456168972f11b11e76351812306ae1e7449f89010d5a24542c987270e2924fe3ce81230d461e541d683ab072a0d5c4ac87270e2a164c49f895512c61b2c2a58d5a927f0e04356893f0b0225fa4acc989129616144b6479d82460eb41d58cdb0f3a256432583ab197a603ca4a495987560eb44ac895d067a1e745998cef13a632f63558954966717442e5872b0cfa1a324f5c6ab1161274e2a795a092b333142c8895892bb3314351895907ee43642b1980492b317542e586d70f3a256432690570d561b2c4aa49598d5625723cec973131e253c2c2c3810b03092c3e841238b86175409186fd0ae60d7c2c286b90f3a25641e683d300ca274c5998cc5197a160486c84b313c9160609186fd0b86175435c879d06be0f4c5998cc500ca0f342c285730b025e8490c849113d532f609185c30baa1bf435c879d06be0f4c59986ab079a0e2466280650b0a15cc2c08ccd2f4232f490c4ccd8d560e2437e8cc500ca16142b98ccd0c9a43644ae4ccd8d561bf43838851227e0814a4a833f12a932f60f081e30c965e84340870709220ad442884ff125244fc2aa95b312cd2cce03284210dfa07840ef8dfd1c4a3924134826b1a563b1cbd0868508ee124475e8e7d0c1a4f3a4e9c5c30baa1bf435c85cb19de23d419f86d713121b2c769495982460d7c39583d28f3b048c37e88d912460194480863d22e65bcc428833f227e525448243cb8d96263a091c00f03c6005c0f2801d02460e3c1ba807d2fee03821e3c59f0fee5f9a091ccbd078e25641e5879d02460d1410285c30baa1ae432585cb001e077c00e8ccd01b2028c31f869092b31e7409181e303ca0dd40ef8da504d636b23cec3c7068a23621e3c3c71202248c3ce81e103be2cca3cec1e103c607941ea868322e60ad442888ff227e0e9ca4a871f2ad224121e3c3cd197a048c2e185d503be0ddc4e9879d11c21ae41029173078e33323cec5d52de659c431e919d03be1e744b689590a9e334c2cf87f71c7d1e7600781df003a1f2406c8ccd19da03043ce49d391f65bcc31e919d13a627fc2a7958901422292666cccd04de09b48364ccd9ece09ac7b74cbd824632f415582050b8617540ef86b911b2430c135907e997b048c0f181e5197a0dd40ef8da51b5a09ac15588d8997b32f467e4cc5999a1aac6624cfd87965e6c1bb88e111f621d409a9173078f02ec1e3885a8e1303fc1594123804e460c091870899bf41bc84d82691ee51c262e185d503be1c2467e88e111f6236435c86ab19bd33f61a281e1001e078c2ea81df003a5bcc1ea8cfd2ce21a1406c81292012406c7f48ff520aa0acc7ca82e9052e24a266fd00d20563faa384c2ab06ee21d447088fb19be1df442e86ab0e11337e0db80bb0269048e0139183024632f6007801d022203648f742ab83c2077c1554123824632f4470970711f5048e66f800f003a044406c8cff2de60f2c0918f5e99ff003c00e811101b208ec67ec3d50d0a17540ef8f5920363fa466b967112020ba482a4cdfa012337c1e5901099bf003c00e811101b2337c65e8f4c99eb041c8fe4cf383c607941c697c52f720dd2677c96d0d5627fa676c8a50d5621fa673c66d07225f12672c15111c1338e1c6800f03c6077c00e8cfd2f8902360468eac92331634a6947e982b65a7a3e4c0a12f351e2ea8f971510c51d7e3af842f08763efa3afceef08463bb23aec58f1b26198ca8641eb8e6e33920dfc26b1e9903d667380f50ebe07940f0832903d61e2c03d8901037e567c9a041bf837e0444b1f41bf916207944948cef04960e941608127037e1d723afc0f50f1601ec0f583ab07660ec44ab88b119de24a448082c50ebe4c6207ac0f519ce07ac088800f03be007406c879d9e920ba47a7478b9232339cbcd433d92b21aac4e940f583d603d41d583b307620444b8e81e1001e007406c8f4b1e8633b47a640f599e6339c0f581110b86078400785d503ca077c00e82f906520c9c06c8f491e963d3c35e84d9067a13e427a8f451ea23d1c2f680f50f161e4c8aa87e925ae0fcc7a9842126290cf60f58111001e007467980d90baa170c17c891919ce07940f08329064e1af47a78f4b03be3d247aa8cf51e8a0b9c0be913503560cbc7a992d70f321e748f287c91cce338c19e4cf589b213f47a8818d007617b476d843f1d264b8a679c1eb0222003c00e80d91eb533be45880e7125133b6bd38297126133ae8ee853899cf0d0c48c4cdb92021aac491491991b207ac0f181e51232340467f8ce711d20eac1ba838f19b5) (q (ReplayFast.packedGroup 6 0x4ebc19987c911f50a56325802703c607940ef87b3059a043414a894f12965c5440f84e313125fcc457959512850a560f281e30c96009c3d9833d052a23ec1419572859b192c0f281e3004e1ecc33382cd05860a5445242cd83ca078c01387b3059a24ea3d9c6fd2e550a561cc866506fa192c0f081df29a23a5c428885b078a578c27182df05ce1f2c149829520ca1a0483142cd929e21f406193ae83ab192c14f81d501761994166433d8c96009c8c181e11b56375c14c86811a010b369d789b283ab0a7c0f181df050a0a7c325839113664ebc00b895729a2216c1e295e30cce266c05f87e50b86052c01889310baa1ae4355888710de07840ea81df11d20b343e480a104821ecc1a186850e6625dc1009092802f0a7c00b87b7067a077c443828d1366234c14480bb12ae239eb428e3e91a7221c0f181df0c96199c4cd87e52cd20a123f2c28d13660ddcaf487068f6f0a7c0f085cf11ce1f94a79433d855622ec19e89b303c2077cb8a88630f02240219ec1df0ba1005e14f81e103be005c15585d1073a0cf419987c911f622ac4708ccd1d92240219ec37d03be0f043eb971511f6234c05088ac80430de44b3401783c217540f281df0ba2043447686670cde5f141ab963f00425ca400b96f319a21a0cb388d0721ca33bc67684c30679008643a84bb11e9005e010810d0772172c2e181e1002e17540ef872d0d7256547f78ffd1f7a47240c78199033a41047e98f09209600b43db48ed83be17442e181e103c61754b348289050a192c1ab82b500421a0433f88ed066625b412081990d723ef24b6c8fb073a3a5a476d6f310ea12d4476429f853e23624b3cb331c35258e0f081e3056a0acc33895fa853f258c14f89668537595414d953e853f04144838343120a0a7ca0e49678b9617543e4887901ea1b5cb15890492c7041448383330672241407a87c910f124760f08ffd05324042487c03319ba488a464c56524c1225644a88c891ff33cc08248f186725d923a8c33505a25cea35fc6652f890a3635f8751051a077c2e884bb0222003c00e80d9135a2474352c2c527e517461c89160851b0444007801d0d4a1afc14684bb01d6252a146c28d0222005c00e85d1121e04247a145d1851a04442e885cb002e077c00e866302123e547c38f4304de19f4af388fe851b078c0ef83910cca0a32473c3ad19e523267c48f9705323e2a461c37d26f522c61c18d3a90db0ce4473479d8ab650aa3c5c15112e91afe39286bf0b1e044400b801d0b56166467a47518d7e078c0ef838f050a041235fc1110d5f003c00e86a581b2339c06d45b98b1e4982271c02112ad0d7e35786a50b7100860108955058f592413c402183c2079401083b302ea0cc43619341058e1f5489f951e8043008426c810d12da25cc1af84e3021a25b401084d912e60d7c4f5839b10da0df40ea8b211a125f7c9bd92872d2e04dc02e95bc89c71b94378884e86bf21b41be81d5267a518c428885b10ba45143e987dd2fe659f44b38955058e22c41cd81c5226e017409b8750858f07840f283b3030e27cc1934021821a00844b6897312c6152cbfd40218042003c0ac8cc50b86175435f972506760df44f7839d1245081635182c6821b1e2c0868333252233141be820513de248c1ca839b2b2a2322102c37d040a25ccb3f975d0eea0d3ca17420586fa248cb7a839507365654458410d8b86175435c878b073a1e746828d09040a4d4499e885b02920f148a58e3f0176138cb7a835f021a33943e4887e86bf05248a5855b0b86003c0f181df05120a143338357081256541af963f1252371445844e38676258a1afc7c9208e138c47842058f161e7468285c30baa1ae42cb800f03be33142c584cd1186452c0a495e30efa2174a68864b040a336c14497c506ba0d7c24486c10809081616282050f9233b2684c37d03be0f044918e972fbe1f5c136971519b5341e19d833912a934164b9833b073a156c2cb837d1a0a0f023cec39d0ab6165c1be879d12e60cec1de8d058faa1f5c3ba967f13de162c26692611bce234a3cec39d0b86175435c837d0786583c3eb8cc50eea1e72487c0c10186243a680c1e303ca37246e5837499ff02eca464ccdae2a1e024fcc4c9105924de3ea87d70f961dd413097e68f171e2c1ce85d50b961b540f081e5126e0ccc19d832d0652056c1d988b112ce539c8a09656926f0e74666893713f133361ce837d1302248c355896693030e7449b478b8baa172c36a839d0f1623943ea913f19991e2e1ce81df0672263c4c086c929ce55743c58863120a1dd47f682691c7d33f62c5856124c13336a739495130132f62c6926096671f548a2913f120126261bf833b21a645ca4bfd1b92fe525762ac85ac92b320cc2c59490927f335c7ac81bf99a606fc7a4492b84d23a1a491d60b078124561be88ac92035954b22953e915b0f04bef87d50176451473981c48f3b578c163c14922950aae0f081e3076a1c2214fc37906f62402091c77f09310436b3f95851201041609183ab021a239c0828123021a0eb446e88d911c20e242c04161a27e1f2c14a8720821b048c1d583ad02c224ac482810d020a1e74bf48851228a4c64155888082c30414381879d02460eb41d585cb0b86175436b86b902c224a419b86cb21c60f2489741618b86175408287030d721e7409185d50756) (ReplayFast.packedGroup 6 0x3fec8eb81e9894a40fa001cfbb00063e6c8078299207e340c783802b28223fec0348fed009e47b403b8fd11c5607a214ccccb0007000c037806700e601c47e88f07207e3fec04c8fed201e00243f081e9a8264082001cfbb00063fb4a0d8ffb201e07a411c8f07005604947358cc483d307a482491ed207e0b2430d94048417067c81041e980063fb40f4853f009e4f1411b81aa83d308e4681903f09464b9c82d40039f7602647fd900f006e17cc105904908ae4bec783812527f608c481082e7053213d4200840708ee01247ae826903d21e3c3c9875900050a667dd8f0720ba3a7c02d81a1254a40fa105cfbb01323fec105900f053216dc7838233008602a22dbc53f00f604942228a27046206aa14ccfbb201e00dc14c420ba01e00dc10582998842116c2268f07207e016c251878d19b5082e1059049201e0a6478382331a064eb41f6d03f0593128c82d4299822200dc03d8445026a0214927874b20ae479459c420b8222403c22b92fb1e0e04d4927941120ae40fc2f3826b0b6d02668078069841640fc04c8f0700d240c4681905105923e6c3a6905b05320fb4088812911163d721f6c06920620264783820b207e0b247cd874d20b6340c8288043089e01b40f381ff19b227cc221904885930264783820b207e01a48188d0320a2113c14b92b5128e04743cd8f5d0f6a493c164826b20ad01a61f68f9b01323c1c105903f00d2416ca26842108aa07cc8288f5d0c1a4ed2034c3ed1f360264783820b207e184c30c81f31eba00f409493b520a211540344619841640fc04c8f0700da108421c91e120a10fb604c8f07041640fc0368e7b2376414204cc3ed206210ec30c905107da40c42f68125133e026482d847d102d18661f690310bda00b4220820887db00b402c820b207e0fb482885e10c1a186496092b520b63e6ca26842104111866016879922aa47946689433167210847ae924f20ad0fb60168059041640fc22683ed0c323e6c14b81130e961d248f291551672081c82b85b1249e4fbc7ae4619841640fca26899f20b50fb6105903f089a17cc30f805907da3e6ca26905b024a111496090490f3e388cbea92a91f76240c7e843ed87da111482443ed8232082c81f844d0be6187c0168e232faa3eec7e889030e9639ac8f289ff20b5082e10583ed085e3c1a1f6c20b07da108c81843ed87da17cc10584210086101c26c842b2092065495992d51fa241747dd8037026e1da2105c20b0c323c1a66dd05719ab19fc82d420b805a0fb4251812520b6082c3a591e513fd0fb682885e119aa336c1f68f0699b7186466ac42d20a133462f0882f0c65333e8aa93b3256a3e6a30cc619094a3e6c66690510bc23a0c04f882f27663d72666c4a3198b416c341906093ff2ce440bc67f20ad01a6988881700d206540549049047606344ff9020902f40fc40b823b033e4124599c5391a61205e7e881ff20420cb440b83030f3229ac8de84b51c7527fe9e98fba93e701b40f381ff1a06113c82880a90bc2212c11f819300c23f424cfc125133d27be3038125088e335202fc22b0502403c7fd80dd00be3e6a4f5c6ef20412796379904893371bcc81042218442333c7ae88111f7525d62bc8577243251b4b2048e380121062424c6ab109245ca2f7c5f10bde1c4246fc3410db11cc627b915e8e37032c20786052d3117ee0d7840f20cd09f6acc827c864b0e74b82427d876256a412682b3043217ec192827d20ce0dd41bb896d1aae1c6c3988ab52d622a92398c3b12b52093415982190bf60c9413e906706ea0ddc8e6867112da355c1cd89751336237c471872125264f1c434877310a206d43c38d4d026e595402e873093370cec43fc87f1c3525d65a596512a3525ce1448747a87a125a38dc3b12b52093415982190bf60c9413e906706ea0e344b68d5715522d7cb4a8b3e8e03156c0cd93ab0da909f61268d57076256a44b691cd0ce20acc10c8325017617ec20781af06ea0ddc1c6870104fa38fcb8a877310c60ec4b49871b0e421b0c1ce832b02fe2aa2380cb5f036e0e743a343258762093415991cd0dfe1c04a798661064917ee1d8835905aa0b5c20785fa92db0ec412682b304321bf41c8896d081e06bcb4e496d87221bf41d8824d20ce47d42fd494f86fa483a4a5c37d0fc91f661bc87d884f7014c13d475d8e4a1d724a1c15121d10fd601c83f4927710cc76546458be249da1b8c36306e1122e24586449253196c766469d8dfa1a723ecc3350fb124760ff93b691db0de478948e7867250d2469c34b2d49194e1d3914e806700cca30437186e2194a457c3ab1abd1a8616b86a090ff5a4c3ea487daa2e2072437c39b08f51f96a3c859e8f6f0b540b792728d7f0e4433694c4867b1cacb72429f87221afa142c0d5281507569679172802f0a7c00b81d5071a5f1433287b7129e338c4b9838303c6077c1c68285017606dc3b9913f03c6077c1c6828501aa2794be284b313fe1cac19e891d072a0eac1e5871c8f6f078c0ef8295871a0a1405d97c50c964eba0eac017053e077c0ea97c505120e4405d84e3052a239c4d9429589c602ec14a8399059b0cecbef429591ce253a0eac017053e075414a8357072a078c0ef82850176192c33282cd0f6e253c1bf870710ba1f741e0833b12511ede16188a506fe1c1c42e87dd07820cec43f42cdafbe))) (q (q (ReplayFast.packedGroup 6 0x40840019031087601ec0f0840b00b608847cd808503221182014c0290592000c818802928823fb42f6803b23f23f4402b843b02423e6c8078033024a02043ad8f5d0e96096405780450b0d04860019031087647e47e880570237046c807875b04d6415c2538cd4810b046c0728003206210ec03d813c8053000c81880291e0e021409082d3087604f60998a2682430214055d3ad20b6128c17e40858052078400190310842021481f84512092074c7f680ab201e07cc7ae8811035102ae00190311e0e0b4c3f8874b237a080c04fd0570d0a4182042c0291e0e016c66593ad03a6403c82d8fed0c22208a014c18d00d6507c310952b07624f747f6803f03c2000c818832b05aa0094014842108aa40fc2528f9b015e403c041c1f31eb900a60cd9049000640c417e840b084a14e45b2400380523c1c042905100064bec7fd4003a01e020c001808520a24b5482480291e0e027c0c68cfb0a723f440348fed28822474810409f810a41440148f070472176a042c0851fda00a478385dd08b241242108083207e182c00180ab105e48a499784a51fa23e6c04c8ffb03c22044807809f1eb902ae0428fed01061122042c5dd00523c1c001808520ba029ca1c40858bba00a478384590b6d020e0148f071a06113c2ee90508053021482884911fa200a481f807723d900a6001808520a2020c7f694412042374402684911fa2505c7fd805903b204fc96a904903be05246e983db086613dc7cd806f102200447ae80ab016e00a4a2987352da651bc3a587490a1614343ab915525ae0be418082fb031604f40e4927b286211dc09080c9070e092c1aa44f781063fb4042905100060134a0b8ffb25aa4124219900f10420464a2e879e8923000c042905125aa020c7f6944100f6056c0d44083810a4144041903f28220c5a041c003010a414496a90490866016c01684911fa2020c3a5874923ca48a4997861120b627fc807449181323fec0f08003010a414496a9049092211dc016807b009a04fc03a80251d1e02ac3a5875719960784408900f1eba3b74a0a4491862e000c042905125aa412402693f9207e347482e8491204217cc202840909b2108411891f91fa214e467d8e3316da1d3c40784b30aa112462f5802d1d1e0ba4a21408589ee3fec24884f71ff6021481f8d0b201d13de2ee84f707ee16d43a491551a520a4403d8003009a02647f68def201e53f495a81592ed64cec7cd44f78006347482e86ed209213dca1885db81323fb22dac5dd0842519480744919fda403c042903f0006180424890210b6a3d74014811f106e415c377905d0c3234722dad03f13ca182c2ee842100061cc482b8cb70d4d1246114929c810b403c2ee849120b6181c22590490842000c09280850dda4aa482e9061106a13f435d86330e16176c82b44918bba112c8248003092213f402a44918bba112c82480550c26408480785dd0842000c0268dd10bfa347423b85b520ae185c24891eb090e1a647ae8e271fa2015ca2b8fed0c33199c65d45b5824a176c30c82291fda00b42da4619a87233a47f682910bcf00b42f346138e9a1776001935f20ba1bbc2ee90208b6b2ce4135878f23ca20ec418864f0b6a18ca2eec00326be41740ce85b78dda412218bc0991ff50b260cc8f068007000c8074299a3ae3fea001c2991fda1804027800303f500ae01881528007000c828802b05924acc82e82991fda08d44f542c980064144015904905323fb416483d700a90b262db905080ab1bb482e402b800641447dd8f0700560154164903f088e3c1c7fd805920a2082409285db0102415c3a491551ade34a482d82910c4a1d62164cf0700aa3fec00190511f7600ac21a84a30412416c2ed85dd20ad015600190511f7600ac18b905700aa40fc092883680ab000c828861320b6181c18b90570bb601547cd862d0c3218cc41a92a90591184e18b90570006414414c8fed00aa3e6c7dd93ad04524084309903f289a1d3622589e48c2710d43058cb725610c5e18b85e1a0b617763409060862f000c82882991fda181c18b92a9106a111c2518633207e1774a1e905d0452408437993eb20910c5e00190510593111ca32429980aa3e6c00190511f7600dc03485e11ff60a64783874d20ae17e4164883123ca50cc4098cc31eba096482e849122be0c5c4f7905a85933c1c8288613059240fa309c0691ff6414431686190c2618b415887598c8619f23a6cf0700d23fec828803703ce2ce43c991e5255220c4164903f0c5a1864a278e330c0e3f4482d93ad1a36516230cc42125310b2621a87ec853301a47fd90510532479441882c908931fe481f42c980e24f6214cd43310262ce47ae825920ae124406e405585320154783844f03d1015614c842105923fb40348ffb000641447dd803700aa0464089945708921d2c9548f5d20ae479441a85f90922457c4098cc304b2417418b8613a0b6181ca274449800641441648fed1f7600dc59c8793255201a47fd811312063b442248fd1207e385c824429985920a647f645e7967209ac41e429980d20a6217ed1d7207d0b267dd82c900560bf2164c2c905fb3c1c0f4800320a2180402782fd2042179c4f2844f1b35179e810800320a21bbc82e92b303490bf611a81fa8593000c82882fd1ff60b24252903f287a112c11485b793364122164c2fd0533) (ReplayFast.packedGroup 6 0x4e415f88dd12ce258c1d8981682730dfc1cd81df1fbe583c1e1937b126e607c01b81390ed1062e1bf81df04b2005c1e197150fad048609088fb03c6077c09ec2950209048608688e8823723644749789057e21d415588dc8227276c3ea40dd8b9607842ea81e50766565465f40ab933247c204fcec31ea102667618e9a80d344fc8a280690385024e36b80858d960002041c5cb0baa1b5c1e5800081031b24000407f9a9a1704428407ba95e5452035d145227e595c034d5051b81017e26685530a6d016e1da87b280b307c475440559bfe012c282403b8a12598a01ac5950e3100ce34786430d2100a62ac928e800704dc02e872e800300a48288003206210e480780351ff600047838003206200bc01d88352552044c7cd8071006600a42318469024a18b402a4057808e497a01dc03b20ae00a4828800320624c942f0403b8076412401a8ffb005241440019031264a416c31380011e0e00bc2ef86330c1640fc03c87ef024a1fac3a980558102015c8e485251fa100ee0148003000200cc29f8468806b00047838003206200bc01490510bbe0822000c00120ae403c01a8ffb00d23fb4020802920a2183400190311cfe39ec7ae8f9b02520a0493c40018052414401a8ffb0c1a403c00190310bbe18ccc1388311f3646f403384831eba04a4057939900024bbc2564035a01e00cc0149051000640c401a860b207e114c824805f0076415c23e8cc71fda08ac0fd85ff00a900ee0149051006a181c2f04035806a00cc0019031005241442ef93f108ee11f473f90571eba00ec229903f094a3e6c9da80dd05023fb201dc003206200a482880350bbe18cc73f8f5d27e211e441891bd07e64794035900f0066412422f84db1cb618b47dd805b1fda345c0f6818d276a099c12d8fd11f36210408e80a3014e0664502902105ba06f201ac02920a2000c8188035007200ec7ae8fbb1fda08aca1c905d13d60f5c82e8033005241446e88dd31c3e089482d84a3207e114c2db4033a0c200cc7838003206200a4828802f00b246f4678847f1eba4e6482b84772592177c03d905b0c0e18cc41a92a91c7a3e6c057807f1fda011c490407fa3ca000c818802920a2177c0f686ad20ba1c2c03f407b800640c40198f07005e01648de802920a24e64340905680b3403c418874b000640c40198f07005e00a482885df264a044c82d8f9b289a3a0c81f4033800640c401490510bbe016481f803310623a0a019c003206201ec019819b1f7646f48f28e2f20ba082c0149051243a3fb402093e6806700cc7fd8059207e403c01490510c16000c818822b1fda0c1482b822f20421bbc82e90610e1601fc41887f880ff46f48f28e3b19ee345c23b84d904b24afa03dc02920a200cc7fd904900f608bc4cd407ba09200a482880591666064c4cd405f805241440019031007a00fc0208f5d1f763fb4270892a80b300cc14c404585aa553a019d00f006640fc01490510c1a000c81885df1d0620bc73f8ccf1eb900ce04c8fed201e00a4828860d000640c402f8f9b0066011402c405f800640c40148e7b20a100ce04c8fed0066415c807802920a2183400190310bbe513482d884b264a000441793f122aa11dc02f80599cfe3d72019c0991fda077c01490510c1a000c81885df0c6620c441791bd22aa120c7ae8033207e011411a900f20424ad497b8f9b1fa220440ca8fbb0fbe4122022c02920a2000c818978f0252403c73d8f9a8067000c818802920a218342ef8633106246f42418f5d105e333c807402980523c1c3c88ccd207d00a60148ffb00b2000c818802f008a4a840194045800610ec818403380523fec02c8003206200bc98d80331fda00a47fd8059000640c4017805b0b621794022820680b7000c81883f108fa11fc82b873b1eb9011682b80291ff619fcae9900e80670c5c014c003206200a41198f070876000c818802904663c1c017900f045a3fb4019874b23ca2ce404f403380663eec0019031005208cc783802f201e08b47f681e1022638cc7cd8fd11022020a019c003206200a41198f07046240841168fed00b610ec4dc4029806600a402d804500f64eb482d80ab094640fc22881aa80f700cc02d80451e0e00a4001903108763e6c0998a27035611440f4405b9e0e0494807404580663c1c8fc8fd100ae000c818843b00523eec01c862100fe1d2c8de8e2f20ba4a9c0228f5d2cd63fb410187a120ae412433f845107d90116001903108fe397c24183ef1fda415c26c947b0cca1aea019d3dd1fda00cc022900f1f363d7408b8003206211fc05685ed04d2243a022c06b275a416c251807a8067000c81893dd1fda17b4035941f0c4254ac1d882f900523eec01e8033275a0aa4094865127764dcc81f842108ba05bc8248fd100c6016a019cf9b00d60114019807ba37640fa019cfd100ba000c81893dd1fda17b4310952b05f200a47dd840b0846016c824819f0065016e67d92f880674f747f680291f7618840d2803308ba4a9c82e4045800640c49ee8fed0c4254ac0148fbb23f24084a34903f084606549e990488067000c8188423012500a6014850b00663c1c0cd935b2092063467d40338066074c7f64033805200cc7e880570a1601147cd93ad20b6128c8e3903e808b000c818843b023500ce014850b0c4201d401991c9207d00ce0e98fed23f2)) (q (ReplayFast.packedGroup 6 0x166436089a307b20f7c2b280a30d5252cc42b880109da052427381a30a8611e226fc6a30e0e192c94d449187b20f7c35484e689070bf4241849109be2354c0e815b09c60bf446a859907be0f6c1ee858d2a2600a429f84f793f6202428f44e38906124426f82fd11aa0ebc08884f713cd137e26f83cb0a7e0bb226fc4df0b321b04c0e815b075e044427189d909ef030c39596e32cc9138e36083db0b1a544c014853f13d2147c164880689bf0bf426dc3df07ba136c46594b30f9a214226dc55f079512b639596e2894b539c4664491890626d424884b51339124617e88bd0b3216342d386c10a7e0bb44d1448389060bf40de88bc89070bf459497f7096a231223cc1771351117689980dc88a30f7c1ed86c90a410bf617e856529d50f261ef83dd0791112643194e68867211437b440f86fe386a1f8d1450f0e1f544348e1b0dd6547a1aac85129650bf617e835507be0f743e6876310a2218c1f8935087e7028c0d143f18dc637021f7c37f07be0f743e687d510a2386c1f6c6f128c50d5617e83550752165c4fd85652a2a21a43c38ebb114e028c1f680e502650fb61d485ad2a2a21a43c3886b0fba071c0ad81a90e560ccc47289b486ab0d544fd86c10a8627c21e4d36703850d562b285a70b5a15bc2c6872b13ce26d41cd837d27ea229c0518de70ee61f540da88e502920ccc0d542fd85fa0d544fd85970d820d542b283c9079626d21e4c35513e20e6c2b283d907be0f6c1ee9035204e15ac3e7844f0f1220040e194fb09d10d5617e856506aa0c341e4839b06fe0f7c1ee856b0f121f743be81c31d76386caf1815b112e0ccc0a480a3034d0f2617e83c887af11c409e43c987be0f743dc885b22e64a444b443558aca0d541e483cb8e5616b21e4d29113510d5618b82ed0e56268a18bc5650b590c361ec83df0d5248cc6a6430586fe518c3728e1a860305240d142ab87be0f6c1ee876305550bf61ef83db0d920bee28d91b710ca5452176c3d907be0f7435494a50f9d0aae40382aa85c3166ca6d41eb873a092c1bd81ea85bb09341ac82d5050e4604023802485a70ec410682b512ce0da419992948537451489f829a85930f741ef876285571b2428d429fabee06ca14cc591267a4d440a4885b277e4daa14ad0132032109c80a409f80e6218204cc099013d0a3e1d8833f2ac90a361d58dbd2ad608341b486c32e020ad2140c39d06fe5fec1e086eb0de252bca8f426f82ea56640d080f701f604f2132c35104ca097c98581b684cf199c8d9422590c621a43ba8787036e0886abe96548417094c05c400f801e25b2104c00f0e35080e00785fa83e7003c40841ed801e25c20f4c00f1031079600786c683c7003c45a41e1801e2212043c00f010d00460078010830b003c0c241df801e1a720ecc00f051d074e00786548393003c30a41bf801e182209ec00f0c0904e600785d88237003c2eb410d801e137a082c00f081d03d6007881a81bb003c1864093801e0bb2012c00f0049020e981857f2c8100762ca96de802f0e9c8a8400f823607840ef800f020a0e3412c97c5002e36bc80888ff07921a1411f400f801e0074086872503910076007811b027a26cc00e80bb1c7e1df442e917309c500764d985c30baa077c4ab86b90d5640347f58f5b04d2005a007c00f01ea046c00e89ad1176020c199834312ee255c16893092eba269c4d0855701260a3444380a101ba077c08d81e1048204e480240dd83be046c0f08241053e26b406e8fe70273153c31e899481bb241c1c1825b0fa1024e4ab83830b8617540ef89b30d7245cc3558851201a3fac3e5825b002d020e4d681e103be08f43e480a7110e130c4ca401d801e03d408d81e103be020c11f87c9003a024c09c93da81272294438898909c500760ef828d053e1abc43c81bf039200743428f5881070df404183332831020e1a18333116e25544c4898f051a22040508914801f03d408d80930b96175406e86d70002020c14f800f0d962412007c37d003a003c1e195db0fad003e00e829f03a6003a00ec28d03be02ec0638cd70cc655cc449400f801e077c00e81d91e91074e0e4829f001e0074134826b03a63d640ecc0d90f920cccbef41d38d0a5f7c19996f283930a7c00781df003a40447f7801704d209ac7af90590cc60382041c1df0e5a020c8088fef002e09a413593ae8127024c4d6418b8d9a0002049c093134e151406e95a112ed024e2e585d52b3e024c4bb413d853e041414688870f920d0c4bb895705a20284199858f0266556c07289a729ee06f445d41218ac220ca07ac13d01ea0e74082812081eb041407a839d110e0ea41d388bb055624c209ec11b03ca0e7409e83a312ee0ea41d388bb2e5224c209ec395071a461a090c3a312ed046e09e88e9023621d414688fb073a062a08dc13d11d2048415588dd07320df40c588fb053e236408d824b05421f543eb87cb0eea077c09e8121053e046c7ef81b505c223820c5c13d11d204840ef818b11b2046c1508fdf121a1f5c13795da837b1664942413d820a04841d788ff04b2005c6d74121824204f4474829f020904f645581e106fa04f400b82bf11ba259c4b183b110d904f6455837d073607841e187d5228a44fc48088d711b904e61628016824323ec45581e303be048447a8139027a23a209cc39b031623641bf83b903c2) (ReplayFast.packedGroup 6 0x52444e887702ee5b5a1edc1ed07b612dc23c892d2dba25ea23cc1ed096e0f6c2418479126624944d4447983da120c1d183df07ba4e8c29f82fd0efa1d8c3eb837d078244e41998149253e11e40d245a987b624ca228c59301ba1c4217ec3df07ba15aa155d1850236475a0f6c2fd066607b41558451135d0bf60f682fd11ed11462d487d511c90bf60f68451131617544a686111142028417e88d711a10bf60f682ab135e05d41d9959503520bf44fa461183da0aac4d7837d073a0f7c1ee82c307861f343ea45d583da11444c582ab135e0df41d8820d12de175419d88d122fa5ca4338930c8bab08340f682ab135e0df42ea896688a307b415582c7135d0aae0f6845113160f741ef82ab1bd61844468445183da16a4428896f22e622bc50042ab8c2607b44fa82ab08a214fc2a3815b139e028c0d483410c290bb61ef83dd05d9184e0f6861311411856241898a8c2707b41ee83df0f9a1dccac2896f123e0e0c45881b713c202ec13383db1299184636587b92b75182607284ae8c0f0df40b18b208c0b0e6cbef45fb87325bf22f6c6e30e0917ae04d96ab011e00922f2c57709a2055c0e981d08bc30de4b3e45df8a8a27ea2eec54b119517662a285d88bb7028c09a45d98a9627a22ebc0af03464f3401e80248bab0cec4b745d3a68e170c0ec81ca8b8703ec2e145cbab3212942e1c0f7004914ee1da81d30395129607d958e892325fc8b942c98cda45ec27e93de852f01b4be8853a83db12442e1872903da129414b85d305922722248c4a5052e16b429f849105562722248c5ad0a7e0aac2e181ed094a0f7c1ee84b113ba1f3cbfb8801092227ea164c2c913f507b62e1829703da17541ef83dd05561d8c2a388630b9517560f6981d02b611420f6c4a513d212940f689a90ac20f2a2e9c5c3052e0f7c1ee82ab08a21d8c2a3815b10c660742e5d5151181170e25281ed052e265c4d48547055511461ef83dd101211422dbc5970b1e16aa2d4c3df0b5112962ad84a48b530f743e6454d8b2e4a12292d53f0a43129cb2a44a5879607b42cb83d9136a169c0f68297132e162c16489a2861b11bc04942eda722578a164c54d05d908962c787290b5107b6290830d05920e74252837d03da16341ef83dd24c216b429288cd0e4a27ec3e682250faa2144182871e89ef1634aac430d8b2e156ca8981ed859207b414b839d094a27742cb855b07b2279c18689d909ee12fc462430d8a9a0c32292c4b911390b2614b81ed137a0b2443185252a2616642cb88c113920e6ca7345258a7e0a5c2ad8525139108168a487752bc608149a8405f8b2e017a27bc1ed13b213dc1cd84a513ba165c2668de70faa546c4af45b1827a00941ff850089ef07b42b089d889db01248ac43ef8e4a364a18ac417083216ec004840483db0fbc18a81ec894b151c27b431587ba0f7c29087b910d20e7418a9291094912feacb81772576133423bc5350c524a621f7c59903da148441941ed8a420a5c1f785990b6e07b41ec85b083db0fbc0f684bf112e522c4a083db87be0f7427643d98b1e16e20f6c5b707b21c941f7852124c216dc1f785990a420a5c2b7830d07b614940f685c313f50f662908477052e0f621edc4bf114d0f661ec83db21f2442c201840100124f822dbc3ef0b6e166414b854d037a27548ad8d4d2a0625ea2dbc3ef0b32148414b89c30b6e225c930856f0a8e27a40f685c3a51a05dc9a285348b6f0a5c25f89c287df16dc2e188cb0a4253ac1f789f08b870a5c2e1854d1181170e29083148b6f16dc1ef83dd06fa1f343b988512f8e391c48b94ed28ee27c22dbc30d0a4216da2e0c6ad208d16e639285a88b6f53ac18a88d48b63275418689c28a4314842d8418b85f2062a2dac6d9000116c629f855b0b6216648ad86d90002149436589828b631494466457f88025e5c2fe87108a430f7c1ee87cd05921f543fe88631b8214fc1ec83df0a42139c37288e48a4314fc2b0855b0a4a27a2241c3df07ba529c721447982ee27221e4c8e308050d2e3ea951a862b0df41cd83df07ba1ee43e683c90fb61dcc0ad8e1b0ba606d217ec53f0a490a5e29082fd09061664750847907b60f741ce857f12a252ec33b886510ce21ac3e387410fba12bc072919b26c60ecc0ad89910d960ce4189831506960a5c1df457f890616643608ea10afe567c164886329765254496457f88f20e741ef83dd0892251485c89e885fb148417e88d508f20e7417e83df07ba1d8c3dc886310b6539c6a688cd2522232a290c1bd08f20e742c782fd005253ac466853f09ed120e2b2848305fa1484a7588d48a43159424182fd0afe14822c3c3fb2b4915fe2b285b908f21594241857f197a279a2bfd3ed0eea1f5c13c94c3132114961ce84f68a4321cc2dc88a68a1b1ab4416418b8db2062a27bc3df07b6138e364962929cd0a661fb82990d464a6cc02864b1ce2486226dc33922e1120e23c839d06fe0f7c1ee87cd0ec61f54428886307821c14372951e88931d8c224447988f2136c594848309c6229c2cc86c1112e0bb42a18deb1139138e23c84e30a7e0f2a271c4db0b3211e43608ea1303a056c59484e30e562572271c3df07ba138c176894109db529ca5d44e387be0f6c1ee84f689b70bf427188d509b611e2271c4790e520c5a23cc2fd117a11e40de89b488f3120c44482fd117a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2174a3147f98ff22fca407c2d1066e5d72353c6872986177c12a86d9010a000416187928d0f095435387c90d0d1a9e35387c9188e46341c693a7292a31c2404c6cb16a51fee1bf96831c351a9e2ef82550ff6202435382c509762f2a404c6a709762de41ce8c471d921c84a8f86712b5a1b2c6384807970e0b0c5d647fb8d4e0b0c25d8c0e8d4f12ec64745df8bbe1fec353919d06821b1a1a5d621228a0d2a353c7fb0bbe095464886a729861b1a3fdc5df0fc3095425d8cb48eaf0e0c0db45c18a961702376c0132131177e37685df0ead1ed63ad8f5e8eaf1bb412a87b50ff60dfc3f0839d0ef624341e1864b0faa1f5c8a2877522921d5cbe39173049a02ec8c08ae306ae5c0a3f0c7e106fe16641da81d1039e0e7408081d92c1e0f0c35187d70eea578c0a487ed0ac20ffc28247e1873a4fdc3f047fb8dda09544038afd2c421fec3c04807a986314ca4a88630ff7452439847b58dda09543fd96130faa451489f88070f6a5954a5d8ad2900f530c36c800129761e4a3fdcbf30dda02143fcc8d715f90216a61808518a51fc605d939e8fdf055c0d247ed8d561aa462047eb8c7617acadb473587321cd23f0d18b18751bb612a93db0f92311c376967b17951bb63e4838d0dd91f66b3a8be68533158c14c465195a61944428885b228a0f14b2a81171c7d1f3e3658ba28f9312ec12a47b9a29245cc57147b581d203ac56947a196e65bd45a3479b8d7640323c9c6cb1b191e3e3658c648ddb4e9c376478d871218423adc0c301822efa353cb1d073a1a9ca3547598b321b023abd62115851bfe37f91f48ea7051c012474f858a49f4b09464f8226421a0f6c64f10761d3a001c1ed00051b7e0f686de800f07b4003472f83da1cba3a7c1ed0ff51cce0f687328e9b0e64161960086370eb41c6824d06364d4a3a5c46b09311d2690b8bf28e7308e43484735872e2f9a398d17318511c6e338917c8ddb021463846c7810a31ca26fc4df0e091abe1d88c528d4f57ac3ea469d858a2cd2343cbcb2cf6311a32ad197103d19468b98bda8c871b2c578464186b2570a319d1a51b81189e0e482dc8c33540ca5a43df8fae09e212ac255142e0f7c54d8619165229f42c785990e4a189c52983b5298636049e492d314e1189e30c83df153653b45208255142e2ca43098a7c8c332a7430c8a7d07be2a6c12a8a17298611e4538461987be2a6c30c8255067a285a30cca9d1482095450b83df1536278c547858d1ab9185e33b917c8c270e741bd94bb057e44f2308d4b508a346e4c1143df88a20f7c3938a7d073a18442cf9823152a153c54384b3151e198c96f8a63059b02ec1664611904a1f74a8d8a6288a3184c3088a9c87bf0f7c54e84511a7e184e2598a8e87bf184c53e83df151e3b043eb828087bf184c53e83df241a0a02309c45104aa5b9450b445188a229f4520839d0c262a3c6ec8e470ee61dd489f881f2a3e1bac2cf461388a229f41ce8a410c262a743318a63069644fc39086710d19185641287dd2a35114652084510c265fdc54e445188a22902309c9e3151e18461ef881f229245cc53145fd8faa207442883c107db0fb42cf45d987360afcbd7921686bf1a8c989425584aa235c529430b8752451489f830b0f9507d636587d880ab07d4a3d805484ab0d7c12a447986fe50721afc3a906be29f45318a2d0696451489f89010e3e08343658a7088a32a3c06f942886bf17641d6889b07165a445208a63057a4514b1b82ebacae11e4b2a42bd8ee62144a8494d084ab298c1d4889b07060bac54d85fd14fa0f0c3ea87d7228a44fc3ba96572caa1c7c390967f00ba183c54a835f153a0ea489f87210ce253b43928a412ece2a3c331871704aa1a1c1ab835b08a2188415e435f83da0e0c1e187d70eea583c4868e3f2bc61904056873906bd17f61758a9b0bbf1cac80842eb94c60e0c1d482eb14fa0f0c3ea85dda28a44fcb2a84a70e410bae53182eb0bb3597c54e40858db20212175c3a90bb229f4461960f064a0bac25396968bb35a4452089e3151e45cc8dc83de8bab0ea4bef8d892f8d11e60f686ab00ba45cc99e885b026e053c1e281691c7e4d843b643dfb046167c54a853f0a9e0a6454343dd8b2207841ff936a87b702ecbef42fd8ee6214475842ed8bfa10020f6c3df07ba1d8c43187810a4a11e4176859307b607b41ef83dd274614fc17e877d0ec6218c2ea8deb1166153ca4a97f1118222e40a4930f06824a7c46284c110e5175623c81ed07be0f743b1881f274614fc17e877d10c65fcc2a79495119a12cc4ee89c91306456c4b4838312e90bb623c83db03da0f7c1ee8763103e4e8c29f87b910b60bf43be85d50bb237ac2ef838b05da38fc9a8870728ee052405d86a30c965f3c84497f313b9176623c81ed07be0f743dc885b05fa1df49d188d50a9e0e2c1768e3f26a251dc46081490d46435c46245d587be0f743b185a98f02218c292447987b607b41ef83dd0ec64e8c3c088630bb237ac29285dc87b70f6c23c83df07ba1d8c3c088630a4a22f2241c53f03490f6e0f683df07ba4e8c29f82fd0efa1d8c3eb83db02ea120c4d588bf0b51120e0f684790976222223cc1ed07be0f743b193a30fae218c1be839d2a3e1bac1e043db83da0f7c1ee8763274614fc17e877d0fae0f6c25d84b71112220c447837d073a0f0489c84830666) (q (ReplayFast.packedGroup 6 0x192c709462785ae086c31349178d5a2c62487c13d035524362b692c6920f5bc40fd490586d2051c1b644d389a634ca481c5bf233d23fe145868b04a260ea47dc10b1dc123e6369832c91ef134c36b48f58c524c02474d1f326be1c62471c043007e14022efc5930bbe1c6432480dc91c31b4404946a189a61a8246ed26d0a6923668eb947f065901160c180448d431b4435048d58d060912468c36d03c523363658c1882333e6480681191e09232e8b98b1880af46cc02b8286918b5a6c14548c180865f7245fd40f0a6522f603880670489010612695f101520104abc44e59f6e411c2729026917706bc8ef48b98d1e00cc33e465b85b2196a45bca6714ae2a6450d88552cfd22d631d972288a31144a59489d87162272452c10b0c5d2276431920710d122266288c4f07d63132443c56f1d6d218630e93008cd72184335484b86fe1f9241dc6290c3a119a410c4cd0a6601dc95c4615873a5e54bef4521a92a31ba043c0870976148452d85550c2a29ea30bc4b314f118562598a790e5e046c5404555916a59fa290c83b0c2a021c25d861710761554259859f1042212c08d85209097286c549833b0736199c1ed92de904312cc39789891425155604386170aaa212c2c98391035a19940bb8820909720ec30b84bb010e155426684b32df62a4c33385912c864b7c0aa80cf25ba104c2d8483b8976185c043883b14ce046c3bf483b8e5e1dfe2598a5e8c2f12ec45286170efe207c41287750fba59fc444477f8c2e12ec452883b0966167c425853f0cd60e6c1bc833b2fbe2c8405d815b0efd185e25d88a510761854c1183790676227430b8a50907720ec44348a589760df453086113046299c40e881f072244fc3ba97c7017652ec45248b58eea207cc1148b38eea221e3eb951a905f0b0cab7477f8cda16548bd959d284e126424b80f50efd208644e88210e311cbeb1c895b2c85021e25d8087096e29da043c4bb04b2229c04388ab07365ab41cd87d50fae45143ba9137038a5f1c89c805d015a053c0a5872e810f12ec04384b7105d021e3eb87752f8e44e405d8149096612dc54188870cce125c84481770aae0b84ba097cf08de021a446c54f0b3d1cbe25984b7019222343978754915712dc50848a7896e2972452c819148d22868b98b0a913b0e441da869b0ba2206402b80e291370544485489798f259fc611447782ee166c23b928c80b7093402d48938a9e29da447c63b0d15222e06b96ef12e521d602191f290771dd48a4883b10ea2a64b3f8a66911329ec53088771429221e542967f14b911065428a5d2dea2a2a21ac4350882109c47c4441a06e110477e4435a04a40a421a8efa910b134c32d4883808601340d1469383521a4c0d2488194162854b7a8a1a90f3263402182948c5f18bc067802490ef0e6cb564875a496518a439c4b3152521c65f0833717a506260c48183004921b69408c2d0d52309a290ca5f14260de419d83f10a4245f2430c54b11ae2942425c54b151921161ce881d270e2092420d173141520f62598a8c90772a0441bd17314b520d62b793e2906328545078d4d143519ae2a58a148cb719ac32d80928c5f18bc012482f94ee546c52e482d8da61b4467044eb8d5213aa411c39d074e5faa410c6fd0b361334ba082e10d66162431486d701ba581423992649037433478a842921a918be1b69358882b475ca2691a2842f105410b862e8ff305ec3fc48198cca460240bc38529d1204e0bd853500da068a3d9c2d50f65074699b92a28303166c1da81d1039e06040e9481182f6537a403cd5f0cca1c9c91d8363291259b2219c6cb08651fe60b880248fc3104c23047c9acea29223dcc6ad0f435254365833729591e3e03980248edf1b2c93494948eb71d341a590f5010a0d2c99085930e9a34fc12a84c118ca30ec4078ca68e9b0214393834a8097012c0fe4731a4ba58821a5c08506961cc43a6858f29da198c392871104aa16b42d58579273e124cbe992b321323b823a6c085037a0d2a398c34b04aa0214a76875b01be1c947af46c7843246121a5c7c9191e021412a8c470d8e1cc41a58b1a8e63311c3988c0f0d362f2c19d87e28e63311c1bc874c8d8f1f246478255195a4fb43ba87d72a36311a1ebd2df2606020cbe983d68d3745ec2e885ff0722198c8c08047049a06b41da93e70f6635ec34d81bf0d0f24a404942718f4a0de41cc824b04e25cba334c1690cb31dbc0034651873a1dea2efc6690cb2024a042c255010a177c5bd83450976467465a45df810a177c12a8c91058a0b0c5e68c1116f6194436394c307620834a4c8b1c84f3598413c46518fc202162ef82550d0e0214328919d068a0d0446f83048d3b0d148ce46518ca21a7439894c3068608343c7837f058a2b0c4b3833b17291e3e5d68afd2b0a5a4c3b947318db200043e782c50d5f1b2c62946a7876254ba34ecb2f058a2d6a328c69d100d02163438085071a4e9c36c872b29120c164048000810b02143288255073a1abc3538ebb0f0245148a487d506091abe3dc87d72a362b8a328c6870b3219441da81cf136204040ec8d792986021400086af0cce544cb7785610f411abe1ce825510221e3a042c651049a021457e86af10a21cc2357d13f2e0652543574085810a1a1a353c6571b81194612a85df0d4e1fe4161865090234fb44eb877d0dca) (ReplayFast.packedGroup 6 0x11fc2748ba5066a0b441bc8399053a1f544cb8852931b2e9419a82d106f20a743dd89c292fb19dca5147f5827a068a274c33b0227044c220447f88fe27145cb447f873226344be8ac52b3e56645e580e50cee11fc5e389ef166111fe2368151099255b43b187730ffa218c3fa948d0e4612bc23f851109d125f648d897c93e30eccae14271857e0df43ba8271037127be050834304dd04ee89f87cb1b821b1409d43df857e0de419d83de93d7102c233498d857e0e644c64017802e56624f4cc3d2cfe32a2498c24d12610f7ebb28b7883b70df40ed81dd130e1cdc1ef49e787065b124f2c383291a1ab4b3749e1851604ac1b4824f1a420c9a4eecc8f13b35234a778942926326ac4db83b501fe05b40b98931020a520a178c33505e1273e10696ab0bd20d0c4e749d5811200924e7c0fd01f232e401249c98ea246c4a4649578722255a3a8c1510ea1270e5e38ba50ea31ab43a849bd86865aca4dccad518162f744dac33b2cfe45bcbd449b3818e2eba303c3390c0d26c670d83c107322b52286c4c90a8614324d7c1db03ba1f2a4d6c3372e6926a623686771351268e4d1813493531b24a5449a78a2e12ba4d1d7e3015e043a4d0c46d07521122275c4c909d5267e86894e68c13103433b851f0a36056c2b4860926c5267612582bf2b21266e9679210933302ec0524997a976499c4cac6cb066e25dc16894ca9323162c281401987361b2c19c94bf2a3e0394432886b056e1f1c3ee81ff00320c4246dc38b11b50a6e1ce87730eea0a6c9ab40ef873a5f7c06280bf11ca242c3ea9145227e56cc077496f92de105a00fce470ee60e7400f8dd8931f04e48df4449899211224c6c33b1bc5262e0b387d485c7092c17141eb857e0cd416881ea93075924a8d497fabfe539a4bec399067627dca8d97df12161f5406280bf228a44fc077497b8ee622c24bbc3830fa103beb2b96551b8204dc07786cb0cd109e6365827892eb00048bc90470dce413a4b9c3912cda1c624b8d1dd25325e024b7c76b0c491ece12683b10f6525b6be18ecf166d189631291d7056d25a6234861f08c1258e35d90548dbf04dc36f495f82b6017a4aec6cd1091256e12980248ef3094c3bc4957850e5a3c38c48d391a65cba4a8d5b3154524c607f9635135524b6347868b0cca1cb2490c6d901010c6e4d58ea10af603fc1da81ad2dca4d4c73191cd0636248403a867b25d524ae36497ec84cb0e742f6837f272e0c2c13294d08bdb1f5415e82a085030dfc1ce97fb050217f43eb913f229217b4a8f492386f60de45c8427d81ca09f2175d17310a24514175491f8712186248ed56b14410a3619f828c91f304143e440a5814a04d247bc67b2c7523a60638a0691bb03e407e8024917b083499c8d568647014c19142fd87160bf245bd70329c91de60988133007a038229ec727071e48ec332932305160a1cb3585ff0a7a23da171c3890c9a391c06387730ef257643e587a705c5223e1d3975891170d8c6af4267a3ae5eea04bc09702690856195832d06d20b5416b82150426072413344cb91ba14ca003c4cb000d161e2c985868c2f12ec30b4881809a23a23b7c3a30edd181e1d08606807300e4982484192a251ca40cc661111d062e285818a8f930e4440c475b80ae1d6a14bc44f052d17a61268d5687eb17a41fa476986fa248a335c39b164116ce01b8768802f039400b45838722199438c453da5861af2239c4b3096e31da220c37b12f9099e082828a84af11cc12b40d7976206da043cdef08c9015e043858329ba021c2c183ad049a12ec1c68deb00ae099c33380cf29e60a1cb2d868301ae0d041918e63213222f4a4c8a048647093449840d79bd6099c12683ad2cb61a0c06b80cf0ff20e34333828729e60c8c91f9099056257c449981fb287a16fc486853c86471a0c33d826701ae033c3fc838d049a199c14394f30e4e0eb473189fd125a07eca1e87c90a1216fc486837508c6465495d85b30881015e04385831bd61c9c1d6824d09760e343358841068205f437f88f9039246cca798057050e02ec1ba8e631aae5cfc191943d110213342ab93e491032204b8187731c7e21ca420c0870b0619ac6f583ad049a0e34420923f2e9e2cac1ba82db0b7e171caa6824d1256482a420c0870b0619ac1d6824d071a49ac340891f23660a1c023954d0f935d34b19466b804e24748334583810e0e349d384bb010e160c9918deb0cd6155c3e486672c720fdc981888b121a561c23887f926024aea3e4cb3b10e6210446b87c89083235c523466b8cd65e0c46b88aa8d13029c31e89328cd7167c40f91491082235c52b9173148d160e25d8087071a22dc33583d306c65c441c687852476509c33285831a7e1a24bb997b48cd712ec0438deb0cd51a2633e8688916f021c25d8deb0e4e19ae44083a9116e19ac39e91ff0cee291a420c84114352556702911e92a333a499a831d0a7125360218408928f1b44b864945acfe282a4a0d1e71baa0a1a49bc6672d9d23de1c686652bde08dc143471391ee14e22c1d1bf0e26164cace453d849a465416d853d0b060dd2499c345048914f629e85370aba1052498c2190c4e20ac1ba492d849a468410781bf05b218ba495c1fb0d020a1a47cc21b11f12486126838d24d6398c3408229050d015e126838d00ad247e1d6824d071a0dd434094f2923b))) (q (ReplayFast.packedGroup 6 0x844107815b0aae046c67544e989d201a44cbc98317d1149e4c18a2680d3012c034817513de12943198a170547164c500406980d20a8c5fa852716b91c66bf180e1027a4f42363c0f92b45149e0508343041a56dc11e863b03fa011c09a40698546012c1c085930676149c331806915660cec1c088e505e619ac8be87d50d86056c33891450c66595433480e50d8e2cf2034c663073a164c1a184f915aa239433587d502b601a431982130cd1149e19d82a3132e001c4d88b6e89f302841a1820d2d5656dc11e86690c7600240fe42a380960e9c148852706762d7457f84f90676092c17c8c85054652ea293c04b074e0a440898aff0a4e2d7427cc6630b260d0cbb09573015e079427c87191a4223161ac8cc88c670b540aa94f08a4f092c17c8c8516ba19dc15187230d92323c0be855710050a8e236867701e6218c43388690ec61ebc3a08787054e12bcbf784b10a2e149a025c04b0e4e0e3c1ea97f71abe52849d3948906660e545a482a3180e2fa460580c705a70b444f242a384960e045aa82d10f961eec4f38b748097012cb5d82d31856307c1518bdd0d9627f4179d66111c90a8e6158c1f072e0decb5d824b057e110415187d485a7012cb5d83810c660b4c6458c550d5a054416882f30e661eec6479595124a0e545fa824b0f9518ce1c0804b2d760b4c6458aff18aa1ab40a882d10d9618cc17942d3809609c6a8d89830fae5be4636404b809630ac6218271136e56645ee80e5133909c61bd8ae511ae2f741388c4716920ec40508343041a56dc16989470c7606fa138c39b0d92150c6b894bf02b603944de8b48809709c402589b72b3e2fd46058c0f11670e743c5404b84e222cc2ca8663118a322c5fa83df191e05f40258b5c918b0cec462889b162d231647289b90faa1f5c37b87752cfe2dd2459c9971166322c64286ad291e05443bb8801134a2d747ce8c7c9167001c6548457916659fa1efc9d91286132405d87fd0e961f32138c2712b3205d48ad959f118a198c9cf890d017604a46f7845707be277222bc3431006091c22b8566918b231464589b31909231600382bf130a32b2138c8c50bb20cec22087d704e202ecab98ab293bb277464549b3936627724facbf513ea301a513cc55000e319a50bcb5d000e2dba4cbcbf5132e301a4c5c38113161102500c6630cd127ee1c087bd2a7a1cda4e1c2bf16791bde1d486f6936308344d846f7a28a44fcb2a965701ca056cac094230ded26c61ce837d12ce2b146ec8b108cd30784334417f876612940e5817f0261255e5cb89f71795241e5fa88c591ae2bfa45ecb4905a22d52423c0a30ac606aa413c88f10c5200e050915c89f302841a181a909f206820bfc17f03c11efe2b1929a8f5709743e542a38cee44fc3d582a30f951d162b183f72b351cce4a1950713cd19a624b849907fe11c4012414d829a19a237dc33b16911bde1d888bc8a3b209ca5d430b95ca08545a442f7800a235c5ee42ef8a3a4824bb441dd81464cca077c4772b2d025e20584ae800b0014b5d800707221994077809705dd076e3de81db0e6d025e2c985832d760de41c8866505ee025c4b9836906c6093c2e980d12a49025e35180a1012e02ec06880cb03b20c2caee951f10c621943ba873f03b90bde1bc8af315aa059c3ea89b085df5aec37d82ef0dee56541b1828b118a0a1c06889070d150bbe37d83790dee05dcacb959501f60d841b18d6d0516078c0f380bb2a9e05240dc87770f7e0bbc17b82d10d5a31b237dc37915e62b5458b81670f761d4237bd1f706f25774a8f886310ca21ac3ba87bd0f8e1f7439983bf18da2654605430b8aae0b8447a974083bb06e437b81492e41076e1248956812f0a2c04b836906c6093c2e940efa3ee0de41c8866503765f7c4d880bb0faa0a2c124830b03b603bc5f44005800e077400286fb2b3e2aca399c1510d5a5234a5c82f68df70e443328ab3094a456c0ba9599076615b407b85832cda0da414e959d0d8b0824a9285d287d71b24a5695b2853b4b641118330800b02841a1821515aa0cec17c829d02fa00142ab81a8800b142c1bc8b1702a21ab40d481a10a7e15749018b0907d642547eb84ef000a200c3ff876d0efa1d1442391e5291a0bdca1986fa853b0e7458d86c50d9256cc2c988650b061cfc35186f70a7e151c0d481ab161205e414e42158722456c10a856d0b051b1658d878b162d08561d9959f02ea0d0c4f782152b3a4b620eec2f906f20e4433281bb07360cecbef89b1121619ac05d80bf018a1f540a5828b228a0924b2a87cb00ba0774399876d13ee05a214ecd1d2b35001e003829d0d8a2e5c14e80070d8a27ec4e192af1fc627fe36c95dd000127f657280ff2ec22d224fdc0c70bab175460f46c5ad761b145d282d100322b147f189ab0fd22f2a00cc37929f2006415789668d8b5aec4e1414f8f8a1f1c39b886504921c8c3388964800f0a740038b97136e007c5724007936e0df41ce89c512362b144fb951b067619ac3ea890b2fbe451489f846d029e052c0a880bf2caa37043e6805d0d8a001a4e2c33b1385012e0508343041a56dc0d0823d0c76012a14ec29d138927d65c48be9073a0ce46ec49f3804a04f42c349c5932e2f724e1c39d1bb1265e1ce8b8908ff0cec6ec429d853a2e5c23f829d183e0ce41cc82bf1bc5214e236956c853b) (q (ReplayFast.packedGroup 6 0x267ca5a94d126a2297c530864b0d46178c45349e193c20ebc6af89e11bd624ac04249e1842a564c5c649dd92561d6a4e4d589173126f6adf9374937301c4ac748a78976229a4d9c7d3111926c62a297a4934b03949ff46af8d921aba4cec1e1026926362648541126b24d428d498b8fd21d6a445c5412b11178e2c8930307ee36a496f41ed8bc607b210ac2151116255e2598bd691170854445887b17b5222e10a828117be567c2748bd107c22f6210ac88b12ae262cb0a82bf12fa0df42598677168645f410a83391831262e14084b3187d25f62598b9092af0e644b989570c262e5433b854523fd255e4b9828112ae5654274959f06ae5874b5c80010c261b2c5c5492b8a8a24aa4b9c0d52ae61d1a1eec0fb01ee4d1c09e83dd0b85255e3098b98924b035433397bd0509243e36c87930001241689f85ec9117222c47cc4bb148d228e1408bde911712eca5d88690fa6184cbf9875b146921ee43d97f2900f0d2c45183b90a8a0d2a3f4d7f32db620723f0c51920811f163678e43290235623d9ce4314dd1d1e06a86670e8e0a1213bc38103720b9c13b4753841a0284a44954d06b61d4a3d1c557121d1d4e1a283ad11aa0ad224ec2d1073e5cbc24e46c5874a538a2ffc5ed1d2e5b54bef45b18b2216c22efc1e50c6607822eac5571da914f604a81990ea513e69448d9487fb05bcb74430d892e42241fe830c861709d478c42f788c65f349c9429d86b24df213ac4370886111478d4271ae2e4392003c1d7064d00160038005050a19949ef804f01aa45ec2ff957303f509461b1836906860c9a002c0070722201c002421781765f82100c0890aba1f820a7c1b9029206940d080a30acd00160038665000a1f2405d800f2d7624c40a785932fc230ac62a8aff0d960e0c1d182d1042e37020a7c007000a24c400787c9017609d40a78ae515e6272458b414f84e21752007c00f01fa23e410187b2800b053c5ae80070cca053c00282cb049e0d8c1b4820107220bdc27c93470ba609440048104800b053c5ae8007061613e40a782010cca0e4412880bb000a2d22128c28b06c656544ff4201829e001c332829d05960da41b1824f04a2080425286c484130824a924251853a001c332814f059609442c9858301ba0bdc5fa8c8508da03cc33b94bb10ce12c43a08c7d095e028c2b1863513d50a760a78007053a13e4185c2f7029e2d7214ec665072205d48ad959f094a15b42c1959d2cda0da41b1829c85ef053c17b8b6e85c352ec1c182d1042d0b4e36c93010aae18a41704005800a319c4e48ca8842f076c431414f800e085c06880bb06165aec41189ff029e13e4aca959706c2170c9a397df04e9053e003821701a2032c18586650722053c3c087870eea21a4169859306be160c3e2953f0d86577433887f92576155c34585790a72187c06e82510bbd085e003866507220a2c1b1830b13fe085caca84f995fe13e45884217800e19941c8828b049e094414481ef03e20c2c0a787810f0e1dd443482d306be024c31b87c52a7e1b0caee86710ff2085c266813d12090c2e003853d0a4e0854100814f0f021e1c3ba886905a65114185414facaa1e8c0a7452782f2149a185c343065a18cc18547c59b8221a43c387a32c4a2fd23d1c2f7242e301a29ec343000e0854050866507220a2c1b1824f02560fe44f0432181260c84baa42d385a60bdc4f4452782de041227cc00515c90d7e2c986b30b050c2e10981048403080457f42d3991659fc61542cb8b2625ca155c72707aa222c29e427598aa322cb5d82d3185508461fb93de84030ee40038b11000a0c2a0a7c0f317e901a605d9572809713242a1851a80330e04125897c800f0064003872729122cc2003c019172e2ebc003804b00d20d7c5984069873a2f1c356815110be2f2cacf8925131a2e22025c019000e2e5c5d7833b06f22b144c1951b12ae0bcc8be8ba50faa1f5c0be86c30ce245143ba96552cfe03945e385570a72235c1558b88800f2ebc0038bc080330064025872729122d22025c04b003201a40a78ae506be2d220a7c0191856053cb5d970e829f00640258c2b00d2235c5ee8663070e164c27c86fb0cd6259c0ad82190c660a8a034cc2b000e30f200cc04b0b2600641dc8727071e0f54bfb8d5f2942551c9d3948906660e545aa864b02222cf436582d10702092c44787cb10c61f145b787a30622031c13a820105961c8a00cc0692d7600641088c5505a20e041d186cb0b0a2fd44d5815b029e0c4a108c01900d25aec025821106be13a429389ab02b62d5445e969f16f1149e5aa898b167913a62ab84cd023603ba1afc66301425d84ab980f701f6034c09e82a303b24d1c0d181a106b20d849e4961d09ea2432108ca27000e0b444c589f51fc626ac3f48cac803301a4b5d804b00322bfc62a83a105a20844365858517ea1c7cba28865191e1f1c2ab831316ba056c05095731cee068c066813c842301a400c8c5505a22bfc1088c8518aa5aec36583a11c8e1dcc8a2913f0f86591a108c01900d22bfc5fa8c5507421b2c44788632b61006602580690a4e13a4b5d8211156600645aa42118cc649041c0899d04222bcc16886cb0fa21c7c12f886320ae1ef44fd86d91d1605242ab84cd06bd084647282110fa9267692083bf0faa44fc108942d15e5084689f914505e6240433586c32bba) (ReplayFast.packedGroup 6 0x209c3d9473395862962324d59f0695186619b895c8b9731cc2c28bcc85ab05d440181a92b86025416a85ca886719240a7859d2fee186460684332cea2f9230cd7f71bd619240a783830b3a10cc30c85410e651866608861917cd1cce0a884c91586549c5f544338c9237ac1d7915b068205d49d3856d0af20d64ae180a1100655cc2b380d30c7a5d4c123403193d200c217acbab19120064628426185a20cdc3994069829e0e0c331806922b6567c25281750aee4e7c48680bb03c20fa416a814702925e1c0dc87730eee44fc40094bb17e25af45f940698cc6053c1c1859504c20bd4aca83572c3a1a8c0348b9b14820cdc0b3843280d30e0ca5d88630eea223c03484b718990bd617a8b9b175a2b0c5d542f5a976218c3ba888f18a627a4a4684c901761d2c3b14261829e0e0c5f08b8117e20b440a88ac317e656541ab961d0d4621c417a89e504c225da4f4cbab111e3142324c7e7135603fc0b9816d03c204aa1b8c3710c9127560e789d513d12b265538619155d2b0e3658e432902263254ed0d129292a6e4cd88a301fa0784a9280248f8b058c3e24a9590a2216c8a283c515291b7e3ea87d70eea1b7a54ac1c30dbf45140e289af0dbd2a3e648816318ad2a1e1be83f08cd30f445d642158736391c3348dd88277167c943976d0fca5e2c40e881f00ba44fc3ba97e704ba548409d40bd8a960e6c1c3859f2eda47fcbc5881d103e211402e877513be085405e45dd87361772542c38b0eea4524a4981b4937f475c4df4927a52e52fc4938dc084cf3704b2b89010d86099a53ec6df2cad214e2a5885294e3030c0608abe94c7608c5774a538e4e4e3a525c55d264e118a3f3c9ab02e605b44db80ff076a0254050895a87eb03fc0994039826e0fd43f38038949324841a54a418a962eaa516d1ab26ed289e0408084942f0ea4bc5499b84a603e423880cd017120264cd8808940309a47f349fd93360212249c5912ffe601424989fb899e04324b6d673103d24eebe1896d1d9e24ec75749f5885e44024f5c56f29fd27a60e581cf24f24e7a4ead39f009224324d2d7e71c7e2f224cdc50b1241256e4ad9632843b19ec10e4957870e06d2389c7130a69249eaff86de91f318f423348a3826604c404481e090a7153c5da47f78dbe070a3b2c4c311551d5604a89d483e707cc0d4472f8976286a265c4bb140d0fb68e284ca84270e2c1a6978b0b3e1fdc36f4211874a057e1a6978b0b3e207c3ba838b08a2277c36f41538cce08420a6c4b718fd03c646b800281db0d8c1ab94c70eb5032633e861b0d2102b604a80248063218ca5d4003829e2b2447c800307da0e349d38bd12b421b2c2a794bf134a2f52001cbd311462f4c0a78ac907360fb412c88f90222249c1be80ed0a8a5fccbb6978b103a207c0af8775036e06d4056803100061d543b280c910a6054a076cbd307da23e40a78ac9124e2f6c0768bd904f22f440be89570c660e443a394c70546084c12840ed86fa0e6c2a598232eda1f94bc5881f01e203b419c8775029a06da1f6c14f15922dfc1c383ed17be278c3088bd717b21cbc1e88bda8e5f16443978557099a2f5446d854f24550fb61f68bd32fee255a1f6cb7f070e053c56489270736266c1f68bde9337053c564839b0fd22dfc0a78ac9124e2f6c4cd8bd912ae046c25b8bd493370e6c2a598232eda252cbc5881f00ba0ce43ba80bc8bfb0f443ad43ed8bfa18448a29137038a1b7c3ba877d0fae207c42e83ed081d1b7e02e86df036919a63b986eb2c350f46a8b881d2fe502f61c397e7017a05360da803102990856255956c83af12ec525414f829e0f440eb897312ad075e0a7821507a22f4c1d784b317ae24d425b8bd5014604cc09a80f701a607840ec81cf0ada15e4ba9866917a20d04b5082d52cba075a334c14f042a2f4c6f58bdb2d6e2f7c5bf84b317ae12dc5ea83891c8618644318bd92292158c26f4641868205d49d396a113de0d640eb43d1829e08545e983d1071a37ac2f1d3a7121d0f4610a814f17a637ac5ed8a470cba2dfa169c5c72ced0b3e1c796ea829f0f4410a814f12e6131cafc84b31685053e1e882d3029e5adc6f5893512fa0e9c12583870bc652ec431886510d21cdc8db87d3059e1b24446898d096630e461793470146158c09981352b3601242e145e39892266c61d414f829e0b4a2e9c641274d053eb5b94bb10c621a43ba91490fa6053c5cc838b29a21c14a5a888d0c961a8c5c985e3171d053e1e88deb2d6e24d4a5d88690fa6218c8a48775074e167412583870e6e0b3c4f5814f070e0e9ca5d886304961cdc1678865236e1b244c68668829f37ac1d783452ec255cc07b80bb01a6174c0ec814e8cd327a43258669168927ae624888d29a21c14619864b0d46178c3f646698b224d1c3344935811203ec09942d387a208545c6838705a6131e2598c2485a70e9c33b872110c621944348775236e1cfc3e9888d1846028c0348c290a8a1b244c68c27126a0fdc2b184c72b36118423497ff02e6129403c86310d460b4c60a91a9211d01a605181772b3e15740d181a902920d1c03481b893d352ec43191490e0e2d2a1e8c4bb042a296c1e895f91441278646f808087a3278410a8a5b1bd6095451a83a70d9256cc4318775229227a453397f70e4e0e3c52f80df07a2031c46f8f8493d328d41c38deb04aa)))) (q (q (ReplayFast.packedGroup 6 0x6407180171bd6037c12a874d0f69005e25d80e3002e0064056834b02122ec42cd817725761b0c4398617073a547c431913f096628f452f96832dce17fa084c017003202b41a582f501c7038c05683af003237ac3a691c30109038e00b80ad00320d2cacb80e30aae13342cd81770a6a164423b807302120fdc92c40e38aae13342cd81770a6a0ed4071847700e6040413742f58b3605dc95d8557099a14d40d686fd0b2614a417a96050c6611dc03980b713e50bd62cd8177257606b42ab84cd0a6a164c37e85290c521b5c2e68475016e565a13bc2d1066a5a7a00cc277003212ec056828d896628f200cc65d015a09dc00b828d0966297c00c8175068212dc54185630352029c5144019803229b4b2f861915250a3613b8483015a297c53c895d14da12dc3098a83149e3e74514401994da00645274277897602b413b8a3505ea5fdc522861922e628dc4288175227e2874ad9828d14650bd60568a3505ab27dc51c4277815a005c2c8849b075e5fdc17a82d50a8a1b2430c91730d562124428885710b2216c89f873f0f4e0f14a7395b30dea0d44318849d02ea456c31989d50af2192c13b80bb092a48641ff853b096e293224eca231dae13e216ac50b015a005c0a785450d92229c1fb856307ae0b5432f86b924ee171c893868521b50bd61d7859114ce12740ba915b068215dc2bc84b705ea2a2a24ec545093a29d4721833710ca12dc39f8a8b2a321a8c16a449d94ea006452b42f58ac648640d482f51379126e056849b10f6127227cc4b714d5127652d84911501126e00b85910a16198c2a2859f103e1dd4bf380bb1242456c2bc849b1bde335a1ebc56307ad0bd60d488e303150b562b183f70b22435c2f284fe84df04f4b20418b8a7605540d2416d87320bd207bc3370d9a1272056c01707e605b40c582d509f203dc137814f015a31945d187d9074e0b8a137c9b70966319207bc4f905aa062c0b6801707e61524acc84a502ea03dc1ce8633027a009404a826f03460ccc29f884a8a9331944f18ba289f30fd40a7849103150b560c582d52cea053a16ac4f9031605b400b83f31356056c2a482d51729152616a8a9d187513e60c583f50c32053a0c5c16d002e0fcc0c584f90a921614056c0ad0eed161663996b718a515260b6801707e613e40c5837d0a925664252817501ee0e74319813d004a025413781a3066614fc3f2454998ca30744e28ba289f3062c0b6801710f613e4acc84a502ea02b407b8633027a009404a81a30ac611ca27cc4b30f66313a056d599094a05d41a080f70c6602b41374483a8e25fca0c5c16d002e0fcc0c582c70906053c2598bbf0b0a3012241c9ab02b60b5462496b718510fceacb80fb01ee04f40bb855707e610ca16ac33705a21dba0b6c01700a2053c0b9816d05aa120c0ea87d88907005c0b982d502da01440a7890f07bb4634ad942f5857e253a0c8c3350bfd05ce2c8915b2b3212940ba89ef0af203dc2ef863309f2009409e80952e3105b600b8051029e05b40b981910b960b562cd81770aae133429a928d086623d4b1c4191802e01440b68173029e142c36c8191096e318449a80a30e8906461d382d10d9e390c431886510d25cbc3e387d3132a22342a290bb0ac62eea0b9c14f17d60cdc365949510ca21a439f87d3111a300405183f70ac611a41ee86310df230420b6c01700a2053c0b696b709d205cc0c88c530b0a2eb20c8c9830c262e8a0b9c01709d21b64b5b81730d5e00020b9c01700a20bd20b6c01700a213a448740518b223a844d580ff0fce266c16a857902e605b40ec819103c20ffc02894831b290f76aca959706c20f72219c4cd01dd0b5675089ab133615dc0b9816d0b61005e25d84331bd6005c0bb82d5147e298453d839d2a365abc19d87d515323764bef894b227e2a3405d853f2a3e048e2ca86630d86048a219c4bb0a92053c21982d5002e294412a8a3f14f61d2c0ba83412b325c6c005867702b2120c9104549897610cc16a801704aa298453d84912cbe2a62219c0170772201a16ac01705aa15540a783b50e6615242e9817500621b0c402843301092016c06880513191cce6f584bb14b5174e25d873304a915261a58a5b11162e32219c74d071e1e1216ac2d508ae053a16ac01705aa05d422b84bb05fe152452e8f9d14410bfe47e884f06661b0c48e42d588ae0e741be82d50ef650745c542d586fa507452c42a1873a0df440e881f104a44fc3ba87dd2a3e06dc47282a105fe1eaa034c3432ad500c61a08910802f0fd40a78383006205d41d98017068201a429f859f103e1dd40da8149034202842e9406987660b5200bc0312b3e0fd44478017178a30243098c88802f0bd45f88bab0966092c33b94bb1902005c89f8069057a323217ac9f7029d00c61fa814f111e00c46f582f518d62f142c28c0885eb223c1fa803107720bd4259882685eb223c1fa8031125610ca018c14f05ea27a40188bf093d3053c438833513d121c6aca839506c205dcacb890b1296052429f954f10e2068a17ac14f15860bd45f84ac3958631ac5e281eb18112b0e4ae89e99742184c5f2495d9c8644ec2f0488f87ea15540a74871812a170a30cc5450c31209e6408bbd18720fd460184b70032325463180a3068205d40d08d2f02691eceb5b8c6887eb1f9c1fa4777ab3e12cc641474b94de) (q (ReplayFast.packedGroup 6 0x1c1a24acc27150a30b223ac0e50b2a198c1d49655297e0d343c087870d8614fcbba978714821dd443497e72a7e02ec3388499092e1a2c22687b08363042400b85cb028606c45808299092906c622e849483232b6c57d96f51601058e0d481a10ac6056207bc16301ed04260d88191017a03941cd81c5228a1f5425d81092d5a28d20d8c191021202f4072839b038a45143ea97a90f021dd489c97c706fa0f0cbb6853f04ba0ccc0a492451aee44d44534191802e04240c88109017a005c0858109002e132c084801703621f5c3ed87750fa644e4be39585128a052405d8a150b3e14fcb4388aa8363005c08480bd0362178400b974f24f21a945068a051f3a22aa0d8ca0b08f60e5c56c84c315ba3e745524109817a06c408443e3896e2eca17fc4b3178506c6072839b038a2a1cbb64109802e042405e849d002e03e407e81b109662afa0d8c01702da0df42e38215018e1554a0e89f705022c345768b0f162604f4091c16f0b0e0092084c109073a048c00b8ab7157252ec25b8863157a1dd42a483e28247005c08481b1073a137c2a485550c262b42084c0bd002e042455c81230fae1dd489c97c72cfe052405d8ac1096e0d4455e4123802e546c55c4109802e03f41be81092a361f543eb87db227e1dd48a487d322725f1c2cf81490176048c1a88585096e0a8c0b7941d15d5048e29f87752f8e02ec00b94952f560bfca8f8a6302fa048a17fc7752cfe44e48a4837d16320bfc1ce85ff26a10c9654d816f82de18ca17fc7752d0659fc58c4109802e0df408487d70fb61dd43e991392f8e167c0a480bb096e11d41a88adc82130e7407e80f9002e22641998aa50142507414087e915b22b9c57183b102fa5aac10687eb0b2a198c151958b128e1af438840bd817a042430b8017021202f40c884bb09361dfa0c8c4bb167502f608480bd023712ec00b85cb14b628e41d483810a4a59fc0db81b514f605242c887e90696155c26696430a02224c6f78a01200902f600b8109017a132c1cd84bb146a26d451f82d505020cec1a58a451296046c2a78a3a817b064408485d9017a126c25d839b148e0a0413c87e914ce29641a5811b02fa29742a782fe817b126c25d80bd14c1064632880170212184c50485e50322286c33183d7115506461ce8a0b064a06443388a0d2b0228122ffc2e50bfd179650585551429172e25d8a0e88ef1dd48a48e47184a45cc643413b85ea235c2598bee8213172c084813b08ee12cc5d4447789f211cc3b984768b97042400b813b05eb12cc57c4109802e04ec08482f50b96179414c845d11ae2fda2f2c4b70bbb235c5f645d3875226c42cf881d228a44fca7387488b97164456583a70fd22bf42ab84cd297612dc4318af711b6046c58042f5827604244cd85cb05ea19a42ab8471096e2e9a2e6d67505d50bd627c877305e91176051856307ee25a42c8866308ba1efa2e5c109002e04ec56d8abb0b962c0414c917315ee26cc42d45cb8cc6172c57e97f3103a207c89f877524265f9c33880bb056e1a2c24b92fb025d172e08d8495896e2bda0d7c54f185d04ee09d81af092a028c00b849d0966172c241c37d073a120a2e5c0030c262e4224ec4b3159e184c55f44958276005c0d784df096612dc249c8d717f104ee9ff813a842b5f1c3ba87d72a3605b62598ade827706bc2e5813b042a05b42a7847f89662eca10ac37d0736125429f854f08fe0e6c3f4833b2a36124c64b413b82762e3c2a7849c827704ec2a78215185d04ee1be839b0275172e00b85c7896612dc581416d873605b22c2c4b711422b720d7c1af0b0a235c24d80028b0b04240d78017073a137c2a4c01701460fdc2b1846912d218f4bb888c30292020c4fd964089bf12dc5668613157906c655c8613000506be08481b1035e17743b944938faa26fc4b341b19336005c1be81af0eea1df43eb881f10ba167c29f81b109be028c1fb847108c225a48e38493056e19e406e8545163906c625b951b15b900660d8801889070cec456447181460fdcb218461082604f21a8c5632d0d0426084814306a211c4613848318f2028c097852981761d5c292c77309f3451489f852489071084bba44718a960d46084859f103e1dd42388351184d11c6084859f103e1dd4b3f8b8d2fce02ec084859f103e1dd409780a3096e225a0a1c01708e104260848143090613e41be839b06761f9445680a310a513e60788b930a9612761be839b1296167c199881d108a5a4c5c544838906126e1cd96ad0bba1f520c8c37d05a2064224ac37d0736253c4a5859f103a207c3ba81b5036e0b7c3d54483817a120c24a85d90005125613c854f183630c47ce8b4489070df41cd894b2f16167c199815b103e2d143ba80a12b5e06d2166c5451881050e0a18475002e0e742aa8aaf01420b340974477814604b4bf34475802e11d20a1c8cf002e050a23ac54b15c111c656d82a18aaa2bea137c26f175659fc5c6426f9c8e255c6408151184905b619d894a821314fc00b816d0b3e207440f9145227e1dd41378525021109be89f91450a4a2b6a0b6c53f04dd050e55c859f073a05b4150814323fd09be137859e86a31d5c05d948316b10bd68ed97e684df207c3ba81afa3b65f1a0a1c00315b219c4ac08aa4821359fc57d40e382b206bc0a140ad84820d1a00cc5910b1211c42d84017815a) (ReplayFast.packedGroup 6 0xe3c16d82eb01be021c02a87270e2a551c35981390c6a0bdc060958506a2562217bc08705b60bac05e8727071e0bda1a8c7731f0644fc3738dc085ef12cc46b8a5f149e0eb4a7c878514d90bae043838701ee015405e97f705b60f5c32f82eb029214940da42eb8ac6435cb2084cf0d710b6e04380f700aa158c051822127fe04d407280af01765f8cbf3813d0ee6593c0d14213acbe084a110d3ff0bb602bc0fbc0a30ac60fdc238846117f611a202ac087017a015425b84bb14ba088410881f684435fdc2598a8283ef12ec5454055810e02f402a8345014255cc16d976080ab021c05e80f704420bac4f1835100aa0bdc3c0881f0b3e14fc8b986ab10b64cf41e281492fce02ec09880e5038207140ad83a1034a0d045a7405583ee01542ab8491192d0d4604382eb13c6088461781f705ee16a2175c221070e02f45a082eb06a25d1c8088fef04b61f445a743518e4e2da21a6d4f918c10bae11080bd01ee079c0fb805505d6326c29f814c85ef0e1c3ba91492fce334c3834221810e153c2cf881d103e45143ba82212fcd0bae1c787272e790b6e05d80e52fce1dcc3ba9145103e07042cf815b2651021e07b82f70ac602f404383450c7a029c1238def08d1021e16d82eb002e021c8b9885b078a5614502408785b6021c00b872e810f03dc17b8563017a0e3c39385930e2a551c35981390c6a0d341a28689014e18b40438246869b0b6c05e80172fee28142608aac85ef0b6c00b834d05b60bda1a6c4bb14210bae00b82ea85ef005c3b242db817a03dc00b834d06a2028c2b193ff026a0bdc1a0834505b62a921a8c34d017a03dc00b84b715ba2c2c355967509224cf45758b0702920d042ea434d817a03dc00b838f0e4e5fdc2c9965f274e522438a86a3069a153c1098aaa869b0f1c1a842db956a59d455340f781ee005c16d8ac1017a0d345e48b93122612442e6434d8e4e522459642db85b603dc2aa845117310b6e2aa80bd0e4e0e3c3c280f707c22e2a084c381181a160463740f78976005c05e80f702120b6c530883d2fee2a64108c21122e50b6e25d8a14842313e4428410985b604241a682110712157435d85c0871359e42a589c88423042407b8210869b042407b80850a825624108c5550f1a299a084c0f704220e042a58108842302f4bfb801705d608442a597772cbe000a108c54b04210bae25d8a0a85b7152cac482db01ee0e1c084861114cd0b6e07b82eb2b120b6c52e42eb81ee130c05e97f704220b6e1c0810982a20422108c14d14bd057e0af8f6d04da3d920afd0791f6642d2091c17102fa0b6a07bc0bd01ee14fc00b815f0246084405193ff026a039405d82f706820d141758b7722e646644d242eb95c2306c1d0928b13490846091815f01ee005c10885450a9e555c58289c1193e4d44428913f292a0baa0f9c1f303550bde05181f3253d057e05e80f7002e5fdcb2f87272912084c2a5815e8427028c4d193fe8423153c618415f8a9e2d8a091c54b01ed04264b6859e81ef02f4084834502be0eac07b817d02d60d6419586c32fb2048a0afc1230212028405e834508ea057c1c4859f142e207c0ad877509ba06820afc12308ea132c1d4815e8247042405e834508ea03dc00b8123042205f40ee84b705ed084600b834d22e6216c1e2967515de33fcab94123868a2b9c57082130716048c0be83ab02d61d4c4288359000644fc19583a728f9042600b8475017a08441d580f702fa0d040ee93a706b20cac36197d9154a0bdc55a86ab22e6215c39f8aaf0dea054421c8108842311d4108873d0713167c2aa84951039084600b84750942132c1c484d10422000a268c0bd075a167c40e881f229252d4b1b8c1a8997568461044a184260e1c564834c892b44fc2904477ae0635d223ac0bd071e5fdcb2f8727274e52241a8814d0aaa2daa1e3c7a1154d0d46001814d119a5fb21a6cb190f722bd2109cae715c2247c56c40f781ee053606383c681ef02f400b80f7029a1554109873d1961084e1a88b19119618644288aef227e56cc5688753155d05361c3814d069a2b8462289610752084a1a6c34d06a321f42cf434d8c222b9a07bc0bd002e0e3cbfb965f0e4e4e9ca448351069a15544878ca701ee318a1a6cb0f069a2c321a8cc1915be30e43e28c3a869b250c3fe913f12a10bde58596f516090bd62fb86b885470bdc345426faa2a32420d8c17d22b9053662486111881050e2598b12827727dc1a54123a96a2b9a08dc3572da104263589173246213ba06bc55722fd02f608480d70c2e005c08480d705ea046c05e80e5027603e407e813d07525954a5f834d0f021e1c3c4847310d212cca9f8ba9094215ac2878c83292a11dc0918c4e8237035c08480bd01ca050c923826e81af035c084811a81af02f408481b108ea0a8c5d880e5029a0ea40e2834d0f021dd406b81b5017605242a783510bb9053605e8109036211d4151859101ca03e407e813d075259541a687810a7e1dd406b80bb06a24db41ff802509a2236c0a642a381ca198c22e8495054603f403780730ba652fc2ab9192892b05bc24a838307525954a5f834d0f021b0c357853f0eea05c40db87f12571125661189d3182911d60d88109017a11d408480bd01ca2ec424a449d8aaa323224ac3a92caa0d343c091450eea452406b84952cfe2eac64696e72c4e))) (q (ReplayFast.packedGroup 6 0x5c1c685e28007000c0a789f7001e04b40eb4191a74e2482096c3a7002e003c4c54003801e07640e2812d15ae000c0c88016825b005c0e281d91412000c3ad89f715964c8cbfb84c1025907664ee8016838b17f400b41af90d2539a0c8c4910eb505b64588c6882a71884196414badc652241b180bc828b0e840a1c38327e904b62868c0281f70de4b2640f1875e5152076c3592fc9038606a866d07224602064c0d50cce0a143a38739026901760d281a9011204f202ad1490eea0e2ca6881b90c9602ec9e1400f802e015402e8145001e03b4078859d002e017439680e1014606bc26383a9019245cc2598c8681e3038402e80a30736120c48a833905023082076c00f01c2005c02a824d00ba028c1d889cf01da03c407d8c270a9611da07dc8b7093903c61d8824d014605bc078816c81db120c1408b4a801f03ec076801700aa03843e4800f0176052c60a83e1184d03b60708055002e14a43e440e1802e017402a8145002e015449880ed15b60384076801700aa24c417840e181da005c02a8931001e0e743e480e107b503b600b8055126203b40a1819101da005c02a893102862c04b3a8ae922e6216c1e2805d014604b471f414381da005c02a8931054203ee00b805500ba167412685d106be0a340f8863d037e24b2076c0ed0aaa005c02a893101f6054c0a1416d825e0acc10c810482a71674396801700aa24c402e80a3035e0854096c0f10259050e1c1839d2d5e507457a40fb85022c62078c0fd01f2028c2b1813d02de23741fd959b0a0a11a40be95a50c8a20d2076c01700aa093435f89310f9202ec10a40e186722b62064c85110b645141e281c52b821d5a05fc15b05b5015602e80a3002e015405f97f9055604d409980bb01ca032400183a5038a1e043c3877510d238fca4a8c208193491c3ab40bf80aa03c406480550752017405180bf07a2235c49785cd17ed0326064805d002e167407680e1098d03b602e8055019203b400180170cca0e440dd80a30b3a038407d80bb05160a24097824f28620394087976d0402152c16640ed800606ec00b81530b26160c07680bb098e03ee1be829b2f8d03b6332839101460a2c144812f049e043c690800900e6080c9f340bf8676245202ac05d002e028c07680fb2ff204d405d80d5017e01540b640bf8eae1dcc3ba877d227e207c42e97f322e6525405f40fb81da005c07d805505ed03ee00b805d01da167439681af01f6050a0d7c9370e8d050e0a18acb16022be44ed82fc82870e74b57814281f7155402e8017014604d409989730176034406580fb0eae03143ba82db0fae546c15140ed802e0aac00b80c900ba01542ce80e102d903262aa805d002e167407080c9002e028c09a813301a2032c06282a30ac6164c16d81a30b0601cc27e846081930cec06440e187221174b0e8747284e567431e867d1259032602e80a3042e04d2062c1d907f102fe6398deb15e9017600b84b7017e24c402e97f92cbe0eb40629691069a30da062c0e115b9017625b80bf0b3a032439681af002e24c4062805d01da09e4a4a86cb132631fc44e838b124d03b663082811899017600b8931018a0ea43f4805d0e8e0354c1080ed29065164a4c41af802e24c406283a9139e47643a3881d00ba167c25981ae819312dc00b80bf126209343e4800f0d7e02ec06482c904f211ca164cc4d02971494be340c995ee0b1c57540bf896e005c05f97f9055603240a580f115b9052ea6087e901c2052cb3a89790b99052e46b8c0081c32c2cb3a8aea8193005c05f82ab2ff20e3425b80552dd61d1c064967509663162064c4b3193501763f4805d18fe264c2e6405d8502017464d40c595ee0a0458540bf85fe1674062872d096e005c05f866701aa2494064846f2111031625b91a705fe005c33283910b3a02fc14280d5124a4f7c9cf86bf2c3a0b241af943d049e13d418694830c6e043c69083f9125a0384bbe882104a219c419991ff05d60df44d840bf86a212cc249405d84f21fa41be833b2a365f7c485866b2ef21f5405f80c50296017497989af0cb10d462598b0285ff12dc00b897308e6005c02a8383067627dc4388d3722f90bde56d82f185022b9a064c66701926082175c82322fa26c48ff42a389663202101c63d04825f34be54145a7fe03f410180a3026a034446e824d01aa0e34bfc94a1075a23ac151867b0d061a04a79828706ea22eca1e81451496068a151c3ad049a173c90585090c6a0a8a16dc5630fe905861d38160851b1994165422188165eca00cc0190b61084e10c8626810f166c04341c186f20bc20a6c38f14a5016e0d6805a81ef000c5ee40e1a30223fa05ec3912e21021e2ab84be80ab24c40a740178966015400b8087097628f200bc0bd00aa03dc043814d0146158c00b93ff026a0394bf180af027a03840d183fb02b614140e086a30f0225f440b82fe802f053405180bd00aa005c55c8ac7026a56348b94211a63e173205ec055010e02f425d828c817b02f4043801704260536043805508fe021c02a84bd07c5021e25d814d096e021c07b8055148a0a6451d4087817a03dc110808700aa12dc5c797f704222eea0a6d7f70179021e02a801701ee088425b8abc80ab12ec04382db05d601540a682f70a4a391a17bca5f11221734549414d8efe1514248814d1525015607b8593017a) (q (ReplayFast.packedGroup 6 0xad60018005185626dc5fa83a7049f000cb468c928413000cb7a8c9c82270e74a8b85ec81a30ec41fe8a9a818b218c43388690ec61d043c3821280a3031c908864d08da216442d87f3078a1214a5881b8803f000c028801f000a311cb7d8cb4803f014400f80c5037a522ca6180d119fa0cec39a837b09220afc22087d502ce1d8463940d1a916530c39a8599183a2f6c6248339057e4b9409087ec803f0144062801f01a2126c08994eb0ac2159455880a1160e0cec94287252ae611c423a896f286e0d0c40d41138676044c56941c991ca13e43ea41098ac253aa068c0c500a2007c19d839d06f65abc58e82790926120c335856102b6200c5bd401f873a2b8c13c8c1d01a23124a7585650ac217645ed92850e4a11c400f8c3a81a313e42f640518006034400280c50e5a042402881c9136e27fa0e4c003067604240028209039209c414583431385082600191f7025a1b6486282bf2d1a304a0e4c00313de270c4c240518006001412c8c4b073a539c03f899f10d6310c61e87dd02e60144b5d844101ed042600180050412000c1ce8c4b120a539a068c0d1018a0724a618cfd073a522c459968d037a04220e4c0d1018a522ca61837b19fa06f412781c900fe0afc5ec424f97be308415f88f081a303144fb80d0842f01cc9c640d181a20e7436494e710ca46dc10b824f0e4a53ac18b853f0ac22b74a4d8ae0849f52fc00080e50e4a4ffcbb094bd24922d0210bcae716965b2cbb040d186f60964381839d0d92539c03f886310d21dd48a489df0f0e4d44a6880d10d461174325824f0ac2162c48c80bb1b32085a13eccfb0b920002064c39b06fa239436f866a818b1184062872d0192000c1ce827d2d5e32d213ec003073a2614a7388b310ca1f1c104968d19662f3c4988c13132a2df44f78c748413000c1ce86c906765a341798b1e8193000c1ce8c4718962e5ca7388632292534432580c9187a2d2425896cf186903461c5839d056903162308209018a0df46248b9501a22b8c2cc948b02422f6c620821baa6652ea068c279183a034462094b510a237148ec8bda81a3158423f8b46818b031406842138d8a19dc07989a681a30e74a73886304362e6406885610b16084c090421b86fa0e74a73886322921dd44b9821b0ac2162c090857704fa1c14b9b86a30c96140c4ac8149037202ecab9968a84fb0e74a7388690f0e1b2457392170c0e0bcc5ef8c21297e0ccc13e421b86fa0e74a73886313be21a43c387750d92086c03f8ae1056b1fdca5f421b873a086a062c59902420314068cb9900fe2e4a062c37d0b320484a45839d29ce218c3ba8973043601fc61c8b45096255ccbb080a1186202ec06880cb0aca06e40628300842715dc46d420988c208241ce89f72d5e2f32104c97308ee27dc249833b06f20e74104827911ca120cb57917d0faa19dc8ec8c1084132c748b98851227e525439094bb15e219c4569816f049a0ec48e682b50d8e03f446e82130411124e19d839d11365abc6584483ad5e31ca23fd5730a4e200a23bd4c31262166423b848310660cec23f8491981230447e58be6890714fc2b0847f18121e4ca55447f86760de41ce94bb10c6219443591490f8e1f748b983bf132a31ca23bd4c306760e744c294e71166218c43291490f8e11dc2c5917318de265460644778d922324930853f0ac254dc46386ab096232aa23acb150c86359ca5544738d920bca230c003000a53b4392928529d60c5c2b0846108e3198c00e890d09da4e7a230c461171e12c45c8446188ae27dc5e2414b829621ba22ec45d15c21aa4573445d8d56245a228c45112aa381486e86eb2251114635188151c0a448437890de87f729744c18a6a87c70f8c22284431e750f8e79a8447223d0f869bb853887b7000c532898314e50f460018c351306317a1e3c00324a50c2e00195f484eb0c2c13a8447087643c21dbc00318561ab4645427180061aec13841f580060b145cb81f517490bf617e83898006489a1a8c00315650d36001890915650c8e0019738861b000c37d8b5c85ff04740928ee285fb000c53f8a43057e295217bc00314ca0cec53f42f1800631f419d8c3485d70bac5bb86ab16890bae35486ad16950b6e782812520190b3600197488593000c5ae42ab800658ba151d4bf14210a8625a8c768537000c01094cf183d0a2e0019756850b000c48342818006265c07b424f9572267c56f421b987e55846224217a7aa4c4a10ac69f0cf61b52101c3372a6d08062a1953683e356b41068343116a06fa0ecc20d2d69075e0018c5526122bfa0e4c37f00fe5d9419c8c1a838b150c91884ea8323402c3824167866e059a0b6c2c51309052e3ea9145243504b600195dc80af1e944694017a8b60eda007c7270295000e0078017025a015c0b684bb025a000c43d8a5a82db0e340c84003800615140964003801e07240e28003002e04b42cf881d103e44fc3ba87570176390c0ec81d7236629d4333816c83b304b4248812d0b3e207489f8e43104a1f74a8d8c5683af000c1c686550b3d07160e2812d13ee04b424881c9025a167c40e913f002e000c90986712b5a2d7a0c5c7ef0315072600180170b3e207c3ba875701761f220e2c0032c06005a0a7c24d07621bfc0df824d07621bfc8d1821b064607241434003800604b600b800f0eb5000e2858003025a) (ReplayFast.packedGroup 6 0x1249bc41f1809204d20f4c4d90aee140c54a952282c7134400284de825304a40f9415d804a07a40bc816280fb01f4415836f06ba009c325828702b9074e2a780f301ed01ae02b8005067613ac02b89b7066619fc0f889cf041a01ac2f681d2854b1cb435d866120bd07c619d854e83a70cec29240578cba015c19982f70cfe0df419d86510a4a074c3ea882f01ee08341d881df2932153a0e9c33b073a19fc17b9145227e539c1a5959f0a9e5c2c98c833b01ed015e186865d0666015c0e981df876208340ba97292d66094416b81012a5e1fac0df41d38bfe074c26180c10a961bdc3b997e683a708343db83b103e217a465c970d01ca074c36194bf0a95015e2ff84ed0906015c142817507660e9c2768333054a12d42a086d722f652ec431877503be59fc35a85a883bf077c2e28321014e191e25c852883bf45ec33380931252191c35e81df2606581c2b586d5082e14a427a86c913951b5e0ea8544854b0b5c19586d10ad6093c286835f0b51015e24183a70bfe130c1c480c10496015c3d682a48d9f17cc2fc86908d7f218c43494bf0eea45243c394b314f91ae632a865d07811acebbf92a684130fdc104826e8d6312f4b3a84b280bb155c02e46a986b2572229ec1930a79088e04480a104451a9620b8df327d11a2624188552bc5116e22d8043080d131621d84c48aa310f43ef880d0aa11a068218513206d000e00192da8cff000c37d467b800622f2002c003000919b60018b608cd7000c3cb44c580061312334c0032ded198600197168cbb000cb5d46598006449232ac0032481193600189868c87000c48d46338006227a314c00314e5189e0018a548c33000c5c4461780062b52308c0031825182600189488c0f000c65745ff800629fa2fec0031521154600185508bcb000c5f445e38006307a2eec00318cd174e0018c5e8b9f000c62a45cb800631d22e4c003152d171e0018ca88b83000c58b45b1800631b22d4c0031915167e0018c0a8b3b000c659459180062f2a2c3c003194116160018b1a8b03000c656456b8006323a2b4c0031969157e0018b088aab000c579454f80062b922a5c00315fd15260018a188a8b000c649454180063212294c00318f914960018b968a43000c61e451f80062992287c003188514260018c4689db000c61544eb8006312a26fc003148513760018ba489a3000c5e744cb80062b12263c0031781130e0018bae8983000c5e344bf80062de225ec003169112ee0018b3c896f000c59844b380062d52257c00316f912860018b74893b000c5b7449b800628ba24ac00316cd124e0018a9e8923000c60344858006303a241c00317e910860018b1e87ef000c652439f8006273216cc00319310a8e0018a8884df000c61a421380062ffa0e3c003177106be1d4820510c61e046e081c30d86257a0c2c3fd02b1022e285801e80b30164833824d2b5a17a410683b1035e06fc37f81850d0209fc33f81c7289a414c820842d0115071e210808b9fde414c7af901101163ff20c2c3430bd256b402c824d035e06fc1d882d720ce1bfc1c68289030a040407c81c7041a1b6c9398245032a20a20e3c0e5041a0ec411b86830c7a08e4b8686db128e51348f386c3038e606476f82a2838f000c04291ef0546071c925856101321e5a0e3c40d2079061602c828903de56b40d781bf05ae17a410681c7046e08e493981350309071e02c828903de56b40d781bf05ae17a4106834324e609140508185830a45d20d7c6612e4d036e05781292dd9016602c83590bd2273cb9486ec80b317a405795ad049a0ec40a7828700b2011c0df80db05b223720a7c64b0cc2009c0a740978006324c10980970ab6324204bc003192606bc580948b17ee084c29f809718fe1b24ad9886510ce46dc3a08608835f06bc0018c870426324c2b081c6835f025c63f840d042614fc0d791b710ca09ba109c3f716020e7c648809718fe10342418c870752151c36494e710ca219c43491b70e821e1c28d851f0ad213241098a8f191a0c945fb4483812e12c463f43f780060e7c6488c930b32544c64381c70006324c2cc8832873f000c04b8c7f1926165ca8984b1190d08862ac80c58b2e544a04bc0031926025c4648029018a2c0204bc003192616342c58c87191a025c1cf8c90812f000c6498559012e2c041108dc10d861b2c41a817d18ad08860018c930146162c64688630eea04d405d948d18590806434878710ce1d0407986770d8a088425740978006324c2c68c8708da15bca458bf70402324433b94bb10ce1d04acb92dd01ca025a100c00319261634643858b038f0e7c64641af80061b24649851b0992158464640c599220ea40d78003018a3234649880b01461594a948c8d0752056c0d4833310da1b2410040c58006324c3c383a90a16157c36085ad0af2028c36480bf17ee0314643930307ee1a144b490da817f028c9ff80e501fa03e405f81c6818b0ea42368677018a1c8a1cfc9a11602000c649859902423234a618c5729162fdc1cf89a884df000c649858d2ab609ba23fc35727811076036841c82f70d1400a808f02f620440d0855702b111de08591fc88eb000c4ff446180062b545798ae5135a2c7a220ccdf04d609b47b043018006007c15a8aff17ea0e946478005049e30aa15ac003003e323c00182b518aa001461583a3049d))))) (q (q (q (ReplayFast.packedGroup 6 0x130a11ac05d0222022c05f97f7021605847c5830b05860a020b0c0e901d6185a0a1c057204502fe02e808b017e0444a96823502c21f2436386d70e12097c32a82c50996050c263425f8a9605142a0423580ba022c05f952d046a05860b08284846b017408880df011619941c88013017e426412f8ea9046a3b8212fd52d0222097c009909900ae577c7c6425f8222097c3e4847684bf54b4088805702c9097626582c10c2d096e24282c10b21076e0ed82c109ba0cdc29241eb822217f20edc5e5066e03da0b2c11101be17f47a740bf8116017416780bf02ca173c2a094970a790596088805702ca0de4b254165873a275c2ee4161873a044402b89d70bba1bb447340bf82220b3c02b85e30a4213b41cb89d68117022c27580bf0a8903f605396c0817f260c2e5408b8b96022c21083a100ba1b2c38f88690f0e02fc98c8610817f0eb4a7c84ea811712bc1a285cb1bd60ebcafc94890ad2134436684eb12ee390c36c83a3066e092c432909f0c221f1c0f5405d82ca0174396816500ba151424985cb09d60aac1bc82d1011615a407e8611017e0fcc2ce89e7051605843dd40bf817e151207ecfe3017f09e4210408b82ca01742a2808b092501760b284930b9602fc26884eb00ba15a419b82d12d3e0e8c7bb94e702b61084432886726ea26ac3e387af01ca184433b899524fd01760b285cb092601741a284ae80bb37ac21083a109d60cdc16880bf09a20e04365871f0fa2218c432824904961ef43e3861106220c4c1d681ff02b60acc4f380f900ba167205fc4eb066e0b444b986cb07460e340ed861112620eb412684211eee37042b4886310ca21a43de87c70f0e279c18883130b3a07fc0ad8557017e0acc20a894101f203f409e8dbe83b70e0c19b82d10d960e8c33b872310c6219439b87c7062212bc0ff8293068a0284a4488d5213905960b280052a5a126a0b2c0050c5217fc1cb805702ca19b41be82790a92547c432886b0f8e1f741df81db09be0bf41da8fe30db2147c0f5c2d112ee0c44124825f03fe560c82b41db800a17fc314866d06fa015c1cb951f10c61ef4332851f05a21d440ed85930b91059600281eb140648ec2b7856d0b26172435185ff00ae18a41cb866d04f215240b282552a6e05dc29f96b90a6d07ae00285ff06fa015c31484df0a3e19b40f582790a920ed44bb959506961b64bb2827704b609740ad90811f0a487c0e5472f8bfe19b4190470989da0b1429246dd81d6120a0c0c4750302143a36bc5cf058a13721e3c3c705911b1e06f8f4d0bfb030c2fe84c68d7b0ee400f4625a28a1f5443b453d916213b2287d4bb11ce1792284c089075a0da41ad8253079a1d5426a853c87a7189420d42ef8e560bba198c6bd06621b5c79243298d921f3a177c3d505de06742d642ef87aa0eb41e98359065216b42b28561033e04d4a1b813301ca156c1a29545291603fc4b786bb05de1d7c220850902a22d2a284d23520bd11065578b73168a4c7c5bb42ef96c62aac5a782ef16c90ca636e8a9b0b5a15dc0cb819d028d0c962df983e81ff44b407f431b85a64b62095c5650bb6028c094813281ff03fc18d812b0d860ca42a78dc110c64524192969108810c9618d812b0d8603fc2a78dc110c64524a5983250a1d0ca607f8753065103fe3a9812b075a03fcb5489ab23aa1c22220c52524221482194c31b02561b0c98e835086370014257833f041a04ac36183ad02d64bf41ad815b1aae1c24072884d084104ae1a0812a82ff4ea49a840ff81fe0ca418d817f0ef10ca61d880ff26ea0c74384418985a64a9a095c12b24ae0d6ca4e80e507620d64195815b12ca0e3c1ea81890e561084bf7878710d254540be856883130f54395812b24ae0d6c4b283b106b20caca4e80e503120a3c0ad917310a24514bf7835083130f54395812b24ae0d6ca4e80e507620d64195815b12ca0e3c9a9828f0d8e13ac2a785252fde1e043c3914910d24d44a6892111b82545437286610c96148428496530652034c0c4412b82560f52194c4410f0504ae1d8925706b20ca419582b10e5e266c0f283fd0eaa04aa397c72b24ae0e3c1c683b106b20ca41068715895e12dc4f1849c8e234cf4257470789d604442a287070842015c257820d00411c1e088854509d60de402b871b0e0e0b1426895ad095d1c1e27581110a8a015c1a487d70eea59fc2ce87d5227e05d44c2951f06961b0cb6c46ff8dfe1f8c16446ff8222015a2fec0c1018e17f237ec39d074e120a37dc26f0d560fda37cc6cb0ba51bd607b82c309d91bb62a082c30921154607b967f0b3d138627085508dcf203c2cf45c789da173c40785a883d717fc313862909be07ac28f41b586fa4fb40da852102a2171a138c72d04e11b7e32c849a8db7126c16484b3097a128432c967f01f745bc07d46d78d7a10b479746bd8662110c2158f268663111c22289f480ef01dc198882d2979114e229935c8d6b15bc9ea467faa162462305d2910052101a288c5110a263f722e2c6d90ae3202400040ab8abe14a41fb80ab0425140e00f886c89cf15c49b444e3906a556a1b7c58d2cce544a1aec85110b645141e28ebf2afa5f1a0e8c5430992138a0b2c39d29ce21948db95290a861324364851b00c61cfc43187ff10be54dc27386f506720594305842703a10c861ce940c844b165c2ad822485ef) (q (ReplayFast.packedGroup 6 0x55fa01dc5970d6a00ea03ec1ef032647e418e833300fa02e4aad859702421ad42c7803b068a1aec062828b24960f8c1fd84670a6225d2062c6bb23de457c13a8469118e0b6a05cc1ef02ee064c8fc831d03fe056c1998145055647bc05c87f880fb07bc0b88177032647e418e807503fe056c199807d004a0aacaad859702421ad42c7803b07da08a41a2868b0ce251640628ea917620a6a155c14523de396402482750abe09bc2e983a92cae0b44187407d832601f40a291ef017302bc142407d855601f41b481ef23f20c74aad85970d6a139c2c6803b07da08a475480df0d16516405c42ab83de064c8fc831d00ea0aac142859702420312155d1f9063a0a52062c35b06ee0d5c19980c52c660ae41a28671050a556c2c7829b9dc245f414540c59086474a03ec07500fa07bc0c9831d053602c405782ab108208a41438285018a037a155c1ef03260aac1ba85732ab60a12155d1f9055e1a2a14dd1ef028a556c2cb86b509ce15cc1f6825301720ab41ba4295a8b21a2a149c405304a100a145ca6914f62a047e58a5a850b04cc77081448503174c29488ed04dd07be8e391f90326119c0f7831d041f535c2da41efa3f2064c19841d9876207620eac0050e5907260e481d522e6214489f94950bca0eac42b880106824e9c1ac81ef0c2e4c7c6e0820f090907be9d38359068237ac4f8848513de250c2cf41d583aa185c304821083ab189c355917310a2215c89f8801039201546f58619090a03044a1859f1bd612143818627292a17941d9817506825a849d395991372471c1ac84b524e227c4195849101fa0c6c7be82128393120c37e96ae80ab0154bfc826282f703dc304872704221842096d4bb0c2d0156bfc800503920e34140918924ae0ebc142828b001e11840ea81ef05261a1423f81330196043c1fc817b034204b40a480552d8d0a4e1c697f90502495c8c483af050a0754149893283ab07540074293826a04cc0658d2085170a048c48363071a0a1c14292572ff20724342800f048e0752142d7f9014209da140c3452ff209de358800e83ab12cc13b84ba839307240a2838d0f0a0014a5081d501ee1794b3a861083ab00141c68785050207542e54281800a5224257948904ef26b425e41d583aa178a0e4c1112dca0e343c281c884c70724131825f0bc6173c1ce96af001d098e13180570382003c13b86ab2c9613b213bc263001e1c0c0e4872d08ea0a9482f859b02ee5ccc95d42638392097e6f58474839307242a78555001e0e8c1c191732d5e21442a582498d960e8c19b82d1227e1f0c0b387cb0e3a0c4430b82492aa907260a283a90392178c75d8781229208d68b9800e8393572c07481458c6605142a481c9046a18a20e4c2630a16072412f81450a9218cc28f85cd09260e3c1e7849a84c7072412f81450a92095428f931f09260e3c2a487852b7218a20e4c1450a92015c0e485fe84bf097c2ff83db04be015c0a285490bfe0e6c1be82631a26189a131c25f00ae05142a485ff07360df41e087d50dee126a12fc1450a3e152431987270422124a11ac00f071619b4b3a86bf2929083e0be9474828b051407d85ff06fa015c19086c90c91051607d85ff06fa015c39740fb81f6147c0a2917310a244fca4a8629093652ec0ef8626828b03ec249838f2c3103ee1a2849a817f1c94853408b8a12550202ec72b062d008e2ad81a2801f022c02e8023017e051400780fa83eb179437380f681f70174088808b004602fc0a286650cd2070407d86df0f92174412680bb0026003402382cb24be256c1ca97df0b8d07061c1837d09d903ee011805d017e19a425e84b3093a0b2407d8d3a828b12dc24e86ff071e1c9c25984bd273605141a840bf8046022cbfb805d017e19a40e0917b068e11d40fa96b9059a00020fad17b0222155c26681f50ba2042c0b08f8c83eb50f4a1c91ca8383017404580232fee19a41a383c71ffd037690d8350817f5fdc06e80bf0cd204440e0869b0db507061ce8669078e07d41de87d70f7a12f425087510965037605f97f70cd2198c2748347073a04b436c905701ba0f1c0fa9653077a41c43ea81c104c619ec3e540ddafee19a434d865901ba0d2205fd7f70591008e045805d017e008401183b5041e5654096420fafee008c34d81f50382044402b820f073a0b14aaf420fafee008c34d81f50382044402b85cf09da0b4406089e50b5203f432341f586460e0c27641c18222015c261964b09b90606294964b0ba5008ebfb811100ae198c2ca80230dfa06042e7848305c213b20c0c11100ae060437a82c306f2592c2f2418186fa1bf40888057077e03763ea913f0a1d008ebfb83890222015c23a84e92b2e171c00583490faa44fc0c0402180ba044404580bf2fee198c11a802301ca5d3c06e80211a7e07d2010c6a302225d3c91f80570e1a0c2c0fa85d111a2079c107825f038200842aa425f8536153a0e0c1c122d617820fad2792ae224fc26e825f0a4903762ca97f72c3a160c1bb830b0d721f548a28ebf0aaa132c16288e680475fdc08880570b2a008cb0e858306ae0d6c159830b03fe07d4770822f1ffd008ebfb811100ae198c140828511ee4c0400084751dc21a2c05383d3004619e437c80dd04ed0a163418ee104660ada140c6630e2e0d5c1ad82b30d22107c7704277852a21e48ac425f9306) (ReplayFast.packedGroup 6 0x48c2b080fb015614a40648c7f00fa166405580fb0a52048c2c585b880fb03ec055817314ee032463f807d0d46048c57b81ef18ee45ec5d380c1070614a40a587810eea06cc0a493130aee0fba064c6ab00fb03ec0558529024601f406485530865032603e80ab01f60324294407d815603ec03e81c718fd01f60bf80ab01f614a4091807d02e231ea03ec0fb071602ac294819100f601f4a618af682ff02ac07d817314ee350c0bf412381f602ac0dd8af702e629dc29494c302460a820ddc0fb015605cc53b81bb03fe1e040a541ff81f602ac3ba889682e707fc0b9820e83ff05cc03e80ab01f614a40ff8af7037a4a4463f8c79040b540ca5941ff815603ec294929101f602ac63c80ab01f614a42cb817300fa1b2c6e08863229252cc9428c7e82e702ac07d899302e62bdc0ff8c7f0422308a0ffc0fb015605cc0e3caf70a52163caad8c7b038e14fc2b08c7909921b241d49515297e112443291b70952146a0e3c0ab01f653ac2944173815603ec29485992916567c8d3928518f603ec0558c7f2d1a308a07dc1ff02e6089407d9487038d07fe07d9747041d071e35d88c720bd061e1d093f482e703eca44849481f703ec0b9872903030014131417381f61cac007839f02e606042af417381f61cac007838b00fa37ac2c386fb032103ee39580fb05b201540e388af03fd03ee39580fb2b3e157c0b9839f0303084413740fb8e56161c39580fb02e75fdc1fb40fb8302157c3818055038e1bec10495fd02e603ea0c0d31f04dd05c62cb8170829702acb108af68157052c1028181073a02ac0c38a3b120a1c7a0c3c0ab029608141ce871f05023b245c740ab8156061c0a58205073a1dec55e96210f0245143ea87fb171d02ae0c386c3029608140c0839d01560ee451d8a110bb229342f6811304ca451489f834b00fa5954b2b87210b2e0394255815b0ce246143e691d72ebd061e1478181040a28ec309818714990a3e0a582050502193c5c18187876a02ac2cc81810772073c36586c900fa061c1a542818e9e052e0a5820522da06041ce83b915162eec16283c30faa451489f94e70696486c4738b0b2b3e01f2102c28f029630dc102847900f90816102828f168108161bf828f050202ac102882f17aa530cb858adc840b06041ce80ab07721f543eb913f2292539c9a8834b040a5332147c39d2d5e0a3a14dc00b27090a3e14080ab02960e741478b0b298601f419a812313ae326a147c14b05020de44dd8c01130601f4b858b6885030a040c0814b2df62a2a140c18114b9052e14780ab0b1e53b439294d503020ee41a5828113ee2b740a58a5c851f06f4055428b8d920d2a0c0c28b051e1af405585972ab6156c2b78de703010a3e055839d051e556c2ad92910ade03bc5858b0522e25474199833902923b5403e428f8156083ca618b0713ee2b72145c0ab0427163caad86bc83031dcc3ea828a8193530c10740ab819202ac32882a2819302ac151826f0772071c06483f7073a0bc4a8d89d70faa0b648a2913f1d7652ec2af869b042503261ce828e815702ac03e8339000a0ee41fb837f030102ae00283b907ee0a6c2af839b0156084c0359171019102ae14d82ab038e00141dc8291057e02aa14dc9b70536084a155c00507ee0a6c10989310abe0e6c147429b873200141fb828fad5e09ba145c2792272239403e814906663b52140cba7171e27dc5db42678e56521a0f7c1ef04361dcc1338a5d27da308a133c1ef04361f54133951b14ed099e0f7897b04370ea48a2913f2cae1c7ca8a815b0d86017c1a541ef83de071c13782a3043614a443b837907a226ec3ea91d90425086e151826f26460fdc8b98851228a44fcb2a93192a7e0394477821283df5e64431878103de086c151931904265254480807d041a125210dc1ef000a07fe4f183f683df5e643eb878110c6391c3be885d242207fcb2b815b0752545438f86c300be328c0f78c7b10ee30ca0f7d21703dd07febcc87812cae056c43183a92a2a1c7ca9f86c30d9619c402f807d0696095498c8bfd051e2d920f7c2ef0e52521c5fe40c9ad5e0322070ca7111d2284a061c0c301822ef2062c4bd13f2128205cc513207901f60708c4d00fa0314575407d81c2313405c8c6100fa174ca458be306fe083c948821b18b503862e9872b0b5a156c107407d80fa31340708c6114d65fdc25a8c5881c30e2c53580e118b234ec3be885d22e6305a070c1ef15d601f46268a6b1ac23aec46b878117c61dd4b489585173901f607081ff00fa2baa0ffc0e103df048c2e941718aa6544a091c59909ee083a070ca6b18b20e74ab389d6818b174c0628c590b1a0382082c6e50e090386aad820e818b0df41ce93f514d6174c05c8c61041e0d740d794b318b502e62e987250b1e174ca6a820e80fb235c5f1807d14d6174c05c8b9d06f603840628c6081c31c94331868d2ace1c6a062c8d717c6174c1ce81130bda31748a2913f0ab6099a05cc0e1049a03546308d49116e305a03ec5d3073a3aec3c091450faa11ec5ce94ed18c2103cb418c168077056c0ff8075063a47e40f7819302e201f409a8133020a0784a2c80af004a3964024827500760d14140955b0b2e1ad42b985750b1e0fb43458e4f07260aa4156812306e900ee8fc807d032604d40f7817100ea04cc18e945903c20414a1d803b000a))) (q (ReplayFast.packedGroup 6 0x73c074802901ba064c0cf8199011216b427386b506ea0d242c6874703c21d54aad935d1232082c3429793200e4014168900281c3073c074802901ba064c0cf819927ae038413d836906664d7415786b307322bec4c08b1481c306640cf80dd039e4f5c074802904ee0f64a7685791c062a8473780e11e9909de0748029033e066413b41cf81d200a406e819f03320c5c39286b5039e4e2c13bc6bb07322aba0e7c19f01ba1ad418b872501460274074802903260664227837b0696029419285af061226441c640e981ba064c0cf819906661664a61936301d2073ca8983d9072a0ed413b938511921b042b78a49251a0decb16839916b20e7c606847917c90e7e1be83c10faa44fc1cf949514dd0e7e2fd8b6a873333e4272428b851600021c6c45d0173411c05c8fce855f0e6481b9043055e40a2198c2e101d6409a0f4cf451eaa3d5c2708f5080530cc4014838d0326067c0f4935d25fe0292198c029071a4d7406e8193033e06640f48331014a0e64021839b8736544c2bb83250b5a101c392831b26250e6e192840483d30e340f48b5a8527010c149439987320b441859024873340d4158902683d300a41c6935d03d20ccc1cc86c30d7a0e221ccc193033e029400f834a871b00a406e8193033e0da20f4c02901ba064c0cf836903d10e062b7883528fe3daa0f4c111069600a4199819f03264d7405286c305e500a606e819f0332028c014834b03d20ccc23941e9862e1c941a595e50492464498f838b075229ec2c581e90d810d561998980805303740c9819f06aa00a441a86c3296d0d560cc819f0326037405183810b2e0ccc01492850ade20d436182f314f609246f3835487130bcc51243818b1656941bdc597089e1ad429a4379856e287a1bac04306de100a1b9c37305960ab487b4373a20e07e4875436f8b1633020f7c15f059607ba1b4c5970d6a0dcc13e420b91ba082a1aec67f06dd0d269b783468673429485682af21650cde85182d1214109de0cc819f032603740748599039e0ed4005936281d316640e7836126c602542e186b5028d037613b834101d2028c06e4335863213b2198c6811f990ca6383861086470c641a540dd828a12f4164831d06a2189406e431d859204eeacf813a81d309dc18e959f06a20d04164830f028a07040cf80dd22ee03a41f88f92863b09dc1a0830f06960b240e0833306331b24190430f84ee0d040c9819f06660b2435e8005095e0b24acf835105e6239415286c30fae13341874313a2e61492188c11104c50c3e41a88da80fb10fc03e430b887a01f217fc4b900f90bc6258807c85df10ec03e42e1887201f216dc44500f90b662a3807c85a310c403e42cf885e01f2166c42d00f90b2e215807c857310a403e42b1884e01f2157c42500f90ab6211807c8553111c03e40eb888601f203cc0eb00f109fe9f6853c84fb156c27141d1873a0742017c02f098909eea7580048493025c54042358be6116a0dec1bd000900c61d88030845306543804227a6ba5fd413641f9886e01f20c1c1c901ed0606a10812282834ae426688be821b1d341a59547010903c62a78555021a01542658381049203c2086c1810e5903c642882350a9d03ae2888fdb0a324482052c27d1f7101e67ec91010a2a4442029c0e901d62a8a008c011055e18b40fc805302660512008c04f282e029415880110d15014e300804f00f218b48e485af0c1500463169327002250c424680a505520ab41578053009e363c300862d01e215dc13d81fd04fe196a078c053021902960089431055e50f4029804f1b1e475c316860101e20504243932b014a166c2c4888503f9029600881410216457ca1e80a523ad0506300943d23ae0abc0089431028203c4225862d264e4714316818313d64e7c24c853708de23820c1c079015e089c08740f18b1a123c0784141a38a18b40a08183264d05060278d8f002250c4157805323ae50f43168079004a02bc0a08319264e14ac2978d3282831634078c0a5028900461578053009e363c31681f9057208a427880f105960042078c22909e20ae4029804f1b1e0abc300941701e20ac415681fd028209ee6c78079004a237405b8145056616220a0c14104f61a2a078c62d00f2014c0278d8f057208a427891c909fa475c157844b0c0207e4a0b91c50d42024c165810f01e249842cd81fd2b5624b2165c0af016e16241598135028908a6a1e82290c5a07e48eb844b03550ae68eb844b287a08a431681f909f606aa157c62d03f247bc088804f1b1e18b403c860100a60abc05780250572487c165848924024722165c4d509ae085c34342b98222497a159c62d00f2165c8e442af8c5a07e477042ab85fe3ffa151c123289a1a3a150c895121d0a3e5ac8151167d0a0641c807c84eb02dc098426fab3a4772046c08d00f9005600d8015021d09b613a846900f909ae9ae86a484d3103403e426583921842107cb1913c62b02104c6c904a907fe35782c5065107be76c81ef1ec609ac7bd41ef84d209b483b410d89a604320efca2b146201fc51241c78e4a1c5a0ddc467066201f20bfc6cf080d05ce381800f02e30b240a5c34303bd048e231843500f903ee49d807c819302dc3c740ab8192015425b80c1274e0e3c05540c989660cdc25e40ab870e12bc25e82e72a6245ca03ec0ab01f6308c05580fb0a52) (q (ReplayFast.packedGroup 6 0x10608880570082018c80f819d09425c9425e406389421ab425e40418222010436f83c7049a01a435d8063017901a602081110dbe0f1c12686a30a7e155c279806902220d2c02b86df078e280c23a86c92a721c1a034c72d00c70e44385966c8083156c2b0803700810116ba7978c8083567435d92a70e4a105c020870f0d210106392858f038e15fc0914037808a158401b800b0222010435d82eb023a45dc7cc4041808a00dc088804129da287a020c0450ab600dc00581110082380c8bb91fc808304441c88041076202e2022c0370016044436f83c7049a011414682c906a212bc02dc9890979011601b83c702221b7c02b8101072201041d88262806f044402d803700ae030a01bc1110aae015c080811100ae142c0cf819503361c0c7e38fb1004204dc17c804500d21b4c29186d1202a018c09c816920361db43b891e50f3e4b5c7f9822b1fc200dc59c40698136023c0888069065a0bf411583910cca0db4143402180160082080c19f04e1030e0cf81951f8e04441a580c3065e09a480a40c3800214649ae805b0222067c02b901480b7065406191fd0222156c2b0809b011e067c0cd800b0832040402d821f020604741568f8e820704747c8405ba3fa016c088834b0c5e040cb5989208207199c0ff936f110e48bc2dd85bd0cfa206202dc0bb02220364058805b1aae41ac1d48bb12bda06da080c7250b1e53b42d5847101bd038e129824d01b1030e0058195033e156c69280b9010f076403482151b7900c69768308801700c408194c301c6002c2ad8195303a07fa005c0e3020600c4088800b1c16017434e829a801704040d681030b3205dcacb803102225c6caca836700160324071951301b6142c1ec81590f3a029411d8349010e100c35d8399018607a2071c1030b3200c40d68111063a038caca81772b2e0d9c0d1800b2e3603240ac40e3863a038c081869d05b90c7618e810329861664018855b27920ebc0ff40e3863a040ca6180e30e560d1a071c1030b32544c1ec94c30062044418b8d810ade03bc04281ff067a037c071431d8206467413282dda98600c40ff40e385b2038a132c55b235d07fe36c890f00020b0c35740e39dfe047c7aa40878b3206b42ad959502ee565c005971b06ae0d8c1b38087019205640d185d7249903262c584cd29b603242c44087ab2a0d9cacb81770ab61664ba1879d0352009405380b70702021c071413b8a1602e2080c101020700c4081805502221b7c37a805702760b0c0ff834b2b3e098a0ffc0550a1a16a428586fd08ea093c1a186c906be000499f8677203904ee24181c90276003a081c03102220bf41d78d5f02060b040c5c26501ed040e018811105fa37ac12d86190a4a0f742684031876a0444018959502064674b2f88df144d040e01883b52b2a0406a6180b98222292202dc6d903fe0002018cfe30062052c23a40319fc611d416e81752b32040c080803100b6062c09e80a5034500c60ba82dd1fc6597c1a080312d4212fc0c5831b238e198405c42dd9fc614fc1cd814b2b32040c080831d0ac6016cb2f84bf018b1984062405b878e0a9433282dd00b50c761cd814b02225664080810322b615b42bb81751fc60ed42b3813d02de14ec1cf833306820d2c0e0831d06690e7e08881a12ede00f40218507073e0f1cb2f831b00610e7e35485d106360caa1cdcfe308e90e3616d81f91e190dee16582db1e1d0dd62dd841a8693029c05243099be60cb217dc009080d0bce9489043053e0b3481a42d1a05207e4821429fa6ba1dac0994109a0660b84156810920a5059e0b38bbd05a21f5c14f91491a9a2f0a168d51b17210a7e26387d5227e54842a68bbe82cf131c14f872517220cec0b384c70772377455f88e50437086c3ea429f873a2f0cb578b908527195ca904167898e0a4c5c28b9112460a7c5cf81670f761af43a8929117790a7e5c8833b098e530c1688abe85270a7c5cf83f5157e0a4c168cb91098e1af444d82f30b2e05f4b408bbc853f0fd413c8abe85270cec5c8427786fa0a7a117c22f046206ea109d1b52b09082e35d8f0482db05b457d85c10d3a2aba0b6c5c104ee2c64a768ac1041628542a68ae102da2c52107c559017d082e55785c10d3a2bec1dc85c105262b04105821304b2083a109c2130b810a4e2e094ed163209de1ce96af15c1082e586858d2ab6007a0e2c1c52969073ea73856a82135fd482040f5a976184203dc07b028a1664507859704aa04240e78a7b01ea46443ae8248839f05142cc8a0f0b2e0954105814500f604242b0875c821305142cb82550b32283c10580bb039e29ec0848144839f05142cb825513b2296a03dc07b14f205142cb825508da166450783a9039e112453d41cf828a165c12a8599141e073c105c24903c354548c78836839f05142b0859704aa1b24a7687251472031c18b82d904d23de42968f8080f705140e78a7b0ac201ea0e7c14514f211b42cc8a0f0752165c224825480f702ec0a2859704aa1664507857701be53b412495150716218c03d87750d4606e40a4899081eb29ec0a2853f0b2e09542648599141e1b242b2826905f503a69c589910c4603d2070c55b0d79029601480dd033e0f2a014c0dd033e06640e780e10052165ca8982928053073c0708043005202a403680dd0326067c0cc834b07360292014c0e10086) (ReplayFast.packedGroup 6 0x25c2079d437043e04d2078c38d21460bbc78840e786620b42061c56d0ade030a064c0c920520ab481b40c985c20b3481240c586a2235c25d40c3a4c614ca05ec005028902e63468283026902de1d280f30cee52ec43388690f5e1e1c153961f0d8902d6307867326a25344ac281ec81230ce419b82b1061642aa037c11100aa1b1a033c34300c7015c7ff40538cc21e6a015c4b50a81002e01580630042009417f86d90b2e014c00581110179014e36c806700de01cc41d8712805700ac088800b00a65deca23806280570bfc03180210db2088403182ff1dc2024401086d9041e044404e802b01c658cc1ca80bb0016017c05a861480c702e417f8021044202dc77080a500c502de05b800b022201bc05ed099005502de0108111027609f41a5406380c657cc08e8f8d01b63dc2031c00b2f2a008400581110056037ca76805f077602d2015c00b004200ac0888063016e2a8405e8731164d02f61628279164902de333968b2505018e0058063073a02d41638aa6816b0df405a941d16a102d61be93f480c700ac25a8b5680bf2aa45af8b4d16ae0e2c0c3405b8d0a09b202cc05901d60b2c7d540599f520b347d6402b80421a740108059000200ac012800b0222467439580a5021601a46bf94ed00b6521c513405b8d761b8c08c4059805600840058111233a1cac052810b00d253b436c8903290e49dc175811880570084015919c806f00044e386eb0dd2410a01ad23f02b100ae01083ad095a00841d6802b04ce0084aa28034805700dc1a280a500420eb4aa286bb0056009400581111e0a046408f93cd21323d6a01bc345014a00841d69545022200dc02c86bb1e0a046408f96a31eb501660c78345014a00841d69545004a05540ab80350b2e017c481831f24ee37340648118806f00841d6954500564a4401ac11113f900ae1a280212a8a0baa010c311004200ac00188af031653640018021115e00ac02a8035097a59ec25740358c86149410884d08057000c02a800b0996185c2a78351068a0534b3d84208043000c02a800b0522097490b87810582000c02a852507061dd48a48d3b098e5fdc26880550625000e012800b0222008417e86f50cb200ac0a4800302a216a413184830222152c8a9834302de06ac04d93190f021dd413f88a50a81000e01581490016044401086590dea0bf401282c30006185c0a8859f006e454c1a1816f034a06ac0ad809b03861e043ba93ed114a1bb2015c0210cb2044437a82fd004a002c01582c3006a00de0e4800e806b002c012802102220bf432c802b058600d40c18328806b008432c834300160444012915305fa00ac00183910cca015c05a8f8d022a09da015c1110a96120c07386890a8a003c1c8866522a60d0c02b80b51f19008608882630042044402b800b004a05bc01b915306860834a24802b02ca198c02c835b04a64d3c01a85eb0f465a9a02cc1111aae42647b8403780420a4400583c7049a0a3419482c900b60d42010c11100ae002c010854b0b5213b4bae967f069e57b2010c11100ae002c02c80370042195438186610ed1016625e8457094100de162802522a65aac152802b0e12115c260402b849a17a41c8866503c50096012856502221574015834b0382015c19a80250aca158c088855d00560d2c00580370a1a12840b68f9d261216c201bc6f5006e0b0c286859e806f14342d4402b804a15742b1856500aa00dc12d8059058200aa02cc18b115e07d201bc03700b100ae01584c080b300942b2855d022202141f284be806f00942b285630a7e0c447ce88af018900ae2868524804b00dc2ab802b004a01540058059068222bc33080b72bfa018a05bc4d1058218440a6842129b212ba031c5252dea130202cc0370aae00ac0128059001e1c0c35d866100aa002c1ea901f01e2076c1d6925706ee0d6cb98870480b300ac0078025068a1ac201bc02b004a00dc1a08474806f00dc0008111004a0f54020c6c90e9900de0158475005600942b3811100aa4e9c1c7980900820c9418d93770e2a00dc0cd819525fa18ac36a84cf2aa208649ce83ff0151010601293a706b60d641ea8041041a36f4353819511a90106012802b07aa1b0c02a800b04ba588c0bd402b804a00ac8ce4037822247bc7709611024500ae2ad802513c204443a6808507aa237caa4834506090096031802b0ab615840208037068600940304047855a3ca2012c02b006e01040058025022223ea012c63b0686156c2b08087041a5aac0bc823d2842011c0fe802529da17a405b8059015e1f02023c111008e0112034c11123de583477040638056156c05c4061848a091c6f981808057002c0888041006e015caf98343032e06740078703024a3bc4775813700d23bf40318f0123ae3bd4030860d017a13642ab834b01860b0c32a82070f321d9cb57802b2fbd030e0eb84ec817b19841054069832e3bc40ce8eeb0686003c3818069059a3c02034c137046208dc77a8ef3107e00043228f050cc213642d94063808200dc08880572be60d0c0078703050a027c2ab82a4808301042ad85610a7e002c088834b00d22d1459f806300fe2d2a034c0bd02220d2c061806929da27e422040c393f22d6205ec2eb00c602f43568b58817b53b4034c2c508ae2cb2031cb3f058a53b45914041822201042ab834b0222015c0e083190591)))) (q (q (ReplayFast.packedGroup 6 0x2440d483410186556c05ac1d501ed02460be8369016a02840a280210056018c019817d00521a84048810b02c23e841658fa2812307641068683037e08fc3008090816b05f40198539016a037408bc06301e2022407f93a125f903c60318055005605148bb8e030042045c9de80ab1fbd037605a802b00c600a43968005028a015c07b91770baa164cbc8954b0b065f4a05ac17d06d100ce0be803311b2018e1a180a4806705f48eb8033065a0d0414e883504fa068c05a826d0c3e018a05ac0290e5a5874440407787122812019c6d323ba00cc031d299050900ce0be92912ed6068a014c0330b2e048401986bb0e4a00a2019c0290066001435d800502fa155c39680ff06824bf40d482d3044500ce0be81450042018c2ab807700ae3ffc01981a309fa03c203bc06306820eac2ab802902fa1c9c03b88d923ae069c4a3814902d901de2ab817d02e614e2031c0290d761c9c07b403386860372014c17d0296018c1a08343005200cc07b8557034613f403e403380c60d0c1a080290296001435d818905a6155c3478175117200cc0dd93430b7e0b5c1d891d700ed018e031814b016a001435d40b581ee22bc35d4063829605f42ab817123ae14e4a6d86d10da615b405a8145004205cc4c7838f00c502d60be85570a721b44ba3800524ea59c405a80fb01420c320b8c17d118a0cb436886d30aae05c4a6d856d131e05d6b3882f50d2105ce2ab86d1028a008493a9671012105c60be855711b206a20b6c6a32ce25cfc12187108297521c2db86ba807f297c01f8a790296115c546414b828a052c509803f024e29e201fc14b1426051401f8a8d0ac205b412a931f15261ca42d6416d828a00fc9488a8c807f05140b68a6d2a922a4c1c28341296a215c4008851227e0eac26c814b1426250c12a855b02fa3b540d48dc1007e1b0c0c2416d82da59d4549416d828a089413082548297297c0a294c314da052c53c83a31bd60954594968d1525052e0a2837d2986507453640ed851203b451c814b147e115c51a414b8296051439280f504aa0514266858b0ab629140d78a07119203ba0a5c0f504aa05140a59487147d052e0a58a452dea28d20a5c0f504aa16dc0a241278436546a076c0f504aa049c52280ed071e550c0a2412781ea09540938145147e37ac5038205146e0ea40a58851227e1c7c36180ed0ab605f41a083fd0d25052e8b98a34824f051407a826704a903b60a2859706ca0d9c1ca83ad075e0eac5198a07146e1b2c07687290e3e29144319149296628fc2c58553099a1624235820081db0514076853f0b5903b61d58a370d960e5451a80ed040503d651a82d5028a03b41c180f5148a4c7c0c88a07298628da07ac1452a922ca451b9309140d03b60a286a30d561e5452240c185b2401205ad0e1219a0ac486a408387520e742a5406f8cee120a015c083029600ac0a283b302ea015401089d500dd020e0158083029605140768021115e01bc257829905fd020e015814b028a02d40608383010603b402a81eb01fa0bfa060c0550a49020e05a802b067e052c0158145076605d402a802103961494072808310b645cc45784d0816b00ac19f864b029605141d98387018205d401081cb01ca020c3d4827303ce5a847a682bb041a5742041c3c50e8606cc9bf8126805702d4276802b010615148b98851227e52ec0b884828057052c01581448107052c2768383028a008407684e906961b240a286630b2613b402b80f50986160c34d86a30dfa120c36e83eb039e194c29f82d910c60d4cb96808281eb0514ac98173090502d605a80f50296015c0a2839d13ae567c33540f58296015c0e080ed09d20c8a05ac14b073a051402b81c111ca275c3ea87d7227e26bc3ba914901ea1da48be80b5064103d60a580f50289052eacf82b507ea03b41d984a50c81001e1ac800681db0eccaca814b02ea1c0c0b693a706825a841ac80ed238e1aec330862b26a2214442d83c503060514042802121623f5428b849f0f99060e0a5817507ea088c4f881a1035205242b38999115105b615a80f68297052c08880f702da060c02a84d08307044445780f682db030408880f70766567c6af85690b3a2764275414b828a06f41fa859d0c220e9cacf85690f1613aa07ac70701e903de1318145038200840a5805701ee05b42d48483076e59fcb8f877306a6585a0b6c145004207040a580570dfa0ef43ea87d7227e1dd4a5d855081ef015c37e84ed0a3a03da0a5c18302da052c0a281c100420e740c38057077a1f5c3ba81b50d36063cac28524831f59fc2504187873a008438397ad2c264fdc3ea87d7227e26bc3ba91492a3e1c8405ac6950169060e0b8816d854a07040a28703001e015c010816d03060b220b6c39d077a1f543eb91450eea486c0b6967f0a9d060e27685a90a9659fc3b991450dee4c64241418181420c3a0bdc145021600840b08fa4822f3da408b8f9e805b00b4ae78b3882f33bec167902482d30bbc781416782ce2ea20abc1110d7a09220aac68f042e048a0a6c14d1df60b84780414d85520bbc814413b96b22d6c4ec8b3e82732d6c59f931f155104de5ad828f038a2d62028cb5700a22c9a08fc11f055a0b3c791411f9e5a0bbc877411585de0b6c8794047808e43ac1678f1e808f0bbc023407da066412c03e8f0882074c5c45441018c3e) (q (ReplayFast.packedGroup 6 0xa0bdc221000505d60e3800282e74e2400141719322000a0b6c35d000502fe05f8002825704ac001416b84fa000a0b2c6b50005058e273800282c31d64001415f9192000a0aec3170005056e1ec800282ab544c001415399fa000a0a8c2290005053e48c800282971e74001414592b2000a0a1cd83000504c6aad8002825f53b4001412da986000a090d19d0005045e9488002820b498400140ff8d82000a07ec597000503ee2d0800281f3154c00140f78ac2000a078c55b000503762c5800281af159400140c78e4a000a062c599000503063958002817b16b400140b98b56000a05bc5a7000502d62d280028157168c00140918b1e000a045c58d0005020e0fc90c680d7000c03595130146020c81a812101e60ab48134083800601aca8980a300060484079806f859607e4812406b8f22000ca8980a3024203cc073406780060bcc16580eb206d015e82282cb2075015602a82ef05c23cf202ad0ff05523c82010d24b12c5005623280fa801f24e41204003802a003c010800301061552001c01500aa003c0018145004211d403385e32b96039402b81d280cf59d4326821080af5d8409983ad0115005600180bd00ae051407f818b074e01ac03780150122058c30380c7000602f4010842107060e9c0a2834100ce15a4a8a89d910c616743ba972f0372052417282df108e0b641f5409180420d0403380912d1a1612048c09105c64c7c2c04091a63e1642033c00300ce051200ac06f0042000c05e8057028a03fc00a8421012245ca00ac003017a015c0a280ff03160eaca5d886906821e1c1e680ab002a5d8409881331146079408b83fc802b0d640108003028a039400a97ef02b6231419580710c56088c4ce40ab8042000c0a285db27fe034c066801502b901be00180bd00ae051407f818b00d6149412580210a9e0eac25e833f02d60d6405b406780ce001202bc05700d6130c00180bd0e5a00842a58249202213e415e406b80ae000c0a28021017a5fe4124854b0e5a0ea42769173049e21442b5913f000a54fc05193ff0ce201bc07c868d0172053a033c17d03b9015e1dc8003017a1cb402b86910c961a3c338806706fe01541ce80211d2e53444a9806b0123463c09640698d221a3c0998135042e05540dd915f0ac6493a02bc0690042015c2c289f70a9d015e03483b900aa0e74048806b11ae015cb66848481230ee4033837f000602f4396839d015645f2034c3b9000602f43968069012102ae338868d0c963a5a048c3b900ce01541ce8021000a05f42ae863d0c6a18e429c86c30da2024c38f886322925344325868d0cf20312034c3b900aa001431e8639089a0ee402a80050aba05f400180bd00d2133404885010a0a49dc41a409187720524186890a80d30ee400180bd0549015e00180550042015c033839d028a024403480048123000c35e814480d3028c09780bb1c7e5f843b9913f00d604b202bc0670006051474287730efa21743ba87d700ce0dfc89f840f020a370202ac65d0122000c0a2806700d20dfc02b8055030222b2048c0210aaa019c041d6750a9d01f61bd8f11059e42aa034c0670b9e59d42764067800602f40078067068612ba033c003028a02f404b84eb001e0df4010842111ae0cec43f818a80af00840414055800602f4a244053af6200ae02181f0804300ac12f8003028a0fd405e830107e60a92001c07d0222098c0018057068a008408880550d8e5fdc02980fd000a02140348067018101a66f7900104d6400c15c82b11dee08e480340678006015c1a280211ffe044402a86c72fee3f7c033854f0996108417495fc80cf000c02b834500aa019caba806880cf00840018fdf00ae044402a86c72fee014c07e8005068a3ffc0cd81951f5e021c173818b0426149202bc0030042044402a86c72fee014cb298fdf04c60d0404840038622044402b800300cd015e001811100ae0b2425e918b001e00ac1a6409181563ffa03ec1110056098a039c5f91299011e0be80050aba1c94023832d0d164b84414404782fa0cb4369836b000a1574023867d0b7a470441440478b2e13342c595ab0cf900a6a5f845c803b057c1f38166800f1174a5b924a800b001ca7a8005000e00740998135005200cc024817e8067047ca0382a2805304d409980af02fa155c06b813d036201f403986cf07c206ea00ec2ff0289001601980070052018c0238005028a015c91d801d02c9011e0318033000e050c050830d289100ceba3800782fa00cc2ad85570122011c05a83ab01ba022405080ff000e4e9a06ec0290066156c2ab8091008e00ac05a83ab02fa5b2433092fd01e208340bd4091868202d2023c0330ab6155c05a80470066155c0be80dd029603dc048414b81ba00cc2ad8055008e155c0be814b01ef475c09192bd080d0376019855b00aa011c2ab817d01ba03dc0a5c243065a37bc291812281ef475c0919421048d0376019855b008e155c014809123ae048ca1085f90d164eb42de85bb0cfa1c9c07f81450cc2008415580ab20d902462ad802b0aae14fc0be832d0d86148c09183e909420d4425e8dc10d5a218c3ff815109dd011e01985570ab600a40be80b506821c9c0488661008e383c99640c38c7e4ddc0a94091a5aa0682019c0c302fa00cc29c809103761b4c01484cd29b615b427f85f3036218fa061c17d0066) (ReplayFast.packedGroup 6 0x2c61778efc815f035c0d140ab81560b3c78140aba07205a405580af016202cc05682db223502ce05897f523c2002408b97b0816302ac87d861f015e050c08a40af81563c7479c85f30c3e02bc33a8404815f022c30f85f32fea478494c80fd00123ba420380f9016a1a0c2538f3e81570aa478e80ab01d63cc2055c0ab01f2148c82b86e11e824b2c13740ab815613d47a08e0f259902ae20c80ab082d02b607880f702861064055c5bb05f502a622c821e81470b347e14099859a0aa479540898d924422020c017008101ae06080bc80bf1a140a7405580aa0b6c1658f2c80ab3cdc167910a8083015405e813500b601040dd868300be01ac167903480d73ccc2518f2480bf015409a805b00820b6c1658efc80b70374045943680ab039c0808056808302dc07e829e804f1e4402b40258d0a009402d805101ee0654bcb8123262a01543b581330081009602d8685018e01ac02880270e9a017c06480f70d764bb404c924b004a1b2485482e12179017e02d8051004e1d3407b806b018e1a14060812301121aec02f40899be603dc0ce824503be47bc009c0130831017e02886850e9a03dc06380c101f614fc0d0808900bd027e36c880900a9022619980510d0a048c6f9874d018e027c36c808900aa1cec8f78208813f56d417586c913d9026604c902e80bf03dc43681230ed6073408c824914b64c7c507402780a20a7c02d80f700d6031c34280c1004e027c070886c804f03dc3258027018e03ec05585f70d6e017c34c409f813e0b84156910e813f43ac16690fc81330b848274095853e048a036c29f019101ae02d80f72f2d017e24582752af5016e02d868501cd016e43a8685037609b400e9796809b0bfc178803e808f4d6c04f8132803b045c18a822680175ec411a804d0355000e07e80f102aa002c00180a7013603c4202840306ea011a005c0030016029c00e823b01e202f40b280ef01fa02dc04881170d061aec809902d205e129c3728028803b03c405380e6801703c400180a701ce03c407e806b02c601440b98003014e065c0fc8117047208ec00e800d287e0694a0790348007000c078863101fa02dc0488117014a03c435d8828800701b400190290f2203c407e80b70122059403681170a6624f417590ea800703c407e80b7012201b40b2811700d6025400184550a664b74361893d000e40f2001c00301e2058c028817301fa01ac0058099007d002e07880a508be002ca1c805a801703c405281211daa06940058531212d000e07880bd014a048422f8411013a03f405b809102c601440b9811700be06340b580a30da2000caa880a90d76180a054c093037e0dc2001c0030f6e0562051c0f1014a03f405b8091022e58b402d405f814a03f4078806b1daa052c02f809988fa413202fc05f007d0256078806d000a02543c880e6812b059407e8533260e0aba036c117012a03f4078806b00da029480a4095846a03f4078806b00da40dc37980fd01e201ac03682352202055446086ef220d01b6021806d089e02a200ec289003901ce06c80df016605ca02fc05f16e22d440398b6a81070a2404c893f02cd01ce1cb84da80cf13340c24011848a0044123405181e202f43428131022e014403380f1017a09b40cc818d02d64b8402dc0f11051014607880bd0d0a014407880bd022e016c04192e1006d014602d808301e20694098808b022e01cc05e8685012a117c02881af0de20dca04ac53108a1020e098808b022e01cc07880a5069208ec073405b81e2068c0d5817d0076016c041809480ef4d2c03b4095826203c40458117286202f4044c0c10159020e078806f8d0a02f202dc0f100b602f2033c04d23d501662ed80af0265014603781b0802f028c044806b01fa10640288067002e19c40418095035e0284052812100b10256051924f0d15020e03580fd0d79014600b867101420294033812900d6028c04a808900a237dcbd885df083e0adc07e82a080df0b2c041405780de015a02cc2d916b5014604480a300d603f420c805100af409c156903480a301ac07e808901461064037401780d603f405e801701461a0c044841900ad005e04480a300d603f420c81b7017a031c03580fd0146005c04a8089083203242038325014202948ac8450802f02f406080a100ce01ac07e856d0aee005c02c80cd01961af45d88051012d016633c80a3011201ac07e841901420294033812900b215dc0888755027a05bc0749631036a202435e909722424f2c84740178146022403580fd083202f40608067018a15f42bd8577014202949619131267e005c3aa816f036a202489082cd2211005e05080a50146025406680cb0162061c0c6832d0726005a033c0a300d60254050816d04f6019c05e8685273e4de40c4814480cf05b4051808900d603f420c8066836f06dc07582cd220906de88e82cb221905b6051809502da03cc044806b01fa1064064827b017a0304051809502da03cc044806b01fa106405086b30a060dca0dac6d901d60b2c47941b1a19e0ab486441af835e439c16690f0835f0ab41709100808f063c266818d030d000e0238002835b44b40014127824e000a0d3d3950005008e011800281d303a400140e181c2000a0cbc69d0005063ec01800280bb0174001418b9ed6000a0c3c36f000506169c580028307099400141818566))) (q (q (ReplayFast.packedGroup 6 0x1c002800d1bee015a006c1530082001c01e9373000602ecb1e80130d861b64192861d001a06b40b780630c7e1b540a4818d011e1a7c462862f064e05d45d883950e3e218c3ba81b28027000c02080bd01021d32006c04712d5001e0208005011a493c003804903765ec40a980bd0d06004c067800d02164264019866f279a51040f9400d800a001c00981bb017a1a0c03e80c10082023492780492f62054c2f9800d002a0064310801a80330104002808d009206ecbd88153249e02f40608683000e17cc009801500fa0034067863f0032006e0aa889500f628240938a46803308bc0d481ab00ea04f200ac2b70236038c3108287045a18fa009c003000a06ec00380bd0d0601f403280c1018e0104046805b249e043402497b102a617ccbe9961101b2003400d825701ea004c31f8093099e006403d8015056e56041179552802b0afc835811314ad004e310863706f100367738125023a0b2c7724007811a0bdc0dd40058006001402097d308310016001800526aa5fd49d840058082004a001c0fd01e205540018005000e045c2008903000e000c08b82ed23f603c44ba4007800e000c078800d002a02348f080f101fa0594bb58812802b000c00680f1004d0036078826d00460322003c0f101ba133427f8003000a03f400388610281001e07880fd001a056c003400d80ce063c0c68014800f03c406e84cd09fe0b4c001841b04d9000e06b8003001a06ac0d4813f02ca00ac0bd8117017e014435d943f0041000e06b8165001a00ac0bd8117017e014407e805d014e027400180170816062c299817d23aa1b0cb168903129a07ec01680db01be0964003902f1f3240347f58e4b1ff100ae0c192dd0047102c001400d82f6045c06b8349006205ac006812d0056240c13688830811003606b80bf022e0d2401880230d76059407e8535082605ac361817b00a20032017ca0f301620c2014c6050206025a006c021287e006c006811102660394087829100523c1482a900d005e40bca1885e71fd5008609a80212f1a5d3c01a4021a49600fc01084811eb500c606b803b02f6045c1a4817d005609b4a18824102f6045c1a480d702fa00ac13681bb0a6200c472c97dd12e900c61a4813502f6045c06b817d005609b40dd853102ee0ccc02e89752fba011403b402b80ba18f41a34025a49600940e88a9914de0df40c8402594f609242a1953a8003000403480010056035c07b80250062031c03082ed00d900c601280010056035c07b80312f2e0bb40d3806c8063000401580d701ee022c0298060804b000406b80308003067c0158001004a00e406b80f101ee4bb4192922f019203dc0788325245e1b640968195033e035c34292ff0c3a021c08584970136023c0a8862f00e5009607b80a9000200ac06b808325da032407886d901ee02a406b8025033e04840ca92ff046608e44628251050e037c01640838056067c01cc12101e20a2a000c0f108a600ac0cf812101060654078834b00720002041c0f101ae03dc192922f021101c600f813a80c30184036c0d701ee03c4034806d01ae0bfa036c08504d2492c81e406981ae03c405697f50299018607b86bb01ae03dc04580c700a711c405c4047899e1a5c0b840398fc23f4a019c071020d00c60bc82ad016100b624b80828057035c0788031005600b40508a2d0ae100b606b80f1008e00ae018803301ee03c406b802b033602840168297245e46ac35e8121051e1abc0518fc4805b035c078806c8057035c07880f7006600c4030813302221b6404f94210056542c34580ab289a5164404809920fa3c2c85e802d1e7900c601980f701ae00e401880a1048e50840624031807200cc07b80f101ae014c0348031018901a6015840680a700e401980f701e2035c029813502660c9404a80f30bf20794a88868a80a716f42dd80390066035c07b80f1083a032407985f90d1619f419280d0807300cc090803901ee035c02980690336065405080c30be217d404880e110da3f0483990cb05ce2cfa048c091018e17ba034c0d701e2011e02380f700a602ca018c19500620322019c0d7033e03dc01980f301e201a402380b3807205e2034c133024601a4a2680250d1500ce0cf813501ee035c06980b3006603040bf40338166067c09980d7018200ca059c0f701ae02d4a1080b2816b02dc06b819f026a493c07880cb008e02d2065c19f018b035c0788094816f067c09a80d301aa04cc07b80f101ae02ccbd886bd016e0d0c03480c7176204dc04b40b7868e0a5412040b3833e035c01c80f1053e05e201cc0f101ae0ab4177829f0072067c77e403987d202cc01c8497019a221c06b80f1053e0bbc1568efd017603dc078819b032a02843aa814706b20d8435e83cd027500e606b80f1053e0b841569037016e035c15680b301e20a7c05881951f92067c0cd80c50be23ed481e80392029031606b819f014204840ca80f701e218fc9bb80c30c36188434680c7018a032c18383032119032e4e89084818b22246318c6500fe31a205bc0d701e202cc14f82ad08fa40e2059c0d701e20a7c05980d707d2048c05ac685023d02ce05980d701e20a7c0508195033e0b8415686630cbe048481b80f701e2035c06186b326ee007c28186af222d02ce06b802501e202cc14f82e1055a444a059c0d7004a0ab407880472081) (ReplayFast.packedGroup 4 0x402e80150012022c0af80130d92545443291b700964c7c5304013941e01fc50a400980260054000800b0c7a035c053826d2862002402e800508161b24017812d048e0ccc0124015801a000402e80dd02be004c507839d2d1a282a009c00100ba003400581e10716000431e80d7014e09b4002800300220ccc1048320801b002c002840b0002002402e824903a22a6406e815f1436049c533400b801228c4006800b13122882006c009000201740ef81531409002e000805d144900260008007818e0572002c00101ae029c47c4001800e00040358005000602f4004800b011a06ec342814f23de479c00a400b80820d2c0528063032608ec36c80128013000cbfa935d000637cc000804100d60014136800b0116053c082876b0832105c9aa821d2f1a002400d950a801700741e44007801a002c00380032fea4d74008401380f20b340758088800f0004140800b0026013c003401380260004002801923de005200cc00100dd005602081ef01d9004e00a800b80060004113800a801b0004001800d044e002c006c0010082013400680010502004c00ac043000d004e0008005001a06ec02f8054801b000400194bd25d200da005c00100ad001e0008163017a001400593790d0a4222002c001000a0a04003803d001a5ec40028056801b)) (q (ReplayFast.packedGroup 3 0x539c14c88632ac62bea003c00b2bca0022002c001000e000400580d7001a029c31e800504da0d54008400d8016000c0068ab5073a5a34552400d80160a4c00440038016000c09689208017000402e80030696002c095800d025a0d1a006c001000601741a585db017604ac19980d702ca09ec00b805927fe003400786bd02ae03740fb871915fa30a429386ab015e0524014400d8006000402e834b00161712004c009001a003e005800100ba176c05d800300e10036005800101ae09ec02e800302c2007c09c8096801700042ed80d7002e4ffc001863d000a09b410b868b22be003c0c080fe8013003400580050816) (ReplayFast.packedGroup 2 0x68003000201740058009000a001c25a8af8801b001400683a90006000402e800b001e2c0414c8afb0a1a2b6a007c00100ba002c004800301160444007400d801625fc006400f825e198c1eb8adb07be2bea006c005001a002cac28008801b000c000805d0016001c55d812f1602)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42160 : (runProg 6 (evenMask 217) (s42160,get4 s42160 0) p42160).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4473 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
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
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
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
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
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
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h39 h40 h46 h60 h63 h64 h76 h78 h80 h88 h90 h103 h104 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s42160 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3710,(R (R (R Z7424 u16 16) u80 80) u88 88),(R u1 Z3 1)⟩,⟨Z953,Z4703,Z953,Z953⟩,⟨Z1759,Z5549,Z1759,Z1759⟩,⟨(R u113 Z2558 113),Z6396,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z164 u20 20),Z4002,(R Z7566 u64 64),(R Z164 u20 20)⟩,⟨Z1140,Z4857,Z1140,Z1140⟩,⟨(R u40 Z1940 40),Z5718,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u120 Z2868 120),Z6564,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z340,(R Z4318 u90 90),Z7776,Z340⟩,⟨Z1365,Z5266,Z1365,Z1365⟩,⟨Z2184,(R (R Z6044 u16 16) u80 80),Z2184,Z2184⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6787 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z551,Z4490,Z551,Z551⟩,⟨(R u29 Z1505 29),Z5420,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2323 109),Z6228,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3462,Z7020,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3762,(R (R Z7442 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z984,(R (R Z4786 u20 20) u90 90),Z984,Z984⟩,⟨Z1818,(R Z5596 u90 90),Z1818,Z1818⟩,⟨(R u113 Z2605 113),Z6436,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u76 Z184 76),Z4031,(R Z7643 u88 88),(R u76 Z184 76)⟩,⟨Z1169,(R Z5193 u20 20),Z1169,Z1169⟩,⟨(R u40 (R u39 Z1980 39) 40),Z5774,(R u40 (R u39 Z1980 39) 40),(R u40 (R u39 Z1980 39) 40)⟩,⟨Z2942,(R Z6600 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u40 Z366 40),Z4352,Z7821,(R u40 Z366 40)⟩,⟨Z1396,(R Z5313 u20 20),Z1396,Z1396⟩,⟨(R Z2215 u47 47),Z6082,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),Z6846,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4526,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u29 Z1565 29),Z5447,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2467,Z6284,Z2467,Z2467⟩,⟨Z3506,(R Z7109 u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u65 Z64 65)⟩,⟨(R Z1038 u88 88),Z4807,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1834,(R Z5632 u90 90),Z1834,Z1834⟩,⟨(R u49 Z2682 49),(R Z6476 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u14 Z261 14),Z4215,(R Z7685 u88 88),(R u14 Z261 14)⟩,⟨Z1204,Z5215,Z1204,Z1204⟩,⟨(R u40 Z2045 40),Z5968,(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R (R Z2998 u90 90) u124 124),Z6668,(R (R Z2998 u90 90) u124 124),(R (R Z2998 u90 90) u124 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4395,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u76 Z1445 76),(R (R Z5342 u20 20) u90 90),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨Z2243,Z6120,Z2243,Z2243⟩,⟨Z3335,Z6875,Z3335,Z3335⟩⟩,⟨⟨(R (R (R Z746 u13 13) u16 16) u47 47),Z4561,(R (R (R Z746 u13 13) u16 16) u47 47),(R (R (R Z746 u13 13) u16 16) u47 47)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5476,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2509 113),(R (R Z6326 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3570,Z7254,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3881,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u1 Z102 1)⟩,⟨Z1101,(R Z4831 u90 90),Z1101,Z1101⟩,⟨(R Z1866 u104 104),Z5670,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u120 Z2773 120),Z6524,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4262 u20 20) u90 90),(R Z7722 u64 64),(R Z298 u78 78)⟩,⟨Z1315,(R Z5240 u90 90),Z1315,Z1315⟩,⟨Z2151,Z6006,Z2151,Z2151⟩,⟨(R u60 Z3054 60),(R (R Z6733 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z529,(R Z4441 u90 90),Z529,Z529⟩,⟨(R u93 Z1489 93),(R Z5373 u20 20),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u76 Z2281 76),Z6178,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3397,Z6948,Z3397,Z3397⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4603,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5521,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2526 49),Z6360,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3632,(R (R Z7400 u16 16) u80 80),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3719,(R (R (R Z7429 u16 16) u80 80) u88 88),(R u65 Z19 65)⟩,⟨(R Z960 u20 20),Z4770,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1763,Z5566,Z1763,Z1763⟩,⟨(R u49 Z2577 49),Z6408,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u76 Z172 76),Z4007,Z7586,(R u76 Z172 76)⟩,⟨(R Z1144 u88 88),Z4863,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1957,Z5732,Z1957,Z1957⟩,⟨(R u120 (R Z2888 u88 88) 120),Z6576,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R Z349 u103 103),Z4328,Z7780,(R Z349 u103 103)⟩,⟨Z1375,Z5272,Z1375,Z1375⟩,⟨Z2188,Z6052,Z2188,Z2188⟩,⟨(R (R Z3183 u46 46) u61 61),(R (R (R Z6792 u16 16) u64 64) u80 80),(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨Z558,Z4494,Z558,Z558⟩,⟨(R u29 Z1509 29),Z5426,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2328 109),(R Z6246 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3467,(R (R Z7069 u16 16) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3769,(R (R Z7447 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z1017,(R Z4790 u20 20),Z1017,Z1017⟩,⟨Z1822,(R Z5602 u90 90),Z1822,Z1822⟩,⟨(R u113 Z2615 113),Z6444,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z190,Z4044,(R Z7650 u88 88),Z190⟩,⟨Z1186,(R Z5197 u20 20),Z1186,Z1186⟩,⟨(R u39 Z1990 39),Z5797,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u60 Z2958 60),Z6638,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z380,(R Z4370 u90 90),Z7840,Z380⟩,⟨Z1408,(R Z5317 u20 20),Z1408,Z1408⟩,⟨Z2229,Z6090,Z2229,Z2229⟩,⟨Z3306,Z6853,Z3306,Z3306⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4531,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5455,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R Z2484 u80 80),(R (R Z6298 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3533,Z7138,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3860,(R (R Z7472 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z1042,Z4814,Z1042,Z1042⟩,⟨Z1838,(R Z5641 u90 90),Z1838,Z1838⟩,⟨Z2731,(R Z6484 u88 88),Z2731,Z2731⟩⟩,⟨⟨Z270,Z4226,Z7690,Z270⟩,⟨(R (R Z1224 u20 20) u56 56),(R Z5222 u90 90),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R u45 Z2084 45),Z5976,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u63 (R u60 Z3005 60) 63),Z6690,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z459,Z4401,Z459,Z459⟩,⟨(R u29 Z1468 29),(R (R Z5347 u20 20) u90 90),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2253,Z6134,Z2253,Z2253⟩,⟨Z3351,(R (R Z6932 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z768,Z4567,Z768,Z768⟩,⟨Z1639,Z5492,Z1639,Z1639⟩,⟨(R u113 Z2513 113),(R (R Z6334 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3585,(R (R Z7298 u16 16) u80 80),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3885,(R Z7503 u88 88),(R u65 Z116 65)⟩,⟨Z1107,Z4838,Z1107,Z1107⟩,⟨(R Z1870 u104 104),Z5678,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2778,Z6536,Z2778,Z2778⟩⟩,⟨⟨(R u39 Z309 39),(R Z4270 u20 20),Z7735,(R u39 Z309 39)⟩,⟨Z1322,Z5247,Z1322,Z1322⟩,⟨(R Z2158 u46 46),Z6014,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u60 Z3061 60),Z6743,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z536 u12 12),(R Z4447 u90 90),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1493 93),(R Z5380 u20 20),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2306 45),(R Z6188 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3417,(R Z6971 u88 88),Z3417,Z3417⟩⟩,⟨⟨(R Z904 u20 20),Z4651,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1712,Z5527,Z1712,Z1712⟩,⟨(R u49 Z2530 49),Z6368,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3639,(R (R Z7406 u16 16) u80 80),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3733,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R u65 Z23 65)⟩,⟨Z969,Z4774,Z969,Z969⟩,⟨Z1799,Z5575,Z1799,Z1799⟩,⟨(R u49 Z2587 49),Z6416,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u76 Z176 76),Z4013,Z7630,(R u76 Z176 76)⟩,⟨Z1148,Z4871,Z1148,Z1148⟩,⟨Z1969,Z5741,Z1969,Z1969⟩,⟨(R u120 (R (R Z2892 u88 88) u104 104) 120),Z6584,(R u120 (R (R Z2892 u88 88) u104 104) 120),(R u120 (R (R Z2892 u88 88) u104 104) 120)⟩⟩,⟨⟨Z353,Z4336,Z7785,Z353⟩,⟨Z1382,Z5280,Z1382,Z1382⟩,⟨Z2197,Z6060,Z2197,Z2197⟩,⟨Z3205,(R Z6822 u88 88),Z3205,Z3205⟩⟩,⟨⟨(R u76 Z595 76),Z4507,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u93 Z1535 93),(R Z5434 u90 90),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2360 109),Z6256,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3493,(R (R Z7073 u16 16) u80 80),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3794,(R (R Z7451 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z1024,(R Z4797 u20 20),Z1024,Z1024⟩,⟨Z1826,(R Z5610 u90 90),Z1826,Z1826⟩,⟨Z2628,(R Z6456 u88 88),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z226 65),(R Z4202 u90 90),(R Z7657 u88 88),(R u65 Z226 65)⟩,⟨Z1193,(R Z5202 u20 20),Z1193,Z1193⟩,⟨(R u40 (R u39 Z2031 39) 40),Z5841,(R u40 (R u39 Z2031 39) 40),(R u40 (R u39 Z2031 39) 40)⟩,⟨Z2965,(R Z6650 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4378,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1412,(R Z5322 u20 20),Z1412,Z1412⟩,⟨Z2235,(R Z6100 u64 64),Z2235,Z2235⟩,⟨Z3318,Z6864,Z3318,Z3318⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4536,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1590 93),Z5462,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2490 49),(R (R Z6306 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3545,(R (R Z7191 u16 16) u80 80),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z87,Z3873,(R (R Z7477 u16 16) u80 80),Z87⟩,⟨(R u93 Z1077 93),Z4819,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1852,Z5656,Z1852,Z1852⟩,⟨(R u120 Z2762 120),Z6496,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z285,Z4235,Z7699,Z285⟩,⟨(R u29 Z1255 29),Z5228,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2116 109),(R Z5984 u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3041,(R Z6698 u64 64),Z3041,Z3041⟩⟩,⟨⟨(R u14 Z478 14),Z4415,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u29 Z1474 29),(R Z5354 u20 20),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2264 u12 12),Z6148,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3357,(R (R Z6936 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨(R Z774 u80 80),Z4572,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1655 u80 80),(R Z5509 u90 90),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2517 113),(R (R Z6342 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3596,(R (R Z7305 u16 16) u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3982,Z7520,(R u65 Z126 65)⟩,⟨Z1116,Z4843,Z1116,Z1116⟩,⟨(R u109 Z1906 109),Z5693,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2787,Z6548,Z2787,Z2787⟩⟩,⟨⟨(R u39 Z318 39),(R Z4286 u20 20),Z7748,(R u39 Z318 39)⟩,⟨Z1329,Z5252,Z1329,Z1329⟩,⟨Z2171,Z6022,Z2171,Z2171⟩,⟨(R u60 Z3068 60),(R (R Z6764 u16 16) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u76 Z542 76),(R Z4452 u90 90),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1497 93),(R Z5388 u20 20),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2315 109),Z6198,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3428,(R (R Z6981 u64 64) u88 88),Z3428,Z3428⟩⟩,⟨⟨Z922,Z4667,Z922,Z922⟩,⟨Z1735,Z5535,Z1735,Z1735⟩,⟨(R u113 Z2550 113),Z6380,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3651,(R (R (R Z7411 u16 16) u80 80) u88 88),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3741,(R (R Z7438 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z979,Z4779,Z979,Z979⟩,⟨(R Z1813 u103 103),(R Z5589 u90 90),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2591 49),Z6428,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z180,Z4024,(R Z7637 u88 88),Z180⟩,⟨Z1155,Z4887,Z1155,Z1155⟩,⟨(R Z1974 u104 104),Z5756,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2927 113),Z6592,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z359,Z4346,(R Z7796 u64 64),Z359⟩,⟨Z1388,Z5296,Z1388,Z1388⟩,⟨Z2209,Z6068,Z2209,Z2209⟩,⟨Z3209,Z6841,Z3209,Z3209⟩⟩,⟨⟨(R u76 Z605 76),Z4516,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u29 Z1555 29),(R Z5441 u90 90),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2412 109),Z6270,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3500,(R (R Z7079 u16 16) u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3811,(R (R Z7456 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z1031,Z4802,Z1031,Z1031⟩,⟨(R u40 Z1830 40),(R Z5618 u90 90),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u120 Z2666 120),(R Z6468 u88 88),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z244,Z4207,(R Z7670 u88 88),Z244⟩,⟨(R Z1198 u88 88),(R Z5209 u90 90),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u40 (R u39 Z2037 39) 40),Z5956,(R u40 (R u39 Z2037 39) 40),(R u40 (R u39 Z2037 39) 40)⟩,⟨(R (R Z2994 u90 90) u124 124),Z6660,(R (R Z2994 u90 90) u124 124),(R (R Z2994 u90 90) u124 124)⟩⟩,⟨⟨(R u1 Z414 1),Z4384,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u60 Z1420 60),(R Z5331 u20 20),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2239,(R (R Z6112 u16 16) u80 80),Z2239,Z2239⟩,⟨Z3327,Z6869,Z3327,Z3327⟩⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u46 46),Z4553,(R (R u14 (R Z696 u13 13) 14) u46 46),(R (R u14 (R Z696 u13 13) 14) u46 46)⟩,⟨Z1606,Z5468,Z1606,Z1606⟩,⟨(R u49 Z2505 49),(R (R Z6314 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3555,(R (R Z7199 u16 16) u80 80),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3877,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u1 Z91 1)⟩,⟨Z1095,(R Z4826 u90 90),Z1095,Z1095⟩,⟨Z1859,Z5663,Z1859,Z1859⟩,⟨Z2769,Z6516,Z2769,Z2769⟩⟩,⟨⟨(R Z294 u78 78),(R Z4254 u20 20),Z7715,(R Z294 u78 78)⟩,⟨(R u93 Z1299 93),(R Z5235 u90 90),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2136,Z5994,Z2136,Z2136⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z6712 u64 64),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4430 u90 90),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u93 Z1485 93),(R Z5366 u20 20),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2273,Z6156,Z2273,Z2273⟩,⟨Z3375,(R (R Z6941 u16 16) u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4595,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5514 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2522,Z6350,Z2522,Z2522⟩,⟨Z3616,Z7364,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3990,Z7547,(R u65 Z130 65)⟩,⟨Z1121,Z4850,Z1121,Z1121⟩,⟨(R u40 Z1925 40),Z5710,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u120 Z2817 120),Z6556,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z329,(R Z4296 u20 20),(R Z7753 u64 64),Z329⟩,⟨Z1360,Z5259,Z1360,Z1360⟩,⟨Z2178,Z6034,Z2178,Z2178⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z6782 u16 16) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u76 Z546 76),Z4473,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1501 29),(R Z5403 u20 20),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2319 109),Z6216,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3455,Z7002,Z3455,Z3455⟩⟩,⟨⟨Z932,Z4686,Z932,Z932⟩,⟨Z1751,Z5542,Z1751,Z1751⟩,⟨(R u113 Z2554 113),Z6388,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3691,(R (R Z7420 u16 16) u80 80),Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3715,(R (R (R Z7425 u16 16) u80 80) u88 88),(R u1 Z8 1)⟩,⟨(R Z957 u20 20),Z4704,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1760,Z5552,Z1760,Z1760⟩,⟨Z2574,(R Z6398 u64 64),Z2574,Z2574⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z4003,(R Z7576 u88 88),(R (R Z165 u12 12) u20 20)⟩,⟨Z1141,Z4859,Z1141,Z1141⟩,⟨Z1943,Z5719,Z1943,Z1943⟩,⟨(R u120 Z2871 120),(R Z6566 u64 64),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z343,(R Z4319 u90 90),Z7777,Z343⟩,⟨Z1368,Z5268,Z1368,Z1368⟩,⟨Z2185,Z6046,Z2185,Z2185⟩,⟨Z3158,(R (R Z6788 u16 16) u80 80),Z3158,Z3158⟩⟩,⟨⟨Z554,Z4491,Z554,Z554⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5421,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2324 109),(R Z6230 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3463,(R Z7026 u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u65 Z32 65)⟩,⟨Z985,(R Z4787 u20 20),Z985,Z985⟩,⟨(R u40 Z1819 40),(R Z5598 u90 90),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2612 113),Z6438,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u76 Z185 76),Z4032,(R Z7645 u88 88),(R u76 Z185 76)⟩,⟨Z1170,(R Z5194 u20 20),Z1170,Z1170⟩,⟨(R u40 (R u39 Z1983 39) 40),Z5777,(R u40 (R u39 Z1983 39) 40),(R u40 (R u39 Z1983 39) 40)⟩,⟨Z2946,Z6630,Z2946,Z2946⟩⟩,⟨⟨(R u40 Z369 40),Z4362,Z7823,(R u40 Z369 40)⟩,⟨Z1401,(R (R Z5314 u20 20) u90 90),Z1401,Z1401⟩,⟨Z2223,Z6084,Z2223,Z2223⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),(R Z6847 u64 64),(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4527,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5448,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨Z2473,Z6288,Z2473,Z2473⟩,⟨Z3527,(R Z7111 u88 88),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,(R (R Z7468 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z1039,Z4808,Z1039,Z1039⟩,⟨(R u40 Z1835 40),(R Z5633 u90 90),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u113 Z2708 113),(R Z6478 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u14 Z262 14),Z4216,(R (R Z7686 u64 64) u88 88),(R u14 Z262 14)⟩,⟨Z1209,Z5216,Z1209,Z1209⟩,⟨(R u40 Z2048 40),(R (R Z5970 u16 16) u80 80),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z2999,(R Z6670 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z441 65),Z4398,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u76 Z1447 76),(R (R Z5343 u20 20) u90 90),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u60 Z2245 60),(R Z6122 u88 88),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3337,(R (R Z6886 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),Z4563,(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5479,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2510 113),(R (R Z6328 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3572,Z7263,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3882,Z7497,(R u1 Z103 1)⟩,⟨Z1102,(R Z4832 u90 90),Z1102,Z1102⟩,⟨(R Z1867 u104 104),Z5673,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u120 Z2774 120),Z6528,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4263 u20 20) u90 90),Z7730,(R Z299 u78 78)⟩,⟨Z1316,(R Z5241 u90 90),Z1316,Z1316⟩,⟨Z2152,Z6008,Z2152,Z2152⟩,⟨(R u60 Z3055 60),Z6737,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z531,(R Z4442 u90 90),Z531,Z531⟩,⟨(R u93 Z1490 93),(R Z5375 u20 20),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u76 Z2283 76),Z6180,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3408,Z6950,Z3408,Z3408⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4604,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5522,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2527 49),Z6362,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3633,(R (R Z7401 u16 16) u80 80),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3722,(R (R (R Z7430 u16 16) u80 80) u88 88),(R u65 Z20 65)⟩,⟨Z962,(R Z4771 u90 90),Z962,Z962⟩,⟨Z1765,Z5567,Z1765,Z1765⟩,⟨(R u49 Z2578 49),Z6410,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z173,Z4008,Z7599,Z173⟩,⟨(R Z1145 u88 88),Z4866,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1960,Z5733,Z1960,Z1960⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),Z6578,(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨(R Z350 u103 103),Z4330,(R Z7781 u64 64),(R Z350 u103 103)⟩,⟨Z1376,Z5275,Z1376,Z1376⟩,⟨Z2189,(R Z6054 u88 88),Z2189,Z2189⟩,⟨Z3195,Z6812,Z3195,Z3195⟩⟩,⟨⟨Z564,Z4495,Z564,Z564⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5431 u90 90),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 Z2356 109),(R Z6248 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3488,(R (R (R Z7070 u16 16) u80 80) u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3773,(R (R Z7448 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z1018,(R Z4792 u20 20),Z1018,Z1018⟩,⟨(R u40 Z1823 40),(R Z5603 u90 90),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u113 Z2616 113),(R Z6446 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z194,(R Z4190 u20 20),(R Z7653 u88 88),Z194⟩,⟨Z1187,(R Z5198 u20 20),Z1187,Z1187⟩,⟨(R u39 Z1993 39),Z5800,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u60 Z2959 60),Z6640,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4374,Z7849,(R (R Z400 u80 80) u88 88)⟩,⟨Z1409,(R Z5318 u20 20),Z1409,Z1409⟩,⟨Z2230,Z6092,Z2230,Z2230⟩,⟨(R u120 Z3310 120),Z6854,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z4532,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R u93 Z1580 93),Z5457,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z6300 u16 16) u80 80),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3536,Z7139,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3861,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u65 Z69 65)⟩,⟨(R u29 Z1044 29),Z4815,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1846,(R Z5645 u90 90),Z1846,Z1846⟩,⟨Z2734,(R Z6486 u88 88),Z2734,Z2734⟩⟩,⟨⟨Z276,Z4227,Z7694,Z276⟩,⟨(R (R Z1226 u20 20) u56 56),Z5224,(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨Z2107,Z5978,Z2107,Z2107⟩,⟨(R u63 (R u60 Z3006 60) 63),Z6692,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u14 Z465 14),Z4402,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u29 Z1469 29),(R (R Z5350 u20 20) u90 90),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u60 Z2254 60),Z6136,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3352,(R (R Z6933 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨(R Z771 u80 80),Z4568,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1645,Z5494,Z1645,Z1645⟩,⟨(R u113 Z2514 113),(R (R Z6336 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3589,(R (R Z7300 u16 16) u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3886,(R Z7505 u88 88),(R u65 Z117 65)⟩,⟨Z1108,Z4839,Z1108,Z1108⟩,⟨Z1871,Z5687,Z1871,Z1871⟩,⟨Z2779,Z6542,Z2779,Z2779⟩⟩,⟨⟨(R u39 Z310 39),(R Z4276 u20 20),Z7738,(R u39 Z310 39)⟩,⟨Z1323,Z5248,Z1323,Z1323⟩,⟨(R Z2159 u46 46),Z6016,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u60 Z3062 60),(R (R Z6749 u16 16) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R Z537 u12 12),(R Z4448 u90 90),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1494 93),(R Z5383 u20 20),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47) u61 61),Z6192,(R (R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47) u61 61),(R (R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47) u61 61)⟩,⟨Z3422,(R Z6973 u88 88),Z3422,Z3422⟩⟩,⟨⟨(R Z906 u20 20),Z4652,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1723,Z5530,Z1723,Z1723⟩,⟨(R u49 Z2531 49),Z6374,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3641,(R (R Z7408 u16 16) u80 80),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3735,(R (R Z7434 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z970,Z4775,Z970,Z970⟩,⟨Z1800,Z5579,Z1800,Z1800⟩,⟨(R u49 Z2588 49),Z6422,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z177,Z4014,(R Z7631 u64 64),Z177⟩,⟨Z1149,Z4874,Z1149,Z1149⟩,⟨(R Z1971 u104 104),Z5745,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2893,Z6586,Z2893,Z2893⟩⟩,⟨⟨Z354,Z4341,(R Z7786 u64 64),Z354⟩,⟨Z1383,Z5283,Z1383,Z1383⟩,⟨Z2198,Z6062,Z2198,Z2198⟩,⟨Z3206,(R (R Z6828 u64 64) u88 88),Z3206,Z3206⟩⟩,⟨⟨(R u76 Z599 76),Z4513,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R (R Z1552 u78 78) u90 90),(R Z5436 u90 90),(R (R Z1552 u78 78) u90 90),(R (R Z1552 u78 78) u90 90)⟩,⟨(R u109 Z2361 109),Z6258,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3495,(R (R Z7075 u16 16) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3795,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u1 Z41 1)⟩,⟨Z1025,Z4799,Z1025,Z1025⟩,⟨Z1827,(R Z5611 u90 90),Z1827,Z1827⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z6458 u88 88),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4203 u90 90),(R Z7667 u88 88),(R u65 Z227 65)⟩,⟨(R Z1195 u88 88),(R Z5203 u20 20),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u40 (R u39 Z2032 39) 40),Z5845,(R u40 (R u39 Z2032 39) 40),(R u40 (R u39 Z2032 39) 40)⟩,⟨Z2978,Z6654,Z2978,Z2978⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4379,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1413,(R Z5328 u20 20),Z1413,Z1413⟩,⟨Z2236,Z6106,Z2236,Z2236⟩,⟨Z3319,Z6865,Z3319,Z3319⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4546,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1591 93),Z5464,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2494 49),(R (R Z6308 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3546,(R (R Z7192 u16 16) u80 80),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z88,Z3874,(R (R (R Z7478 u16 16) u64 64) u80 80),Z88⟩,⟨(R u93 Z1082 93),Z4820,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1853,Z5657,Z1853,Z1853⟩,⟨(R u120 Z2763 120),Z6500,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z286,Z4246,Z7703,Z286⟩,⟨Z1278,Z5229,Z1278,Z1278⟩,⟨(R u109 Z2121 109),Z5988,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3045,Z6704,Z3045,Z3045⟩⟩,⟨⟨(R Z483 u12 12),Z4416,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1477 29),(R Z5357 u20 20),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2269,Z6150,Z2269,Z2269⟩,⟨Z3359,(R (R Z6937 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨Z776,Z4582,Z776,Z776⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5510 u90 90),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2518 113),(R (R Z6344 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3613,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3983,Z7528,(R u65 Z127 65)⟩,⟨Z1118,Z4844,Z1118,Z1118⟩,⟨(R u109 Z1917 109),Z5696,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u63 (R u39 Z2801 39) 63),Z6550,(R u63 (R u39 Z2801 39) 63),(R u63 (R u39 Z2801 39) 63)⟩⟩,⟨⟨(R u39 Z320 39),(R Z4288 u20 20),Z7749,(R u39 Z320 39)⟩,⟨Z1330,Z5253,Z1330,Z1330⟩,⟨Z2174,Z6024,Z2174,Z2174⟩,⟨(R u60 Z3072 60),(R (R Z6779 u16 16) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u76 Z543 76),(R Z4462 u90 90),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1498 93),(R Z5397 u20 20),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2316 109),Z6200,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3451,Z6987,Z3451,Z3451⟩⟩,⟨⟨Z925,Z4668,Z925,Z925⟩,⟨Z1736,Z5536,Z1736,Z1736⟩,⟨(R u113 Z2551 113),Z6382,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3675,(R (R Z7412 u16 16) u80 80),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3756,(R (R Z7439 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z980,Z4782,Z980,Z980⟩,⟨(R Z1814 u103 103),(R Z5591 u90 90),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2602 113),Z6430,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u76 Z181 76),Z4025,(R Z7638 u88 88),(R u76 Z181 76)⟩,⟨Z1158,Z4889,Z1158,Z1158⟩,⟨Z1975,Z5759,Z1975,Z1975⟩,⟨(R u113 Z2928 113),Z6594,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u40 Z360 40),Z4349,Z7818,(R u40 Z360 40)⟩,⟨Z1389,Z5298,Z1389,Z1389⟩,⟨(R Z2210 u47 47),Z6074,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),Z6842,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z606 76),Z4518,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u29 Z1556 29),Z5443,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2421 109),Z6272,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3501,(R (R Z7080 u16 16) u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3813,(R (R Z7457 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z1035,Z4803,Z1035,Z1035⟩,⟨(R u40 Z1831 40),(R Z5619 u90 90),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u120 Z2667 120),(R Z6470 u88 88),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z247,Z4210,(R Z7671 u88 88),Z247⟩,⟨(R Z1199 u88 88),Z5211,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u40 (R u39 Z2039 39) 40),Z5958,(R u40 (R u39 Z2039 39) 40),(R u40 (R u39 Z2039 39) 40)⟩,⟨(R (R Z2995 u90 90) u124 124),Z6662,(R (R Z2995 u90 90) u124 124),(R (R Z2995 u90 90) u124 124)⟩⟩,⟨⟨(R u1 Z420 1),Z4386,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u60 Z1426 60),(R Z5334 u20 20),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2240,Z6114,Z2240,Z2240⟩,⟨Z3328,Z6871,Z3328,Z3328⟩⟩,⟨⟨Z724,Z4554,Z724,Z724⟩,⟨Z1611,Z5471,Z1611,Z1611⟩,⟨(R u113 Z2506 113),(R (R Z6316 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3563,(R (R Z7200 u16 16) u80 80),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3878,(R (R Z7484 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z1096,(R Z4827 u90 90),Z1096,Z1096⟩,⟨Z1860,Z5665,Z1860,Z1860⟩,⟨Z2770,Z6518,Z2770,Z2770⟩⟩,⟨⟨(R Z295 u78 78),(R Z4256 u20 20),Z7716,(R Z295 u78 78)⟩,⟨(R Z1304 u90 90),(R Z5236 u90 90),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2138,Z5996,Z2138,Z2138⟩,⟨(R Z3049 u124 124),(R (R Z6716 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z512,(R Z4432 u90 90),Z512,Z512⟩,⟨(R u93 Z1486 93),(R Z5367 u20 20),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u76 Z2275 76),Z6158,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3382,(R (R Z6943 u16 16) u80 80),Z3382,Z3382⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4596,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5515 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2523 49),Z6352,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3618,Z7377,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z141,Z3992,Z7548,Z141⟩,⟨Z1128,Z4852,Z1128,Z1128⟩,⟨Z1934,Z5711,Z1934,Z1934⟩,⟨(R u120 Z2820 120),Z6558,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z331,(R Z4306 u20 20),Z7754,Z331⟩,⟨Z1362,Z5261,Z1362,Z1362⟩,⟨Z2180,Z6036,Z2180,Z2180⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z6783 u16 16) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u76 Z547 76),Z4475,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1502 29),(R Z5406 u20 20),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2320 109),Z6218,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3456,Z7004,Z3456,Z3456⟩⟩,⟨⟨(R Z933 u90 90),Z4687,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1753,Z5544,Z1753,Z1753⟩,⟨(R u113 Z2555 113),Z6390,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3703,(R (R Z7421 u16 16) u80 80),Z3703,Z3703⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3716,(R (R (R Z7427 u16 16) u80 80) u88 88),(R u1 Z9 1)⟩,⟨(R Z958 u20 20),(R Z4768 u20 20),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1761,Z5553,Z1761,Z1761⟩,⟨Z2575,(R Z6402 u88 88),Z2575,Z2575⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z4004,Z7579,(R (R Z166 u12 12) u20 20)⟩,⟨(R Z1142 u88 88),Z4861,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1949 u46 46),Z5720,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u120 Z2877 120),(R Z6568 u64 64),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z347,Z4322,Z7778,Z347⟩,⟨Z1369,Z5270,Z1369,Z1369⟩,⟨Z2186,Z6048,Z2186,Z2186⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R Z6790 u16 16) u80 80),(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z555,Z4492,Z555,Z555⟩,⟨(R u29 Z1507 29),Z5422,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2325 109),(R (R Z6236 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3464,(R Z7036 u64 64),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3764,(R (R Z7444 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z986,(R Z4788 u20 20),Z986,Z986⟩,⟨Z1820,(R Z5599 u90 90),Z1820,Z1820⟩,⟨(R u113 Z2613 113),Z6440,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z186,Z4042,(R Z7646 u88 88),Z186⟩,⟨Z1172,(R (R Z5195 u20 20) u90 90),Z1172,Z1172⟩,⟨(R u40 (R u39 Z1984 39) 40),Z5781,(R u40 (R u39 Z1984 39) 40),(R u40 (R u39 Z1984 39) 40)⟩,⟨Z2953,Z6632,Z2953,Z2953⟩⟩,⟨⟨(R u40 Z372 40),Z4364,Z7830,(R u40 Z372 40)⟩,⟨Z1406,(R Z5315 u20 20),Z1406,Z1406⟩,⟨Z2224,Z6086,Z2224,Z2224⟩,⟨(R u120 Z3304 120),Z6849,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z4528,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R u29 Z1567 29),Z5449,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2482 u104 104),(R (R Z6294 u16 16) u80 80),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3528,(R Z7115 u88 88),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3858,(R (R Z7470 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R Z1040 u88 88),Z4811,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u40 Z1836 40),(R Z5636 u90 90),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u113 Z2713 113),(R Z6480 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u14 Z265 14),Z4219,(R (R Z7687 u64 64) u88 88),(R u14 Z265 14)⟩,⟨Z1215,Z5217,Z1215,Z1215⟩,⟨(R (R u40 Z2056 40) u56 56),(R (R Z5972 u16 16) u80 80),(R (R u40 Z2056 40) u56 56),(R (R u40 Z2056 40) u56 56)⟩,⟨(R u63 (R u60 Z3000 60) 63),Z6676,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4399,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u76 Z1456 76),(R (R Z5345 u20 20) u90 90),(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u60 Z2248 60),(R Z6124 u88 88),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3339,(R (R Z6902 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),Z4564,(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨(R (R Z1631 u16 16) u64 64),Z5488,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2511 113),(R (R Z6330 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3574,Z7281,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3883,(R Z7500 u64 64),(R u1 Z104 1)⟩,⟨Z1105,(R Z4833 u90 90),Z1105,Z1105⟩,⟨Z1868,Z5674,Z1868,Z1868⟩,⟨(R u120 Z2775 120),(R Z6532 u64 64),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z300,(R (R Z4264 u20 20) u90 90),(R Z7731 u64 64),Z300⟩,⟨Z1317,(R Z5242 u90 90),Z1317,Z1317⟩,⟨Z2156,Z6010,Z2156,Z2156⟩,⟨(R u60 Z3056 60),Z6739,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z533 u12 12),(R Z4444 u90 90),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1491 93),(R Z5376 u20 20),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u76 Z2286 76),Z6182,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3412,Z6952,Z3412,Z3412⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4614,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5525,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2528 49),Z6364,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3635,(R (R Z7402 u16 16) u80 80),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3726,(R (R (R Z7431 u16 16) u80 80) u88 88),(R u65 Z21 65)⟩,⟨Z967,Z4772,Z967,Z967⟩,⟨(R u39 Z1770 39),Z5570,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2579 49),Z6412,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z174,Z4009,Z7603,Z174⟩,⟨Z1146,Z4869,Z1146,Z1146⟩,⟨Z1967,Z5736,Z1967,Z1967⟩,⟨(R u120 (R (R Z2890 u88 88) u104 104) 120),Z6580,(R u120 (R (R Z2890 u88 88) u104 104) 120),(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩⟩,⟨⟨(R Z351 u103 103),Z4332,Z7783,(R Z351 u103 103)⟩,⟨Z1380,Z5278,Z1380,Z1380⟩,⟨Z2191,(R Z6056 u88 88),Z2191,Z2191⟩,⟨Z3197,(R Z6819 u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u76 Z593 76),Z4496,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1528 93),(R Z5432 u90 90),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2357 109),Z6252,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3489,(R (R Z7071 u16 16) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3774,(R (R Z7449 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z1019,(R Z4793 u20 20),Z1019,Z1019⟩,⟨(R u40 Z1824 40),(R Z5606 u90 90),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2617 113),(R Z6452 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4194,(R Z7654 u88 88),(R u1 Z195 1)⟩,⟨Z1191,(R Z5199 u20 20),Z1191,Z1191⟩,⟨(R u39 Z1996 39),Z5802,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u60 Z2962 60),Z6644,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4375,(R Z7851 u64 64),(R (R Z401 u80 80) u104 104)⟩,⟨Z1410,(R Z5320 u20 20),Z1410,Z1410⟩,⟨Z2232,Z6094,Z2232,Z2232⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z6855 u64 64),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4534,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1581 93),Z5458,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R (R Z6302 u16 16) u80 80) u88 88),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3538,Z7152,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3866,(R (R Z7474 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R u93 Z1070 93),Z4816,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1847,Z5653,Z1847,Z1847⟩,⟨Z2754,(R Z6488 u88 88),Z2754,Z2754⟩⟩,⟨⟨Z277,Z4231,(R Z7696 u64 64),Z277⟩,⟨(R (R Z1227 u20 20) u56 56),Z5225,(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨(R u109 Z2110 109),Z5980,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u60 Z3009 60),Z6694,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u14 Z466 14),Z4403,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u29 Z1470 29),(R Z5352 u20 20),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u60 Z2256 60),Z6142,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3353,(R (R (R Z6934 u16 16) u80 80) u88 88),Z3353,Z3353⟩⟩,⟨⟨(R Z772 u80 80),Z4569,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5497,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2515 113),(R (R Z6338 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3591,(R (R Z7301 u16 16) u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3923 u90 90),(R Z7509 u88 88),(R u65 Z118 65)⟩,⟨Z1111,Z4840,Z1111,Z1111⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5688,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2780,Z6544,Z2780,Z2780⟩⟩,⟨⟨(R u39 Z315 39),(R Z4278 u20 20),Z7739,(R u39 Z315 39)⟩,⟨Z1327,Z5249,Z1327,Z1327⟩,⟨(R Z2161 u46 46),Z6018,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u60 Z3066 60),Z6754,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u76 Z539 76),(R Z4450 u90 90),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1495 93),(R Z5384 u20 20),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2313 109),Z6194,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3424,(R Z6975 u88 88),Z3424,Z3424⟩⟩,⟨⟨(R Z907 u20 20),Z4656,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1733,Z5532,Z1733,Z1733⟩,⟨(R u49 Z2532 49),Z6376,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3642,(R (R Z7409 u16 16) u80 80),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3737,(R (R Z7435 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z971,Z4777,Z971,Z971⟩,⟨Z1811,(R Z5587 u90 90),Z1811,Z1811⟩,⟨(R u49 Z2589 49),Z6424,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u76 Z178 76),Z4016,(R Z7633 u88 88),(R u76 Z178 76)⟩,⟨Z1152,Z4883,Z1152,Z1152⟩,⟨(R Z1972 u104 104),Z5754,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u49 Z2895 49),Z6588,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z356,Z4342,Z7792,Z356⟩,⟨Z1384,Z5292,Z1384,Z1384⟩,⟨Z2199,Z6064,Z2199,Z2199⟩,⟨Z3207,(R Z6838 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R u76 Z600 76),Z4514,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1553,(R Z5437 u90 90),Z1553,Z1553⟩,⟨(R u109 Z2363 109),Z6260,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3496,(R (R Z7077 u16 16) u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3799,(R (R Z7454 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z1029,(R Z4800 u90 90),Z1029,Z1029⟩,⟨Z1828,(R Z5612 u90 90),Z1828,Z1828⟩,⟨(R u120 Z2660 120),(R Z6460 u88 88),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4204 u90 90),(R Z7668 u88 88),(R u65 Z232 65)⟩,⟨(R Z1196 u88 88),(R Z5206 u20 20),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u40 (R u39 Z2034 39) 40),Z5855,(R u40 (R u39 Z2034 39) 40),(R u40 (R u39 Z2034 39) 40)⟩,⟨Z2989,Z6656,Z2989,Z2989⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4380,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1414,(R Z5329 u20 20),Z1414,Z1414⟩,⟨Z2237,Z6108,Z2237,Z2237⟩,⟨Z3320,Z6866,Z3320,Z3320⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),Z4547,(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,⟨(R u93 Z1593 93),Z5466,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2495 49),(R (R Z6310 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3547,(R (R Z7193 u16 16) u80 80),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3875,(R (R Z7480 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R u93 Z1083 93),Z4821,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1854,Z5658,Z1854,Z1854⟩,⟨(R u120 Z2764 120),Z6508,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z289,Z4247,(R Z7704 u64 64),Z289⟩,⟨(R u93 Z1292 93),Z5230,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2122 109),Z5990,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z6706 u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4422 u90 90),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z5358 u20 20),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨Z2270,Z6152,Z2270,Z2270⟩,⟨Z3372,(R (R Z6939 u16 16) u80 80),Z3372,Z3372⟩⟩,⟨⟨Z830,Z4583,Z830,Z830⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5511 u90 90),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2519 113),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3614,(R Z7340 u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3986 u20 20),Z7532,(R u65 Z128 65)⟩,⟨Z1119,Z4847,Z1119,Z1119⟩,⟨(R Z1920 u103 103),Z5700,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u63 Z2805 63),Z6552,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z321,(R Z4294 u20 20),Z7750,Z321⟩,⟨Z1332,Z5256,Z1332,Z1332⟩,⟨Z2176,(R Z6026 u64 64),Z2176,Z2176⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z6780 u16 16) u80 80),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u76 Z544 76),(R Z4464 u90 90),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1499 93),(R Z5398 u20 20),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2317 109),Z6210,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3452,Z6994,Z3452,Z3452⟩⟩,⟨⟨(R Z930 u90 90),Z4675,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1737,Z5537,Z1737,Z1737⟩,⟨(R u113 Z2552 113),Z6384,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3682,(R (R Z7418 u16 16) u80 80),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3758,(R (R Z7440 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z981,(R Z4784 u20 20),Z981,Z981⟩,⟨Z1815,(R Z5592 u90 90),Z1815,Z1815⟩,⟨(R u113 Z2603 113),Z6432,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u76 Z182 76),Z4027,(R Z7639 u88 88),(R u76 Z182 76)⟩,⟨Z1161,Z4892,Z1161,Z1161⟩,⟨(R Z1976 u104 104),Z5769,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u113 Z2933 113),Z6596,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u40 Z363 40),Z4350,Z7819,(R u40 Z363 40)⟩,⟨Z1394,Z5301,Z1394,Z1394⟩,⟨(R Z2212 u47 47),Z6078,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6843,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z607 76),Z4519,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5444,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨Z2435,Z6276,Z2435,Z2435⟩,⟨Z3503,Z7091,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3816,(R (R Z7458 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R Z1036 u88 88),Z4804,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1832,(R Z5620 u90 90),Z1832,Z1832⟩,⟨(R u120 Z2673 120),(R Z6472 u88 88),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u14 Z255 14),Z4211,(R Z7676 u88 88),(R u14 Z255 14)⟩,⟨Z1200,Z5212,Z1200,Z1200⟩,⟨(R u40 Z2041 40),Z5960,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R (R Z2996 u90 90) u124 124),Z6664,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R Z429 u13 13),Z4388,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R (R Z1434 u12 12) u20 20),(R Z5335 u20 20),(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨Z2241,Z6116,Z2241,Z2241⟩,⟨Z3331,Z6872,Z3331,Z3331⟩⟩,⟨⟨Z741,Z4555,Z741,Z741⟩,⟨(R Z1627 u16 16),Z5474,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2507 113),(R (R Z6322 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3564,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3879,(R (R Z7486 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z1098,(R Z4828 u90 90),Z1098,Z1098⟩,⟨Z1864,Z5666,Z1864,Z1864⟩,⟨(R u120 Z2771 120),Z6520,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z296,(R Z4258 u20 20),Z7720,Z296⟩,⟨Z1309,(R Z5237 u90 90),Z1309,Z1309⟩,⟨Z2146,Z6002,Z2146,Z2146⟩,⟨(R (R Z3050 u124 124) u127 127),Z6729,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z524,(R Z4434 u90 90),Z524,Z524⟩,⟨(R u93 Z1487 93),(R Z5368 u20 20),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u76 Z2277 76),Z6162,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3392,(R (R Z6944 u16 16) u80 80),Z3392,Z3392⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4599,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5516 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2524 49),(R Z6354 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3619,Z7386,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3994,Z7555,(R (R Z162 u12 12) u20 20)⟩,⟨Z1138,Z4853,Z1138,Z1138⟩,⟨(R u40 Z1936 40),Z5712,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6560,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z332,(R Z4308 u20 20),Z7756,Z332⟩,⟨Z1363,Z5262,Z1363,Z1363⟩,⟨Z2182,Z6038,Z2182,Z2182⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6784 u16 16) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u76 Z548 76),Z4476,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5410 u20 20),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2321 109),Z6220,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3458,Z7006,Z3458,Z3458⟩⟩,⟨⟨(R Z934 u90 90),Z4688,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1755,Z5545,Z1755,Z1755⟩,⟨(R u113 Z2556 113),Z6392,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3707,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3718,(R (R (R Z7428 u16 16) u80 80) u88 88),(R u1 Z18 1)⟩,⟨(R Z959 u20 20),Z4769,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1762,Z5554,Z1762,Z1762⟩,⟨(R u49 Z2576 49),(R Z6404 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z4006,Z7581,(R (R Z167 u12 12) u20 20)⟩,⟨(R Z1143 u88 88),Z4862,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1956,Z5723,Z1956,Z1956⟩,⟨(R u120 (R Z2887 u104 104) 120),Z6574,(R u120 (R Z2887 u104 104) 120),(R u120 (R Z2887 u104 104) 120)⟩⟩,⟨⟨(R Z348 u103 103),Z4326,Z7779,(R Z348 u103 103)⟩,⟨Z1370,Z5271,Z1370,Z1370⟩,⟨Z2187,Z6050,Z2187,Z2187⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R Z6791 u16 16) u80 80),(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z557,Z4493,Z557,Z557⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5425,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2326 109),Z6240,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3465,(R (R Z7068 u16 16) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z35,Z3765,(R (R Z7446 u16 16) u80 80),Z35⟩,⟨Z988,(R Z4789 u20 20),Z988,Z988⟩,⟨Z1821,(R Z5601 u90 90),Z1821,Z1821⟩,⟨(R u113 Z2614 113),Z6442,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u76 Z187 76),Z4043,(R Z7649 u88 88),(R u76 Z187 76)⟩,⟨Z1174,(R Z5196 u20 20),Z1174,Z1174⟩,⟨(R u40 (R u39 Z1987 39) 40),Z5796,(R u40 (R u39 Z1987 39) 40),(R u40 (R u39 Z1987 39) 40)⟩,⟨Z2956,Z6636,Z2956,Z2956⟩⟩,⟨⟨(R Z374 u16 16),(R Z4369 u90 90),(R Z7832 u64 64),(R Z374 u16 16)⟩,⟨Z1407,(R Z5316 u20 20),Z1407,Z1407⟩,⟨Z2225,Z6088,Z2225,Z2225⟩,⟨(R u120 Z3305 120),Z6850,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R u76 Z615 76),Z4530,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5454,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z6296 u16 16) u80 80),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3531,(R Z7116 u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3859,(R (R Z7471 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R Z1041 u88 88),(R Z4813 u90 90),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u40 Z1837 40),(R Z5638 u90 90),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u113 Z2719 113),(R Z6482 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u14 Z267 14),Z4220,Z7688,(R u14 Z267 14)⟩,⟨(R (R Z1223 u20 20) u56 56),Z5220,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z2083,Z5974,Z2083,Z2083⟩,⟨(R u63 (R u60 Z3004 60) 63),Z6680,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z455,Z4400,Z455,Z455⟩,⟨(R (R Z1461 u90 90) u124 124),(R (R Z5346 u20 20) u90 90),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u60 Z2250 60),Z6130,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3341,Z6907,Z3341,Z3341⟩⟩,⟨⟨(R (R Z750 u13 13) u47 47),Z4566,(R (R Z750 u13 13) u47 47),(R (R Z750 u13 13) u47 47)⟩,⟨(R (R Z1632 u16 16) u64 64),Z5489,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2512 113),(R (R Z6332 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3575,(R (R Z7296 u16 16) u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3884,(R Z7501 u88 88),(R u65 Z115 65)⟩,⟨Z1106,(R Z4836 u90 90),Z1106,Z1106⟩,⟨(R Z1869 u104 104),Z5675,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u120 Z2776 120),Z6534,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z308,(R Z4266 u20 20),Z7734,Z308⟩,⟨Z1321,(R Z5245 u90 90),Z1321,Z1321⟩,⟨(R Z2157 u46 46),Z6012,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u60 Z3060 60),Z6741,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R Z535 u12 12),(R Z4446 u90 90),(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u93 Z1492 93),(R Z5377 u20 20),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2289 u124 124),Z6184,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3413,Z6956,Z3413,Z3413⟩⟩,⟨⟨Z883,Z4615,Z883,Z883⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5526,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2529 49),Z6366,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3637,(R (R Z7404 u16 16) u80 80),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3729,(R (R (R Z7432 u16 16) u80 80) u88 88),(R u65 Z22 65)⟩,⟨Z968,Z4773,Z968,Z968⟩,⟨Z1789,Z5572,Z1789,Z1789⟩,⟨(R u49 Z2586 49),Z6414,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u76 Z175 76),Z4011,Z7616,(R u76 Z175 76)⟩,⟨(R Z1147 u88 88),Z4870,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1968,Z5738,Z1968,Z1968⟩,⟨(R u120 (R (R Z2891 u88 88) u104 104) 120),Z6582,(R u120 (R (R Z2891 u88 88) u104 104) 120),(R u120 (R (R Z2891 u88 88) u104 104) 120)⟩⟩,⟨⟨(R Z352 u103 103),Z4334,Z7784,(R Z352 u103 103)⟩,⟨Z1381,Z5279,Z1381,Z1381⟩,⟨Z2192,Z6058,Z2192,Z2192⟩,⟨Z3202,(R Z6820 u88 88),Z3202,Z3202⟩⟩,⟨⟨(R u76 Z594 76),Z4506,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1530 93),(R Z5433 u90 90),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2358 109),Z6254,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3491,(R (R Z7072 u16 16) u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3793,(R (R Z7450 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z1023,(R Z4794 u20 20),Z1023,Z1023⟩,⟨(R u40 Z1825 40),(R Z5608 u90 90),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2626,(R Z6454 u88 88),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z221 65),Z4198,(R Z7655 u88 88),(R u65 Z221 65)⟩,⟨Z1192,(R Z5201 u20 20),Z1192,Z1192⟩,⟨(R (R u39 Z2003 39) u47 47),Z5809,(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨Z2964,Z6648,Z2964,Z2964⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4377,(R Z7852 u64 64),(R (R Z402 u88 88) u104 104)⟩,⟨Z1411,(R Z5321 u20 20),Z1411,Z1411⟩,⟨Z2233,(R Z6098 u64 64),Z2233,Z2233⟩,⟨Z3317,Z6863,Z3317,Z3317⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4535,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1582 93),Z5459,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R (R Z6304 u16 16) u80 80) u88 88),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3540,(R (R (R Z7190 u16 16) u80 80) u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3868,(R (R Z7476 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R u93 Z1076 93),Z4817,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1848,Z5654,Z1848,Z1848⟩,⟨(R Z2757 u56 56),Z6494,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z283,Z4232,Z7698,Z283⟩,⟨Z1254,Z5226,Z1254,Z1254⟩,⟨(R u109 Z2115 109),(R Z5982 u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u63 Z3018 63),Z6696,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u14 Z476 14),Z4414,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u29 Z1473 29),(R Z5353 u20 20),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u60 Z2259 60),Z6146,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3355,(R (R Z6935 u16 16) u80 80),Z3355,Z3355⟩⟩,⟨⟨(R Z773 u80 80),Z4571,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1654 u88 88),Z5501,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2516 113),(R (R Z6340 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3595,(R (R Z7304 u16 16) u80 80),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3931,Z7517,(R u65 Z125 65)⟩,⟨Z1114,Z4842,Z1114,Z1114⟩,⟨(R u109 Z1905 109),Z5691,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2785,Z6546,Z2785,Z2785⟩⟩,⟨⟨Z317,(R Z4280 u20 20),(R Z7740 u64 64),Z317⟩,⟨Z1328,Z5251,Z1328,Z1328⟩,⟨(R Z2162 u46 46),Z6020,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u60 Z3067 60),Z6755,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u76 Z541 76),(R Z4451 u90 90),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1496 93),(R Z5385 u20 20),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2314 109),Z6196,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3427,(R Z6979 u88 88),Z3427,Z3427⟩⟩,⟨⟨Z921,Z4666,Z921,Z921⟩,⟨Z1734,Z5533,Z1734,Z1734⟩,⟨(R u113 Z2549 113),Z6378,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3649,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3739,(R (R Z7437 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z972,Z4778,Z972,Z972⟩,⟨(R Z1812 u103 103),(R Z5588 u90 90),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2590 49),Z6426,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z179,Z4023,(R Z7636 u88 88),Z179⟩,⟨Z1154,Z4884,Z1154,Z1154⟩,⟨(R Z1973 u104 104),Z5755,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u113 Z2921 113),Z6590,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u40 Z357 40),Z4343,Z7794,(R u40 Z357 40)⟩,⟨Z1385,Z5293,Z1385,Z1385⟩,⟨Z2204,Z6066,Z2204,Z2204⟩,⟨Z3208,Z6839,Z3208,Z3208⟩⟩,⟨⟨(R u76 Z601 76),Z4515,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u29 Z1554 29),(R Z5438 u90 90),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2409 109),Z6268,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3498,(R (R Z7078 u16 16) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3800,(R (R Z7455 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z1030,Z4801,Z1030,Z1030⟩,⟨(R u40 Z1829 40),(R Z5615 u90 90),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u120 Z2661 120),(R Z6466 u88 88),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u65 Z233 65),Z4206,(R Z7669 u88 88),(R u65 Z233 65)⟩,⟨(R Z1197 u88 88),Z5208,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u40 (R u39 Z2035 39) 40),Z5954,(R u40 (R u39 Z2035 39) 40),(R u40 (R u39 Z2035 39) 40)⟩,⟨(R Z2993 u124 124),Z6658,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4382,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u60 Z1417 60),(R Z5330 u20 20),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2238,(R (R Z6110 u16 16) u80 80),Z2238,Z2238⟩,⟨Z3323,(R Z6868 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),Z4548,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨(R Z1604 u127 127),Z5467,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2497 49),(R (R Z6312 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3550,(R (R Z7195 u16 16) u80 80),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3876,(R (R Z7481 u16 16) u80 80),(R u1 Z90 1)⟩,⟨(R u93 Z1088 93),Z4824,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1858,Z5661,Z1858,Z1858⟩,⟨Z2768,Z6512,Z2768,Z2768⟩⟩,⟨⟨Z292,Z4248,Z7712,Z292⟩,⟨(R u93 Z1293 93),Z5233,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2128 109),Z5992,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z6710 u64 64),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4426 u90 90),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1484 93),(R Z5364 u20 20),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u76 Z2272 76),Z6154,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3373,(R (R Z6940 u16 16) u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4584,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5512 u90 90),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2521 113),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3615,Z7343,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3987 u20 20),Z7534,(R u65 Z129 65)⟩,⟨Z1120,Z4849,Z1120,Z1120⟩,⟨Z1924,Z5708,Z1924,Z1924⟩,⟨(R u63 (R u39 Z2807 39) 63),Z6554,(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨Z328,(R Z4295 u20 20),Z7751,Z328⟩,⟨Z1333,Z5258,Z1333,Z1333⟩,⟨Z2177,Z6030,Z2177,Z2177⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R (R Z6781 u16 16) u80 80) u88 88),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u76 Z545 76),Z4470,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1500,(R Z5401 u20 20),Z1500,Z1500⟩,⟨(R u109 Z2318 109),Z6212,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3454,Z6998,Z3454,Z3454⟩⟩,⟨⟨(R Z931 u90 90),Z4676,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1749,Z5540,Z1749,Z1749⟩,⟨(R u113 Z2553 113),Z6386,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3684,(R (R Z7419 u16 16) u80 80),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3759,(R (R Z7441 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z983,(R Z4785 u20 20),Z983,Z983⟩,⟨(R Z1817 u103 103),(R Z5593 u90 90),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2604 113),Z6434,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z183,Z4029,(R Z7641 u88 88),Z183⟩,⟨Z1167,Z4896,Z1167,Z1167⟩,⟨(R u40 (R u39 Z1978 39) 40),Z5772,(R u40 (R u39 Z1978 39) 40),(R u40 (R u39 Z1978 39) 40)⟩,⟨(R u113 Z2934 113),(R Z6598 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z365,Z4351,Z7820,Z365⟩,⟨Z1395,Z5305,Z1395,Z1395⟩,⟨(R Z2214 u47 47),Z6080,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),Z6845,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z611 76),Z4520,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u29 Z1564 29),Z5445,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),Z6280,(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3505,(R Z7107 u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3823,(R (R Z7459 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R Z1037 u88 88),Z4806,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1833,(R Z5623 u90 90),Z1833,Z1833⟩,⟨(R Z2678 u124 124),(R Z6474 u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u14 Z256 14),Z4212,(R Z7683 u88 88),(R u14 Z256 14)⟩,⟨Z1203,Z5213,Z1203,Z1203⟩,⟨(R u40 Z2043 40),Z5962,(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R Z2997 u90 90),Z6666,(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨(R u65 Z434 65),Z4394,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1444,(R (R Z5341 u20 20) u90 90),Z1444,Z1444⟩,⟨Z2242,Z6118,Z2242,Z2242⟩,⟨Z3333,Z6874,Z3333,Z3333⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4556,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R Z1628 u64 64),Z5475,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2508 113),(R (R Z6324 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3566,Z7248,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3880,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u1 Z100 1)⟩,⟨Z1099,(R Z4829 u90 90),Z1099,Z1099⟩,⟨(R Z1865 u104 104),Z5667,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u120 Z2772 120),Z6522,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4261 u20 20) u90 90),Z7721,(R Z297 u78 78)⟩,⟨Z1310,(R Z5238 u90 90),Z1310,Z1310⟩,⟨Z2150,Z6004,Z2150,Z2150⟩,⟨(R Z3051 u127 127),(R Z6730 u64 64),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z525,(R Z4435 u90 90),Z525,Z525⟩,⟨(R u93 Z1488 93),(R Z5371 u20 20),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2279,(R Z6166 u64 64),Z2279,Z2279⟩,⟨Z3395,(R (R (R Z6945 u16 16) u64 64) u80 80),Z3395,Z3395⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4602,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5519 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2525 49),(R Z6356 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3620,(R (R (R Z7399 u16 16) u80 80) u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z3998 u90 90),(R Z7565 u64 64),(R Z163 u12 12)⟩,⟨Z1139,Z4854,Z1139,Z1139⟩,⟨(R u40 Z1937 40),Z5715,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u120 Z2867 120),Z6562,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z334,Z4314,Z7757,Z334⟩,⟨Z1364,Z5263,Z1364,Z1364⟩,⟨Z2183,(R (R Z6042 u16 16) u80 80),Z2183,Z2183⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6786 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z550,Z4486,Z550,Z550⟩,⟨(R u29 Z1504 29),(R Z5418 u90 90),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2322 109),Z6224,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3460,Z7017,Z3460,Z3460⟩⟩,⟨⟨Z936,Z4702,Z936,Z936⟩,⟨Z1756,Z5546,Z1756,Z1756⟩,⟨(R u113 Z2557 113),Z6394,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3708,(R (R (R Z7423 u16 16) u80 80) u88 88),Z3708,Z3708⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42160 ok42160)
