import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s21362 : Store4 := (node (node (node (node (node (node (lf 1161938600137375748) (lf 16845438984) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 26940786663461) (lf 972886380693209102) (lf 26940786663461) (lf 26940786663461)) (node (lf 64327135158293) (lf 1153055660864077932) (lf 64327135158293) (lf 64327135158293)) (lf 3547567)) (node (node (lf 756688309946753158) (lf 15973179502) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 131404458745999) (lf 127554355527716) (lf 131404458745999) (lf 131404458745999)) (lf 8389369941) (lf 3375457)) (node (node (lf 114908697043081) (lf 7305577260705321746440) (lf 114908697043081) (lf 114908697043081)) (node (lf 1564861) (lf 972868789983297572) (lf 1564861) (lf 1564861)) (lf 7986798631) (lf 7895963151853741735960)) (node (node (lf 119307280507029) (lf 9003056017858387312648) (lf 119307280507029) (lf 119307280507029)) (node (lf 663623) (lf 17181638704) (lf 663623) (lf 663623)) (lf 8389566517) (lf 105564659515436))) (node (node (node (lf 9463472261) (lf 1071941932593037320) (lf 9463472261) (lf 9463472261)) (node (lf 57728186064937) (lf 134150351650836) (lf 57728186064937) (lf 57728186064937)) (lf 65426781003799) (lf 3490077)) (node (node (lf 81000834017446539126980612) (lf 1130512369261789222) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11215841098488869093392) (lf 1769520) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 23623114844) (lf 3187075)) (node (node (lf 3556941843) (lf 129751499767816) (lf 3556941843) (lf 3556941843)) (node (lf 4362575925) (lf 9003056033251550101540) (lf 4362575925) (lf 4362575925)) (lf 128108541542568) (lf 92369580261406)) (node (node (lf 1269899) (lf 127552744914956) (lf 1269899) (lf 1269899)) (node (lf 128656552321162) (lf 1153035866164822072) (lf 128656552321162) (lf 128656552321162)) (lf 2023543) (lf 1425454))) (node (node (node (lf 4764917767) (lf 891797947900542990) (lf 4764917767) (lf 4764917767)) (node (lf 1044936279962468488) (lf 8560181044298291658772) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 9076798002144061472918) (lf 3260711)) (node (node (lf 3154255887) (lf 118760544624710) (lf 3154255887) (lf 3154255887)) (node (lf 134702591025331) (lf 127556637229126) (lf 134702591025331) (lf 134702591025331)) (lf 876647) (lf 6420151563962208682000)) (node (node (lf 954846693886673028) (lf 7305658325498614562824) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1564735) (lf 8707800042780114944038) (lf 1564735) (lf 1564735)) (lf 139104127639757) (lf 138549069316126)) (node (node (lf 29140078370853) (lf 9002902897670079692812) (lf 29140078370853) (lf 29140078370853)) (node (lf 7449747527) (lf 1071975471858434118) (lf 7449747527) (lf 7449747527)) (lf 2056427) (lf 7822338320538517733428))) (node (node (node (lf 22541666230281) (lf 11007123492) (lf 22541666230281) (lf 22541666230281)) (node (lf 846771849111306380) (lf 7674593214670058078230) (lf 846771849111306380) (lf 846771849111306380)) (lf 1810587) (lf 3178821)) (node (node (lf 783713206178758790) (lf 127557845606504) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 3825639449) (lf 16510550134) (lf 3825639449) (lf 3825639449)) (lf 7852564517) (lf 98965710602256)) (node (node (lf 711652314142883974) (lf 8560181037701221892104) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 106115624304824) (lf 1062950674377408560) (lf 106115624304824) (lf 106115624304824)) (lf 131407344877742) (lf 112161460944936)) (node (node (lf 1368103) (lf 17181032462) (lf 1368103) (lf 1368103)) (node (lf 123709085556881) (lf 9003074071839315427408) (lf 123709085556881) (lf 123709085556881)) (lf 17249042656) (lf 7822338327135587500096)))) (node (node (node (node (lf 1138823) (lf 85221278351368) (lf 1138823) (lf 1138823)) (node (lf 31339370061863) (lf 1044953870336065550) (lf 31339370061863) (lf 31339370061863)) (lf 119311307530389) (lf 3244301)) (node (node (lf 11476770955) (lf 16510050422) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176664260750) (lf 11140464678) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1024093) (lf 3514795)) (node (node (lf 114358941221000) (lf 82472499068936) (lf 114358941221000) (lf 114358941221000)) (node (lf 2056381) (lf 1153012775078117412) (lf 2056381) (lf 2056381)) (lf 15638257863) (lf 95667712540696)) (node (node (lf 101715094446217) (lf 9003074032256896827400) (lf 101715094446217) (lf 101715094446217)) (node (lf 5436399625) (lf 140753461166128) (lf 5436399625) (lf 5436399625)) (lf 139104664576181) (lf 7822284272944942678060))) (node (node (node (lf 11074117765) (lf 1130538755527983112) (lf 11074117765) (lf 11074117765)) (node (lf 92919941079177) (lf 6789149498030877360148) (lf 92919941079177) (lf 92919941079177)) (lf 122610110881991) (lf 3473695)) (node (node (lf 95117487743109) (lf 1071947981182058534) (lf 95117487743109) (lf 95117487743109)) (node (lf 12148170899) (lf 16375513136) (lf 12148170899) (lf 12148170899)) (lf 141302345490649) (lf 3416479)) (node (node (lf 3556941829) (lf 17180983304) (lf 3556941829) (lf 3556941829)) (node (lf 4094074925) (lf 936839987327270950) (lf 4094074925) (lf 4094074925)) (lf 15638233256) (lf 7084333437505344225310)) (node (node (lf 1279072875734794252) (lf 17181016076) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 7315496973) (lf 1108004267937939512) (lf 7315496973) (lf 7315496973)) (lf 135805928259798) (lf 116559910174766))) (node (node (node (lf 11208302727) (lf 1044920335231418382) (lf 11208302727) (lf 11208302727)) (node (lf 15772000427) (lf 1153035863748902932) (lf 15772000427) (lf 15772000427)) (lf 123709622509721) (lf 3211569)) (node (node (lf 87420906365067) (lf 1071965573368102982) (lf 87420906365067) (lf 87420906365067)) (node (lf 134702591025317) (lf 17181491270) (lf 134702591025317) (lf 134702591025317)) (lf 1990885) (lf 83572547584016)) (node (node (lf 954862087250813060) (lf 8707610875103090622472) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 4228243487) (lf 1153035864956862502) (lf 4228243487) (lf 4228243487)) (lf 139104127393965) (lf 94569274638376)) (node (node (lf 10773348927599370608644) (lf 1062968268711362572) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 7449665551) (lf 1153049061244076102) (lf 7449665551) (lf 7449665551)) (lf 14020088509751603462204) (lf 138550545711156))) (node (node (node (lf 79790579942186610048679940) (lf 2056240) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8707709974640019669132) (lf 8560181045397803286550) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1826971) (lf 3457357)) (node (node (lf 26939175854089) (lf 1071984265065775208) (lf 26939175854089) (lf 26939175854089)) (node (lf 106115288703145) (lf 134155988795496) (lf 106115288703145) (lf 106115288703145)) (lf 15638241445) (lf 105562780467216)) (node (node (lf 963857191877664902) (lf 972891877848776712) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 140750441906360) (lf 140750776483888) (lf 140750441906360) (lf 140750441906360)) (lf 7986896979) (lf 117659019165736)) (node (node (lf 1324114368224616454) (lf 1153011674090078222) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 15034097808) (lf 1153055658985029712) (lf 15034097808) (lf 15034097808)) (lf 141304157438144) (lf 123158187999296)))) (node (node (node (node (lf 2483101701) (lf 1130512367248523272) (lf 2483101701) (lf 2483101701)) (node (lf 57728185999399) (lf 9076870019049658892302) (lf 57728185999399) (lf 57728185999399)) (lf 134704738771093) (lf 3211543)) (node (node (lf 13624500363) (lf 747687708499165220) (lf 13624500363) (lf 13624500363)) (node (lf 26941189365777) (lf 14496874534) (lf 26941189365777) (lf 26941189365777)) (lf 14832804045) (lf 3178861)) (node (node (lf 10134659219) (lf 90169080578056) (lf 10134659219) (lf 10134659219)) (node (lf 2056383) (lf 8560118002699601379364) (lf 2056383) (lf 2056383)) (lf 16040911015) (lf 117657945423896)) (node (node (lf 828746454143238280) (lf 9002650696090946486284) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 860169) (lf 8707755016679445807160) (lf 860169) (lf 860169)) (lf 139104664330421) (lf 116559775957036))) (node (node (node (lf 1006706695) (lf 10403020812) (lf 1006706695) (lf 1006706695)) (node (lf 128104447402121) (lf 1098959680723877908) (lf 128104447402121) (lf 128104447402121)) (lf 135804250415255) (lf 3195173)) (node (node (lf 774698310208405636) (lf 127553751547952) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1482805) (lf 114361557975096) (lf 1482805) (lf 1482805)) (lf 141302345474257) (lf 3359103)) (node (node (lf 99516071190675) (lf 972867688592605192) (lf 99516071190675) (lf 99516071190675)) (node (lf 8389107757) (lf 7674674288259443916838) (lf 8389107757) (lf 8389107757)) (lf 15906726091) (lf 112160789856286)) (node (node (lf 157234323775502) (lf 9002758782482003574796) (lf 157234323775502) (lf 157234323775502)) (node (lf 130305886871693) (lf 8560226107782356140102) (lf 130305886871693) (lf 130305886871693)) (lf 16577773782) (lf 105565196386356))) (node (node (node (lf 13355835527) (lf 1130538755930636302) (lf 13355835527) (lf 13355835527)) (node (lf 1417261) (lf 101165136543766) (lf 1417261) (lf 1417261)) (lf 119311374647448) (lf 3359035)) (node (node (lf 96217938927759) (lf 138003206504528) (lf 96217938927759) (lf 96217938927759)) (node (lf 9002857885867424759972) (lf 130855843250256) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 133056612319460) (lf 7527028265980833103888)) (node (node (lf 10256777027746147745798) (lf 118756382998536) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12953575583) (lf 9003056034351061729318) (lf 12953575583) (lf 12953575583)) (lf 1135037413930401964) (lf 7822230227550390878248)) (node (node (lf 99517413499013) (lf 9529851918) (lf 99517413499013) (lf 99517413499013)) (node (lf 6510223437) (lf 1044953874765250640) (lf 6510223437) (lf 6510223437)) (lf 9445872513900345131228) (lf 117661435084876))) (node (node (node (lf 84122371432581) (lf 16845946950) (lf 84122371432581) (lf 84122371432581)) (node (lf 61026184060967) (lf 1044953870872936470) (lf 61026184060967) (lf 61026184060967)) (lf 2056395) (lf 3539279)) (node (node (lf 44531361882121) (lf 6051171642093026263048) (lf 44531361882121) (lf 44531361882121)) (node (lf 105565532881064) (lf 135255768875116) (lf 105565532881064) (lf 105565532881064)) (lf 1892455) (lf 112159850332176)) (node (node (lf 31337759301653) (lf 9002947931467330224136) (lf 31337759301653) (lf 31337759301653)) (node (lf 712775) (lf 1071971067906097200) (lf 712775) (lf 712775)) (lf 16577880275) (lf 7084333445201925619756)) (node (node (lf 127004935774343) (lf 1153012773601722382) (lf 127004935774343) (lf 127004935774343)) (node (lf 12470512451469814947858) (lf 1108013066178445416) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 3219847) (lf 117661971955796)))) (node (node (node (node (lf 106501) (lf 138003205914632) (lf 106501) (lf 106501)) (node (lf 57727649128485) (lf 101165002326036) (lf 57727649128485) (lf 57727649128485)) (lf 1098997070630109332) (lf 3424537)) (node (node (lf 3020038157) (lf 1044925283906158628) (lf 3020038157) (lf 3020038157)) (node (lf 35737416605713) (lf 135251071254566) (lf 35737416605713) (lf 35737416605713)) (lf 15101321375) (lf 3482023)) (node (node (lf 14161207443) (lf 108860778528776) (lf 14161207443) (lf 14161207443)) (node (lf 1400987) (lf 9002902910864219226148) (lf 1400987) (lf 1400987)) (lf 9076870068535266164902) (lf 117657945423896)) (node (node (lf 972878684850667656) (lf 9395634188) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 876619) (lf 8707800052675719594040) (lf 876619) (lf 876619)) (lf 1135041812513849524) (lf 7822230230848925761582))) (node (node (node (lf 1543626759) (lf 10403037198) (lf 1543626759) (lf 1543626759)) (node (lf 128105521160329) (lf 8560117993903508357140) (lf 128105521160329) (lf 128105521160329)) (lf 9076798002144061571270) (lf 3326245)) (node (node (lf 918828891447050372) (lf 138003206307896) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64324987297813) (lf 135252279214136) (lf 64324987297813) (lf 64324987297813)) (lf 1153045214564942040) (lf 3506559)) (node (node (lf 117108257235077) (lf 9002749773083725561864) (lf 117108257235077) (lf 117108257235077)) (node (lf 16980123837) (lf 7674737338654227218470) (lf 16980123837) (lf 16980123837)) (lf 9224444023324234301610) (lf 7822284265248361283614)) (node (node (lf 855771350710796430) (lf 1098955282677366796) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 990906280989769868) (lf 9076734941847163109446) (lf 990906280989769868) (lf 990906280989769868)) (lf 7852597305) (lf 1474612))) (node (node (node (lf 7305658333200028598407) (lf 10403102742) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59926672416781) (lf 127553416003606) (lf 59926672416781) (lf 59926672416781)) (lf 1827037) (lf 3440961)) (node (node (lf 711647915559436422) (lf 1071971070926241872) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 9002857885867424645268) (lf 15571026024) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 7852630117) (lf 94567664025616)) (node (node (lf 118208171548823) (lf 7674674271766769500168) (lf 118208171548823) (lf 118208171548823)) (node (lf 1441187619047702584) (lf 1153052357631524902) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 909419) (lf 116559507521576)) (node (node (lf 1026919682631073957) (lf 129751902421006) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 6510223437) (lf 1108004269548552272) (lf 6510223437) (lf 6510223437)) (lf 25636552766) (lf 1753174))) (node (node (node (lf 6198790635083801870468) (lf 2056408) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 131403384971431) (lf 101166076067876) (lf 131403384971431) (lf 131403384971431)) (lf 6510321741) (lf 3359067)) (node (node (lf 10035389090457605750792) (lf 9002650693891923230728) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 864792845361676440) (lf 17181868148) (lf 864792845361676440) (lf 864792845361676440)) (lf 7047274535) (lf 6420178589958019465240)) (node (node (lf 1261038683667218452) (lf 1062968268442927112) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 14362927238) (lf 129756868476976) (lf 14362927238) (lf 14362927238)) (lf 2007157) (lf 7527082324569524437036)) (node (node (lf 1035923583082487942) (lf 7674674275065304383502) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 16309215443) (lf 1108019663248212084) (lf 16309215443) (lf 16309215443)) (lf 3350935) (lf 698136016694919176))))) (node (node (node (node (node (lf 1106053) (lf 738675560167014408) (lf 1106053) (lf 1106053)) (node (lf 31338833174565) (lf 972891878251429902) (lf 31338833174565) (lf 31338833174565)) (lf 7852433429) (lf 3178761)) (node (node (lf 756688309946753156) (lf 16846274670) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 855780147877691534) (lf 129753378816036) (lf 855780147877691534) (lf 855780147877691534)) (lf 761941) (lf 3408225)) (node (node (lf 79724123619464) (lf 7674512142180183867400) (lf 79724123619464) (lf 79724123619464)) (node (lf 1548467) (lf 8560036937906308562980) (lf 1548467) (lf 1548467)) (lf 6912794663) (lf 92369177608216)) (node (node (lf 101715094462601) (lf 9076842994153359736840) (lf 101715094462601) (lf 101715094462601)) (node (lf 860231) (lf 1099005860212703280) (lf 860231) (lf 860231)) (lf 7852564533) (lf 117659287601196))) (node (node (node (lf 10000343173) (lf 1130534357481406472) (lf 10000343173) (lf 10000343173)) (node (lf 57727649128457) (lf 135249863294996) (lf 57727649128457) (lf 57727649128457)) (lf 65426780905495) (lf 3522845)) (node (node (lf 95117487743115) (lf 1130517866820010022) (lf 95117487743115) (lf 95117487743115)) (node (lf 11215908654132681310224) (lf 15570108464) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 193520556802128) (lf 3219847)) (node (node (lf 5704425491) (lf 130851011411976) (lf 5704425491) (lf 5704425491)) (node (lf 4362575917) (lf 1153049058962374692) (lf 4362575917) (lf 4362575917)) (lf 128108541542568) (lf 6641602572536254922782)) (node (node (lf 156136825323532) (lf 129751768203276) (lf 156136825323532) (lf 156136825323532)) (node (lf 1679437) (lf 1044953873154637880) (lf 1679437) (lf 1679437)) (lf 974963) (lf 7527136368864564609070))) (node (node (node (lf 4765048839) (lf 936833944174329870) (lf 4765048839) (lf 4765048839)) (node (lf 1044936279962452104) (lf 8560226080294565445652) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 9076798001593970114710) (lf 3309863)) (node (node (lf 2080497675) (lf 138003206422598) (lf 2080497675) (lf 2080497675)) (node (lf 103916265447589) (lf 129755660517446) (lf 103916265447589) (lf 103916265447589)) (lf 1594336947366314084) (lf 6641512492847125954576)) (node (node (lf 954862087250813074) (lf 7674593206973476683784) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4362592303) (lf 8781587019075087368230) (lf 4362592303) (lf 4362592303)) (lf 139104127639725) (lf 6420241649148895789096)) (node (node (lf 10773348927599370633253) (lf 1153030365653811212) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 5436399631) (lf 1108004268877463622) (lf 5436399631) (lf 5436399631)) (lf 2072701) (lf 112162266251316))) (node (node (node (lf 1677860873) (lf 11141341222) (lf 1677860873) (lf 1677860873)) (node (lf 1062952877763674276) (lf 936831191234248726) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 1827027) (lf 3195205)) (node (node (lf 1187857) (lf 138004682965102) (lf 1187857) (lf 1187857)) (node (lf 4362543145) (lf 2097368) (lf 4362543145) (lf 4362543145)) (lf 827429) (lf 7084360451406527102992)) (node (node (lf 7895918115861830975622) (lf 8707754990291166740488) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1153027620231151800) (lf 140749836845104) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16040935598) (lf 7896161319033439420456)) (node (node (lf 1324083581899038726) (lf 6125057700878335901710) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 15034097868) (lf 1153051260938453072) (lf 15034097868) (lf 15034097868)) (lf 17249042624) (lf 7896125303430559924288)))) (node (node (node (node (lf 1204359) (lf 137997836484616) (lf 1204359) (lf 1204359)) (node (lf 26940786663433) (lf 1062968268845580302) (lf 26940786663433) (lf 26940786663433)) (lf 134704470319253) (lf 3457297)) (node (node (lf 13624254603) (lf 16846340214) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176664227982) (lf 101166210285606) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 15101305045) (lf 3539297)) (node (node (lf 1204243) (lf 6124994647185017716744) (lf 1204243) (lf 1204243)) (node (lf 1564851) (lf 828752495148138532) (lf 1564851) (lf 1564851)) (lf 15638257831) (lf 98966247473176)) (node (node (lf 119307280490633) (lf 9003083039456151584776) (lf 119307280490633) (lf 119307280490633)) (node (lf 7047012361) (lf 140753863868464) (lf 7047012361) (lf 7047012361)) (lf 134706483601589) (lf 7896071249239915102252))) (node (node (node (lf 11074183301) (lf 140747891343368) (lf 11074183301) (lf 11074183301)) (node (lf 128104447402149) (lf 7674593213570546450452) (lf 128104447402149) (lf 128104447402149)) (lf 122610110881943) (lf 3490079)) (node (node (lf 112709673787525) (lf 108862053597232) (lf 112709673787525) (lf 112709673787525)) (node (lf 16308936883) (lf 16509747248) (lf 16308936883) (lf 16308936883)) (lf 141302345490641) (lf 3473789)) (node (node (lf 5704425477) (lf 6125057697579801018376) (lf 5704425477) (lf 5704425477)) (node (lf 499765) (lf 118758396264486) (lf 499765) (lf 499765)) (lf 1925227) (lf 95668115193886)) (node (node (lf 1302559) (lf 6789140486433576091660) (lf 1302559) (lf 1302559)) (node (lf 100344827939109294114947084) (lf 1153051259327840312) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16577872102) (lf 117659421818926))) (node (node (node (lf 13355786375) (lf 1130531059349127182) (lf 13355786375) (lf 13355786375)) (node (lf 11745452171) (lf 1153049057888632852) (lf 11745452171) (lf 11745452171)) (lf 123709622493337) (lf 3244337)) (node (node (lf 96216999387275) (lf 1130537660177088582) (lf 96216999387275) (lf 96216999387275)) (node (lf 134702591025301) (lf 14497218640) (lf 134702591025301) (lf 134702591025301)) (lf 1925351) (lf 6198817656675055681552)) (node (node (lf 1237015) (lf 9002758780282980319240) (lf 1237015) (lf 1237015)) (node (lf 516143) (lf 1044953871946678310) (lf 516143) (lf 516143)) (lf 1135037413930598604) (lf 95668786282536)) (node (node (lf 99517413531813) (lf 7674521152677973508110) (lf 99517413531813) (lf 99517413531813)) (node (lf 1504262754050588686) (lf 1153051260267364422) (lf 1504262754050588686) (lf 1504262754050588686)) (lf 141304224719085) (lf 112163071557696))) (node (node (node (lf 84122371432583) (lf 12349300792) (lf 84122371432583) (lf 84122371432583)) (node (lf 1062952877763625100) (lf 8560226081394077073430) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 1728715) (lf 3359055)) (node (node (lf 44531361898505) (lf 76974940848136) (lf 44531361898505) (lf 44531361898505)) (node (lf 106115288703129) (lf 135255500439656) (lf 106115288703129) (lf 106115288703129)) (lf 16443613413) (lf 1179664)) (node (node (lf 963857191810515078) (lf 8560226073697495678984) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 696397) (lf 118761215098928) (lf 696397) (lf 696397)) (lf 16577896691) (lf 123156577386536)) (node (node (lf 1324114368627269638) (lf 7674593210272011567118) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 123159329734800) (lf 1153056758496673872) (lf 123159329734800) (lf 123159329734800)) (lf 3162371) (lf 138551351017536)))) (node (node (node (node (lf 73733) (lf 936833943771676680) (lf 73733) (lf 73733)) (node (lf 57727112241161) (lf 1153052356020912142) (lf 57727112241161) (lf 57727112241161)) (lf 1098999269854716114) (lf 3277079)) (node (node (lf 7453250302387237781643) (lf 90170355744804) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941189333009) (lf 127554489745446) (lf 26941189333009) (lf 26941189333009)) (lf 16980353237) (lf 3195245)) (node (node (lf 12013707411) (lf 91268592222216) (lf 12013707411) (lf 12013707411)) (node (lf 1466539) (lf 8707691955289546227748) (lf 1466539) (lf 1466539)) (lf 16577781959) (lf 1245208)) (node (node (lf 972861642219094152) (lf 1152999579327774732) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 7047094281) (lf 1153030368606601272) (lf 7047094281) (lf 7047094281)) (lf 134705544077493) (lf 9298113870836938735660))) (node (node (node (lf 1543577607) (lf 738675560435449868) (lf 1543577607) (lf 1543577607)) (node (lf 101716168319113) (lf 140747420860436) (lf 101716168319113) (lf 101716168319113)) (lf 118211661586583) (lf 3227941)) (node (node (lf 918813498284261508) (lf 130852286480432) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 31339638464533) (lf 14497022008) (lf 31339638464533) (lf 31339638464533)) (lf 141302345441489) (lf 3383707)) (node (node (lf 117108257235091) (lf 8560027915313891016712) (lf 117108257235091) (lf 117108257235091)) (node (lf 1024061) (lf 8560118003799113007142) (lf 1024061) (lf 1024061)) (lf 15906726059) (lf 117658348077086)) (node (node (lf 1288063580368977934) (lf 1153012773467504652) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 121510062301325) (lf 8707800060372300988486) (lf 121510062301325) (lf 121510062301325)) (lf 7986913385) (lf 112162266251316))) (node (node (node (lf 11208417415) (lf 10403086356) (lf 11208417415) (lf 11208417415)) (node (lf 26941055131661) (lf 108861718052886) (lf 26941055131661) (lf 26941055131661)) (lf 123159866687640) (lf 3350935)) (node (node (lf 96217938911371) (lf 1044949473161969744) (lf 96217938911371) (lf 96217938911371)) (node (lf 9002857885867424759956) (lf 134154378182736) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1876069) (lf 7822176171160722800656)) (node (node (lf 87421443301523) (lf 1044909887320358920) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819226783) (lf 1153049059096592422) (lf 12819226783) (lf 12819226783)) (lf 9298226494919463764140) (lf 98967321215016)) (node (node (lf 125906229502117) (lf 108861181181966) (lf 125906229502117) (lf 125906229502117)) (node (lf 794705) (lf 1062968273274765392) (lf 794705) (lf 794705)) (lf 9445872513900345000124) (lf 1671244))) (node (node (node (lf 92918464454789) (lf 13959913552) (lf 92918464454789) (lf 92918464454789)) (node (lf 61026184060943) (lf 1062968269382451222) (lf 61026184060943) (lf 61026184060943)) (lf 1663131) (lf 3277139)) (node (node (lf 44533509398541) (lf 6124958618387998687240) (lf 44533509398541) (lf 44533509398541)) (node (lf 105565532881048) (lf 135255903092846) (lf 105565532881048) (lf 105565532881048)) (lf 7449944167) (lf 116557896908816)) (node (node (lf 31337759301641) (lf 9076734907762302648328) (lf 31337759301641) (lf 31337759301641)) (node (lf 843847) (lf 1098992666072973360) (lf 843847) (lf 843847)) (lf 16577880243) (lf 95669054717996)) (node (node (lf 127005338427527) (lf 936826793187737614) (lf 127005338427527) (lf 127005338427527)) (node (lf 14430150867) (lf 140753059381352) (lf 14430150867) (lf 14430150867)) (lf 3260675) (lf 138552693194836)))) (node (node (node (node (lf 2483200005) (lf 1044920334828765192) (lf 2483200005) (lf 2483200005)) (node (lf 31338833158153) (lf 114359142055956) (lf 31338833158153) (lf 31338833158153)) (lf 1098999269653364884) (lf 3490073)) (node (node (lf 5167521805) (lf 1130531060825522212) (lf 5167521805) (lf 5167521805)) (node (lf 35737416572945) (lf 17181229094) (lf 35737416572945) (lf 35737416572945)) (lf 14967038111) (lf 3252619)) (node (node (lf 14161436819) (lf 114358336749576) (lf 14161436819) (lf 14161436819)) (node (lf 2056363) (lf 1153030367264423972) (lf 2056363) (lf 2056363)) (lf 1908841) (lf 123155503644696)) (node (node (lf 972878684850651272) (lf 108861046964236) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 15772262603) (lf 8781587028970692018232) (lf 15772262603) (lf 15772262603)) (lf 1103514964915290292) (lf 98967723868206))) (node (node (node (lf 2617368583) (lf 747682759824424974) (lf 2617368583) (lf 2617368583)) (node (lf 828755251310133384) (lf 8781478922788425629716) (lf 828755251310133384) (lf 828755251310133384)) (lf 8191327264458147414166) (lf 3162407)) (node (node (lf 918828891648401540) (lf 140754334187576) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 93091568025198314593337364) (lf 17181376568) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1153045214564942032) (lf 3539327)) (node (node (lf 117110136316053) (lf 9076536749378697986056) (lf 117110136316053) (lf 117110136316053)) (node (lf 12685058221) (lf 972886382303821862) (lf 12685058221) (lf 12685058221)) (lf 1941613) (lf 105563719991326)) (node (node (lf 999886538786652302) (lf 140746883989516) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1062963875027697804) (lf 1153035867104346182) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 206716105818168) (lf 7527136372163099492404))) (node (node (node (lf 1122313) (lf 1130512368188047382) (lf 1122313) (lf 1122313)) (node (lf 59926403915789) (lf 135249997512726) (lf 59926403915789) (lf 59926403915789)) (lf 1810643) (lf 3506497)) (node (node (lf 783705509597364358) (lf 1130534362313244752) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1515577) (lf 15839461484) (lf 1515577) (lf 1515577)) (lf 893029) (lf 95667175669776)) (node (node (lf 118207768879239) (lf 1153022668803866632) (lf 118207768879239) (lf 118207768879239)) (node (lf 1441187619047702576) (lf 936849882931986480) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 909359) (lf 117659019165736)) (node (node (lf 1026915284316102788) (lf 130851414065166) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 5436448785) (lf 8781695128555888640080) (lf 5436448785) (lf 5436448785)) (lf 25636487230) (lf 138552827412566))) (node (node (node (lf 684626317392527492) (lf 15570526312) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 131403384971407) (lf 108862657576996) (lf 131403384971407) (lf 131403384971407)) (lf 8389402717) (lf 3391835)) (node (node (lf 79724190736521) (lf 81372987424776) (lf 79724190736521) (lf 79724190736521)) (node (lf 516157) (lf 17181884534) (lf 516157) (lf 516157)) (lf 7986864231) (lf 86871619387416)) (node (node (lf 1261038683667202056) (lf 1071975467697684488) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 15436669062) (lf 130856380121136) (lf 15436669062) (lf 15436669062)) (lf 7852679221) (lf 7822230229749414133804)) (node (node (lf 126455112851590) (lf 8707691943194918322190) (lf 126455112851590) (lf 126455112851590)) (node (lf 14430134419) (lf 140753864687732) (lf 14430134419) (lf 14430134419)) (lf 3416479) (lf 1130481580922486792))))) (node (node (node (node (node (lf 1138821) (lf 747682759421771784) (lf 1138821) (lf 1138821)) (node (lf 22542605918217) (lf 8707800029585975410702) (lf 22542605918217) (lf 22542605918217)) (lf 12544308438262509879316) (lf 3211529)) (node (node (lf 1006739467) (lf 16375832692) (lf 1006739467) (lf 1006739467)) (node (lf 1071961176664260774) (lf 135250937036836) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 8389369933) (lf 3440993)) (node (node (lf 114358941237388) (lf 8707529810309797806088) (lf 114358941237388) (lf 114358941237388)) (node (lf 1548459) (lf 9002758795676143108132) (lf 1548459) (lf 1548459)) (lf 16040927463) (lf 94568200896536)) (node (node (lf 119307280507017) (lf 1153049057083326472) (lf 119307280507017) (lf 119307280507017)) (node (lf 581641) (lf 140753058463792) (lf 581641) (lf 581641)) (lf 7852433461) (lf 1409068))) (node (node (node (lf 11074084997) (lf 1098963530357309448) (lf 11074084997) (lf 11074084997)) (node (lf 57728185999369) (lf 17181081620) (lf 57728185999369) (lf 57728185999369)) (lf 119311441748167) (lf 3359007)) (node (node (lf 112709673787531) (lf 138003206160422) (lf 112709673787531) (lf 112709673787531)) (node (lf 11215908654132547092496) (lf 15838576688) (lf 11215908654132547092496) (lf 11215908654132547092496)) (lf 23623114832) (lf 3375485)) (node (node (lf 3556974613) (lf 134149546344456) (lf 3556974613) (lf 3556974613)) (node (lf 532541) (lf 1153051257985663012) (lf 532541) (lf 532541)) (lf 128108541542568) (lf 94568603549726)) (node (node (lf 156136825651220) (lf 134149814779916) (lf 156136825651220) (lf 156136825651220)) (node (lf 7315529805) (lf 1062968271664152632) (lf 7315529805) (lf 7315529805)) (lf 974935) (lf 105564793733166))) (node (node (node (lf 9597689991) (lf 1130517865209397262) (lf 9597689991) (lf 9597689991)) (node (lf 11745468587) (lf 8707800032884510294036) (lf 11745468587) (lf 11745468587)) (lf 123709622509781) (lf 3326247)) (node (node (lf 2080497671) (lf 1044943975603830854) (lf 2080497671) (lf 2080497671)) (node (lf 103916265447573) (lf 130855172161606) (lf 103916265447573) (lf 103916265447573)) (lf 1892581) (lf 83572547584016)) (node (node (lf 7822230218758660702340) (lf 972868788104249352) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362592287) (lf 9002947947960004640806) (lf 4362592287) (lf 4362592287)) (lf 139104127590605) (lf 94569274638376)) (node (node (lf 10773348923201055662084) (lf 972891878117212172) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 7449747471) (lf 140751985492038) (lf 7449747471) (lf 7449747471)) (lf 1711436585662906428) (lf 116560312827956))) (node (node (node (lf 2751602697) (lf 16845684774) (lf 2751602697) (lf 2751602697)) (node (lf 1062944631225090188) (lf 7674674279463350894614) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1827019) (lf 3293509)) (node (node (lf 9346855575561) (lf 138005219836022) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362543129) (lf 129757942218856) (lf 4362543129) (lf 4362543129)) (lf 15906709733) (lf 7822230214356251344912)) (node (node (lf 963857191877664914) (lf 9002902895471056437256) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 140750441922748) (lf 936857579513495600) (lf 140750441922748) (lf 140750441922748)) (lf 16040902830) (lf 116559507521576)) (node (node (lf 1324114368627277863) (lf 8560027918612425900046) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 14027423888) (lf 9076870055333542608976) (lf 14027423888) (lf 14027423888)) (lf 141304157438144) (lf 116561118134336)))) (node (node (node (node (lf 1204363) (lf 828747552714588168) (lf 1204363) (lf 1204363)) (node (lf 57727649128487) (lf 1071975468100337678) (lf 57727649128487) (lf 57727649128487)) (lf 134705007239381) (lf 3522833)) (node (node (lf 11476787339) (lf 2097307) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 108862791794726) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 15101305037) (lf 3162467)) (node (node (lf 1543675923) (lf 7305586267904576503816) (lf 1543675923) (lf 1543675923)) (node (lf 1564843) (lf 1044925280483147812) (lf 1564843) (lf 1564843)) (lf 16577847527) (lf 105563317338136)) (node (node (lf 119309428007061) (lf 1153052355618258952) (lf 119309428007061) (lf 119309428007061)) (node (lf 860241) (lf 7674737348549831868472) (lf 860241) (lf 860241)) (lf 139104664461525) (lf 105564659515436))) (node (node (node (lf 738671712145571973) (lf 140754333794312) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 101716168335497) (lf 828743699055116308) (lf 101716168335497) (lf 101716168335497)) (lf 135804250415303) (lf 3522847)) (node (node (lf 112711552868493) (lf 138002668585008) (lf 112711552868493) (lf 112711552868493)) (node (lf 16308920467) (lf 2097200) (lf 16308920467) (lf 16308920467)) (lf 123709890961617) (lf 3506557)) (node (node (lf 5704687637) (lf 738665108900970504) (lf 5704687637) (lf 5704687637)) (node (lf 8389107765) (lf 1044926379994775590) (lf 8389107765) (lf 8389107765)) (lf 7449976939) (lf 7084360459103108497438)) (node (node (lf 157232243326990) (lf 9002749775282748817420) (lf 157232243326990) (lf 157232243326990)) (node (lf 130306155323595) (lf 1153055657374416952) (lf 130306155323595) (lf 130306155323595)) (lf 16577872086) (lf 123156980039726))) (node (node (node (lf 10134610055) (lf 1071941932995690510) (lf 10134610055) (lf 10134610055)) (node (lf 15772016811) (lf 90170020102166) (lf 15772016811) (lf 15772016811)) (lf 123159866687700) (lf 3195187)) (node (node (lf 87420906365063) (lf 1107994370387132486) (lf 87420906365063) (lf 87420906365063)) (node (lf 134702322458773) (lf 127557308317776) (lf 134702322458773) (lf 134702322458773)) (lf 1990887) (lf 6346436645261274316816)) (node (node (lf 47830836387863) (lf 1153012773199069192) (lf 47830836387863) (lf 47830836387863)) (node (lf 516127) (lf 1062968270456193062) (lf 516127) (lf 516127)) (lf 1135037413930598572) (lf 7527055300772736909352)) (node (node (lf 95119098552453) (lf 90169483231246) (lf 95119098552453) (lf 95119098552453)) (node (lf 1712209) (lf 1153052359779008582) (lf 1712209) (lf 1712209)) (lf 141304224653533) (lf 1572928))) (node (node (node (lf 92918464454791) (lf 16845832248) (lf 92918464454791) (lf 92918464454791)) (node (lf 1433647) (lf 8707800033984021921814) (lf 1433647) (lf 1433647)) (lf 2056403) (lf 3408207)) (node (node (lf 44533509398543) (lf 5460875831733246869512) (lf 44533509398543) (lf 44533509398543)) (node (lf 101716973658265) (lf 17181769832) (lf 101716973658265) (lf 101716973658265)) (lf 15906676901) (lf 138548129792016)) (node (node (lf 1253401) (lf 8707800026287440527368) (lf 1253401) (lf 1253401)) (node (lf 1459221260487196676) (lf 1044949469739221040) (lf 1459221260487196676) (lf 1459221260487196676)) (lf 16443662547) (lf 138549740404776)) (node (node (lf 96218610196615) (lf 972868788506902542) (lf 96218610196615) (lf 96218610196615)) (node (lf 1728595) (lf 1062977069904658536) (lf 1728595) (lf 1728595)) (lf 3187075) (lf 116561923440716)))) (node (node (node (node (lf 1409392645) (lf 1130517864806744072) (lf 1409392645) (lf 1409392645)) (node (lf 31339370061861) (lf 82473304375316) (lf 31339370061861) (lf 31339370061861)) (lf 990910679573217428) (lf 3375385)) (node (node (lf 1155085) (lf 891802896575283236) (lf 1155085) (lf 1155085)) (node (lf 35737416622097) (lf 129753513033766) (lf 35737416622097) (lf 35737416622097)) (lf 16980353229) (lf 3244397)) (node (node (lf 14161191059) (lf 9127198728) (lf 14161191059) (lf 14161191059)) (node (lf 1466523) (lf 1153022670682914852) (lf 1466523) (lf 1466523)) (lf 16577781927) (lf 138548666662936)) (node (node (lf 972878684850667668) (lf 972859992279531532) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1663051) (lf 972891881070002232) (lf 1663051) (lf 1663051)) (lf 1135041812513980628) (lf 117659287601196))) (node (node (node (lf 2617319431) (lf 747682759690207244) (lf 2617319431) (lf 2617319431)) (node (lf 128105521160357) (lf 7305739396888977145876) (lf 128105521160357) (lf 128105521160357)) (lf 135804116164759) (lf 3260709)) (node (node (lf 7527046280383705464964) (lf 1130512370469748792) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 64325255864357) (lf 127555697705016) (lf 64325255864357) (lf 64325255864357)) (lf 9445746397716005191888) (lf 3408255)) (node (node (lf 117110136283283) (lf 8707601867903835865096) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953559221) (lf 8707691956389057855526) (lf 12953559221) (lf 12953559221)) (lf 16040943819) (lf 1294366)) (node (node (lf 105014031999119) (lf 828739301008605196) (lf 105014031999119) (lf 105014031999119)) (node (lf 130306155323533) (lf 8781587036667273412678) (lf 130306155323533) (lf 130306155323533)) (lf 7986913337) (lf 116560312827956))) (node (node (node (lf 13355901063) (lf 1130512368053829652) (lf 13355901063) (lf 13355901063)) (node (lf 26941055082509) (lf 114359276273686) (lf 26941055082509) (lf 26941055082509)) (lf 123159866671256) (lf 3375425)) (node (node (lf 96217938911367) (lf 1130531063778312272) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002839869819446395028) (lf 135253889826896) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 860261) (lf 92368640737296)) (node (node (lf 118207768879251) (lf 140746615554056) (lf 118207768879251) (lf 118207768879251)) (node (lf 105565935485086) (lf 1153051258119880742) (lf 105565935485086) (lf 105565935485086)) (lf 1135037413527748780) (lf 9297969753449839362088)) (node (node (lf 125906229436549) (lf 114358739402766) (lf 125906229436549) (lf 125906229436549)) (node (lf 663569) (lf 1071975472529522768) (lf 663569) (lf 663569)) (lf 9445872513899808129212) (lf 138552156323916))) (node (node (node (lf 92919001325701) (lf 16846028880) (lf 92919001325701) (lf 92919001325701)) (node (lf 61026049777679) (lf 91270471270436) (lf 61026049777679) (lf 61026049777679)) (lf 9224371956932425629850) (lf 3342675)) (node (node (lf 44533509398537) (lf 8559928836122088685576) (lf 44533509398537) (lf 44533509398537)) (node (lf 101716906541208) (lf 17181818990) (lf 101716906541208) (lf 101716906541208)) (lf 7986815079) (lf 9298113855443775946768)) (node (node (lf 31337759285257) (lf 1153035862943596552) (lf 31337759285257) (lf 31337759285257)) (node (lf 127008023044231) (lf 1107999865461932080) (lf 127008023044231) (lf 127008023044231)) (lf 16309182643) (lf 98967589650476)) (node (node (lf 95668787273862) (lf 118756785651726) (lf 95668787273862) (lf 95668787273862)) (node (lf 16309199059) (lf 1071986468182671468) (lf 16309199059) (lf 16309199059)) (lf 3293443) (lf 138552827412566)))) (node (node (node (node (lf 172037) (lf 1130531058946473992) (lf 172037) (lf 172037)) (node (lf 57728185999397) (lf 14496727060) (lf 57728185999397) (lf 57728185999397)) (lf 1098999269854716052) (lf 3391773)) (node (node (lf 3020005381) (lf 91269867372582) (lf 3020005381) (lf 3020005381)) (node (lf 91880723694654925561987088) (lf 13288128560) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1843297) (lf 3408249)) (node (node (lf 7748434236364146507923) (lf 14496628744) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2056347) (lf 1044953871812460580) (lf 2056347) (lf 2056347)) (lf 860201) (lf 6420223629252828135454)) (node (node (lf 1302683) (lf 114358605185036) (lf 1302683) (lf 1302683)) (node (lf 13758980235) (lf 9002947957855609290808) (lf 13758980235) (lf 13758980235)) (lf 9298262528114529304756) (lf 105564793733166))) (node (node (node (lf 4764852231) (lf 85221681004558) (lf 4764852231) (lf 4764852231)) (node (lf 1044936279962468516) (lf 7674737328758622568468) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 9076798002144061571222) (lf 3211559)) (node (node (lf 1171471) (lf 936857584546742342) (lf 1171471) (lf 1171471)) (node (lf 101716973740197) (lf 114362497499206) (lf 101716973740197) (lf 101716973740197)) (lf 1153045214564909264) (lf 5829855753602429288464)) (node (node (lf 117110136283269) (lf 1153011673687425032) (lf 117110136283269) (lf 117110136283269)) (node (lf 16980091061) (lf 972891879862042662) (lf 16980091061) (lf 16980091061)) (lf 68726792233005) (lf 112160789856286)) (node (node (lf 999903581552459926) (lf 8707691942095406694412) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1062970472097464460) (lf 1044953874094161990) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 2072827) (lf 7896071253637961613364))) (node (node (node (lf 1677795335) (lf 1130517865746268182) (lf 1677795335) (lf 1677795335)) (node (lf 130303739125901) (lf 17181098006) (lf 130303739125901) (lf 130303739125901)) (lf 1810635) (lf 3522881)) (node (node (lf 783713206245908618) (lf 1130537660848177232) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 35737953542169) (lf 15973679214) (lf 35737953542169) (lf 35737953542169)) (lf 7315693605) (lf 7527055287578597376016)) (node (node (lf 118208171532435) (lf 7674737322161552801800) (lf 118208171532435) (lf 118208171532435)) (node (lf 141300197744825) (lf 118759604289584) (lf 141300197744825) (lf 141300197744825)) (lf 16040935654) (lf 1376296)) (node (node (lf 1026919682362613892) (lf 134149948997646) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 53331750395921) (lf 9076843033735778336848) (lf 53331750395921) (lf 53331750395921)) (lf 210014640652350) (lf 1835104))) (node (node (node (lf 756683911430455428) (lf 16846225512) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 105015105872015) (lf 114360215797796) (lf 105015105872015) (lf 105015105872015)) (lf 794717) (lf 3539291)) (node (node (lf 114908697059469) (lf 6051198663690790535176) (lf 114908697059469) (lf 114908697059469)) (node (lf 516147) (lf 747687701318516772) (lf 516147) (lf 516147)) (lf 7449927751) (lf 86871619387416)) (node (node (lf 84122774184073) (lf 1108004264716713992) (lf 84122774184073) (lf 84122774184073)) (node (lf 126458200121478) (lf 134154915053616) (lf 126458200121478) (lf 126458200121478)) (lf 68727329415253) (lf 98967589650476)) (node (node (lf 126455515504774) (lf 1153022669206519822) (lf 126455515504774) (lf 126455515504774)) (node (lf 1089988771796639890) (lf 140753998905462) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 3482023) (lf 698139315229851656))))) (node (node (node (node (node (lf 1204357) (lf 1130494775062216712) (lf 1204357) (lf 1204357)) (node (lf 57727112241189) (lf 8781587005880947834894) (lf 57727112241189) (lf 57727112241189)) (lf 134704738771155) (lf 3293449)) (node (node (lf 9597722763) (lf 16846323828) (lf 9597722763) (lf 9597722763)) (node (lf 1071952929991475342) (lf 17181212708) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 761933) (lf 3490145)) (node (node (lf 114358941237384) (lf 8781316786604770230280) (lf 114358941237384) (lf 114358941237384)) (node (lf 1548443) (lf 9076545771971115532324) (lf 1548443) (lf 1548443)) (lf 16577798375) (lf 94568200896536)) (node (node (lf 119309428007063) (lf 8781713103371979554824) (lf 119309428007063) (lf 119309428007063)) (node (lf 7047094343) (lf 140753326932016) (lf 7047094343) (lf 7047094343)) (lf 68727329169461) (lf 138550008840236))) (node (node (node (lf 10000375941) (lf 1130537656016338952) (lf 10000375941) (lf 10000375941)) (node (lf 101716168335525) (lf 8707601874500905631764) (lf 101716168335525) (lf 101716168335525)) (lf 119311441748119) (lf 3408159)) (node (node (lf 112711552835723) (lf 1044926383417786406) (lf 112711552835723) (lf 112711552835723)) (node (lf 1378164161628233746) (lf 15972810800) (lf 1378164161628233746) (lf 1378164161628233746)) (lf 123710025179345) (lf 3391869)) (node (node (lf 5704458261) (lf 135249057988616) (lf 5704458261) (lf 5704458261)) (node (lf 8389140541) (lf 828753594659766310) (lf 8389140541) (lf 8389140541)) (lf 15638249640) (lf 95668115193886)) (node (node (lf 156136825651212) (lf 135249326424076) (lf 156136825651212) (lf 156136825651212)) (node (lf 5436448781) (lf 1098997068683182136) (lf 5436448781) (lf 5436448781)) (lf 7986896983) (lf 112161863598126))) (node (node (node (lf 10134560903) (lf 138003205963790) (lf 10134560903) (lf 10134560903)) (node (lf 11611234443) (lf 9076734914359372414996) (lf 11611234443) (lf 11611234443)) (lf 119311441764505) (lf 3178801)) (node (node (lf 3154370575) (lf 1130531063107223622) (lf 3154370575) (lf 3154370575)) (node (lf 101716973625493) (lf 135253218738246) (lf 101716973625493) (lf 101716973625493)) (lf 1925349) (lf 7822104113566684741648)) (node (node (lf 954862087049461892) (lf 8560036922513145774088) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 532543) (lf 9076734924254977064998) (lf 532543) (lf 532543)) (lf 139104127590573) (lf 7527046293573482151976)) (node (node (lf 10773348927599102173188) (lf 8560226075896518934540) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 7449698319) (lf 9076843028238220197958) (lf 7449698319) (lf 7449698319)) (lf 1711436585126035516) (lf 117659824472116))) (node (node (node (lf 2751668233) (lf 1269808) (lf 2751668233) (lf 2751668233)) (node (lf 1062952877763674252) (lf 7674737329858134196246) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 2056415) (lf 3342661)) (node (node (lf 26939175854093) (lf 1130533264412213352) (lf 26939175854093) (lf 26939175854093)) (node (lf 3825541145) (lf 130857453863016) (lf 3825541145) (lf 3825541145)) (lf 16443580645) (lf 9297969740255699828752)) (node (node (lf 963853893275631750) (lf 1153030365385375752) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 140750441922744) (lf 118760543928368) (lf 140750441922744) (lf 140750441922744)) (lf 7986913395) (lf 9298113868637915480104)) (node (node (lf 10847144907794660253702) (lf 8781388847497343172622) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 123159329734800) (lf 1153052360450097232) (lf 123159329734800) (lf 123159329734800)) (lf 17248813248) (lf 117660629778496)))) (node (node (node (node (lf 80273610948740) (lf 891797947497889800) (lf 80273610948740) (lf 80273610948740)) (node (lf 31338833174537) (lf 9003083042754686468110) (lf 31338833174537) (lf 31338833174537)) (lf 121510599237781) (lf 3277077)) (node (node (lf 13624270987) (lf 2097403) (lf 13624270987) (lf 13624270987)) (node (lf 35737416622125) (lf 114360350015526) (lf 35737416622125) (lf 35737416622125)) (lf 16980386013) (lf 3342691)) (node (node (lf 3422740499) (lf 8707538817509052563464) (lf 3422740499) (lf 3422740499)) (node (lf 1564827) (lf 140748494602276) (lf 1564827) (lf 1564827)) (lf 16040911047) (lf 112160387203096)) (node (node (lf 119309428007049) (lf 78074720927756) (lf 119309428007049) (lf 119309428007049)) (node (lf 663561) (lf 972886383511781432) (lf 663561) (lf 663561)) (lf 139104664461493) (lf 112161729380396))) (node (node (node (lf 1105927) (lf 698136016963354636) (lf 1105927) (lf 1105927)) (node (lf 128105521160359) (lf 118757188304916) (lf 128105521160359) (lf 128105521160359)) (lf 119311441649815) (lf 3178789)) (node (node (lf 112711552835717) (lf 16846094384) (lf 112711552835717) (lf 112711552835717)) (node (lf 133052988022930) (lf 108863999754296) (lf 133052988022930) (lf 133052988022930)) (lf 141302345474265) (lf 3539325)) (node (node (lf 83418980840614172431630340) (lf 7305649318299359805448) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 499757) (lf 140748628820006) (lf 499757) (lf 499757)) (lf 16040960235) (lf 98966650126366)) (node (node (lf 157234323775510) (lf 1153011673955860492) (lf 157234323775510) (lf 157234323775510)) (node (lf 114912724082829) (lf 972891882009526342) (lf 114912724082829) (lf 114912724082829)) (lf 135805928259798) (lf 138550143057966))) (node (node (node (lf 11208351879) (lf 1130534357884059662) (lf 11208351879) (lf 11208351879)) (node (lf 1053937981860438154) (lf 10066722838) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 1008925627905638552) (lf 3424565)) (node (node (lf 96216999387271) (lf 140754334302278) (lf 96216999387271) (lf 96216999387271)) (node (lf 6936804533563976614036) (lf 129756331606096) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1990891) (lf 6420223621556246741008)) (node (node (lf 10256524826167014998022) (lf 936823494652854280) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12953575599) (lf 1071975469710950438) (lf 12953575599) (lf 12953575599)) (lf 1067481769849749676) (lf 95668786282536)) (node (node (lf 99517145063557) (lf 91268994875406) (lf 99517145063557) (lf 99517145063557)) (node (lf 663629) (lf 1153055658313941062) (lf 663629) (lf 663629)) (lf 141304224653501) (lf 138551351017536))) (node (node (node (lf 92919001325703) (lf 13288824902) (lf 92919001325703) (lf 92919001325703)) (node (lf 26941189316623) (lf 9002947939163911618582) (lf 26941189316623) (lf 26941189316623)) (lf 1728667) (lf 3457359)) (node (node (lf 26939175837705) (lf 78074452492296) (lf 26939175837705) (lf 26939175837705)) (node (lf 106115288604825) (lf 134156257230956) (lf 106115288604825) (lf 106115288604825)) (lf 16443547813) (lf 105562780467216)) (node (node (lf 13745439023113) (lf 8781587002582412951560) (lf 13745439023113) (lf 13745439023113)) (node (lf 1630279) (lf 1062963868517138480) (lf 1630279) (lf 1630279)) (lf 16443662515) (lf 6641611587432091074604)) (node (node (lf 127005338443943) (lf 8560036925811680657422) (lf 127005338443943) (lf 127005338443943)) (node (lf 5839167571) (lf 1099005866923688040) (lf 5839167571) (lf 5839167571)) (lf 3195139) (lf 138552156323916)))) (node (node (node (node (lf 2483134469) (lf 118757658787848) (lf 2483134469) (lf 2483134469)) (node (lf 26940786647049) (lf 8707538824106122330132) (lf 26940786647049) (lf 26940786647049)) (lf 9003002018649834406036) (lf 3408153)) (node (node (lf 3020005387) (lf 1130512369127571492) (lf 3020005387) (lf 3020005387)) (node (lf 26941055115281) (lf 130853024677926) (lf 26941055115281) (lf 26941055115281)) (lf 15101321431) (lf 3285391)) (node (node (lf 12013723795) (lf 101164197019656) (lf 12013723795) (lf 12013723795)) (node (lf 2056371) (lf 972886382169604132) (lf 2056371) (lf 2056371)) (lf 15503777959) (lf 112160387203096)) (node (node (lf 7969822186296669536392) (lf 90169349013516) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 630859) (lf 8560226100085774745656) (lf 630859) (lf 630859)) (lf 1135041812513980596) (lf 138550008840236))) (node (node (node (lf 4764803079) (lf 1130517865075179532) (lf 4764803079) (lf 4764803079)) (node (lf 128104447385737) (lf 7674674278363839266836) (lf 128104447385737) (lf 128104447385737)) (lf 135804116066455) (lf 3309861)) (node (node (lf 918828891648401546) (lf 1130517868027969592) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 64325255864341) (lf 129754720993336) (lf 64325255864341) (lf 64325255864341)) (lf 1013431976714764496) (lf 3473791)) (node (node (lf 99516071190661) (lf 8781388844198808289288) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953559213) (lf 1153022670817132582) (lf 12953559213) (lf 12953559213)) (lf 15772246187) (lf 138549069316126)) (node (node (lf 122606218043535) (lf 118756651433996) (lf 122606218043535) (lf 122606218043535)) (node (lf 1062970472298815690) (lf 9002947965552190685254) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 7986815033) (lf 117659824472116))) (node (node (node (lf 13356032135) (lf 1130517865612050452) (lf 13356032135) (lf 13356032135)) (node (lf 59926672416805) (lf 14496743446) (lf 59926672416805) (lf 59926672416805)) (lf 190221686292554) (lf 3408193)) (node (node (lf 6420178585566483398790) (lf 1130533262801600592) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9002857884217955877012) (lf 17181573200) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 7047258149) (lf 6420241635954756255760)) (node (node (lf 87421443301511) (lf 7305739390291907379208) (lf 87421443301511) (lf 87421443301511)) (node (lf 1581121) (lf 9003083055948826001446) (lf 1581121) (lf 1581121)) (lf 1957999) (lf 105564391079976)) (node (node (lf 810742502202318980) (lf 14496677902) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 6510223377) (lf 1098997070293794896) (lf 6510223377) (lf 6510223377)) (lf 9335178535360133824700) (lf 1736788))) (node (node (node (lf 92919001391241) (lf 1769627) (lf 92919001391241) (lf 92919001391241)) (node (lf 96218744414351) (lf 11006246948) (lf 96218744414351) (lf 96218744414351)) (lf 6510321749) (lf 3391829)) (node (node (lf 10035389073414974177288) (lf 8707502788712033533960) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 105565532782744) (lf 135256305746036) (lf 105565532782744) (lf 105565532782744)) (lf 7047274567) (lf 117657408552976)) (node (node (lf 10330428896601853558792) (lf 1044953869933412360) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 15436792007) (lf 127557845188656) (lf 15436792007) (lf 15436792007)) (lf 9224480056519836713138) (lf 7084360466799689891884)) (node (node (lf 126455515512999) (lf 140747018207246) (lf 126455515512999) (lf 126455515512999)) (node (lf 14295916691) (lf 1099008065946943596) (lf 14295916691) (lf 14295916691)) (lf 3326211) (lf 698134917183275016)))) (node (node (node (node (lf 303109) (lf 1130533257969762312) (lf 303109) (lf 303109)) (node (lf 57727112224777) (lf 129752305074196) (lf 57727112224777) (lf 57727112224777)) (lf 1761367) (lf 3440925)) (node (node (lf 5167751181) (lf 891803996086911014) (lf 5167751181) (lf 5167751181)) (node (lf 11215908654132681343016) (lf 13959299120) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 193520556802128) (lf 3449251)) (node (node (lf 1220629) (lf 127552476479496) (lf 1220629) (lf 1220629)) (node (lf 9224227824150015983770) (lf 1062968270321975332) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 15638249700) (lf 7822176178857304195102)) (node (node (lf 1269907) (lf 14496661516) (lf 1269907) (lf 1269907)) (node (lf 15772246155) (lf 9076734934150581715000) (lf 15772246155) (lf 15772246155)) (lf 1135041811574325428) (lf 117659421818926))) (node (node (node (lf 2617434119) (lf 137998239137806) (lf 2617434119) (lf 2617434119)) (node (lf 1044928033423917192) (lf 972886381095862292) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 9076770979996205891734) (lf 3227943)) (node (node (lf 2080514063) (lf 1130517868967493702) (lf 2080514063) (lf 2080514063)) (node (lf 101716973740181) (lf 14497136710) (lf 101716973740181) (lf 101716973740181)) (lf 1153045214430691536) (lf 6198790635077291409424)) (node (node (lf 810731505810817156) (lf 747672308155727880) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16980091053) (lf 8560226090190170095654) (lf 16980091053) (lf 16980091053)) (lf 13429720636300764741676) (lf 116558836432926)) (node (node (lf 999903581552459918) (lf 7674737324360576057356) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1062970472298815628) (lf 1062968272603676742) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 2056435) (lf 105565196386356))) (node (node (node (lf 1140924421) (lf 1130531059885998102) (lf 1140924421) (lf 1140924421)) (node (lf 130303739076749) (lf 7305658333195195957270) (lf 130303739076749) (lf 130303739076749)) (lf 2056413) (lf 3547567)) (node (node (lf 783713206245908614) (lf 1130538760359821392) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 4362543157) (lf 16376332404) (lf 4362543157) (lf 4362543157)) (lf 958565) (lf 95667175669776)) (node (node (lf 118208171532423) (lf 972886380290555912) (lf 118208171532423) (lf 118208171532423)) (node (lf 141300197728441) (lf 1044936275599491120) (lf 141300197728441) (lf 141300197728441)) (lf 131407344877742) (lf 105564391079976)) (node (node (lf 1026919682631049348) (lf 135249460641806) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 6510223377) (lf 8781713142954398154832) (lf 6510223377) (lf 6510223377)) (lf 141304224555201) (lf 2064508))) (node (node (node (lf 756688309476966532) (lf 15838961772) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 131403384938639) (lf 14496858148) (lf 131403384938639) (lf 131403384938639)) (lf 6241820749) (lf 3318163)) (node (node (lf 114908697059465) (lf 6124985639985762959368) (lf 114908697059465) (lf 114908697059465)) (node (lf 1414164371881738282) (lf 6789149506826970382372) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 7449927719) (lf 92369177608216)) (node (node (lf 101715094462613) (lf 140751984984072) (lf 101715094462613) (lf 101715094462613)) (node (lf 126458200121478) (lf 135254426697776) (lf 126458200121478) (lf 126458200121478)) (lf 8389566549) (lf 9297969755648862617644)) (node (node (lf 1384489) (lf 7674737325460087685134) (lf 1384489) (lf 1384489)) (node (lf 1744981) (lf 1153052362329145452) (lf 1744981) (lf 1744981)) (lf 3514795) (lf 10402988040))))))
set_option maxRecDepth 524288 in
private def p21362 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x311e1a78c46993b015464e4c9980aa3262655c04f195504760cf811c8aef16fc2bb45398b8214e22e9c5bd0ba517462de85d0837706740dd41b9833a06e22ebc5bd0bad308e1998c229ac7014c6434cb180a632c263ac05718e930e624a8c389ac30fcc21c4d5f82a6003a135c0c9001d0996132830504d5357608f81949ab7144c1bd4d598096355e287837a86fb10b41be4d558a5e152a6a9c22d1aa301246a7c51103f5191632986449a9b116c21c4d4b800a036a0fbc51503ed19de354867698ef015c63b4d49822a11d26a3c27503cd0dfe028837e9a8b14c423a4d43831219426a0c6450986194c3474d2980aa34a269fc40908e9342601f8d089a7b142469dc04b06f51a4e35186929a73096426d83a91a5534de31d82a09a6b062c328c02300fd0bfe359865105fd34ce2838525099216aa698c18b19bb008c03d441d8ad616aa20cc41908b61072151c1e7054618ee66e863a9a5f0c1414145a98a4a13242d44d2d859610442cd42bf858a0afc18f4d2b8a5a14fa694c509193132b62838cac8adf15bc18f4d27806a3482652c17f1949158628285609a37346c2e58245185e1552220c4410a95349630e86269a47093418f4d218a0207a268fc50303d132c62858cb08857000c005814588220b2c0a244278856109c23a4d1d84e2079a68dc5cb0a9a11062678594887f10fc23184409a33015c6444d17888e34561f9843c8c0f19fc3034d13830a011c03f437d8a26012c1be4d11804203ec2d84d0f800e000c0b04d0d89f2342e01f81e89a1304340b881e902a21904309c6970c25341e11c808085b301441bd42d585b20c0c16a4d058916125c25b4c6d80ae31b2681c159093610f20b4cab302ea28720b2c169001605921b4c34506d1167e50e8ab302e2295a2ccc111027d15562cf84c90b3115462aa84c70aa1340604380b099ff15ac2cb41bf860e0c0424c81be82c704440b14cfd898a131c2af4cfb810e035a2d8c087016916b62d684cd0b6133e62a485e0985b0674616847499ef14540fe4cf5869e31ea25fc30d04c512f625f8459097933ce262855e99e3126425b4cef810e02ca676c1a1016533ae1fa857699d3021c06c4b7f96fe2dda673c247001d3396282855c97f30d3c1b04ba997f216e45d44ce38a1e1572670c0350086259266fc5b51745180e2b286028deb046421383fc8dcf08cc130469b8d361b9c2bf86e48d3716042c286f48c6318c435186048c971a6c3254cdd8d42191a66dc00b001a036266cc2450505335e2c0857f0ea115c626885bf0ae211d266ac5050a4131a617287cc8d4f31a40e445fb8d4e17ec34184a099a714743af4cd199a2334c54982011501334e10c820d14e9334653b8aa3040e2a22667c04700f5333614185609997141428f4cc98a221342662c5bf1989331e3048632998b15b423a4cc38566135c00d81c69983091404680d6817716442e940b7816e001405d436986d2128265fc349018e06c22f8c3310a7a171a2eac4a306d30d6c1b3c6870d12196a0dec19d0379052624a85d48287050c003814881070da418083668103020c00180808bdf00042f885ee997b14d41d04cb580aa32d265dc4a31973176c65bc6b10d01186634f8618996b10dc289837e96ff2d742db8b7e996708ac2914cb1845e07ea657c4d7038932b6216837c9957023413b80d699532e545e885b717b1329e0068162994b04440b34ca387e611d2650c24504c12136427884d08e9199633f8664993f1a8c3184c9d885e0de264dc50906f53266217837c992f044c18f463980560b340a245af885a16ba2fcc5f90c71024e0d08092992b023c06c4c938a1e324628b8284991f07340074c81801a05aa312cc810c4932362ab8288991714bc2ae4c898a2e0dea643c51503f5321608b8160990704440b04c818d661a0263fc1330272003a63ec4cf0b2d31ee122828898f3124420a4c778a2e0dfa63ac51703f931ce1f9841a8c131a6c304466b8d6619aa307c6970c1d1a5634d869498e315ac2ca4c6f8b7a1752331c6a30cc531b628b81fa8cdf187434145fd8bfa19ba635cc1b0d0531a6332867f0c6d319e19b8c4098cb06740d080d898c7160419685c498c30b6c1b04c5f848a0a1262ec5070a3d316e2738597099a147a62cc4c50b5514a656c85b91565149e29384c50a51315e26684cf0ab9315626284c70ab9314e2ff86ac98a3069c2e380950a763102286c50d0b55313e2828526989b1764625c6b10d49312635a8c1b1861311e19b836098630cac6184c45866e310e177836098170bac6054c41848a099a61fc5b5156530f61ce847498770c141424c398b7a0cfc2a485d6986f16cc56c4c3583260afc0cc4c33808a01f400280d8986312242c085c48caf195c30ec6a90c3930be0e5833b04c130b608c81bc880b0fbc2024c2b857a309a614c1a50b8a047c2bc8416984f091419d831e984b12240d24c2389121712346c4e70a3d197631785658d4218ea2b1c5630996159206fc50d0ac9037606e800901bd1806300865c8bdb17b434684c2984304440074c1f833a06fa60ec3f3082d306e35486a6983306c460bc655182b1acc3124c138362304635c862b8d1218aa358c6b30d61303e04a8266981b0ba4605c33506c1302619d82628c431ac435986548bff17fc3104c0788fa0c940d24c05868a06ba601c39b076d) (ReplayFast.packedGroup 6 0xd922edc34d0bb537f627681da8d6f047c35b4dfb869e302a6dac5731b69242e19a890a991b02f46464df989da07626e3c48b1b8d37de0ec84ef09da175a2f8c2eb0105121624285f09beb11446f9c497097537c603881089bdf1694466c3470bb11abe35788cc9bdb1ac46f5c34d1bb137a61f0848d096d37960548de49bcf142c28f4de58146003a6f1c1cb047537861f080ad0211377e1fb811c9bbb08145964ddb819e0a0a6ecc5a50bb1375613084ed03b9374e177806f0331372e19984890a76171a6e2c5cb04c5347e0e582d098270cdc48547ef87e610ea35bc57905a51a9624b8449097119c619985c68cdb013c007466b808a0382316c1050212098402285fd846637122eec0ad04cd170e2408c628a6f0b2c2aa43cb86a6372a1d5c34d18261762198c51306ed06ce1f083cd06620cdc1d585370fa61f7c1cb85df090e242c68f83650f421cd41a080c70ab60f2c33686710bfa193431686b7036617741b584210fae371c3ec453787560f84245848f0fe60dac3f743ab875612c42568ae287570cc41f083cd075614dc25984ab0b8612243e987b90e6a0e5c63183510d4a1a2433580bd01a2374c1e54c4d8ab6176a2e1c489069a170c3dc87d918c61ab62d28c4c8b8712243e987b9072e318c35286b10ce6176c2ec83ed0aae156c2d087a1087a10e41a78245050a01541bd81ef18d914de1d58331066e0f844858d1f0106170c2b1871305de149c29b45c3866e0d941a0830d0ac6170c04145ff824a06922e1c16d0b8617fc17a823504c613942a5862b8996147a2ffc73515ea2bb455685ff0c4e18ac60d86b9184616cc2ec45ff836209cc3d043ab8756020c1748331066e242c29385630a6f2bd4576851d0ab61d3a1d5c3ab066212cc25585ff06d61f5a048c267012214dc1d046ab8626098a2ffc3970d561ad431385ff083204f409a86ad0e6a0d342ed8cbf0362155c3d080bd19e91ab61a881bd0d12013413545ff866612142bc8c230d4a1ab433985ff07da105408f81a48d57306c2428c231baa19321d5c3e10fa50cc61f083cd0662177c3ef83ab0fa519a6240857f0b890eae24287850be21aac334853d090a0e5c1d54dd587da15e420948cd8afe308a198c331066a0f8448588cd091602ec2b187d30fbe0f84466848b06620cd405d890b0aa21e1429e8dd49baf0dac3d448cd87c223326eacbff1ba7156c3d048cd8fae0dac3e9433187c20cc424785df0672174c63784eb0a9e133c26585310b36123c2de85ab1b8e0ddc3ec85a51199242e1a78364919b0dc4466890b094e2f0a6e8c34f0511242e25c8407880e11d2198c3e10fa61f7c3c287b9066214f42428397079a160448585c89b9f118c2094dc7892e371a6e6c32908fe027c0d4c12d0351372e06886889b93112c24584b89b8f111425c4dc5804a01fa6e1c077020537062898d3a9b670e8423a46178c3a185a52fc02b1b6525062758597121b133c2a5490b8d5619a41d5c09f075518a627481d88c1701541bc40418c1618a201bc037121a010c020890a921b00dc4a0803f121900de0198035006e297a6dfc4e31b191b060be81628d7b1b0406386bc9b7b00940ed4dbb842a36326dcc03101d201a2610c04d184136de28181e69b6b044c1574d6d809e35b231cc4110c7136ce08a813e9b6301446ab4daf831a050a6d6c055087936ae01481da9b3f00ac6cf4da98936307a6d3c027028d369602981fa9b470f4438d44d789ae36326d0c4cf098e166a214c429084a11d21dfc3bf038d347627f8d1c9b3f08d42748d9d858e07726ccc2b51b31366e02a8c9a9b3313840e34d978a120b621dfc3bf025d36560ff85268a4b14242924d938a2e07e26c8c04900fd333e0c28cce9b1f011407d818500f5363600b82550389362e00e82b3038d362621786a09b0f13bc0ee4d8588b210f26c1c4c506f5360605683ba9aff04ec60e4d7d82aa04726bdc047030601fa6bcc34f181935de23184b69aeb010c2818d1c9ae700ec13784f9054535c619b83610c6b0c34133460f993e071a1dfc60f0c690eee1dd845d077d35be00681669adb09fc69fc51103f9103e2078d3e8113097429980889ad7128432686829ad309342684d67823a003a127c4cb0a950226044824e9a3f0d441b24d1b88c6105266fc5051623139429045d1891e1742581c48b08292bfe09a811c912f09bc0f3489588ca12ea359c351037116a628385a88cff19fc5888aff041a2c2a354c46b07711a8e24c81ba8d43012c1bc469f873a024a321c895112e11d22fac5f50c851a6601d826f09f2079a34bc4e50a3d1a3e62a8cca8d13126460f46878a0a322a33fc67f161a0824581467f8422088457e467d8c1e000233dc4eb1a3519e623e84a08a2b14542d545298a522b7a0a2c18d028919d60218d1e8cbf16cc66f40bb8b7a02ea316c65f0c59188e32f86228c1b197c30646538d121a1a30dc6890c3517de32985f68beb19fc2fa46698d3219a2305c6990c15193e34f864e8c9b1aa432646738d6619ca2f9c6970be50a9e35182a68bd71a842f544c38d1e130a22bc67d08ad19ce33c84568c9b19ec22b43f18cea0fc22f9c67307e10a9e32682a6800317cc00045eb8bd600022fac5f5000117de2fb80009acb143c1bb442b831a10aa682c4451a09341e0c78d0699d716fc67541498b7a0522661c21d1985)) (q (ReplayFast.packedGroup 6 0x206e6ca857d0e9a07fc4018603056e013c455883d079222cc402c5111915200e40188b1043e224a401c223042e22622bec57d0ffd180e01486028e13200c384881a9007200c45382051131200e109821f11211c26402820710051b7636e88d28c0713b412f81da8afb210443180490c06219c384857c9083180c435820910cd180e301818f10ed20e61da8cec906b03ec15b462d804201fa301c6030006008415b46038c0607fc41a80490a4e18b241ac1ff00fd18b671688b11c8e2272301c60303fe13b40ed825f03fe0c64183862d0101180e3018101056e01240ff85270f31180e0ff8080877f138415c83be8a4b08d429241e3841609bc0b98db90c06078a419c65d038920c618c8307034202cc05b802904c520be080802100f920ae2b281e2904b11241bb482180060382406c04f01c119c624486708ffb305c1ac47f988e60f141e188c88fef12242e3447388e611a4230846f108621341e088408f33219c43d820d10c51d363a6889d0446229a3a6c20b042622c233ece39054115861388d371a3904be33e812e89af0adc433883101ce03bc41c80450ffd0ade15b819f0342135c43382b70ac21d340ff879910620e8c00c886104aa36fc31986091c8638ac41c479b86c214aa3ccc2b71c6615843a6807307c91dfe470838311811d363bf82b71c661d3429388670f3220c412a8e4b0c66192c71f8d571922220445488388f330094430477f856e38cc012874d10ce0864430474d8a4e21ea36ec3811189158643985610dba32241c0838d11891c260128e328dbb158428582b704622c4471e457d90c2085443545618ac215f42b0877f1b6221ba321c86304e222022b0c31910e6219c71e830f0506190c41d8561071a212413788a68ac314bc2b0464390e6219c3a680f3061e0c64141877f060e1c2413082b7033e068400786431c5a1b7412a838d11311b7636b80730e85190e239846908c211bc36e8c9b113e0804321474d861e0c64141870910e60adc4338835105e20cc10080ed04de38cc36ec47308c20ee43a683cf0db91d3603983cf0e991dfe1c088728da31b4404f86cc8afb0c64187857c8e1306840cf82b709af009400742b7856e1c2440984d7070a22f2384c4d7071e0e0440744d789ae326c43d468784c2154215bc4d710f60c6418382b704c238cc0e685268afb0a1471a42b790ce0adc72686871c7a139418c830f0afa379c142467b870a21ba2bece3d056e13942be8e370cf61bbe284851e8cf70c1c187879b1c820fa2315c2350a4d15f671a8867020614ae36f86ef0a470a3c36c44fd98fa153218ac4e50c56153a15bc68710420c6418782b7050a38d43fc83c91936203a15bc8670d0e38f427287f70e1215442a6852b099606840cf800f056e0c5429181a1033e38f4272854d001e133c115802d105619ec09e8596862b0e8c00c81f91c6a08ac11787f91006203404280e704aa138c6dd80a1998e028215bc82106320c3c15b83150ff20a241398798862b0e8c6cb880f09fa0c541178522862b0c541158d92862b203441284df00320c1c18a880305a2095415a8dbb0efe18bc31b85ed0cca15f41b64799904a0c1c18a81f9045608bc401880d05a2095415a876e856f209426f882106320c1c1878461062a11bc402828504e238d43fc803b1b3e00ac3cc87fd08360b4c15b880c9b3f20144018e2f1b1a32ce32e8d1c8f3308d429147099042139418c830f08c211bc3848cb3100a0a141388799046a38a46cf88250ffa106c20187a88f331394659880504e220ac2e5880d08c211bc4128d931c6600ac0e787fd08360ade20182b70f31364e18383150c5238cc01582d29967142c659470990421c2434b4817845e149a384c80309e2142c28488051c5e203c13880431b7e19740f346878d0e1c223cdc38511811c2626b881b070a355c46246878d0e38f226bc4d71aae0e443cd44d787221c2443387f71042200c12a821909ae18cc32588a90ff232443cdc383101d1c264338319061e0e444108383101e205c64887f9051209cc38481ff041a364c40247098342067c007802b0ffa1d3c0e7879b025a04943d48709088e0de2648c319061e06840ce80e119220b62726c0ef1061392e10c84d69c9300ac0a34cc98a5e3322723c207112539160e882608c6318c40344e3d90ce38f443f4e43810a039c0504e4189660d9271fc86f070621ea71ec831060e0c64133825908e611841de83a90f1d38ee27485249c73327c3244e379c6a040a454c27301ce0a8241dc83b04e609bc454483b88e611a4230846f107609c44264e35834206740704e33833e06840074e31868a0d62717ce2f0402085c4024e2f9122082c4014e2d9c5a086410688909c5b226410088a69c5703fc63241ad829a06b205dc493067a02ea714c2c903b1389e04f81a69c4b13ac2094e238b8214d423a4e2188fa17fa0afc15d02be003a70fc47d0c99387612582889c3716242c784d09c331334262859a9c2f126c0ac81ba9c2b126c0ac81bc9c170f5c23e8e0b1c2719bc251460d8c1a1a2a708c46b08ca10f2707c1b11c1b18942504e0b865e02640d34bb192d60e145d8495787020e3c4ab4e098a620e826edc06d020d0a2e182830103da376a143c28b061a0a1a703c3ef0ce5381624b8449096d380e1fd811c9c030d3c6214c61869e31826ffc3390bbe) (q (ReplayFast.packedGroup 6 0x1e206bc00d0016035a518c2af063d0ace15a82b3146115ce08b8573055d06a6195848303513a8e0ad804503312e9e24d8ba69d43084c597496b840e25aa74fc275165d3a7619385c689c313840e2497d87f6047418b84748ae3144c2b845c98b4a25f2196c32d0b91052619f81489d23089c1304cb7839a3a42453ccb7114d3a6e19f831e9d33098429784ed0a953a5e006800b01b53a56248841a9d2714ec1324e91815e0982747c57507f60aba746c33f0a92399c61c4e8b87d22b5a744caad13c203a44944e87801a001c0594c7d982a1ac463e4e818bc2304a2ffc3211d010b7616e86570bfd1eb62ad87ac9d0b00840594c4386a2310a741c351066e0d92740c3471cf539fe3588dd88b070f9c4ce457b8af6160c2614e7d8a1213422fac0430bea21ba73dc2df06b10fd61fb83f5055d39e60138d0089fb13ac27e4e7589da39d273bc2451882098c01484e903b939d601281dc8d5b1ab46184e7389d20992738c32b090604b40d24c518666122430e8c1b18a131f61a68c7c9cdf13142cb4e6d99de0982735c61d034939a6003800b00f1399e13382631b0f00a46c34e6588ca0ee2731c35306c103ae07589149cc3000c0a04e5f85120a140278ce89cbb0d340d74e5b867a164424985d69cb30d340d84e5789220ef4235841a9c4f389c1dd4e519ca200941674e5589ce1654266852097f30cd45fc4e5389d2139c16a4b0b8aae02f414349b596c22c2c12d89b49ca30b3c12181da9c9f07bc1434d238b82348a726c4cb0a99145628a82869c8f353c0298282918b16fc4624e41804e00a416a4d4f8512353c1414ca38922328a71fc00500f538f600180da9c4f389c0108009016138de2b58c590b2936ae1fd847486470c8c1ad42d3848636ac1674243859e13bc16941fd847a090c02481fc82c301340b04ddd808a01e2632c351183d1abe09386ae965b144c2d54b0f86a2302a10ec21d1659084610889171516084c55a4b0d8bce02ea32bc65706b12bf62f38c6e8c2f185c0bd495389062c3a496c92d161a37744a9492d925a084c10f8afc961f049c0d244bf808a01241414363897e0d8a230c5bd0676227413184610592175a49fc955165e0814587492d925a081c49f46ab86760744355455f98ca157a612c333184938d61c1895c9c5b25344aa820d130938ae0de804d183d22f645e82609c532a244e88275154d389e01080789bcf011c0b04ddb998233ec1334dbb862609826dbc02100f5357e6af894c844b0114112807894eb141c2d546af8666309431186ae844b001406b421b844a086c1078a74844b244c101891084230894108820f123d089654982251225367e1a58dd89b27011c0b346ab804209820e9c1d30d5535461448d51050507ee02481fa9a7f012469f4d8b80460b526b9c353184d07d60fb8c7503ea014c21f4d5f927a081c4c24d37855204441674d2586260b5a68fc3270b8933b62d085d8998f05640ca4269867609a41674cb79a4a20d2648c5e715753236022804d0325225e1a288a68d77225c35d4c8998da10fa63ec5db191a06c2632c5c104920c7a615c1571abd308e022807c982f066c0ca804700f92ea60cf82a9184d196e06a865a9167307c04388b2974f057c0de48e986260c14168465b81a6003a2bbc2ab0aed186e30d865a91c30aa400748d9850a232414448d3959a29f41038a8e9193013c0fd40f181e22662462c2ab063d230618f824909a1227619d889c917b091c06d48b3837a307c02680da916301240fa48ab848a0cec2398c2b04c1229e05f81b0913f0744132489d84c60af615e831e9133072c44948978c020d6229cc2490a7109a61898268912709141314843869e210a0f1c03503c51e6e1068d728dbb13843cd4523852a148a2bec57d0db922460678dda8bff0cac2ff48818676347a43fc03b112d2186197886090730ccc41c4877809620ba437c0431b6d1b0602386c08d33083434c486b86a21a22433cba90b6616dc5d3486386a23852430c4871c4d17661a685d88d6f0ccc244861d1836069435b8c22906b121c41a484d8d021282424c30d0602098a097c085002a04ba421cc3b06c511fe2508cb70bb1115e1cb847f08ad21061898303107b072c131466d850a0a24043866c8d570cec35582d0907312240d341498a92052241ac09b034d204e023811102fa059a407c19f03421d32404c42d0b59110627584409007172c25985e08f370ae40e346d7809a038234bc045106911ce40784730096204a2bec38d070622f2239ce3f10fe13946f3887f09ca332c401857d06320c3c14288090d2e203c022883b08e61e6c41e84d706320c1c36b86cf046e09823cdc4d7060e0c3c128852700da08e43cd447390fe1a5c001880f107211cc41ec06d0a4d11ce23988d907022322239c319061e0a142394839820220e2407c8030ffd1fe600f84e303891a5e401887f056e38cc01086970ff12026404880f10270adc0108e32901f22ac4598045079220f23fcc80f0702204a239c19d01ba1fe423983c91179200e33d887f100a200a34bc003056e13941da86970996153c05483b507c9206e2718d8a8d8704b409386c2900b142434b4803872221ea3a6c029001d180e0018c648afb21fc0ff8d950afa1d344018603056e015c0ff8d950afa200c30182b70e9a013c40d8223109223141e4880511d1) (ReplayFast.packedGroup 6 0x16cc46f8b2d11a10e2e2e08ce4863b170418d83110aba158c288828285a707ac447428d80563672107c20f1a4d039e07384f70a4d090e1c4887483d712cc0ebc5bd0bc1039e43e80e703ae21c41c5880083af039c438838301ce075c0228049008e13dc0f5852710bd07ae432887106220c6c14185c10b7e119c23681eb109620fc27484d10a0e141422188511172213a0f5c8710b8216fc43e84e909a214141e4888283af11c418d84f7004a01f40f58559001a01fc0738309062e0c7469a818f0486379416981d6848713dc012807f01ce11c418d807d03d6156418e818f1a6a1704184845f0b7a0c5c1dc828d1ca2090c2a582668ab320bc07f809283d713dc012831708da003c0f58878863b230c1c088d0851b13dc18d830903ae0774276826683d7344c69a811c81cf170418d84710b7e0c74233831108be204426a83911032039c2b884d109e2143c3a5802f00a2012c1ba828d0ff6201c414882304ea1e7c0f585590b4e35023a5c81107222064073838d103e16fc2e084d10a1e13dc411880706360c44142880b041a1d2a40fc5bf0b82134428784f101ce13dc18d8471062e11b40128e0d00fe076c128881f1a2634d40c7811d001e379404980ff0d4222b4451885d10ae22dc20f820d1a11207e07188d111c603fc42388af114a083401d8560903320441c884ef09da131426a82d91b0600bc02b804b100e206440f88270ff613e477988230a5a09d42618b2d1051130e2b384c30c8a07aa408c87d09d2233a3a5c2710e9513de27b8811044e08ac07384ef10fa22ec44344f789ee21c2073c5c10b7e039a27bc8c709ee204411388a11059231e1b78811045613dc1c888c6917716e445d4b2d8b7e3aa245ac5bf1659204627b8ef51cfa22d441388190b7e16cc414838310223aa628985ae916b3aa445a4ef5872239f245fc8db117e36c44224ea98b7e16f41648ea89de7170418d83110a1e33366d88ccc9cfb22d411a887c916b22d427b8240916b13dc27488cf116929d6274851e919f17042df8e7c9197142412048bb914222ea45cc4231de922d645088cf070a20b2450c309062221b62de83610bc5216e2df8a7489ef07fc11482331de622e44368dc109ed21561c688d089ef13dc233846d0b5710ec2d644f786fa0e0c27b85bf0b7a22d4450885b0b5a107c68488550b7216ac46584c50822165277ac2710f3d21b6779823310da16dc44548b99dea32741198ef5196a22e47794ef59dea3bca472c38d070622fa45cc8e511713bd61c188709de708dc43e4ef18a260b6227bc4f709f22282472c5b711c9231e463838510393bbe281820110fe3bb632e87f89c4b0ce47124eeb809208b403e4ee984ae0712773c21904ae0a963fc8e390549390e25684289b0f1414288823e8d531244354841a9a3f0d1c23d8d1e984f11dc25045d5868a17525e2c49906a206f2353c4e30d4d18fe1648d868abf0cec613855e8c7718ec5e2460990fe390c304863e8c770e144bf429f8c760a7a772c0430ac12a2e022807a94f329e45458205122d072600f81c88fdb1e4429e87ec9dc7125c3f74ee187be1bc61ec86f08d4f1a9c1b64ba194fa2fa415a8ba083f301240fc4e61801639821b1c33706c53b7e05682649dbb1c0c03186d4974f0d445d34e258bbe174a60ec48b088a30726a2ce250a9617046a24d1f864e128423f86830d16306c3008d1f0b6a0d6276dc49d0bcd3b6628483769daf15142c685d69cf70c8473d4149893a179c0a44ead86560692626c34b18991b7600d86dc9c430cac7104cb9863211cc29d830704cd20ae01c882a8d6f0c9435b41d389ce074a5a7ccb909412cae1c6897693db2cac4f68a0d04e227d2595cb4f1d5a2caa76ac32f034d358e30e8ec6981f002400180b8931f21843c046b78cae069a2c5c1310b151216629848481eb1adc41c8313181d039e28b84d081cb039407388ef01de263a076cd63087103ae07580ed11de03d44ea4ed3843e081459f4ec5959a2a7c111891a9c833b1472089769da311ac22e84169d9f0cf42eb42d186160c041684ecd87522672765c11502810236046831e95ff0fdc57f4aa3922a2a8c1098a88881b0aac2064e1b84e2386a764c0951d8f0c940d34ec587220e145de4e418706257a2d8ce410b61162e1fd858a9c3713fc15140f3867a386c2eb40f181e603c2718c3251c613b0e0a58c189afb073c0164ceb8156003a57fc2a915fd162e1548d7c81db03ac07480ed123510362c58cea880f103420348c186762302760c61d10c13afe5d78bd1071625a275ecad909ee2afa475c02305ad039e07480e711d53aee0c481831acd3836025802500f903ae4e880eb153d306670681ae85870d1460c42bd85860af275cc193058e0662580ceb91602081c10f8944960324c41098b009d732c744bb8205169503ce079899d01de246a079c0f301ea23aa75bc313060a0b5a078ca9f01e2245275ac4cd07f93ace154813102393ac6470831e9d5f012c0834a9784e609bc54b4b4f84e609bc5a74ead84ea2dea312c4cd098a16520d8c4a30c4a06c205ac087004202d2755c3451c1d35be0048d6e9a6f072c69b4e938016000c0a347f78666187460d88390fee02547494ea989de165a753c2e9055d035e06b816081cb266448a80e513a138f60028e3c81b3001400180d89d4b39a46c94079804a)))) (q (q (ReplayFast.packedGroup 6 0x10124e2c19d1ae514ce00e8532905b0e3441644b5891612d23c7c0350f1d13ee22284fa937b122c65f4819845a2062391c4951dad072627181c8857b0ec439141d389ca074a073c0e70579268e6f6868091470d14728436786ce12822eec33f0a9217720e2c8a3142609bc5ac40a18b7a3a6a00bc01701420712473cb2711cd265e07d826092a700fc68e8d0d15cd239e4e789db04e22742472c32b1069238e16582f291bf0ff46d948dd8892331a46dc4b31559235e0c1818f0879235608f8e6a917f12640de4871840208645a8486d8f3e122c6e7486990da268c4348871132d22e672c8b0b0bb512d624b8445096922d623d84a0915b09d41398b289147155c6ce827304e227c244dcb21041a2c12441cb1316c209544de487d90fa0e141c78a3c90fb24041c0890285bb0cac16e487184ae2662436c86915060954552486984b6096453b48658b2235fa42dc50906fd21561eb86c88e2f12746d18716908b0a2466482829073353c41bc009000602ca419c3511bfd1ff63fe81ae902f08a40fd460d8012000c30646b7890e026c35b464d8902193240ac14d183106e61a980d10371183624c8c2b019a06ea07cc60d01f118861a382e51bb2188441147c39b26001c667461b848a0a0c62089c504c10d660bd861b06b10c861a3832109120b723e0c61d183630a23cdc0770335195e19282e50cae254a0f4c011040a00d441981e88f1f082c68e477b810e009c610476f8b2231ca153c05106f1043e08782a70c220542097cc25025e20e227dc4971ac1082624683e10975079627d820903c91c8e298808b07411a1e1bd85ab89960e821e0c3c1141a0f0c5e043c187820f14500459981fe308a2b0c0211b1d154e082807a89ef1dbc063872289eb370421d446788ce11b445a85aa88bf117c2de846d082a155204fc77b013e1f0226dc7c90efa14f43e141eb8622223c0f5830910d90ede272854c863b142c11881fa848705f42cc41eb911e090c0f58878862f08b4283424390d2090c43e83b7071a039c53e8219062e236c18e84e3003e239442a8391102a012c0c784db1c96071c41b82b1004201ec03f80e301f608b442288a30f360d5c17944db81ce29f4271801f0b8216fc2de86370cca13dc46e84eb0b2a154c1ff88b8863b039c53e8219003e0c6c184825104c232bc319864b11ca21541c888150042012c0c784db00f6228c071827105410c5e18b839110290c5e18b80e7063611c4184845f0b7a0ee4343431789ea0c74010831708da03ec0438ebb00f513d6022831c89b7008418b846d045a20640248eeb1af604746f243b78486158422f8471076e1e3c26d84f5071a239442a8b2d11bd1e3e073831b0612098c121889b11aa095c1d2878e89b7136c22f8471076e039c18d830904c60e0c1c688e510aa0e4453e88ad102a007c10c8caf0096063c31786330aca1a5440b83a9106e3444010884500fe21fc11688a2902f22b43a38d2b045a22fc43f88a28ac3235c1c688e6871716140e34243902e170418d831104860e2c2848ccc87170c6c188828510d2219444182710f41090e447885b0a4e08e40f588710716090c2b0881490b71704672885b10e2119c18d88e306220a14236843906e23a7e2ad87aa9b6f04046db4ceb8046011c0be807a997f0fcc2228412991f049c0d14aa384ce098c0438c8e94a30c4c18282ce9433029467549c994a2245c0b78a18938b13b4664480f901e0ada1d3c3a707520e944e243a797a60e9c4e44a93954632fc48f820b152532fe111820d122530466268c11197d36a616f8da89cfb108c55f4e5185320c8a2c1c09b0b052d7e5688b5f157938e61728da988fa36a271ac0d106a631ea714c49b10a138961c78381123136a6250868b0c02208e1928822964f02f45934d9d93ee3a7c5c44b33869e317a593ca971c5119fe1978952843b357c102821f16a5080e33f8203042a08641008b3284072c9c101821c96bf0f244ea48ad81ce29f412b88ac928f085c1008219128d2c9e593820716bd360e5cb8383171926164c2896698870cdc621485181a221426a9c095020935061d383a5134526161c1898486870d0c1ad4d359d9a2b3a693c8bb1aa6311a692ce1310c1346e1978259034d344e073831b0612098a684cabd07062b322eac47d064a1752679c953024e185a1b3c36706b13366760868298930f442514405890616142024a798b4a31242ec488189261052420c8411101086e10d8a788c470f7425144578c46115a468c4970871233e24b843a918f0d446d448c38aba0a1a14ec255053a36fa45dc34f19b122e61d1836c916f137477448af84ae1fe2452c2571ddd22861a98e14910f13fc685429d9c720a7242fc38315b11a9e00f86a690bb2afc1c2891c90af178456b485186a6307a427c4a9095e11d2425c2551ddd211e32e8d98907f049c50e482d872238d2414c33b0396349461746718ce23092242c48510c1209e19a836490470d1c1ac467198a619c2299c40306d914be29785330511207e26284cb0a9d130643f84c10a7d079613881e4903301246a1481194fe2a8410b891c90172a8448e80e913ad201e56c8acb070e2afa400c51d0e411fee68d84b68f3f122c25b476b81060d8419c85e08e9714bc679854a8b4f14743b54571891e38922b0c3c11045156601a820b0ac1141e0c7807e89ef) (ReplayFast.packedGroup 6 0x91419b8dd518cd05a60b4891c9ae7231c690424f898a093a6b0c46f1a81357e42f8abe992f067c64b4cf798ea33dc21f4d4b84ce13b41304d4188da3a3c18f4d359a0e2bb2432c49310c91ca605f80c10e51072612881c9150d348676d8d1b893a0f4c7454cf3864a0b946794d15811e11d2688c3f30872015468a4295852a0a6c3a74d0d8a1210fa603c49d180d03ce24a80f29a1739c430e8683184d0d0e14a83429a0f0e0c5644a2f880628ba681c33f08b60fe42e98cad18dd22a60ac849b1152340a361c49d08aa1b0a1efc3df1595333624e8ccc9923067c6d546c785e61c2c64846c382861b0c50e469f8d3e029c00746c38d861b1c09286e499db346459e4ce5868a39ea66fc26704ca00ac6734ccd87d63b8456544e38a02138c0f44cc789de08fa29ac5351987023c1d0470b99860b9416f870a99871c3417087b091d323a41304cbf88b6361265ec45515c51a7e34f800e81f303e42524bb1905a2ec23cec34706961e724c2cce70125212e42589848d3f339c34f4c5f9a3236c462f4caf801a0fec6d94c7382b631ca656c5470b35307e24d8353183e06f40ae865a991f056c6e94c7382aa003a635c051001d31466e08d1489f313e45844c4b94a2371416a4c29839630bc13285cb11d1309615e847495570eb41f3461395560a0a0a8c1510c260002603c3e71793179c56b4b598a8e150c2684b2d98ae0aba591ce771622337c2858b32960f0cac0d34941891a12ac493479f906e33a22e1c9411ccd161e62b8a308903112c3cf432d9896170a07ac61d01e903de24085870659010672c804101ed2bee5d4816695ef3a7c57a4af388a63b42575c44f1541213623e8c7d10992b86628868295ab1ac46764ac7889e2b8a555c11715550d9e1728366957319a46358c269557014c0b34a9981ba2782542c61b19e92a0e1648c0894b7021c0c98c8d0042003a135c0cd04d5288e23d85fb8bf6318a1e2c5db078a39624efc48f0bbe12e2115c4970455269e63f841492a7164461c492783d611d2454cef10875222e17288229113030405f872a90970e441c28bc88c47188c33788e4905f2ad41c18aae9007123c2eb46418ab632ea311c4790c45085e1058217160d17ae06882868b7308a454144eb89d614c4268456f807e3482283c56f0ba513e610b894c877f082c49e401b80360efa00bc085002d13566a08d34843b08746af8b0904262c8a1d5c5a5016908ae1f98445087903b663680ec83c712542eb41d183a223820a7ce3b0a12053c3468ad2829f08dc115823512362a3c5588a9f159634a452a801303c627540288cad0b6a02d206bc10d007217aa05acaab016a035c5758391124e0e0c563804b0a0e2b8205ac0d715d60e44493838d15aa0e0c5638d5915e6012c5708889157202d454280251556135431e86410d26184c2dc8afb15ee200c5788d39134e20bc0808db7045234c4667816d1532288c52d803f003a04340a785ef01860eaa26ac0d715d60e444938383158e02d45428aab1ab22b8426a842f14b6254c54c8517102d135606b8aeb0722249c1c186a1158d02d64448ab901ae2bac1c18ac709f22b841c88927016a06140c58a5b1446330c31785651a16212a05ac0d715d60e3456a8383158e0e44493804b1b6e269c55580d715d60e444938383158e356457984d50169222606b8aeb0722249c1c68ad507062b1c6ac8af300962b8426a818f1b6e2aac4d385fd150a02d66c680b504aa18cc54c864b0a2e22a416c89de900b00a467747c39a32090227cc0d715d613e442544418b961102283c2190a0e00945424605830a1f0a06bc52701ae249c30288051531149611c852681af181454c80d715720e145638aab016a2a14274852481af004c3028a99070a2b1c5708d291b2e296c55581e313bd0236026808d01ad1816285852703fe08c4115822f124e2a145558ab900260e145638ae11a52365c52d89df02e636e43028c9f1b322d62402c237100a2a12425cd191531141e0ff82210a0d023606d81b50119141e2838ab8905708dc29343bf821a0efa402caab016b2014493882b13be212c56a80ff0169212e4258ac7100a249c0258888816b20ac4ef801f100a249c4258ac70402365c6ac8aeb016a32bc317856512a6296c6c48ae0816b094412b825515e2269c1da80b490572014493801f10962b1c025882b15aa22261c68c9b15d520ae40289271056269c01d884b158e08046ac810115e6347431e8c9f116e1fe45788251076a02da415c03b100a249c4258ac7040236fc31785651a3a3564579480590962b1c008839115d614245708c991b2e296c4ef88051056269a402c84b158e080444488b715e20e44575884b100a2b1a444c26f006a2224445862f0aca34740f38af309e20e3c5708ad5165a0ddc2148e4307660f8a415c26f040236fc415862e9097212c1c289269097301c28180430402007c271838115aa2b844258d071572309431e8c9f1b1a22dc3fc8d99134e2bc41288af7076a207c3464c2583ce21fc685826d13be296c0228d4b199d301e1c18aea96b31a3457b484b820203fc4d3884b13bd2cb604583af19792c9e003800302cd2c2e086817102a12a0e0128d909427067c6f28cb8941b346c74e49db88fa0d142508c190d0618744ed89f1864a0d9a4edc171180d219622388648907120c6474405825a)) (q (ReplayFast.packedGroup 6 0x38c23c826d0bce1b1c19d80b303920bdc0d141c985622ab412881ff039619f40e441a395761a043588c15048a39640d188b9017a1bc604a82610b72040a36ac47909421a0c30e898f05ca1b520d1c6810d06305430e8e5d02e2068a36ac47909421a0c345861d0c02208c4c746c38e6a1b0c12046cb9752118429d854708e622ac4628de5019e2112361c34f01661a043418c7d0c3a09142914641820a041c01080b88be30f4407345cd80e608fa120c2410f4e161e23e834b0ab62d3a279c4f3115a27cc13889ea8a672a7c5688271151d148e430878487b304d409e800e84830f6412087a08a23218436c44f396e22d0c1378a0689bf0f7436444d787e6340a1efc19f12f902ce23c8c48807f00fc1ef40af8166038c057431780920c5a261c04f0fb111a626f85328887311c122834f19720cdc71d43eb868a1ff21efc50109850d9e689889c864f02a4084429f88f60c9c1b3429988fa27c2139c24704920e8207ac33b0fee03d40e582f6848311f407342258046040a073c34b0c8102ce3d282910f1902be29182990ee502362c8841a809f3484046804f1825029e0738bf8809f013c0468d21093a02cc6fd8863069e091419b85e119f2029c2de8e8d18ce336c5518e5f044a056c62b8469015d08961a78245066e319c68985871cbd02ce690808d009e37ec43183371c0239441a7833719ea22ec62a8c571992186c4188240809f3484046834f009e0cdc24e80b317f20ba41128e6d048a12741f386f110e6039c130879f107102ce690808d093a09cc0598e6d188d02ce1398d21011a0d3c122804f066e12741f386f10bc216f46238873063e3a3c0068007055a336c0598a8484e734840468225188d09061a78245066e319c6898e87146108960ce8d21011a0d3c19b8e77100903d660d80f48417142421c407980f22a4a0a7c025029d065e4338bee829f008c52886aa811b34840a78863011a013c0cb849d0a4e0f4c1f4851d1599065e3678c110d95053e046814f1162023402786d5093a149c1e983e91d89053e027808d029e1b520afcaa11522082c48e414f8a4e020454940f59b9603d2046cd1b029e348419b815f011a053c0f58d21009e127417782e90d86124471e83d301ba0fa45d38aca82bf0d841a880dc829f013c24e83d307d2158c36f8ad113aa09cc54f408d811a03740a782251a7e31d424e83eb1dc22d7a0a7c04f0de212741f3814f18ea05760ae891a829f013c378849d07ce057c11d82411236053c0ae415f811a348419b815f04660a7c0228196853f057c1168225809e12741f386f113aa2a7c547826f0db5057e04680dd1a420bbc046804f04a212741f58ee1199a275448d845502be295435e816f1436104456984df07220e145668abd045e08d42168a8f14fa02d40f4c50103d1057e217815d870a2af2046cd2106a20cdc1b08d731a420d4424d819d009e0cdc24e82e9037a38ac0ae808d1a822a8c14f815f07ce1bc4459808f10ea352c23a831f0b9a089214fce3d1ae508964868ea6811b126c6908351037a218c6b98313066e067418d808c809f34840278c13044909fe111820b16a5089613f804f1a420cdc14f8e8307be011411281971bb617c473a43df9a42013c741888913c10a7e14f80dd009e3a220e2c1c51b390a7e02788fa84ff158c0278af5155a348419b836506a2020c1ab8251153207fc13980e9125208e41168aed153613cc14f887e83f7339c1304197998233ec13040af848a1434157819708de0c7a037c2ef0481013e24e8d2107be02bc0fd80a710c601bc599804f19d233e4633406f893a34841ef80af03f6029c6fd8863048a09fc2f08cf91d1a319c1778ce900de36420cbcc5f0885029e67a88bb0a2237ec12283370bc2315467c8c5718723a3463382630b3632dc17781ed014e205c2238c7f18e6065a0fdcd2107be135c0578dfb10c60d3c1228337093a38040fd80d919b635fc72f8b2d1d1507ee19b8e0119ea22ec28881fb07ce03aa057ce4b1a420f7c24e8cf918ce02bc6238c1f1cdb33e46338245069e397c057833704c6178462b8c551872118428681dd0b36089c1f988bb19b633a47478051009a028423484429ca303646778d7e9c9734841ef849d1c96311c26b834f048a0cdc2f083e70142394406c8cdb1d1e039c7364e8f869e091419b82f5055e315c5998e5f1d21392e1ef84d7100b348446380d3093612742f085bd100a36cc1f98e4a900b091419b88049b6717342a18db29d170d3c12280a10bc139de122819d183e32dc0578e3b05e939ce0268c849ca333d469380ea89af11cc26b853b1061392e24e8455199938ee073826080f301e4668488187e622026f6c4e51ce5116622d8459087531662648c589b1b003409f43df9a420cdc1ef836106a2037424e83e907ae36326eac3f31b8a36e403d4dd38a2610726e7c2470125337e2e58cde9b8b008c20a4db9808e012c3f74c4b8396312a6d1cd191b4536ae1338d4b0a95368e4658a75848229d411d4d91848208ec2748cca87bf12741f483df07ae03746c643df87be34841ae849b118e06f44598e3d199e03c26c7c49d08a927764ee8aa901d224926c6c88913a90f7e1ef8d89893a0fa2402cc67100a098a6c2cad9152208345504a2f945e2df247dce831a4105ce0b988fa974f0d4424d819d037a2e9c04784269aff) (q (ReplayFast.packedGroup 6 0xf624e85e1093a179c0298587007a03441f382fb0e2e0a7c20f85ad011a02d472d80d314aa108c37e8abc81a7161c01e80d501a6034402982fb093a075c14f841f06a6067457d81671d4a1c0c45d82771525023624e844f159500f624e85e7066a178402981d7053e107c2c38353033a1acc1ec8d23138a00f472d881f1b4a230a01ec49d053e107c2f386b300a60bec38b844f159600f41f34053893a179c2c38d790b0e1274029815f06a606dc2488aff0cb604f40de8463011a17820dbc29f083e1274227815f00a616b452b80b508462afc63b885b1b0a1d720afc6b300a7161c02980d11af2057a029c335053e107c2c38353093a014c606861b0bc22c9c1ec803d0b22396c6fe82d7102605e608383b5020500f62c38353053e107c60686c317f223342f4849d089e2bac55f8ebd13ae00f40bc827907922b720bcc0e306ae09b45488d850545059e19a8b271d61057e2c3805301aa06dc19a829f083e0d4c24e8361194a3a940b3815f0bc212442de859115e630b20afc29f083e2c9c2c380d501a60cd41ab8353033a12742278aeb123a21e47588afb04f609dc6808add1522057c4cf803501de386a029c5871af20cd414f841f0b0e0d4c24e86d90c260b6c63286b308c617842d6814b164e35bc75285911cb6254c39180b11bfa15dc42280e5062611f416b84a1023e329434280530c320a1c0bc8c4f15261afa36cc29f083e12742278d8907a62b2a363cbf90b0d184e2c383351cc50f661898612853f161c14f8e290fb10a7e36387d9093a0a7c6c483d310ad0a7e2c3829f0986362446380d301aa0f641eb8acb0b0e0a7c46380d301aa363c1ecc3d90edd0f5e42a83d708fa1284341861d0db219fc379474588fa1c0c2f5c5eb024e1d622f5c1a5065e1d122f4c0d106a631dc2f5849b8506315c62a850f1ad10a7e24d85e911660a7a30dc0d106a60674122833b1c6a02b4462861a916738a42c346f9848a0cec722429f8fce0d1c14f45e98936161c71484de89371f6424e849b0bd2346a24dc49b0b0e0d4c24e80f5037a06742de8495116612742f38ae3084e2aac56b83d70dd51af637c86bc89bf12742f380bb09bd22d6083810500d62862455c07111551fd61998e0f116a3062335c04500fd0d26082866b0211031e1a480c71c1d1d0639d87199a3e1d0214fc719053e1fd2147c73b051e1c92091c32508fa0d146138eab18321a0c06280c30c3a048c0d34ba780ee378a45ac12f0c3a1a0c45a412f807204bc0d24b53865e3b5404b8123834a00540914b51878e381a2c3c5870f412cce2668e6e855f15d41574b2d85221df2595ce3d15151c1e705870696430f4c24f476f892a1dba588c07302112c162d68afd95aa02d257ac5a50e312b562d287d8931f263c09b898f02b201c40c94acf892a15244594ac780423402551c4a11cfe1a0254cc42315912a1624e845315c508960138224934f12444d349e380e206246b342138426278a4c0c98112722c841098b0494a3001c001816a93032604103821f129526065a88205130128c60268ca70dad286e595896893e72b3c1c68ae490430014410489f8152227a048c4751b6602424f8c27308e923662628c5511b11e9e24987a6931f385c2c5826a8caf0d1c32b497d981e269a486c6f106f523ee50c83ba919b313c65885ea9177207c58848b3867a2bf2454cdf90779048e091815081e7151407942dd890e0b722d1c8a91c2d0bfe18582ab86260aac422410f8d620bfc2ec85a3021d22b612288ac9163028c6f28c7300d6066233ecad50cf922b60dc835301a2054c0ab86c31bca370a455c06b001d22760988137001d09a616a85cb04d121d6293884a8df3030405f86f89073123c2ef84ba906b19dc20244579b9a0fbc22b48319bca09923e0c3330f81205612f823e900b036454546fd8dfa0dda35dc6bb11991ff605a8c3715bd145621d843f07f2143428a47f78b9614a23d3c33f0bae396c733479f867e151c27385d68e4f0dec16c8eae8dfb0a9c378c50f1a320a1a371cd2719e904be086812e8dab053439842fb85f61f4a2f8c24b001d14ae44486de8a4702bc29544df893a2b1a23cc4cb11b10f7617086e285f738e426f82fb07ba1baa17dc6c70dd611e424f86810d621a0c30e883505f6376226fc4df0f9a11e425086830c3a148c2f887a101a20d4419b8245188e33d445d86c318ae315466482271125137e363847909be1cd2363c0f50fb117c623c85f08d87034472381b88b0716b41d544df869a205207ccd9f0e4d0186030829701f103d607a87d28167336405943ed87da19ca07ac0f51dc2137c07a858289bf03d426f84791a49137e02786d8839314d40e483a081eb03d424d8851048103d626f80f50df9155e24e8e8089bf03d43cf855709be301a2abc0f50e2e155c07a86c70d06187436a455781ea1b1c340879f08f2090460a8e59017a1ac42ed855718f60c0414382450de21b0a3cfc0f50d8e1a0412086830c3a0d3c63e82450dab218438346c788f21c5c25146c389461a0c6b1870c8a231c9429e874081eb02cc28883dd01ea160e027849d016e160a288c6830c3a03d402785108cfb1ac460a8e5d1172052c64441c9849a0a120d1c0cb019e003a07ac6c30daa1b0c12081a3093a179c36381c901ea02ec65e41c98d0602ca07ac49d0d8e03d43a041a3893a) (ReplayFast.packedGroup 6 0x7ac0ab8101075e24a41c28ac9076610a20abc0d101ae370c2938aed1002175471882210ea5054e73887d681eb051c0cf8d4881cf124423a839d134d0346068815f01cd03460688d2081ab2e6412b8b5a81a30344120849d0372054c0ab80d501e905e622381a881cf218c3ec40d181ae039c2c3849110a206e406880d5014a05e4232815702a630ac0c08a19005a370c45441a987e6168a0bcc851037202942318157134d04f62ad86de81cf04f40738e0b0f21039e09e80e70de504f60738d0b01ae1b8406b8e0b0ee9039e2c380e701ae0354068847d0f6a041c08183cd012a128c3378b0681cf161c23b80d501a2039c0bc81d7035207ca073c1b902a6055c06880d508ee04f407384770cf21a0c30e8ec9020507ce43180d70f6d075e0f983d303ad06a60838103079a025424f866f035107ce1f780d70b0e03540688107079a127c3418e1f072e1eca073c1f304f2035c12987cb07a2127c07386830f46088c3b8427981ae094c45087e30f1637341e88e1284a7161c45087bc844718746e641f381ae1ec43e584570f01078e35a86b90c3a387c32981a9072a127c04a83cd0771075e24f88350d0505e606a81b901a2055c0a9813d9432040a087ca51181e320405c40eb814a22d40678a191be2003a06bc587021e04f406b80eb0e3104f606b803d01d637ec39d410f807a043c6fd813c81af0ac401e810f1bf612740bc87cd01ae19e41a286830d16187460d860106461f7c23d8a0c81af05b423e80d70f0d05e66fd8b0c827b3b6c05d41359d860642087c78501d6043c39a412f868a11f42508eab169e30643408683007218745a88b52821f04bc23e810e825f04bc09a803c825f11f401e816d069a2a8c23e812b89421a0c30e8e0f183200e45a940d7868a0ccc2508eab18321a0c30e8c1b034a069c09785c50b8e04ac04284d90802035c326869107320e5c29f410f89421a0c30e8ed5065e1a0460a82b1007a05b41a283691d56301412980390d62376408741359bf61f92085c33315721fd206ac1b902ae054c068835300e201dc06a40f581a2041c0818a1907c503ae1a9803d01a73854582403d807a042c069870d1a3e1c5201ec10b007a161c07582450bba03d426f410b807a03ac2c3855717f20d3c19d82450b7a1b2a075c0eb0079034e01e80d301d7057c26140d3893a161c01e82fb01a61784609833b048a02b461782f715760b9423e84a115c21f3a069c245159e30e42a48a8317f102c62508681182a0d345a7847f1cb2397421083c71ad500f601e82fb01ea01860af8710807b161c058890b155a2a14446888f00c2029401e849d15c632f424880bb01a6042c56b80eb1122078c57f8135085e109c564839b027a15841c38aed0472394c2a683ba827b2b5c1e189e08217034c0588a85093a00f40308587121632f41f9888f09222b8c556888d014a09b407f810113c226a404280eb03fe01b40f1810b15fe04d464e8431084e2894564840d073600542fa841b1536164c0f784d081d7149c57680eb041a086454d85b9150d03ae390870313b61d7a069c0b1150a12740308587197a2b8c49480eb019e034c56b810914322bfc21783891591034e2c3806101622a14571849d007a32f407580cf017a24a455680a5079a04f40f18aff193a034a09ec4a50d0230542938aed0446396439040eb92521244446888f020e040c1d7842901a70e1456440b18162161c030803d093a05e406940a58496032c1ce80a5012503960838109019e2862069c16515fe075c06985e10b5a0cd41a78d7917f2396c391840d0a761504268847304f204f415f824b001e03940f9850501d609fe0af875a84f31644229841882f3161c24e81791af2179a0bcc587093a075c0588061007a034c2f08335069e2fe472d87230a76149c239827915fe1dbc09e82bf0496003c0678179103203ac33c8681182a1ac445c872084f3396c6878d7b0ede320c067817883c72864007813d00e635f2072c0cf07b102c6582849d0bce178405885871af200f424e84550a4e2a840728ad901d6088c10c891d0b7229fa079cd51020d03ae6688dbd152503963ac8c270d0219f439040b1898a131c079407998061572030cd1b00c2127406985871af20fa41e980810a4e246c54f8acd04463b72030c49d00c2179c68d4061960a01e42c3834f007a35e40728cab017a0f5c25286830c3a1d1405884a50d0231f437580610e4903962c3803d1af201e406c80eb1bba039438140eb87ae036413c8ddd01cb149c54940798b0e0d3c19a836500f202c638386c880f3161c6bc849d0bc2075c2c3834f066a03ac0f1853b0a8a0aac239831f0b0e092c24e85e103c6151403c81db01620b5c0a08e6901c901e624e803d0b0e000c6878079050e321c6368455087d039607286ea80f312742f081e30a8a161c03c83d704f3129433783e681d712742f085cb0d8e0b2424e8d891c4e03ac23e84a10d06187413f8455102101e666a827900f10f9e23e85ea87b3374414381f31ad1075609e81d51d6d07b603681ed00b10ed6735868286ff324c1bf429f87122ef213fc6cd0da619fc35f41cf804a23aa0dbce2d04fe3a845c2417382e205ca0b3c1cf1b15057e20f858281ab17c46a740d3961a1792046c32f08fa0692029cc7709360a1a01ec03d053e107c542403d893a179c01e8d790b0d))))) (q (q (q (ReplayFast.packedGroup 6 0xe3c1c08960873f0c644f8439d88ba22521cdccbf1c090e662468e651bd1024e12380a301260e7c6d54369848a040407f8c4104c207041b4439780d601c408080ff130a22aa1cac3f3190610521b4c287049e205a0d7c325068a0fac0d782db0c4e23540cd434b868e1aea1a0c4970892277a085c3cb0c1a385c0ac898f0b46032467b83fb001e22ac085819900560bc42e68d97067307cc21f41a9904e06a2199c4b315910cbe0aa81331c050cb63f6879286531314726432394d62e5c0b88a4282eb27244848175142901e66458078860f144439e4253829a1cd20cfc1610c06067c0d0800f008a014433d87fe82c3094c0cf819d0346033c34b82b7004e1c4c0b082fb90a61ffc0b7885884a70c1c17d82ef0a4e094c43d430785f60bbc29383071ada1e643ae430786320d3c14282fb05de0c1c293834f18da0d943bf84b30af90bee1a7830706c1090655b892102ea287a111c22305ca09020e8c33b063e3ac40e880a905550afe5648385125100b66f2802d001d0aae1818dba8533060c4f1428f86ee31dc465427987c223ea000c0010f59094e00085a6848300043f4422380021c6a0f9cc5918b907b6312868c83c704ec2c8841683af290c1c18a3c83ab021c07d8e848383091474c8c408373001400180c701c1026e04c809b0e8d06c61808634832f220c12b82591355054e30583790d423a4c0c941498346040a094ce7d016904866f28108802b005445140d7832e15e432f886717e1030e50d8391071e2f4204bc0970ece16043a840978afe16143aa404f865a176201ec0010fb9005632a8c15112d000600080d7007a005402740018f7211f425086830c3a388404b8001002a161c37d8e2900c1025e23e832b1a16025c250812902421a043588c151cb239742ed80c30bb100060a4800108fa1284341861d1836388463187148003161c24e800108fa19e4341861d160e02540a981b918ce1bb40e081b082a7288c33c868b0c02054a0e0ccf9182506e62c3833715c219e20a4c149037211f425086830c3a388458380950d8a382c31187050b0e319c2a4870e83730004027c04f0b5a0eac0dc4149838211f425086830c3a38843628e0b0c461c140a4870e838300040e0862302921f4a0e0c1b908fa128434086b11bde1ba20dcc001002a130a0d8c8e50fa906a617a8082834f1a841bc81a580a2040a0c0c5491b01055e1a586ac8247156c395410b82b2064a00ac587002a0004122834f115a213439a40158b0e0004456847d02da1284341868b1836180400a81570e820d3408587de802b11f400088ad09421a0c30e86810d6230540b687351cba37ac72c87cd002a1f6409187b910ca1f5a062c4930825005635885d90bb611f46858b071d5a005409080c3878e031406186730bee10842b483f082af30c40a9c5ff0f9d05466a88102826b028c12280c70b163794639806b1d723022073c0e7134d04be06781ec82570bb45d340d18b260752063c0a90df102ce08d82ae816316f46d9408d8676312a042c19f195d00e62df8506800302140008797011a02ca000c0b10166000423e8039010a0ce43ca80c71642111c3b986811c0219f2058c0b3134619e2046c47d02da17ec23e808c810b021470586ea810b021403b800105de02cc24e876b068211f41978135023e025a042c0b300720344095847d0eda12143b080b109221da422383d3010904ae068849d0a4e178428e8aec81f303fc6a840d1800202cc01c80d70672124c2938df701a21d740e0851d1501034629387530a3a2b64223812e8167034439a403980721e4401c8d0b01ae1df204ecadb04ae2a8204bc3b5094102361a6810a80730234059841f02da03e4194847d09421a043418c150c3a397472c81a7034a00e404b809d0242054207cc08d0166107c0b680d708fa1f141a6812a816702cc06b80f908fa054c2508d0b0d06306c61887f282a711f419784a10d06306c3e486690f8903e60a980f908fa128468586810d6237ac3f840f982a611f4068873f00020344399858506720fbc20287310cee12542d281e30d3a16ec63080f882a7034406b872f01ae04be23e84a10d021ac46f587c6821b0e3c4b24001825e11f400080bd069a383a042c34d08fa32ec25181b10d021a0c1e383ed0f810006690808507fe0434097847d09421a0c30e8681182a035c3df878d160e3ab40948121069a2d3c23f8e5d1cb2025c01c8001078e387c21085690be504be068810d0e75039e0d080e6821b060423e834509421a2c3008e7b01ae1ee2042c0850fca021423e80d709421a0c30e8e710f7d0216042808d064a11f41a282991832128416d814b0d0618746ae81a4811b034404681a8813f0a3c395408d81a211f40ab84a0810b035c0a9847d010a1284341861d011a1e247388776811b218404687e1025a1eea042c15308fa06041a284a10d16180473d847d09421a0c30e8eab068a306401c868102da035c1928299034a069c0868015013e021409787790bde0e5c3088e07161506060688da90351055e341861d1ce21cfa0a9c0d102a6060423e84a10d021a0c60a86b10c3a06e41e2815683731ac460a80d7078a1cb20c0c153079a11f425086830c3a06020d4c0d70e5d06066a98ec682af39c439c415382a612745e44153894a1a0c30e815301ae1efc24e85e7111a12943458601089a) (ReplayFast.packedGroup 6 0xc5c1438c550a9a0f9c0a4823315ea27cc075844c829316b41f38dbd0b4a33443ad40d18a4a09ec07d8277017a016c68285ad05b6092c126831b06320c4c1e585190292068c03982f5081a034426841499a0a05942d6848b07ee377c23a811f07420f9c0a88af50a7605ec33886150fb630540d6873680c301e41e581131a0a1bf40b28060825b2b4456283891245027603c8d05069e001c1828361049a37fc0a486fd014e149c68286fd014e08d41db844f0b5a02d404e812c829301e41e8848b1a0a0f2c089834f000e0c141b0814904721bf440341499b8a059417a8aff0346014c09fc527100d044e03c8d05069e001c182836104960c4c2258e0107a2044c035829882271bf407cc527014f3afc14f838712bd01e6003824b049a0c6c18c848b00520f2c1f084b309560e8423a83f707e601e445580a714a204e40c940a78172052203cc48b000e0c6401484ab0636093412583e1074211d41f986fd096601e4052c5271abd01e62458007063200a4255831b049a092c1f083a108ea0fcc1e581650e261bf42d683f7069e37fc2a884b31af204bc0078073016a0ecc52f8027027d001e2458029069e37fc1e58079000e12cc25580a50e26029c6bc80f9076603fc141822d0b3d03e62458165183a0e5459980e5883a3442053c71301f20ecc0b28e47019e0e52052c02903d612ac25983cb069e37ec05280f90326066c723835f02c2033c18f8431022e0f5c0b540a585de1e6a003c0790916001c22587fa800f0294682807909160d3c6ff83cb02ca029c006800715fe0fdc6ef80b906060ab4084836105ea08b41428c550b2e106a053cd05014a01e41f8834f1bfe00a424580a71af203941af842106fe068c03981eb0756316c18f82af083503961e581650e261544072824113920b8426d40e587960594389807303460a0c1188c7701ca0f0c075c2530fb103960b88d82814f02941f8834f11b2039405381d881cb3414052834f1bfe16b4072810506fe149c1f3812d0aa221a2072cd05014a0d3c6078d4f06fe03ec055c5270755029668285ad00f20d3c6ff83cb014a37ec206816515fe03940558a19034612fc08340e58916042425f827907721aa419484ea814b029403c844b07a231e2052c079069e37fc05280e5097e286413c84fd0d51029668283cb02ca01e41a78dff1bbe0fdc181836105ea10841bf80a5077603ec74a8c5b0755029627e8e9480f30d3c6ff811f01d60f8468285ad022601e429d80b50ce216943ed4079814a0d3c25f802318fe0f84245807f02a203ec141828903de01e20a8c3e10775044e07583e11a0a042408380cf069e0f2c3bd837f014a31fc030c0610fb2094c087c90914aa0e2452940eb869e03ac08780cf097e040a087c0eb069e00a4087811302a219440844151896603e421885271c81044e075834f021e0f2c6418dff0052154408980730056042425984ab08621fbc2d680b5027f21a4096c5a50f05044e6bc848b01d60d3c087812d01960adc0148dff034604540898109096612ac0f584750742133c26385970825044e24580eb069e043c09681a3022635e41e58c830e260adc6ff80290aa2038c1ab80ff03d6341418f835f027e0a14118822913e6135420f844c827f35b462a8ccb03be08f2096c2b700520d3c14182891a9e041408181ef1af212ac039855d027e0454711410f826604e40d18dc31a9d03ae1a78dff0796009c60780b9001a032c70e8d4f1af204fc177844b00ee066462a8c57021e165c4de4029869e304c041836506060c1401482ef01d604b40d481330272068c6a78c0f02a106a61a7808306ca00a409682ef0a4e209c0c483051d2610c4425412d8366020c1a78029097a112c0c7810708920bbc37e8dff18260f2c09688c90a16212a096c6fd069e209c2aa887d040206a4145812d0ea90a2e66b8af883531c7c3b1875114f21d9a075c3e1041203ac25e8463030e063408e4029869e0d9418183cb082e06a41458029091a0f841048df3073a118c0b283b9023a2862014c1b3005110c6649837a80530d3c1b281a905160c140418c13086200a464d82be889f29f4488838914f500a60848421019602e401485cd1a320eaa226ca4f149a3b9c52c4431869e020c0d4841704720d3c3898827024a29241c68a4a88430a0c116810687870e341e1441f8daa1f4220bc417069e209c0a1841115c5105e1a788270286122c20b81b30975105e1a781a9104e050c2458365060a020c2318417050608b408384a70825105e57184a7069e209c0a18dc706ca0c141bf840595920e0456b4401828605a2027c7210eca013c3b643bf8b0216143f94269891e00f2100c1b70c5209a449f8201077d0fc60d081610c810fbe0cb89b487db1f4c3a4853d0ed90fae27f8d46824b04943dc43e787ce0e0c1c08bdc87cf2ee41c68bc687c712b421343d99a9a12e2191cb8d070a25620b8c32307060e340eb817114cd00e62e98c6f007232b21ebc44509f615cc3f7426989f22cba10fc14305f228e2109c0bb05ee09a2103c20711ea27bc10289e4840f084c479820711e1084e10f8212870f0e1c4bb439394fa3b4c4b58942853f0e4c14f43d395ce248c69e8ac487a3116c6bb43c785ca1d5a1e2c48f0f3d0eae41683aa878729ac1c08a68876b1abc3f542cf85ee0b3a1d9ca1d123a05bc52b43ab9762)) (q (ReplayFast.packedGroup 6 0x121c02d82690af216443dc812500c20cac0908cf11d5a187c30c864f02ee0aec0e882fd05b9048620886a101ed02ee01e8d05007209a419f85d3097a02ec20886a1022f049407b410f9972149c415807300da09846738273010a101c22840cf82863b2c1cf8c2e812332e4134833f0b7a00341fb8090819b1f4c3dc8061090e185c75640cb907e075a064c0610e2500e601c826901861e7c377885d007300e408340ab8a8e0cfc17f82cf1b0e393a01cc03d04d20c9c01c8e05160900e605580c9007a001c068803905e61c2c1218165085e05ca01cc0c9019e032c0078039019a284c19f8245030209a42de8eb111c20a04087808508a1043e06480cd019609140688181007a0cfc26384cb0a86200c1318539045a072c0b28521035902ae01c80cd0192033c50980cb048a03440c0803d04d20cfc2de80ab028606e4470800f18423b2c23a83a10a62200c1168262815700e406680c9019e032c0c0803d04d216f4702889d02120a9c05483ab01ea1e7c2d5851e8073033406480cf142600f419f80cb000e0914068826908c6125c2548c6f0ba604242a38de504be00e4050827d0156047408b810f054e0eaa08bc8e30476086c13f410f913a0902055c165030e0a9c11d80aa80730cfc18582a90071033606480cf019600f400380d1030209a419f844b088a1bf41d5879f0a3e132c1d08165019a12a42e980bb082209da066ca1304d216f4203840f02220482064c181007a09a42de81170896111415383ab0f3e147c26580cd009a28c424c80c9036a04241d08c2d1bc9033613483ab0f3e00f408b851f099606042de80cd1426043c24c80c9037a04241d0830b1bca103c6ef410f88961c4c222810e819b00f408b844b0e261114066810f8ac604b40878123029a3a7a08bc181007a09a419f85bd022e2084114824b049a1b5c07080510256175c2e9853b0a8612a423983a1021211d412e80a10aea0ff470287130282094a095c269022e0934070805107561e7c40686d70256090213bc2f3048504ae1d585271bc604ac215871304a721f40878e2502de246a126c0a30211092e08b803d04d20d542ef8df30b5a158c05a85a515ed090670c851e8453003400580e0822f060401e8269067e16f40ce8833093203240668109097637941148117061606d412085d70a860214582424383221c4c38589c8848309a419f85bd0b96098c277822d08ea331408a859b03960b240c8871302ea2722116c46b074204741668da0822f067401e80a1022e22fa114c30d04e630b2113c03d0bbe020a0f7c0a903dd08060e681ef994220820ecc00d0161075e3f286210fe1074639d814d0fcd072617383c683830e3451b41ad885e0eaa088c3f70835035e23583fb1b9e003a049c025009637043508d3d092e06b4088833b039601f403f81051bd2162c007839719ce024c235826711ae172c06b41ad896611242a941119a76131401281dd04661334350804b1a7a37040d68111098a13342ce80d6835b122c1f9822b04861052088c33f004a07740d685cb0b36099c11588810222339a0d6c23301ad06a62d286f6821b06a40868bb683530e041c2897082eb05d417382e30e1905d61e386fe82e7255c1914171811e31aa0b5c5df007905865fd8bf30b662ff20a8c3790012002c46f414987661c4a097c9c902e605d208dc59f0e2503de07b81d68227119425c40f7871a0e0452040f38b4a0b941a540eb87a200f2068c3cb0079031e19b8b22816739c462980f6814f0efc3dc409d8892064a03cca1303a1018617087b880a71bc469d402988021c4a003c34f1bfe0cdc1228c4700a6001c1308233044e37840e08284800f07ac1a78dff00520cdc0298d79188e0bbc0038143015a018403c84c90a7611cc3898245063e02cc753800b022e029c29d847300520ecc25484af18490186623805305de02b438980a9000e35e40a18245066e00a41e5834f04c6344c1198227050a0a0c29a8161019e068c18f8c850236018203cc713079614ec2a584730b8214bc2988d231ce603ec0598061909e0eca029c245069e07ac0298dfb00f201846a84079805207ac0298dfb069e091446c8c47066e001c1e5807902c2033c62f831f016602740638193022e15cc468816a818f325c1468da704c102760658245096612a4257810908ea02b429a8479074101e61228d4f1c8e041c74984b30325014e1a7824511b2311c0038dff05ea2ea406384430282068c056866d1aa2391c3898d5505f60d9a003c029069e001c1228c4703d6014c22584b300f20bd45d480c7034603ca03cc053088a00a425484b3089607ac0038c47048a0cdc245834f1af222442108a13014e032c1bf831f1bc20fd423a83ab045e0722029c007188e091419b848b069e37fc1e58053092e0fcc6f4841508260b2c599841d0b8608ac68882ef1905014e24581eb000e091419b834f1bfe0f2c029807902ca02746bc812f14260c7c1fa80a71c82316c20940a7988e091419b86e30bfa265a04ec07903d6001c6238245069e0bd42938ba90886379425f8e4080f3001c19b834f1bfe3114293807907c20da47204079869e001c62285271bf6029c371806180e203ec6bf405386fe014a003c0791a0a01843508029069e001c1828361013a018429284a900f234141e5811302ca16b41268dff01c60d5c06881050042) (q (ReplayFast.packedGroup 6 0x14546f3854301090236344830d04c220ac6af402d805200b42928d5e805b00f401c83e100b21c4c0148269160a125c25c8101197203fc03085bd0b3e011c04680731852035c01684390ae60d54050408d80b201840ba8527105d016601e8039005209a4582849709720cfc1f080ff020216f403b807100d6149c06b839f0876099c0c187f6805b0e7c08c8ce6805300a40168059051e346476c821104fd016602c885c80f3068c1434059805200b401e803907c209a419f85bd0966129c63785d30a76150c239807908ea101c66286f507fa04540c8812f0e2500a6016803d00720f84134833f0b7a125c01484b30892111463785d30e2614ec2a18473010a01e41f1812f0c72050405480a304c20c3445f4029807a125c016803907c209a419f85bd00520fcc062839f01ee164402c8da3011a399a02cc43918ba3902014c269007a00e41f084970b7a00a4006800b010a324426384cb0d0e147c7204029807a125c13484b9005a018419f85bd0052042c0cd819900b2028c0ad8c731162284c68a8102805300b419f8713005205a40a080a90056227c2e588e880b300f424b826909720cfc01680610216066c0cc80a30866051c4588e411852149a016c061007a00e41f08269067e16f401685d70ba614ec2a18547095612cc239807908ea039408b811107f22d6402c810b0176064c219815b1c8237942938103046a08040fd40bb8146051c17682c70a4e39041ba812080b312cc08b811109561c4c091814100b202a40518261061a02ec0de412381760eca088ceb50221045e08a81190199039601e802d015726f45824059858e297a016c03d00b200b2051c02b03de089202cc497160900b601680f70156164402c803d00720f8413485bd082a028c29d85430b9611cc6e48475074200146c640a3805a09a402c80f7015600f401c83e1067e16f41cf87a704ce098c11a80a30152390458280e509960dd4042800e81cb03941bd40f7807a00e41f08269067e16f42a384ef18de098c255839e815700f402c80ab092e044470c82cb01ee2172088c51f06ee3902055c269007a00e41f0802d00b216f41cf80ab08ea12e401e803907c20cfc2e5826704c6028c1648da1074102ae01e803907c209a42de839f067e0c3c5098cb908e614ec13184610c7e08d470c859b0efe0ddc2b58dac805b00b402c885c805b00b42b6805900c23464088859b01560bc2088c3f3081603de30580cd83260522055c2690f3e331a016c039007a09a419f80ab0ada11bc231805907c216f42c882c105960b242c7826304ca0c34123824901fa230434480cd0a4e39040a88375010a00b2066c2ed0e260ecc0b280bb88662172055c46300b200f4134808d8b9612e2044c7ab0c421e9202cc061007a00e41f08269067e16f425984a718de14ec2a1854708e601e42038cc500b2166c6968b59048a0b2413080fd0de202ac176887480f30af41d0808f02050166134833f007200f42598c6f0a7611cc1f084a70b7a0164186824704e60e7c0448407198a1bd408181bd01c2014415f405984d20cfc01c803d096631bc29d84730a8e150c1f084a700c216f403c8449010a023405480fd057a097c6f2814508ea33141f18e4300b2135c5ac81f105820b3a046c269067e00e401e84b318de14ec2398543094e0f842de826102060b2426b8cc308e901e603c8261034e18ac42540798a7611cc07e82bd00f206ec23a8407198a1bd203cc53b08e6028c15e8475080e33141fe859b00160d5403c4061807a06cc01cc03d0072060405d808d019a03dc03087d304d20cfc2de8451092e37cc2e584d5022201b46f28085049220f46d041118fa6135405487130a4e01fc0e4804b05ee20ba07bc269007a177c6fa40cd807a00e403b852704d203da065c15f05c61da2046c039017600f402d826919e212dc25e84970bbe02340654061817600f401c82690ae2018425b84970222032e06680cb0e25033603b86a10a4e0332088c03d04d2018425b849719e202ec01c857100b60236360808d0e2601dc350813e811b075c52b8cf303a10186134833f0bae14ec23985d30176060401c803d09520184011818b02823b2c0ec406180c200f419f82690ba612a405d80390302175c2a185710b7a023407bce050d4203362d68ad507cd023629d8473011a1c4c2288085019a05cc0a180251d6e1aaa066c1c9024a0be40e0821e811b01cc03680770e2611440428de5001e0414414808f024a10a407b406184d20cfc2eb85470ba600e407182511a7a14942938ccb03fe01dc046823100c21c4a05dc181007200f4134833f022e02ec06685d70ba621b4096852710560444039806d024337940fd40cd8072060408b80bb1a7a09a43cf871301c609442c880cd08221494293851f03fe08c42828061824a01845148a3b145a3b9451a40cd8302045c01c8591007a1c4c02d826907a2105408f80cc822f00e4134803d0902112c03b807100d6118c25e80c503c610542c685cb03ba04cc41840bb807a341401c8269067e1c4c3e980bb0bbe04842eb81230d4204b420d83f7022e00f4134833f0bae177c01c81731052050c012821282e7097c6f282d500da0bda0a1c105105219aa096c03d095214ec23985bd0812103c05882bd0257023c082412384d200f401c87130fa602ec2ef812107a2104a090c03d1a0a) (ReplayFast.packedGroup 6 0xa6c03280410e75008601680d301c6056c0108ce900a203e2010c021184500b6046815b01a6028c071802100fa012c024802d01960a1c6278a0107062822051c0a3011a034c065c0cb017e1cea065c29b017e1c82051c15b11de0e442938a08811b02340ad80a305de032c09980b4819707cc2d68c8f1ab6357a051c03d011a0bbc04185df02b6028c05a85ad18b238dc67f848b07e604ec20a40a3807a023417780830bbe028c0ad80e30b422b5406580df06120cd40b4855481bf0bbc64784970106177c1b0831102d218940fe84ef0b2a0fe41bd843881970bbc04185df191e07b464d84fa811b028c01e815b011a02d406f8341019603bc0768e55026503be01e834101a6038c175804f0aaa029c0af40df811a2bf2065c0a302a200f42458337011a056c0718b05092e08ac1f9815501be0d84186830f062211d4065813881bf00f40468b0507e608ac245815b02fe1052046c0a303ee00f40ad80e302a216b462c80df1a660d04077808d18e2059429482eb06ba029c57c416582a20cdc06980e318160d84053804f02bf03744ee408d8b5a0d0424b848b1b8e34141f9808d08e2344c4a08d4481df190c3cc874e811b16b41f98d051b8e122c1a0849708ea03bc185830d06ba0cbc09c808d075a06c209cc3371a8a35c4131808b106e1d32077c5ad068231646058cff1379028e051815b01de14a409981f3016904ce61f8ade81df00f4051834f1bfe302c0ad8b33083a316c076c0b5156616dc56c40c799b6051a051c03d069e37fc605815b05de013c0778337048a031c58284971ac204cc2aa80a3032603b4549809715bd028e19b8245069e3584177817f1d2610f46a78db508ce067c051413381de0cdc122803d069e302c5828d6102b62c0c0b2813281df00f41a78dff1816056c071813901de057c22f8b33083a2c140b4c4971a0a032c1f2415f983a2c12077c13905de013c01e834f1bfe302c2aa815f02b6034c071892513ba03bc6468ce9134904e6177804f007a0d3c6ff8c0b01c605940998555124a27740778e79134904ce0bf82ef009e00f41a78dff1816056c0998139160a125c1158c5908ce33fc442811b13b9059601e834f0af202ac0afc03d1bfe302c053415b807a1124582415797720e144b94129811604a20a1c391159904b6096891f0706246207ac2ed009d034e01e80d301c6050c291802d01ea2c1209fc91d01de267a07ac499033a112470a81591c2e38f474b8301061a0c4407a82ed0236051c0c98a5b0dcd046e24583f30fde05c423a40f59c2a0c441868e1702b2112424c8ea311ba0664007811b011e30bc09f817901e900b607182950059050e01e80d310c62c3c41987d902861e841488b2d02ae1e5a0a8c1510ee60a5c3a7415185220a4c3a4414381a6310c3d082930eb9034e1a980d2825b0e441c28ac082530ebc1d0412389fe0394296863d0c8a15ec307411b810e33a460f80da809b037406d804d1789045603b8526818b1a84153810680a72b5c1c6838115da3b64564404f8eba063c0c1803d00a60bac062804f092e045428e8053031e060c01e82eb018a013c63683410a4e0f441f981b30aaa029c706811b1705013e3dc8341092e149c5e287ef087e155405385a1009e147457440c58b5a048c2938183031e03143ec41238a3a1d72029c03d0306063c0c480530d46048c0948c2280a7149c029818f10022b62029c52700a6063c3508d5e80a7063c0c1803d027e044429384970312357c02588771b82355c68c8d3b1c2213141ef805300e204b407f8397121a239c40f81db02850286668874280a7063c2938d5f1a32012c6ab81ab186638344eb8053014105261c68aca828b14b401f40a191ce334405086ce82873344434874282830dc455f413f88b632fc6e088ce825f1a8455f40c58d420312088c49707a213d4088411388ba044a096c03d031e01ac0c18de908c6043c50c8eb305e100b63af802d0dd504a60c4818f030600f40918499037a0d4c71e86a2824712640de830b0d4601c407f826b07a2047208dc871113504566e088d68197111c06540c5818a2ef2088c4490735043e1f08398821706e406c40f781522c42073c0fb158d039601d83ea81af09a476740b18a9202c2067c6a11db2030a065c3f31a22039a062ca7108462fc2060c12914ad02ee12b84dd04de0a8432486470d26159426040a3848a0cdc1a7831e814302fc060871c8123125c1ec408d875e328a030c25f0a9d00e617283dc805b0a6c14987a480530cfc2de803d04d200e41f080610052040407f802d0d42012c69d84970996021404684b90126099415582610b96091c1cf8ce700b222ac2198023039e0be408d408d807a00e4014802d1a76131426686a10096040465c83e104d20cfc2de84b30852112422285d304e6166c3558c2f00fd00b601e802900c200b404680770892063c2938091105e032c6694091805a00e401e84b30052023403b852715d902362de833f04d200f401c8029005a12cc2e98c6f0a860f842538101021e12cc69a405980e601b4007402d960a00a40168023007203fc080803d07c209a42de849700b2023473080cf00fd0236011806b02fa035c21d4059807a00e40148269092e12e419f83e1020236e44de809119bd00b601e803907c201640148269160a125c19f80ff020216f4046802d1882)))) (q (q (ReplayFast.packedGroup 6 0xc44eb403390d606fc40185e280630004274823b01c60fa41f2848d09ca011401780d31656038c00084e507d2139c00d801c805f33a464a83bc803b1a3c2f18803060230ea00dc34f06c21a3c61d401183c209bc008800101c60fa427284e70026174462a826f017a078427484e5050e1dcc44487af03a60d8c06987b90f4a0c8438940138002038c1f484e7096604cc62c80b4802302f407183e900223154143401184a202f4071852b10d602ba000c00109ca00441178a948003139c272801115de07fc26984e709ca13a411c801d0022366c0558001005e006c009803106da19842b2887f0a0200ca018c4e5003a00446cd84c506f60ffc201803114e601a450b403188060ffc0ff84d309ce13942748239003a00446cd80ab098a0dec00d805d00622c7c5138069831a398202ec62f0aca15bc019caf110122b6a018c01309a60e2a00dc935121e26244bc801f10122bc42b7863d0cc6327c1c5836c802300bc00e8001045e08e427481ff006600444888913115e197402e40118066006c274801103222a1a008c02f000203a40188013006607fc45780110c5e18dc0b685650cca00bc00e801b000208bc0ff805d153612cc034405d898a132443f85010b5e02d2019c02f003a000411784e9098e00cc0748a7f1522095c2ac8ce315b900ce11c891c805f00746cb89d7003a0254017805d1b2e000411784e9139a273c12b8559006502566cb84e513b100ce00e802f1b2e00042748809031e33f44f38a1104ae138a017c01d1b2e0004117823909d2139427384c503fe23cc47888f711f222bc31786370aca19941bd80ab005e11a468e88ed031e00ca02ec01d1b2e08e44778013003600746cb8001047213a427281ff139a276440588af02b618dc332806909662782008c0110c6222da00ec05d003a0e1400d83330079017600e8385000208bc11c84e909ca07fc0a48b3b162e22bc31785650f1e1a3c5e0401d847201744af823909d20174497800103fe13944b188af0c6e199400f801d0036063403484b312cd01a6269809480bb0074000822f047213a427284d303fe01a402e8945125625240c6801f115e18dc3328095047208bc00d84b31299025622a83ff02dd01a6330862f003a006c000823909d2139426981ff015601a400f88af038e0db44bc82b107fe36ba034c239126200f4259893c80bb07fc27482390002010c00e856510de34741368cfd126e00ce00f801b000208e427284d303fe33f44bd8987031a22bc31b866501560db41ff84550966263200ec001045e08e427484e509ce07fc02e801d006605c44b2894b131222dc670862f0aca21bc68e826d19fa262a02ec90111fe23f44828043003e22dc317856510de34741368cfd120d00ce0198403000208e427484e5125e258c15c8257035900ce201801d000208bc11c84e909a607fc055836d0cc2199c2b285f90dba24ac021886f1a3a09b467e8936803700041178239017613a427281ff14fa04fc00d8173116e18bc2b28145017608e404a805d0036139c0868385147a100c0d1401b812a0dbc02e84e9017629f427284e7098a07fc0d8803317c203e400d8a44806702ec11780951a5206c4019805d09d204fc53e800109ce134c0ff88b704ae18dc3038665036a01a40b680ab06da0ffc228842d0372100c0c441b9945607a45234033806a00cc53041b582b6018c38941b1812a017427480bb047229f400084e509ce25b44b8890304ae0ae420181ad81561a9a04ac4e9017608e409f8a7d000208bc27284c903fe25a404a8b3d17a622dc31785650f1e2f546d88a0310fe14042868bd8812b25a41c28bae80bb063404a805c834713a405d8a7d03fe000411c813f09ca05cc45b86370cca134c0b7c0ab06d9017627480bb14fa07fc0008239027e13940b988b70c5e15943898001045e08e405d81ff028a02ec11c8001045e07fc02e819f0f1e057c67e826d03ce14040b78156833f0e1459c416f89921e3c286815e828b25744a1818710de09b467e40959a5206342628ed906f6202401e822b1cc1000605d8001153d006e201816f003500065508191012a063c67e8d97028a00045c44191896600f20c7cd97045e1a3c1434095847200f42598094828b236c694822f0176139427384d316de2dcc531880916ea1a3c59484f3028a2dc20c5c5e3170106260b78a6e830f061c4ae89431aea25ba0c3c38502be1e3c59c4181929e0e145b2417981ae178a0bbc4b1124d05ce5d9838512d905260a4897881570dac01e84e701561f5a0b8cb19070a24e205dc4e5098a0f3405d87d307b61bac1d28170817702ec073c3d50dd502ee27283cd07760e8c27484c501c63b7c0b9872703fe0e3c1c0891914f62a7411880e7151a02ec4e9417389ca13141e681718e4e0e04561416987c20d220b2c0cb0966357a0a1c13902860e3448f415f870a0e3c5da4143871e050a0a8c97907222fb20a4c385177d04fe00f8a7c8273050c48d40f997a62ecc64c8a6c81df2bb41c68ad681bf2b8c258814915b1032e684838d07022b02051c2c3104502565b4838512a901264ba8385177501065bb838316cd00b61808d2e8043008417b802d008200843898063122d01060108174805b038c0408021805a056c010813e805b034c0ad808d01c630cc06589d6804302340698021079a00b405e80950eba) (q (ReplayFast.packedGroup 6 0x1e003803c834720cc01e419f868200f2087c10f0079065e352803c831f20e401e418d93be00f20c5c22b0079062625a803c82e713ec01e4171841200f20b7c9bd0079059e5e2803c82c7390c01e415f904a00f20a6c1b300790526682803c828b125c01e4123895200f208dc4a70079044e222803c81f3112c01e40e9891600f2072c4990079036e1f0803c81ab12f401e40c9897200f205dc4b7007902be258803c815712bc01e40a5895a00f2050c4ab007901c6246803c802f005c03b80a4802f34f401e8de900e201dc035801701be12da00bc03d0b3204046ac8d191a762434049801711ce21a413280a0813f06540c98077009d02561c889508127207c014824e810f021c4b9838d1305021e1c8838f17b9020e57283a9134101ee04686ea80d300f424b844502350186287805f86f6014602581a4809b1424393404980a23252009c0130dd5010e224803c807f0dec08185e30052303a016c047005900d62778cfe8067212c68c81b6805f13b4030402d891601ec59384451ba9007e29380010a3d007657283831585005e69d84c50d42040402580251b7a077403f80930b161124089839680270f6c3e94011856629da000c001017613a427284e7002229f40098017046234640868323056a1ee406b82d1181a178a00cc15f12dd005e27480bb002229f400084e509ce13140ff801717322f845a0801f1b3218bc2b280191a760b645028c550069006600080bb0022139400b8b9909ce2f842748a7d03fe007c6cc862f0aca2d045d9804310de00bc68e8018802f315400e84e90176004453e800109ce131426981ff002e34ec16c8d9b027e00cc0168035140e221c4e5402d96622d1459e8809005900d6072896f1736083c5f2880917a900ce31e8c9f038e00cc5ce8b31173627e4532852d04ea00fc5ca8809173d00ce15a8ad2802f13a405d8a7d0002139427381ff006618f464f8016806702ec0ff802e8063067c4a1402f965219d45b2401d89d202ec0088a7d0002139427384c509a608ec69d801d01c63154017826d09e603740698b2a805f07fc00b862f0aca00bc598886f171900be07181ff04ae005c31986950c5e1594017886f176e2ed415a80e51a7234ac4ff87b9137e0e8c42085b0805f038c5a28b3916860ad41e48b3d13d61ee40ad8167151500b62da8b46803b07fc27384e50176000400884e914fa095c00b86330c96315429982a0803309b467e8bde802702ec00880130462346402440138022000405d81ff0025005e00f87f901aa36645b9825717c1004e2748a7d09ce134c5a48ba1003e071c31784e717d213945f184d30d1e2f9c27f852d0bda159c62c8bea80230044375801d0026004427484e509a607fc07f8101003200b453b803d096621a44fa89b70752005a016c019000200b411381b30bc100b600c8013020237b4036807701fe007411884e909ca139c01e83e1096600cc38988690fa600bc06b8803005a1a3c04f834d13ae2a5c27b82dd0ee100be3e984b3060e1c4c1d4836b065a26f420c879502c605344ca4019802601dc07f801d098a34ec118800109d2020c00c822316c600d45c940198026000408080ff003a131469d8231002213a427384d303fe0f840178031003229dc4dd89f70752096c00b4019806a013458489af13d2140c1d4825900321822026c2b504ae070c3e9862f07520dcc2b289b310fe264a01acb37162a22944fe40318fa60ea44e1402f8fa60ea44d88991138226e445289ac803b1394273803d003a2fdc2598c00803b13940008011002608c42628d3b007a007401780830966006c347813d17e900be118800109d2139407f8101006a020a00ec4e709ca13a400080130462131469d803d0062035c2e883c5096600745bc852301fe040403b80c9005d00c62728001007a00c45d284b3175500c627280130462178c0188b55170e09b41388cfd17fd00c627284e9002608c42628d3b03fe2d545e58b25006221ba01ac4b310d22a9458f8bbf14163bbc5a6402f966a2e445898b6113f6065c7774013807a004c259805f0099004e017804c8023004400980351536017e68c82be806b004c0088231153500be68c885c802300bc01a801109ca038c1f283e9091a01740f084e700be011400e80da80bf038c1f484b3098a0b6442e4011805e038c1f484b313ae139c27280e307d200bc0198011006a078400e4011806a038c1f4802f0966004400084e909a607fc67e872916f6039431e8c9f14ee2d7416f801f038d013600084c514e900d607183e9005e12cc00881e107ca000427284e7003600d401984e501c600040f0801b006a22244fa4035891a0174026402f83c2038c1f483e5091a0004272868f005e00d402e8843009901760478087077900d6262802f05b21a3c07183e909ca139c2e8801107ca0e8c00084e909a607fc01a8b8b00ba256c4c6893d12ce007c6cc862f0aca156c437405d94ee01145b182b5003e071c0c586371a6219942348a32806b017c01a8385179d00d601a8385179a2e4c58d84ff1b3218bc2b2855b03cd00be00881ff005d00c600f8846805f1a3c27284e709d2134c53b89f7170e2e2c5c4801f024500460f0800109d2139427380110062078411d808313c2038c1f485d107ca1234022802f01a62a2c6db8cdd02ce395c053870b175900c607183e90966) (ReplayFast.packedGroup 6 0xae05280af004f04044bf839117e5002600481290996009c0c8801f02022bb41c88928804f04a42658101004e007c72040278252132c26380db0202022c343837700aa384462e80ce80130024080800b803e142442e8191057d0026013846f08da040407e80090e26002c09684291a32359437e88e7029a0222005c101019d002601780270202036c0058e41006600c40808e411a32036c21980cd0332002401582f0806704047208d1901b6045c037803307e610cc06681990056369a019c1011c82036c018c60b00ad002e0808191001613340af884a8017010c07c819102020ff40058379109500be01780db008d00be06d8093020200bc1bb812c805f036c00780c9004e11bc236810102c604b2013c019005e03240d0819d020203f406d80310052303c05c8027019a00cc06f8a508067203c04a8e411a32355c486823f1c5e20ec3a74031829a178a017c0190322223200cc03d08ea0b4c06440138312014a007c1eb0a7600cc0c880ab024600640078093008e11cc64c83ab010e061423a84270232364a007c0190066327400780190066333c009819107561a3c18a801f0a4e142c12884cb049e07fc0b585cb021a06040c3863d193e02c40178235039603c4191803901ea1c4a007c019006602ac0c881eb001e05ac127801f193200c41d580050a761814239804e80630064019800f02d6093c64c801f0aa209441ab819101c603b400380a901ee00dc01281f9006203ac1e787d281d729f446980eb138e0a745b6400f803200cc0c8800f0126011c64c80ca801f00640198c9d0066064400c801301ea000c002815d01960c542928ab1001e1c2a07ac185027234a40ae40ed803200cc0c88093008e32641d540eb967e2db41388bda809f3824213404595620e3455a403f95a60e345744031871a29f40188219054900de01480070e9500c61c18b64803300fc0198191009e004c02283ab09ca31743478315003e149c2858251049e07fc01b85cb02ae0064018810d0b6a0c8c11a8181196602c609f84e114f90116058803f009e05940228315003e149c11b824f03aa173c65088bc8163013c009803f00660644065868f16bd021e15e812b1c11013e023803f00660644065403f806606440d880331012064401f87d90d423b642d28086807f00cc0098191007e012c1ba801f027100fe0198043084a004c091819119360dec127881f10e604e471f80b0806700cc0b5824f003e00fc0278d3b0185013e1f2803f006605ac127801f0aa21c9c69d80ed01d500fe019816b049e007c403814d006605ac127801f020500ce019801f01ea142408a403380661104098803f002604cc0618dc1009d04ce01f83e4806704c401f83e5006504c601f810387ca201a01fc093008e00fc69d8164807f011c0498e4105b200fa07ac04707c9017602e8b8e81db0b6468c88150205025604a8b7681d703ac293819115b103ae0c880eb07222472075c52703220f940498d3b1abd033e48e839115b102464968217128e24ea007c33b029e01fc69b800e80eb2f445b58a030d322cf2027c09f17b216cc5e840478126007a020c14501d23752019c149019d006e000836f008601c400883f31b8a06b40b981eb01d9005e0a28043002e1baa008c1450086005c023818d10c60104019817d026a0c74415868f03da0b5400d80dd009e02345ae89f5145e0044098404f81ba1a6c09e86db16ae2df41378a0e80830bbc0274033808e0514021800106de005c01986eb011a010202ec3831745011e000836f028a010c00b81350a4a0c7401981f301be007c293804702aa024422d80eb0a0a01d41f28c73016a2a8407a805d0bc6172c09941358086217c00040f58d3e0a1c29140ed828a31cc21a81208047222437540018002008c6e08043026a34ec07687fd01ea386209ac043028a0fcc0d2817d18a1008e09b80018046000428f850903e61414021803302fa08c411c823703fe2d9c59d8b8f162e28fc5e08bc3103619740f240238046010c023804b0672357a011c043009e04d40118195027610dc69e80ec8277010c55f41378086357a09ac1450086005c03e409981321e32098c73f017e1b92090c071034230f206fc145003e07cc10540d787e6069204fcbd7071a2fba019c01f03e63432015c06b02a205fc01581b31d720bac61a82c5026e04c416581eb01ae027c13288491812048407e831906ea04d42af85e3006607143a7409f99a20fb202bc05700d606cc04f81990662037c17582cb01ae178c0b040df9d260de202bc06b0012027c0cc802b0276053417840358316374c0b7402b80d6030a004c02b0012027a015c06b018601ac0d987c302fe32d402a82ed03d634641bd860b047e13140a281550866203c0d28e190056077c002868701be11d2015c80f039a37940078103011e00f40b04009836601ac0cc82ed0012133426285130a2e08fc01581df0052165c01a816f160900d60a98147028a045c21e400983660dec035819905da06cc004800b0006014402b823f06ee051c0a280e907e625f40b78d17005200d20d9c06b1c81045655f8381159501ae08a801700d605141bc8d5e8363024c3934177842a088458e403d82ee00f2016c02d007905a60b4803c813b027401e416582ca00f206fc0df007906b6771803c834b2c0c01e4111822200f2048c0910079))) (q (ReplayFast.packedGroup 6 0x238408e88e3023e00641d8805b0e26007c068879d0f9a0c941ac401f800600341a480430e2600d40098d1900b605ec30a8c150d6222e439a401982f200ba00bc00b006a000c00980c5001e1c9c089800500da326c0218e1905e6063c053803e802700941c080250026005c00181090a4a0064002823700b607cc05a801f0a1600dc015868f0a3607fc53d83d31336095477681e4804b005c009801f0a161a3c00281ff0006042401580370a662af44ce823710de00cc53e401780261a3c001801701f62d7c009801f000a000c00b80430a1600dc07d802500761a3c4738525005613c438981ff01c6006417282a2803b022c08240058a4e002c027802f0156000c0f5803d008e0074007804302ca009c0258425007203ec34b806506f611d468c8005098a132c3438cd1077614ec02a818f00a6014202ac043000605d417b804480a7063c0b3810b0a99013e0018142801f002c0218145001e0182018c0e5009d00be0188003005e03ba018c003080900260048712804b27541c089d280033654012871300a60004033805e8003014c0008d9500620eaa029c1ff0a4e00940ff80530002032a029c0030101009600080570086056c0ff85271c82009402a8053182d015e0ff8527000201ac02a815b00ba05dc02b406b82b63902024c1250e25000668c802f03fe00045498039809600940324001805e01e400081ff02b6346417b8202800300bc0378079084a327440481ff003a056c0a28d1902ce0004001817104060d741af816b0e4e07ac013871306ea1894090806701c210c418982f505ae350c49680911302251c2d98932800301e464e8167005e01bc0ad8d1906de01c40ff80010e1201ec1c9803908520124103892d128e01dc35e851d00d501de1a7807680f734640c8821c80f300bc037836f03fe002c000807480ef34643788287050631546b440018002020203ac02f019d01be68c81ff0d422c04023c15b008d01ae033893280cb01fc021807c80af056c550405583060042029c17d002101463dc876d01661d92021c15b001500d60018016804702dc02b8998802300441b780010d4100460118165006a00441f2801b0fb2056c0f980c08023056c088804303e60042021c15b022203043ec403580d601dc29380430006008c06281648047014401181f30069014601186a100a100d63508d348047010c000819706de116200bc053005e050a008c6a1100d00265828043002e149c01180170a4e0bbc02180df003e142c1fd8009002208ec724819a804735e40114017806a010c00b808d154100d601a804300dd00d602180c3000601d40328079013a067c72082eb006a14dc431805513b901e603280431c820bbc1758075006a067c04b806505de010c7208c6d152501d6032804305d6067c0bf80d700de02342aa80a7155101be06180030dd5019602181991c82002c21b807b16fd008e0058b0f01ba019409e808d00462742032c56300ca0234553406580161baa020c113008101361f980df00990186228800a80bf14744bb405781361b4202ac0d9018d014e712815c80a31f6405a8a9914b9013e0dd81bd06a638f2026c113019d011e00e8450807b32740654039871e0e3440e401d803a03e40898039007a02d40d4806300ca1694380403d81f2007404081130b522024096403981f200740408527123e0e3409c8191125100de5478381151900ae0018a9f07022a7200ec0030226031400e40278006041c082804b0c59007600185270195003e001800e80330e0455740138006032a007c1230025002e00e80030186002c00c800f1405006600180c300160064007c0fb01aa043c0074019871a2822007c00f0079002e01c8003100e00ac062800b03c202f40018039100e143c1438037004e09bc00c814904d2189404f87a90afe1eba015c003007200ac69d8806807b0e9c3e94039803e00dc05e85090a0a0f0201bc003006e00e42848505175e0f245ea4039803e00de00580030056201c69d800303c202f403a863d193e2dac5e8820d04de143c28982870e9e32a41198a7d115e00645e98071012500ae05e802a806718f464f8dbe8017000c0058ced00160e340198d19169500ce05e800b1a7a00ae0018106801700ac00188070702002c59d402b8006201c0058b3c804f0e345bb401d8006013408a4019800602ec0a280c48017142c00f400987e6037a001c0030d1e000c00c800901b61f4c00e8191001600ca00ec003003a1a3c6af401d8016000a00cc00301b6024c645400b80120182001c0030016006401581911a690066004805e8007036c3e980090996009c052811b032200dc0f5801d1a32069c0288425010a0adc001801900f2330c0e28dd6803b036c049800b0fa60024041801d07060ea44cd40378012009c08981a701b60644049800b0fa600ce6838082806306444254027804e3464015c00b1abd009e013802b01fe27b2015c00b019d009e005802701fe033a013c2870f41002e06d801f0126142c0a68009001603fc015806b0e260a1c415852513da009a015c01f0a16002c07f828701b6024c0a680090a4a0644415852700ee1c4c0e2802784ca1e943b982e507dd000e08d80a5000a000c1d082b700310026004811b020205140138ed9014218ea013c0090142046c0134009801202940578101005618ec017c509003d) (q (ReplayFast.packedGroup 5 0x5c582800b000e01a200dc30d00350086180801a801f005c0048005001d001e00b8031000d004600b80110011007e00a8035003b2c1400488a1000d006658280070032002200dcb05001238540034017960a00240ac8006802b2c140048e17000d00360048041000d0006002801f00021c4c00d8b0480170674003400980021c4a003c0090e6900160118001807e000401680068003002439a80010346059c00582b1006600140b68001001a059a002c555024a0012005c00b00020d4460687b8801705b40134007808a24a2000c0070002002c1da87e4800f002c00a40018f9a00040b6804905ca222c32c861900850006003800b0cae0b9419f888b068e195401586b10fa630e42a4858900021d940e58893189a1ea2003c00b000e005632b87d6800f002c3f28007024e120c30f861918d2010a005c00b064a05b400a8113002d005607987d8801700240b6803f00761f6439d800b06e200540c8801d159100563ec8371005a00543508abc802b00b401f891a801705b401f803b0fb200fc1b8812f0fb20dc44af83310b9100260058009002a00b401f8044802b002c004816d004a06ac016803d008d002e004803f02da00940d58929007a2782004c04b006e305432a8345064a00bc00487d300720d6c67287b900160cf400a85490f4222640104015802a1e12005c04b004a028c16d871302b6002c02687d90c160502026c02501460b6c005814b064a056c1a2802f0fa6006c3ef8489035d012e00487cc808f275c0c889d4808b246c0c8891c807703a4089803b1239010e01f817a8047056c38940038006008a018c0030061001e04c8006805b000c073400d8006003401640218042001a020c0d3000d00fe0318006802b0054003403d8006201201dc003001a375201cc343000d00de44b8006806b000c74b4033800633aa017c8a7000d00ae35b80068053000c677402780060202012c0bf000d0076006801c803f01d442e40178006005a00ec2a70c1606ea00cc1590015005e020804c8027056c75c400f8022064a005c15b001500360a28b04801700440cc400780061baa002c0a71441000e01a802f03d6002c055800500da01cc009800f000603142128e3308ea001c02c808f0039001e001800b005e004c39384cb018a32740f580ab001e003404280170052178c0568167000e05a200bc00b006a000c00980c50e4e00342628425000a01b468c8c9d193601cc00b823d03be238408e82cd008a001401a806d0026002c64d837d000602d42da803e802f002c01a802f015607ac0018013018a003c39384cb010a001403680731c66109423a82db002e0ba40218c9d001a) (ReplayFast.packedGroup 2 0x1e00140058007000200340048002800b00340028a8880170814005400f801a004448a400b801a002c53b4009802a008400d800b04c100160038b05000a00740fa4007800e002417680188017001c0048011002e004a003c00f003e001c0058146802b001c00a80010051002e00f801503d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21362 : (runProg 6 (evenMask 217) (s21362,get4 s21362 0) p21362).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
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
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h27 h34 h44 h56 h60 h63 h64 h78 h80 h88 h91 h98 h100 h103 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u17 := (R (R (R (R Z4497 u27 27) u56 56) u91 91) u120 120)
  have u81 := (R (R (R (R Z4498 u27 27) u56 56) u91 91) u120 120)
  have u33 := (R (R (R (R Z4499 u27 27) u56 56) u91 91) u120 120)
  have u97 := (R (R (R (R Z4500 u27 27) u56 56) u91 91) u120 120)
  have u36 := (R (R (R (R (R Z5668 u27 27) u56 56) u91 91) u100 100) u120 120)
  have u39 := (R (R (R (R (R Z5683 u27 27) u56 56) u91 91) u103 103) u120 120)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have good : Claims4 f s21362 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5972 u16 16) u80 80),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z990,(R Z7138 u44 44),Z990,Z990⟩,⟨Z2146,(R Z7847 u64 64),Z2146,Z2146⟩,Z3339⟩,⟨⟨(R Z192 u100 100),(R (R Z6334 u16 16) u80 80),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1194,(R (R Z7405 u16 16) u80 80),Z1194,Z1194⟩,(R u45 Z2335 45),Z3758⟩,⟨⟨Z392,Z6755,Z392,Z392⟩,⟨(R u93 Z1484 93),(R Z7494 u44 44),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2590 49),Z4946⟩,⟨⟨Z595,Z6871,Z595,Z595⟩,⟨(R u36 (R u34 Z1819 34) 36),(R (R (R Z7672 u44 44) u64 64) u88 88),(R u36 (R u34 Z1819 34) 36),(R u36 (R u34 Z1819 34) 36)⟩,(R u60 Z2959 60),(R (R Z5443 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6014,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1007,(R (R Z7199 u16 16) u80 80),Z1007,Z1007⟩,Z2205,Z3456⟩,⟨⟨Z270,Z6416,Z270,Z270⟩,⟨(R Z1224 u56 56),(R (R (R (R Z7427 u16 16) u44 44) u80 80) u88 88),(R Z1224 u56 56),(R Z1224 u56 56)⟩,(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),Z3866⟩,⟨⟨(R u14 Z465 14),(R (R Z6788 u16 16) u80 80),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u29 Z1501 29),Z7554,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R (R Z2676 u120 120) u124 124),(R (R Z5204 u56 56) u120 120)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z6940 u16 16) u80 80),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1920 u97 97) u103 103),(R Z7711 u64 64),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,Z2999,(R (R (R (R Z5528 u27 27) u56 56) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z6134,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1040 u88 88),Z7259,(R Z1040 u88 88),(R Z1040 u88 88)⟩,Z2240,Z3503⟩,⟨⟨(R u39 Z310 39),(R Z6574 u44 44),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1337,(R (R Z7455 u16 16) u80 80),Z1337,Z1337⟩,(R u49 Z2495 49),Z4737⟩,⟨⟨(R Z507 u78 78),Z6809,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1553,Z7607,Z1553,Z1553⟩,Z2768,(R (R Z5308 u56 56) u120 120)⟩,⟨⟨Z894,Z7006,Z894,Z894⟩,⟨(R u39 Z1983 39),(R Z7778 u44 44),(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R u109 (R u93 Z3151 93) 109),Z5618⟩⟩,⟨⟨⟨Z158,(R (R Z6294 u16 16) u80 80),Z158,Z158⟩,⟨(R Z1142 u88 88),Z7324,(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u109 Z2317 109),Z3632⟩,⟨⟨(R Z352 u103 103),(R Z6630 u44 44),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u60 Z1429 60),(R (R (R Z7472 u16 16) u44 44) u80 80),(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u49 Z2531 49),(R (R Z4826 u27 27) u91 91)⟩,⟨⟨(R Z559 u91 91),Z6850,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z7638 u88 88),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R (R Z2836 u103 103) u120 120),(R (R Z5386 u56 56) u120 120)⟩,⟨⟨Z936,(R (R (R Z7081 u16 16) u64 64) u80 80),Z936,Z936⟩,⟨Z2071,Z7809,Z2071,Z2071⟩,(R (R (R Z3311 u120 120) u124 124) u127 127),Z5718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5982 u88 88),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z994,(R Z7152 u44 44),Z994,Z994⟩,Z2166,Z3375⟩,⟨⟨(R u65 Z226 65),(R (R Z6342 u16 16) u80 80),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1198 u88 88),(R (R (R Z7411 u16 16) u80 80) u88 88),(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u45 (R u14 Z2339 14) 45),Z3763⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z6764 u16 16) u80 80),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u93 Z1488 93),(R Z7500 u64 64),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2604 113),(R (R Z4975 u56 56) u120 120)⟩,⟨⟨Z605,Z6875,Z605,Z605⟩,⟨(R u36 Z1825 36),(R (R Z7684 u64 64) u88 88),(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2979,Z5457⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6024,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1018,Z7216,Z1018,Z1018⟩,Z2220,Z3464⟩,⟨⟨Z285,Z6434,Z285,Z285⟩,⟨(R u93 Z1286 93),(R (R (R Z7431 u16 16) u80 80) u88 88),(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2467,Z3875⟩,⟨⟨(R u14 Z476 14),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u29 Z1505 29),(R Z7570 u88 88),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R (R (R Z2680 u100 100) u120 120) u124 124),Z5224⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u34 Z1943 34),(R Z7716 u44 44),(R u34 Z1943 34),(R u34 Z1943 34)⟩,(R (R Z3046 u124 124) u127 127),(R (R Z5568 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6146,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1077 93),(R Z7271 u64 64),(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2275,Z3546⟩,⟨⟨Z328,Z6586,Z328,Z328⟩,⟨Z1348,(R (R (R Z7460 u16 16) u64 64) u80 80),Z1348,Z1348⟩,(R u113 Z2508 113),(R (R Z4747 u56 56) u120 120)⟩,⟨⟨(R Z511 u78 78),Z6813,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u29 Z1567 29),(R Z7611 u64 64),(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2780,(R (R Z5323 u56 56) u120 120)⟩,⟨⟨(R Z908 u17 17),(R Z7017 u44 44),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u39 Z1996 39),(R Z7786 u64 64),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R Z3183 u61 61),(R (R Z5648 u56 56) u120 120)⟩⟩,⟨⟨⟨Z162,(R (R (R Z6304 u16 16) u80 80) u88 88),Z162,Z162⟩,⟨Z1146,Z7364,Z1146,Z1146⟩,(R u109 Z2321 109),Z3675⟩,⟨⟨Z359,Z6658,Z359,Z359⟩,⟨Z1450,(R (R Z7476 u16 16) u80 80),Z1450,Z1450⟩,(R u113 Z2552 113),(R (R Z4838 u27 27) u91 91)⟩,⟨⟨(R Z563 u91 91),(R Z6856 u44 44),(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z7659 u64 64) u88 88),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R u49 Z2907 49),(R (R Z5404 u56 56) u120 120)⟩,⟨⟨(R (R Z960 u17 17) u27 27),(R Z7094 u64 64),(R (R Z960 u17 17) u27 27),(R (R Z960 u17 17) u27 27)⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),(R Z7816 u64 64),(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,(R (R Z3316 u120 120) u124 124),(R (R Z5743 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5996,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z998,Z7168,Z998,Z998⟩,Z2178,Z3424⟩,⟨⟨(R u65 Z239 65),Z6350,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1204,(R (R (R Z7416 u16 16) u44 44) u80 80),Z1204,Z1204⟩,(R u109 Z2360 109),Z3810⟩,⟨⟨(R u65 Z434 65),(R (R Z6779 u16 16) u80 80),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1492 93),Z7516,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2614 113),(R (R Z4996 u27 27) u91 91)⟩,⟨⟨(R Z612 u80 80),Z6898,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u36 (R u34 Z1834 34) 36),Z7700,(R u36 (R u34 Z1834 34) 36),(R u36 (R u34 Z1834 34) 36)⟩,Z2991,(R (R Z5490 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z6042 u16 16) u80 80),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1025,(R Z7235 u88 88),Z1025,Z1025⟩,Z2225,Z3489⟩,⟨⟨(R Z294 u78 78),(R Z6470 u88 88),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1307,(R (R Z7436 u16 16) u80 80),Z1307,Z1307⟩,Z2475,Z3880⟩,⟨⟨Z488,(R Z6799 u44 44),Z488,Z488⟩,⟨(R u29 Z1509 29),Z7580,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2713 113),(R (R Z5249 u27 27) u91 91)⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),Z6968,(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨Z1960,Z7770,Z1960,Z1960⟩,(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R Z5587 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6164,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1095,(R (R Z7296 u16 16) u80 80),Z1095,Z1095⟩,(R (R Z2292 u100 100) u124 124),Z3589⟩,⟨⟨Z334,(R Z6604 u44 44),Z334,Z334⟩,⟨Z1355,(R (R Z7464 u16 16) u80 80),Z1355,Z1355⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z4790⟩,⟨⟨(R Z536 u27 27),(R (R Z6822 u44 44) u88 88),(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u93 Z1582 93),Z7620,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R Z2784 u120 120),Z5345⟩,⟨⟨Z926,(R (R (R Z7070 u16 16) u80 80) u88 88),Z926,Z926⟩,⟨(R u39 Z2032 39),(R Z7797 u44 44),(R u39 Z2032 39),(R u39 Z2032 39)⟩,Z3205,(R (R Z5674 u27 27) u91 91)⟩⟩,⟨⟨⟨Z178,(R (R Z6316 u16 16) u80 80),Z178,Z178⟩,⟨Z1155,(R Z7377 u44 44),Z1155,Z1155⟩,(R u109 Z2325 109),Z3688⟩,⟨⟨Z366,Z6734,Z366,Z366⟩,⟨(R (R Z1461 u91 91) u124 124),(R (R Z7481 u16 16) u80 80),(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,Z2575,(R (R Z4872 u56 56) u120 120)⟩,⟨⟨Z568,Z6860,Z568,Z568⟩,⟨(R u39 (R u36 Z1770 36) 39),(R Z7663 u88 88),(R u39 (R u36 Z1770 36) 39),(R u39 (R u36 Z1770 36) 39)⟩,(R u113 Z2933 113),Z5420⟩,⟨⟨Z972,(R Z7106 u64 64),Z972,Z972⟩,⟨(R Z2107 u33 33),(R Z7821 u44 44),(R Z2107 u33 33),(R Z2107 u33 33)⟩,Z3320,(R (R Z5839 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R Z6004 u44 44),(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1002,(R (R Z7191 u16 16) u80 80),Z1002,Z1002⟩,(R Z2186 u98 98),Z3434⟩,⟨⟨(R u14 Z261 14),Z6378,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1215,(R (R Z7421 u16 16) u80 80),Z1215,Z1215⟩,(R u109 Z2412 109),Z3830⟩,⟨⟨(R u65 Z447 65),(R (R Z6784 u16 16) u80 80),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1496 93),Z7536,(R u93 Z1496 93),(R u93 Z1496 93)⟩,Z2626,(R (R Z5043 u56 56) u120 120)⟩,⟨⟨(R Z616 u80 80),(R (R (R Z6934 u16 16) u80 80) u88 88),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u45 (R u39 Z1885 39) 45),Z7707,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,(R Z2995 u124 124),Z5514⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z6110 u16 16) u80 80),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1035,Z7242,Z1035,Z1035⟩,Z2236,Z3496⟩,⟨⟨(R Z298 u78 78),(R Z6508 u44 44),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1327,(R (R Z7442 u16 16) u80 80),Z1327,Z1327⟩,(R Z2484 u80 80),Z3885⟩,⟨⟨Z500,Z6803,Z500,Z500⟩,⟨(R u93 Z1530 93),Z7597,(R u93 Z1530 93),(R u93 Z1530 93)⟩,Z2731,Z5261⟩,⟨⟨(R Z771 u80 80),(R Z6979 u88 88),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1972 u98 98),Z7774,(R Z1972 u98 98),(R Z1972 u98 98)⟩,(R u60 Z3067 60),(R (R (R (R Z5594 u27 27) u56 56) u91 91) u120 120)⟩⟩,⟨⟨⟨Z139,(R (R Z6234 u16 16) u80 80),Z139,Z139⟩,⟨Z1111,(R (R Z7301 u16 16) u80 80),Z1111,Z1111⟩,(R u109 Z2313 109),Z3616⟩,⟨⟨(R Z348 u103 103),Z6614,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1359,(R (R (R Z7468 u16 16) u44 44) u80 80),Z1359,Z1359⟩,(R u49 Z2527 49),(R (R Z4809 u56 56) u120 120)⟩,⟨⟨Z545,Z6831,Z545,Z545⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z7629 u64 64),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u63 (R u39 Z2801 39) 63),(R (R Z5356 u27 27) u91 91)⟩,⟨⟨(R Z931 u81 81),(R (R Z7077 u16 16) u80 80),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u36 Z2041 36),(R Z7801 u44 44),(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R (R (R Z5694 u27 27) u56 56) u91 91) u120 120)⟩⟩,⟨⟨⟨Z188,(R (R (R Z6324 u16 16) u44 44) u80 80),Z188,Z188⟩,⟨Z1187,(R (R Z7400 u16 16) u80 80),Z1187,Z1187⟩,(R u45 Z2331 45),Z3733⟩,⟨⟨(R Z378 u16 16),Z6745,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1465 u124 124),(R (R (R Z7487 u16 16) u64 64) u80 80),(R Z1465 u124 124),(R Z1465 u124 124)⟩,(R u49 Z2579 49),Z4923⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z6864 u44 44),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R (R (R Z1813 u97 97) u100 100) u103 103),(R (R Z7668 u44 44) u88 88),(R (R (R Z1813 u97 97) u100 100) u103 103),(R (R (R Z1813 u97 97) u100 100) u103 103)⟩,Z2946,Z5434⟩,⟨⟨(R Z985 u81 81),Z7120,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u109 Z2121 109),(R Z7830 u44 44),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3328,Z5958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5974,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z991,(R Z7145 u44 44),Z991,Z991⟩,(R u34 Z2156 34),Z3351⟩,⟨⟨(R Z193 u100 100),(R (R Z6336 u16 16) u80 80),(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R Z1195 u88 88),(R (R Z7406 u16 16) u80 80),(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R u45 (R u14 Z2336 14) 45),Z3759⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z6756,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u93 Z1485 93),Z7495,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2591 49),(R (R Z4948 u56 56) u120 120)⟩,⟨⟨Z599,Z6872,Z599,Z599⟩,⟨(R u36 (R u34 Z1821 34) 36),(R Z7675 u88 88),(R u36 (R u34 Z1821 34) 36),(R u36 (R u34 Z1821 34) 36)⟩,(R u60 Z2961 60),(R (R Z5448 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6016,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1008,(R (R Z7200 u16 16) u80 80),Z1008,Z1008⟩,Z2209,Z3458⟩,⟨⟨Z276,Z6420,Z276,Z276⟩,⟨(R Z1226 u56 56),(R (R (R Z7428 u16 16) u80 80) u88 88),(R Z1226 u56 56),(R Z1226 u56 56)⟩,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3868⟩,⟨⟨(R u14 Z466 14),(R (R Z6789 u16 16) u80 80),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u29 Z1502 29),(R Z7556 u64 64),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R (R Z2677 u100 100) u120 120),Z5209⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R Z6941 u16 16) u80 80),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1924,(R Z7712 u44 44),Z1924,Z1924⟩,(R u63 (R u60 Z3000 60) 63),Z5533⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6138,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1041 u88 88),Z7266,(R Z1041 u88 88),(R Z1041 u88 88)⟩,Z2241,Z3505⟩,⟨⟨(R u39 Z315 39),(R Z6576 u44 44),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1344,(R (R Z7456 u16 16) u80 80),Z1344,Z1344⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z4738⟩,⟨⟨(R Z508 u78 78),Z6810,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u29 Z1555 29),Z7608,(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2769,Z5313⟩,⟨⟨(R Z905 u17 17),(R Z7008 u64 64),(R Z905 u17 17),(R Z905 u17 17)⟩,⟨(R u39 Z1984 39),(R Z7780 u44 44),(R u39 Z1984 39),(R u39 Z1984 39)⟩,Z3158,(R (R Z5621 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R Z6298 u16 16) u80 80),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R Z1143 u88 88),(R Z7335 u88 88),(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u109 Z2318 109),Z3633⟩,⟨⟨Z353,(R Z6640 u44 44),Z353,Z353⟩,⟨(R u60 Z1431 60),(R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80),(R u60 Z1431 60),(R u60 Z1431 60)⟩,(R u49 (R u34 Z2532 34) 49),Z4827⟩,⟨⟨Z560,Z6851,Z560,Z560⟩,⟨(R Z1654 u88 88),(R (R Z7642 u64 64) u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R (R (R Z2837 u103 103) u120 120) u127 127),Z5397⟩,⟨⟨(R (R Z957 u17 17) u27 27),Z7082,(R (R Z957 u17 17) u27 27),(R (R Z957 u17 17) u27 27)⟩,⟨(R (R (R Z2077 u100 100) u103 103) u120 120),(R Z7811 u64 64),(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120)⟩,(R (R (R Z3312 u120 120) u124 124) u127 127),Z5719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5984 u88 88),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z995,(R Z7153 u44 44),Z995,Z995⟩,Z2172,Z3395⟩,⟨⟨(R u65 Z227 65),(R (R Z6344 u16 16) u80 80),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1199 u88 88),(R (R Z7412 u16 16) u80 80),(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u109 Z2356 109),Z3764⟩,⟨⟨Z406,Z6766,Z406,Z406⟩,⟨(R u93 Z1489 93),(R Z7501 u88 88),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2605 113),(R (R Z4979 u27 27) u91 91)⟩,⟨⟨Z606,Z6878,Z606,Z606⟩,⟨(R u36 Z1828 36),(R (R Z7686 u64 64) u88 88),(R u36 Z1828 36),(R u36 Z1828 36)⟩,Z2982,Z5458⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6026 u64 64),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1019,Z7219,Z1019,Z1019⟩,Z2222,Z3465⟩,⟨⟨Z286,(R Z6458 u88 88),Z286,Z286⟩,⟨(R u93 Z1287 93),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2469,Z3877⟩,⟨⟨(R u14 Z477 14),Z6793,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z7571 u44 44) u88 88),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,Z2681,(R (R Z5231 u56 56) u120 120)⟩,⟨⟨Z724,Z6948,Z724,Z724⟩,⟨Z1948,(R Z7726 u64 64),Z1948,Z1948⟩,(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R Z5573 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6148,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1082 93),(R Z7282 u64 64),(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z2281,Z3547⟩,⟨⟨Z329,Z6592,Z329,Z329⟩,⟨Z1349,(R (R (R Z7461 u16 16) u44 44) u80 80),Z1349,Z1349⟩,(R u113 Z2511 113),Z4768⟩,⟨⟨Z512,Z6815,Z512,Z512⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z7612 u44 44),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R Z2781 u120 120),(R (R Z5328 u27 27) u91 91)⟩,⟨⟨Z920,Z7060,Z920,Z920⟩,⟨(R (R u39 Z2001 39) u47 47),(R Z7790 u64 64),(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,Z3195,(R (R Z5654 u27 27) u91 91)⟩⟩,⟨⟨⟨Z172,(R (R Z6306 u16 16) u80 80),Z172,Z172⟩,⟨(R Z1147 u88 88),Z7371,(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u109 Z2322 109),Z3680⟩,⟨⟨Z360,(R (R Z6716 u16 16) u80 80),Z360,Z360⟩,⟨Z1451,(R (R Z7477 u16 16) u80 80),Z1451,Z1451⟩,(R u113 Z2553 113),(R (R (R (R Z4845 u27 27) u56 56) u91 91) u120 120)⟩,⟨⟨(R Z564 u91 91),Z6857,(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u36 (R u34 Z1723 34) 36),(R (R Z7660 u44 44) u88 88),(R u36 (R u34 Z1723 34) 36),(R u36 (R u34 Z1723 34) 36)⟩,(R u113 Z2921 113),(R (R Z5408 u56 56) u120 120)⟩,⟨⟨(R (R Z962 u17 17) u27 27),Z7099,(R (R Z962 u17 17) u27 27),(R (R Z962 u17 17) u27 27)⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z7817 u64 64),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,Z3317,(R (R Z5748 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z5998,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z999,(R Z7169 u64 64),Z999,Z999⟩,(R Z2183 u98 98),Z3427⟩,⟨⟨Z244,(R Z6354 u88 88),Z244,Z244⟩,⟨Z1207,(R (R Z7417 u16 16) u80 80),Z1207,Z1207⟩,(R u109 Z2361 109),Z3811⟩,⟨⟨(R u65 Z440 65),(R (R Z6780 u16 16) u80 80),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1493 93),Z7517,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2615 113),(R (R (R (R Z4998 u27 27) u56 56) u91 91) u120 120)⟩,⟨⟨(R Z613 u80 80),(R Z6900 u64 64),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u36 Z1837 36),(R Z7704 u64 64),(R u36 Z1837 36),(R u36 Z1837 36)⟩,Z2992,Z5492⟩⟩,⟨⟨⟨(R u1 Z90 1),Z6046,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1029,(R (R Z7237 u64 64) u88 88),Z1029,Z1029⟩,Z2230,Z3491⟩,⟨⟨(R Z295 u78 78),(R Z6478 u88 88),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1321,(R (R (R Z7437 u16 16) u44 44) u80 80),Z1321,Z1321⟩,Z2478,Z3881⟩,⟨⟨Z489,Z6800,Z489,Z489⟩,⟨(R u29 (R u14 Z1510 14) 29),Z7582,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,(R u113 Z2714 113),(R (R Z5252 u27 27) u91 91)⟩,⟨⟨(R (R Z750 u13 13) u47 47),(R Z6970 u64 64),(R (R Z750 u13 13) u47 47),(R (R Z750 u13 13) u47 47)⟩,⟨Z1965,Z7771,Z1965,Z1965⟩,(R u60 Z3054 60),(R (R Z5589 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z6174 u16 16) u80 80),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1098,(R (R Z7298 u16 16) u80 80),Z1098,Z1098⟩,(R (R Z2293 u100 100) u124 124),Z3613⟩,⟨⟨Z340,Z6606,Z340,Z340⟩,⟨Z1356,(R (R Z7465 u16 16) u80 80),Z1356,Z1356⟩,Z2522,Z4792⟩,⟨⟨Z539,(R Z6823 u88 88),Z539,Z539⟩,⟨(R u93 Z1593 93),(R Z7622 u64 64),(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z2785,(R (R Z5348 u56 56) u120 120)⟩,⟨⟨Z927,(R (R Z7073 u16 16) u80 80),Z927,Z927⟩,⟨(R u39 (R u36 Z2035 36) 39),(R Z7798 u44 44),(R u39 (R u36 Z2035 36) 39),(R u39 (R u36 Z2035 36) 39)⟩,Z3207,(R (R (R (R Z5676 u27 27) u56 56) u91 91) u120 120)⟩⟩,⟨⟨⟨Z179,(R (R Z6318 u16 16) u80 80),Z179,Z179⟩,⟨Z1158,(R Z7378 u44 44),Z1158,Z1158⟩,(R u109 Z2326 109),Z3703⟩,⟨⟨Z369,Z6735,Z369,Z369⟩,⟨(R (R Z1462 u91 91) u124 124),(R (R Z7484 u16 16) u80 80),(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,(R u49 Z2576 49),(R (R Z4885 u56 56) u120 120)⟩,⟨⟨Z573,Z6861,Z573,Z573⟩,⟨(R u39 (R u36 Z1771 36) 39),(R Z7664 u88 88),(R u39 (R u36 Z1771 36) 39),(R u39 (R u36 Z1771 36) 39)⟩,(R u113 Z2934 113),(R (R Z5427 u56 56) u120 120)⟩,⟨⟨Z981,(R Z7110 u88 88),Z981,Z981⟩,⟨(R u109 Z2110 109),(R (R Z7822 u44 44) u64 64),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3323,(R (R Z5848 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z6006,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1003,(R (R Z7194 u16 16) u80 80),Z1003,Z1003⟩,(R Z2187 u98 98),Z3437⟩,⟨⟨(R u14 Z262 14),Z6380,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1218,(R (R (R Z7422 u16 16) u64 64) u80 80),Z1218,Z1218⟩,(R u109 Z2421 109),Z3854⟩,⟨⟨(R u65 Z452 65),(R (R Z6785 u16 16) u80 80),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1497 93),(R Z7538 u64 64),(R u93 Z1497 93),(R u93 Z1497 93)⟩,Z2628,(R (R Z5047 u56 56) u120 120)⟩,⟨⟨(R Z617 u80 80),(R (R Z6937 u16 16) u80 80),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u109 Z1905 109),Z7708,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R Z2996 u124 124),(R (R Z5517 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z6118,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1036 u88 88),Z7244,(R Z1036 u88 88),(R Z1036 u88 88)⟩,Z2237,Z3498⟩,⟨⟨(R Z299 u78 78),(R Z6532 u64 64),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1330,(R (R (R Z7443 u16 16) u64 64) u80 80),Z1330,Z1330⟩,(R Z2485 u80 80),Z3886⟩,⟨⟨Z501,Z6804,Z501,Z501⟩,⟨(R u93 Z1531 93),(R Z7598 u44 44),(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2734,(R (R Z5264 u56 56) u120 120)⟩,⟨⟨(R Z772 u80 80),(R (R Z6981 u64 64) u88 88),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1973 u98 98),(R Z7775 u64 64),(R Z1973 u98 98),(R Z1973 u98 98)⟩,(R (R u60 (R Z3075 u44 44) 60) u64 64),Z5599⟩⟩,⟨⟨⟨Z141,Z6260,Z141,Z141⟩,⟨Z1114,(R (R Z7305 u16 16) u80 80),Z1114,Z1114⟩,(R u109 Z2314 109),Z3618⟩,⟨⟨(R Z349 u103 103),Z6616,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1413,(R (R (R Z7469 u16 16) u44 44) u80 80),Z1413,Z1413⟩,(R u49 (R u34 Z2528 34) 49),(R (R Z4814 u27 27) u91 91)⟩,⟨⟨Z547,(R Z6838 u64 64),Z547,Z547⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z7635 u88 88),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,(R u63 (R u39 Z2807 39) 63),(R (R Z5357 u27 27) u91 91)⟩,⟨⟨(R Z932 u81 81),(R (R Z7078 u16 16) u80 80),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u36 Z2043 36),Z7804,(R u36 Z2043 36),(R u36 Z2043 36)⟩,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R Z5696 u27 27) u91 91)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z6326 u16 16) u80 80),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1190,(R (R Z7402 u16 16) u80 80),Z1190,Z1190⟩,(R u45 Z2332 45),Z3735⟩,⟨⟨Z380,(R (R Z6749 u16 16) u80 80),Z380,Z380⟩,⟨(R u29 Z1468 29),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u49 Z2586 49),(R (R Z4925 u27 27) u91 91)⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R Z6865 u44 44),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R (R (R Z1814 u97 97) u100 100) u103 103),(R (R Z7669 u44 44) u88 88),(R (R (R Z1814 u97 97) u100 100) u103 103),(R (R (R Z1814 u97 97) u100 100) u103 103)⟩,(R u60 Z2950 60),Z5436⟩,⟨⟨(R (R Z986 u81 81) u91 91),Z7123,(R (R Z986 u81 81) u91 91),(R (R Z986 u81 81) u91 91)⟩,⟨(R u109 Z2122 109),(R (R Z7831 u44 44) u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3331,Z5960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5978,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z992,Z7147,Z992,Z992⟩,(R Z2159 u44 44),Z3352⟩,⟨⟨(R u1 Z195 1),(R (R Z6338 u16 16) u80 80),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1196 u88 88),(R (R Z7409 u16 16) u80 80),(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u45 Z2337 45),Z3760⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z6759,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u93 Z1486 93),Z7498,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2602 113),(R (R Z4954 u27 27) u91 91)⟩,⟨⟨Z600,(R Z6873 u64 64),Z600,Z600⟩,⟨(R u36 (R u34 Z1822 34) 36),(R (R Z7677 u64 64) u88 88),(R u36 (R u34 Z1822 34) 36),(R u36 (R u34 Z1822 34) 36)⟩,(R u60 Z2962 60),(R (R (R (R Z5450 u27 27) u56 56) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6018,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1009,(R (R (R Z7201 u16 16) u64 64) u80 80),Z1009,Z1009⟩,Z2217,Z3460⟩,⟨⟨Z277,(R Z6424 u44 44),Z277,Z277⟩,⟨(R Z1227 u56 56),(R (R (R Z7429 u16 16) u80 80) u88 88),(R Z1227 u56 56),(R Z1227 u56 56)⟩,(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),Z3873⟩,⟨⟨(R u14 Z471 14),(R (R Z6790 u16 16) u80 80),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z7560 u64 64),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,(R (R Z2678 u100 100) u124 124),(R (R Z5218 u56 56) u120 120)⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R Z6943 u16 16) u80 80),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u34 Z1936 34),(R Z7713 u44 44),(R u34 Z1936 34),(R u34 Z1936 34)⟩,(R u63 (R u60 Z3005 60) 63),(R (R Z5538 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6140,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1070 93),Z7267,(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z2269,Z3506⟩,⟨⟨(R u39 Z318 39),Z6578,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1345,(R (R Z7457 u16 16) u80 80),Z1345,Z1345⟩,(R u113 Z2506 113),(R (R Z4739 u27 27) u91 91)⟩,⟨⟨Z509,(R Z6811 u44 44),Z509,Z509⟩,⟨(R u29 Z1556 29),Z7609,(R u29 Z1556 29),(R u29 Z1556 29)⟩,Z2777,(R (R Z5315 u27 27) u91 91)⟩,⟨⟨(R Z906 u17 17),(R Z7009 u44 44),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u39 Z1987 39),(R (R Z7781 u44 44) u64 64),(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R (R Z3181 u61 61) u64 64),(R (R Z5634 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z6300 u16 16) u80 80),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R Z1144 u88 88),Z7345,(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u109 Z2319 109),Z3639⟩,⟨⟨Z354,(R Z6648 u44 44),Z354,Z354⟩,⟨(R u60 Z1432 60),(R (R Z7474 u16 16) u80 80),(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u113 Z2549 113),Z4831⟩,⟨⟨(R Z561 u91 91),Z6853,(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z7652 u88 88),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R Z5399 u56 56) u120 120)⟩,⟨⟨(R (R Z958 u17 17) u27 27),Z7089,(R (R Z958 u17 17) u27 27),(R (R Z958 u17 17) u27 27)⟩,⟨(R (R (R Z2079 u100 100) u103 103) u120 120),Z7813,(R (R (R Z2079 u100 100) u103 103) u120 120),(R (R (R Z2079 u100 100) u103 103) u120 120)⟩,(R (R Z3313 u124 124) u127 127),(R (R Z5734 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5986,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z996,(R Z7154 u44 44),Z996,Z996⟩,Z2174,Z3399⟩,⟨⟨(R u65 Z232 65),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1200,(R (R Z7414 u16 16) u80 80),Z1200,Z1200⟩,(R u109 Z2357 109),Z3765⟩,⟨⟨(R u1 Z408 1),Z6770,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1490 93),(R Z7506 u88 88),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2612 113),(R (R Z4991 u27 27) u91 91)⟩,⟨⟨Z607,(R Z6880 u64 64),Z607,Z607⟩,⟨(R u36 (R u34 Z1830 34) 36),Z7697,(R u36 (R u34 Z1830 34) 36),(R u36 (R u34 Z1830 34) 36)⟩,Z2989,(R (R Z5460 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z87 u98 98),(R Z6028 u64 64),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1023,(R Z7227 u88 88),Z1023,Z1023⟩,Z2223,Z3467⟩,⟨⟨Z289,(R Z6464 u88 88),Z289,Z289⟩,⟨(R u93 Z1299 93),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R u93 Z1299 93),(R u93 Z1299 93)⟩,Z2472,Z3878⟩,⟨⟨(R u14 Z478 14),(R Z6794 u88 88),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u29 Z1507 29),(R Z7572 u88 88),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u49 Z2682 49),Z5236⟩,⟨⟨(R (R (R Z746 u13 13) u16 16) u47 47),Z6956,(R (R (R Z746 u13 13) u16 16) u47 47),(R (R (R Z746 u13 13) u16 16) u47 47)⟩,⟨Z1953,(R Z7731 u64 64),Z1953,Z1953⟩,(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R Z5577 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6154,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1083 93),(R (R Z7293 u16 16) u80 80),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R (R Z2289 u100 100) u124 124),Z3555⟩,⟨⟨Z331,Z6594,Z331,Z331⟩,⟨Z1353,(R (R Z7462 u16 16) u80 80),Z1353,Z1353⟩,(R u113 Z2512 113),Z4784⟩,⟨⟨Z519,(R Z6817 u64 64),Z519,Z519⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z7613 u44 44),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R Z2782 u120 120),Z5331⟩,⟨⟨Z921,(R (R Z7068 u16 16) u80 80),Z921,Z921⟩,⟨Z2030,(R Z7793 u64 64),Z2030,Z2030⟩,Z3198,(R (R (R (R Z5659 u27 27) u56 56) u91 91) u120 120)⟩⟩,⟨⟨⟨Z173,(R (R Z6308 u16 16) u80 80),Z173,Z173⟩,⟨Z1148,Z7372,Z1148,Z1148⟩,(R u109 Z2323 109),Z3682⟩,⟨⟨Z363,Z6731,Z363,Z363⟩,⟨Z1453,(R (R (R Z7478 u16 16) u64 64) u80 80),Z1453,Z1453⟩,(R u113 Z2555 113),(R (R Z4847 u27 27) u91 91)⟩,⟨⟨Z565,Z6858,Z565,Z565⟩,⟨(R u34 (R Z1737 u33 33) 34),(R Z7661 u88 88),(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,(R u113 Z2927 113),(R (R Z5413 u56 56) u120 120)⟩,⟨⟨Z968,(R Z7100 u44 44),Z968,Z968⟩,⟨Z2083,(R Z7818 u44 44),Z2083,Z2083⟩,Z3318,(R (R Z5798 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z6000,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1000,(R (R Z7173 u16 16) u80 80),Z1000,Z1000⟩,(R Z2184 u98 98),Z3432⟩,⟨⟨Z247,Z6366,Z247,Z247⟩,⟨Z1209,(R (R Z7418 u16 16) u80 80),Z1209,Z1209⟩,(R u109 Z2363 109),Z3813⟩,⟨⟨(R u65 Z441 65),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1494 93),(R Z7521 u64 64),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2616 113),(R (R Z5000 u27 27) u91 91)⟩,⟨⟨(R Z614 u80 80),(R Z6925 u44 44),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1871,(R Z7705 u44 44),Z1871,Z1871⟩,(R Z2993 u124 124),(R (R Z5495 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6050,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1030,Z7239,Z1030,Z1030⟩,Z2231,Z3493⟩,⟨⟨Z296,Z6500,Z296,Z296⟩,⟨Z1322,(R (R Z7438 u16 16) u80 80),Z1322,Z1322⟩,Z2482,Z3882⟩,⟨⟨Z495,Z6801,Z495,Z495⟩,⟨(R u93 Z1527 93),Z7583,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2719 113),(R (R (R (R Z5254 u27 27) u56 56) u91 91) u120 120)⟩,⟨⟨Z767,(R Z6971 u88 88),Z767,Z767⟩,⟨Z1966,Z7772,Z1966,Z1966⟩,(R u60 Z3056 60),(R (R Z5591 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6200,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1107,(R (R Z7299 u16 16) u80 80),Z1107,Z1107⟩,(R (R Z2294 u100 100) u124 124),Z3614⟩,⟨⟨Z343,Z6608,Z343,Z343⟩,⟨Z1357,(R (R Z7466 u16 16) u80 80),Z1357,Z1357⟩,(R u49 (R u34 Z2525 34) 49),(R (R Z4795 u56 56) u120 120)⟩,⟨⟨Z542,(R (R Z6828 u64 64) u88 88),Z542,Z542⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z7626 u64 64),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,(R Z2786 u120 120),Z5350⟩,⟨⟨Z929,(R (R Z7074 u16 16) u80 80),Z929,Z929⟩,⟨(R u39 (R u36 Z2037 36) 39),(R Z7799 u44 44),(R u39 (R u36 Z2037 36) 39),(R u39 (R u36 Z2037 36) 39)⟩,Z3208,(R (R Z5678 u27 27) u91 91)⟩⟩,⟨⟨⟨Z181,(R (R Z6320 u16 16) u80 80),Z181,Z181⟩,⟨Z1167,(R (R Z7398 u16 16) u80 80),Z1167,Z1167⟩,(R u109 Z2328 109),Z3706⟩,⟨⟨Z372,Z6742,Z372,Z372⟩,⟨(R (R Z1463 u91 91) u124 124),(R (R (R Z7485 u16 16) u64 64) u80 80),(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,(R u49 Z2577 49),Z4887⟩,⟨⟨Z579,(R Z6862 u64 64),Z579,Z579⟩,⟨Z1811,(R Z7665 u88 88),Z1811,Z1811⟩,(R u113 Z2939 113),(R (R Z5431 u27 27) u91 91)⟩,⟨⟨(R (R Z983 u81 81) u91 91),(R (R Z7111 u44 44) u88 88),(R (R Z983 u81 81) u91 91),(R (R Z983 u81 81) u91 91)⟩,⟨(R u109 Z2115 109),(R Z7823 u44 44),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3325,(R (R Z5858 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z6008,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1004,(R (R (R Z7195 u16 16) u44 44) u80 80),Z1004,Z1004⟩,(R Z2188 u98 98),Z3452⟩,⟨⟨(R u14 Z264 14),(R Z6402 u88 88),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1222,(R (R (R Z7425 u16 16) u80 80) u88 88),Z1222,Z1222⟩,Z2435,Z3859⟩,⟨⟨Z455,(R (R (R Z6786 u16 16) u44 44) u80 80),Z455,Z455⟩,⟨(R u93 Z1498 93),(R Z7546 u44 44),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u60 (R u36 Z2648 36) 60),Z5194⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z6938 u16 16) u80 80),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u109 Z1906 109),Z7709,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2997,(R (R Z5521 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z6122 u88 88),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1037 u88 88),Z7257,(R Z1037 u88 88),(R Z1037 u88 88)⟩,Z2238,Z3500⟩,⟨⟨Z300,Z6570,Z300,Z300⟩,⟨Z1335,(R (R Z7453 u16 16) u80 80),Z1335,Z1335⟩,(R Z2486 u80 80),Z4734⟩,⟨⟨Z505,(R Z6805 u64 64),Z505,Z505⟩,⟨(R u93 Z1533 93),(R Z7605 u44 44),(R u93 Z1533 93),(R u93 Z1533 93)⟩,Z2754,(R (R Z5281 u56 56) u120 120)⟩,⟨⟨(R Z773 u80 80),Z6987,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1975 u98 98),(R Z7776 u44 44),(R Z1975 u98 98),(R Z1975 u98 98)⟩,(R u109 (R u93 Z3141 93) 109),Z5602⟩⟩,⟨⟨⟨(R u36 Z150 36),Z6264,(R u36 Z150 36),(R u36 Z150 36)⟩,⟨Z1131,(R (R (R Z7306 u16 16) u64 64) u80 80),Z1131,Z1131⟩,(R u109 Z2315 109),Z3619⟩,⟨⟨(R Z350 u103 103),Z6620,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1425,(R (R (R Z7470 u16 16) u44 44) u80 80),Z1425,Z1425⟩,(R u49 Z2529 49),Z4817⟩,⟨⟨Z551,Z6848,Z551,Z551⟩,⟨Z1639,(R (R Z7636 u44 44) u88 88),Z1639,Z1639⟩,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R (R Z5359 u27 27) u56 56) u91 91) u120 120)⟩,⟨⟨(R Z933 u81 81),(R (R Z7079 u16 16) u80 80),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z2045,Z7806,Z2045,Z2045⟩,(R u63 (R (R Z3237 u47 47) u61 61) 63),(R (R (R (R Z5698 u27 27) u56 56) u91 91) u120 120)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z6328 u16 16) u80 80),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1191,(R (R Z7403 u16 16) u80 80),Z1191,Z1191⟩,(R u45 (R u14 Z2333 14) 45),Z3741⟩,⟨⟨Z383,Z6750,Z383,Z383⟩,⟨(R u29 Z1473 29),(R Z7489 u88 88),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u49 Z2587 49),(R (R Z4933 u56 56) u120 120)⟩,⟨⟨Z593,(R Z6867 u44 44),Z593,Z593⟩,⟨(R (R Z1815 u97 97) u100 100),(R (R Z7670 u44 44) u88 88),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,Z2952,(R (R Z5439 u56 56) u120 120)⟩,⟨⟨(R (R Z988 u81 81) u91 91),(R Z7127 u64 64),(R (R Z988 u81 81) u91 91),(R (R Z988 u81 81) u91 91)⟩,⟨(R Z2133 u97 97),(R (R Z7832 u44 44) u64 64),(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z3335,Z5962⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5980,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z993,Z7148,Z993,Z993⟩,Z2165,Z3357⟩,⟨⟨(R u65 Z221 65),(R (R Z6340 u16 16) u80 80),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1197 u88 88),(R (R (R Z7410 u16 16) u64 64) u80 80),(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u45 (R u14 Z2338 14) 45),Z3762⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z6760,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u93 Z1487 93),Z7499,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2603 113),(R (R Z4962 u56 56) u120 120)⟩,⟨⟨Z601,Z6874,Z601,Z601⟩,⟨(R u36 Z1824 36),(R (R Z7681 u64 64) u88 88),(R u36 Z1824 36),(R u36 Z1824 36)⟩,Z2965,(R (R Z5452 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6020,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1017,Z7210,Z1017,Z1017⟩,Z2219,Z3462⟩,⟨⟨Z283,Z6426,Z283,Z283⟩,⟨(R (R Z1278 u17 17) u27 27),(R (R (R Z7430 u16 16) u80 80) u88 88),(R (R Z1278 u17 17) u27 27),(R (R Z1278 u17 17) u27 27)⟩,Z2466,Z3874⟩,⟨⟨(R u14 Z472 14),(R (R Z6791 u16 16) u80 80),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u29 Z1504 29),(R Z7567 u88 88),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R Z5223 u27 27) u91 91)⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R Z6944 u16 16) u80 80),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u34 Z1937 34),(R Z7715 u44 44),(R u34 Z1937 34),(R u34 Z1937 34)⟩,(R u63 Z3011 63),(R (R Z5555 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z6144 u44 44),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1076 93),Z7270,(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z2272,Z3545⟩,⟨⟨(R u39 Z320 39),Z6580,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1347,(R (R Z7459 u16 16) u80 80),Z1347,Z1347⟩,(R u113 Z2507 113),Z4744⟩,⟨⟨(R Z510 u78 78),Z6812,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z7610,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,Z2778,Z5318⟩,⟨⟨(R Z907 u17 17),Z7010,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R u39 Z1993 39),Z7785,(R u39 Z1993 39),(R u39 Z1993 39)⟩,(R (R Z3182 u61 61) u64 64),(R (R Z5639 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R Z1145 u88 88),Z7362,(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u109 Z2320 109),Z3641⟩,⟨⟨Z356,Z6656,Z356,Z356⟩,⟨(R u60 Z1433 60),(R (R Z7475 u16 16) u80 80),(R u60 Z1433 60),(R u60 Z1433 60)⟩,(R u113 Z2550 113),Z4836⟩,⟨⟨(R Z562 u91 91),(R Z6855 u64 64),(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z7653 u44 44) u88 88),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R u49 Z2895 49),Z5401⟩,⟨⟨(R Z959 u17 17),Z7091,(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R (R Z2080 u103 103) u120 120),(R Z7814 u64 64),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R Z5739 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z5994,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z997,Z7167,Z997,Z997⟩,Z2175,Z3417⟩,⟨⟨(R u65 Z233 65),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1203,(R (R Z7415 u16 16) u80 80),Z1203,Z1203⟩,(R u109 Z2358 109),Z3774⟩,⟨⟨(R u1 Z420 1),Z6774,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1491 93),(R (R Z7511 u64 64) u88 88),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2613 113),(R (R Z4993 u27 27) u91 91)⟩,⟨⟨Z611,(R (R Z6886 u16 16) u80 80),Z611,Z611⟩,⟨(R u36 (R u34 Z1831 34) 36),(R Z7698 u44 44),(R u36 (R u34 Z1831 34) 36),(R u36 (R u34 Z1831 34) 36)⟩,Z2990,(R (R Z5477 u56 56) u120 120)⟩⟩,⟨⟨⟨Z88,Z6030,Z88,Z88⟩,⟨Z1024,(R (R Z7231 u44 44) u88 88),Z1024,Z1024⟩,Z2224,Z3488⟩,⟨⟨Z292,(R (R Z6468 u44 44) u88 88),Z292,Z292⟩,⟨(R (R Z1304 u81 81) u91 91),(R (R Z7435 u16 16) u80 80),(R (R Z1304 u81 81) u91 91),(R (R Z1304 u81 81) u91 91)⟩,Z2473,Z3879⟩,⟨⟨Z483,Z6797,Z483,Z483⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z7577 u64 64) u88 88),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,(R u113 Z2708 113),(R (R Z5243 u56 56) u120 120)⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),(R Z6958 u64 64),(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨Z1954,(R Z7769 u44 44),Z1954,Z1954⟩,(R (R Z3049 u91 91) u124 124),(R (R Z5582 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6156,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1091 u81 81),(R (R (R Z7295 u16 16) u80 80) u88 88),(R Z1091 u81 81),(R Z1091 u81 81)⟩,(R Z2291 u124 124),Z3566⟩,⟨⟨Z332,(R Z6600 u64 64),Z332,Z332⟩,⟨Z1354,(R (R Z7463 u16 16) u80 80),Z1354,Z1354⟩,(R u113 Z2515 113),Z4785⟩,⟨⟨(R Z533 u27 27),(R Z6821 u88 88),(R Z533 u27 27),(R Z533 u27 27)⟩,⟨(R u93 Z1581 93),(R Z7614 u44 44),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R Z2783 u120 120),(R (R Z5336 u56 56) u120 120)⟩,⟨⟨Z923,(R (R Z7069 u16 16) u80 80),Z923,Z923⟩,⟨(R u39 (R u36 Z2031 36) 39),(R Z7795 u64 64),(R u39 (R u36 Z2031 36) 39),(R u39 (R u36 Z2031 36) 39)⟩,Z3199,(R (R Z5661 u27 27) u91 91)⟩⟩,⟨⟨⟨Z175,(R (R Z6314 u16 16) u80 80),Z175,Z175⟩,⟨Z1154,Z7374,Z1154,Z1154⟩,(R u109 Z2324 109),Z3684⟩,⟨⟨Z365,(R (R Z6733 u16 16) u80 80),Z365,Z365⟩,⟨Z1456,(R (R Z7480 u16 16) u80 80),Z1456,Z1456⟩,(R u113 Z2557 113),(R (R Z4855 u56 56) u120 120)⟩,⟨⟨Z567,Z6859,Z567,Z567⟩,⟨Z1765,(R Z7662 u88 88),Z1765,Z1765⟩,(R u113 Z2928 113),Z5418⟩,⟨⟨Z969,Z7101,Z969,Z969⟩,⟨(R u45 Z2084 45),(R Z7820 u44 44),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3319,(R (R Z5812 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z6002 u44 44),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1001,Z7183,Z1001,Z1001⟩,Z2185,Z3433⟩,⟨⟨(R u14 Z255 14),Z6368,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1213,(R (R Z7419 u16 16) u80 80),Z1213,Z1213⟩,(R u109 Z2409 109),Z3823⟩,⟨⟨(R u65 Z446 65),(R (R Z6782 u16 16) u80 80),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1495 93),(R Z7532 u44 44),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2617 113),(R (R Z5025 u56 56) u120 120)⟩,⟨⟨Z615,(R (R Z6932 u16 16) u80 80),Z615,Z615⟩,⟨(R u45 (R u39 Z1873 39) 45),Z7706,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R Z2994 u124 124),(R (R Z5504 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6072,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1031,Z7240,Z1031,Z1031⟩,Z2235,Z3495⟩,⟨⟨(R Z297 u78 78),Z6504,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1323,(R (R Z7439 u16 16) u80 80),Z1323,Z1323⟩,(R Z2483 u80 80),Z3884⟩,⟨⟨Z499,Z6802,Z499,Z499⟩,⟨(R u93 Z1528 93),(R Z7587 u64 64),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2726 113),(R (R Z5256 u27 27) u91 91)⟩,⟨⟨Z768,(R (R Z6975 u44 44) u88 88),Z768,Z768⟩,⟨(R Z1971 u98 98),Z7773,(R Z1971 u98 98),(R Z1971 u98 98)⟩,(R u60 Z3061 60),(R (R Z5592 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6204,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1108,(R (R (R Z7300 u16 16) u44 44) u80 80),Z1108,Z1108⟩,(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),Z3615⟩,⟨⟨Z347,Z6612,Z347,Z347⟩,⟨Z1358,(R (R (R Z7467 u16 16) u64 64) u80 80),Z1358,Z1358⟩,(R u49 Z2526 49),Z4799⟩,⟨⟨Z543,Z6830,Z543,Z543⟩,⟨Z1606,Z7627,Z1606,Z1606⟩,Z2787,(R (R Z5352 u27 27) u91 91)⟩,⟨⟨(R Z930 u81 81),(R (R (R Z7075 u16 16) u44 44) u80 80),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u39 Z2039 39),(R Z7800 u44 44),(R u39 Z2039 39),(R u39 Z2039 39)⟩,Z3209,(R (R (R (R Z5689 u27 27) u56 56) u91 91) u120 120)⟩⟩,⟨⟨⟨Z184,(R (R (R Z6322 u16 16) u44 44) u80 80),Z184,Z184⟩,⟨Z1186,(R (R (R Z7399 u16 16) u80 80) u88 88),Z1186,Z1186⟩,(R u45 Z2330 45),Z3708⟩,⟨⟨(R Z375 u16 16),Z6743,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R (R Z1464 u91 91) u124 124),(R (R Z7486 u16 16) u80 80),(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,(R u49 Z2578 49),(R (R Z4890 u56 56) u120 120)⟩,⟨⟨(R Z586 u16 16),(R Z6863 u44 44),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R (R Z1812 u97 97) u100 100) u103 103),(R (R Z7667 u44 44) u88 88),(R (R (R Z1812 u97 97) u100 100) u103 103),(R (R (R Z1812 u97 97) u100 100) u103 103)⟩,Z2942,Z5432⟩,⟨⟨(R (R Z984 u81 81) u91 91),(R (R Z7117 u64 64) u88 88),(R (R Z984 u81 81) u91 91),(R (R Z984 u81 81) u91 91)⟩,⟨(R u109 Z2116 109),(R Z7824 u44 44),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3327,Z5954⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z6012,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1005,(R (R Z7197 u16 16) u80 80),Z1005,Z1005⟩,Z2189,Z3454⟩,⟨⟨(R u14 Z267 14),Z6414,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R Z1223 u56 56),(R (R (R Z7426 u16 16) u80 80) u88 88),(R Z1223 u56 56),(R Z1223 u56 56)⟩,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3861⟩,⟨⟨Z459,(R (R Z6787 u16 16) u80 80),Z459,Z459⟩,⟨(R u93 Z1499 93),(R Z7547 u44 44),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R (R (R Z2675 u100 100) u120 120) u124 124),Z5201⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z6939 u16 16) u44 44) u80 80),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u109 Z1917 109),Z7710,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R Z2998 u124 124),(R (R Z5526 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z6124 u88 88),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1038 u88 88),(R Z7258 u44 44),(R Z1038 u88 88),(R Z1038 u88 88)⟩,Z2239,Z3501⟩,⟨⟨(R u39 Z309 39),Z6572,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1336,(R (R (R Z7454 u16 16) u44 44) u80 80),Z1336,Z1336⟩,(R Z2487 u80 80),Z4735⟩,⟨⟨(R Z506 u78 78),(R Z6806 u88 88),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u93 Z1535 93),Z7606,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R Z2757 u56 56),(R (R Z5294 u56 56) u120 120)⟩,⟨⟨(R Z774 u80 80),Z7001,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1976 u98 98),(R Z7777 u44 44),(R Z1976 u98 98),(R Z1976 u98 98)⟩,(R u109 (R u93 Z3150 93) 109),(R (R Z5604 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u36 Z154 36),Z6272,(R u36 Z154 36),(R u36 Z154 36)⟩,⟨Z1140,Z7323,Z1140,Z1140⟩,(R u109 Z2316 109),Z3620⟩,⟨⟨(R Z351 u103 103),Z6624,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u60 Z1426 60),(R (R (R Z7471 u16 16) u44 44) u80 80),(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u49 (R u34 Z2530 34) 49),(R (R Z4822 u56 56) u120 120)⟩,⟨⟨Z556,(R Z6849 u44 44),Z556,Z556⟩,⟨Z1645,(R Z7637 u88 88),Z1645,Z1645⟩,(R (R Z2835 u120 120) u127 127),(R (R Z5369 u56 56) u120 120)⟩,⟨⟨(R Z934 u81 81),(R (R Z7080 u16 16) u80 80),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u36 Z2048 36),Z7808,(R u36 Z2048 36),(R u36 Z2048 36)⟩,Z3306,(R (R (R (R Z5703 u27 27) u56 56) u91 91) u120 120)⟩⟩,⟨⟨⟨(R Z191 u100 100),(R (R Z6330 u16 16) u80 80),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1193,(R (R (R Z7404 u16 16) u44 44) u80 80),Z1193,Z1193⟩,(R u45 Z2334 45),Z3756⟩,⟨⟨Z386,Z6751,Z386,Z386⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z7490,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u49 Z2588 49),(R (R Z4940 u27 27) u91 91)⟩,⟨⟨Z594,(R (R Z6868 u44 44) u64 64),Z594,Z594⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z7671 u44 44) u88 88),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u60 Z2958 60),Z5441⟩,⟨⟨Z989,Z7137,Z989,Z989⟩,⟨Z2136,(R Z7845 u64 64),Z2136,Z2136⟩,Z3337,(R (R Z5970 u16 16) u80 80)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21362 ok21362)
