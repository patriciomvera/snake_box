import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s34454 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539277) (lf 57349) (lf 57349)) (node (lf 88255274414891845003001860) (lf 1008922877850550356) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125907840344261) (lf 7822239241346715402292) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449927719) (lf 129751768203276) (lf 7449927719) (lf 7449927719))) (node (node (lf 1677795333) (lf 3473789) (lf 1677795333) (lf 1677795333)) (node (lf 130304007577765) (lf 9371765728147973521432) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724082885) (lf 8265105227498765598796) (lf 114912724082885) (lf 114912724082885)) (node (lf 1144045712696983726) (lf 1062939679260966944) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14161207443) (lf 1008892084880695324) (lf 14161207443) (lf 14161207443)) (node (lf 103916265447589) (lf 1144000075715313692) (lf 103916265447589) (lf 103916265447589)) (node (lf 12618104422856248672326) (lf 138004682637422) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1153056760913526968) (lf 1153022670682914852) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 31338296188951) (lf 1008905283517022260) (lf 31338296188951) (lf 31338296188951)) (node (lf 516123) (lf 6715425585324827770924) (lf 516123) (lf 516123)) (node (lf 17114587351) (lf 792724803009429512) (lf 17114587351) (lf 17114587351)) (node (lf 3440925) (lf 140753864360052) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597579) (lf 3391835) (lf 1597579) (lf 1597579)) (node (lf 88859811120685952419553314) (lf 6641530511643681980440) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 5839052807) (lf 9371864822732938641460) (lf 5839052807) (lf 5839052807)) (node (lf 7047274537) (lf 1153022669206519822) (lf 7047274537) (lf 7047274537))) (node (node (lf 9597722763) (lf 89620398538776) (lf 9597722763) (lf 9597722763)) (node (lf 11142328842320922066958) (lf 8265105198911463276568) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8707800064226900869260) (lf 1130533257969762312) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16577880243) (lf 129754184122400) (lf 16577880243) (lf 16577880243))) (node (node (lf 86321931657363) (lf 112163272884264) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339772698647) (lf 819749693805658152) (lf 31339772698647) (lf 31339772698647)) (node (lf 778333) (lf 1130531063107223622) (lf 778333) (lf 778333)) (node (lf 1720444884563640382) (lf 1071953479478394918) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 84122707067016) (lf 1008913531129298998) (lf 84122707067016) (lf 84122707067016)) (node (lf 4362575925) (lf 954857684640202796) (lf 4362575925) (lf 4362575925)) (node (lf 140752589668560) (lf 1153022668803866632) (lf 140752589668560) (lf 140752589668560)) (node (lf 3162411) (lf 17181376568) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10000343173) (lf 3260771) (lf 10000343173) (lf 10000343173)) (node (lf 31338833158153) (lf 1008889885857480728) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912455614661) (lf 7822338321638029361206) (lf 114912455614661) (lf 114912455614661)) (node (lf 1941613) (lf 792724803814735892) (lf 1941613) (lf 1941613))) (node (node (lf 95118293049477) (lf 1008889885857701912) (lf 95118293049477) (lf 95118293049477)) (node (lf 8781505959783715618958) (lf 774704902110019612) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15034097864) (lf 1130512368188047382) (lf 15034097864) (lf 15034097864)) (node (lf 1103514964915290292) (lf 1703968) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 6641530511650192507012) (lf 954870334929666092) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135801968418967) (lf 1144013269854748712) (lf 135801968418967) (lf 135801968418967)) (node (lf 2056415) (lf 2097403) (lf 2056415) (lf 2056415)) (node (lf 3162371) (lf 1153049059096592422) (lf 3162371) (lf 3162371))) (node (node (lf 120958896808084) (lf 117653516058659) (lf 120958896808084) (lf 120958896808084)) (node (lf 4362592303) (lf 9371954890327439704108) (lf 4362592303) (lf 4362592303)) (node (lf 1990851) (lf 8707908112678497615880) (lf 1990851) (lf 1990851)) (node (lf 3424567) (lf 8707908145663846449220) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2617434119) (lf 3539313) (lf 2617434119) (lf 2617434119)) (node (lf 15772016811) (lf 7527055291976643887128) (lf 15772016811) (lf 15772016811)) (node (lf 1663051) (lf 1008918473160097856) (lf 1663051) (lf 1663051)) (node (lf 130307430383788) (lf 891795194289324054) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 95667109314694) (lf 878301993364799516) (lf 95667109314694) (lf 95667109314694)) (node (lf 8929043885775664726162) (lf 7527082315773431414812) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12544308438262509879316) (lf 1130504672546062372) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577781975) (lf 792724804888477732) (lf 16577781975) (lf 16577781975))) (node (node (lf 12282175639) (lf 819754099167117364) (lf 12282175639) (lf 12282175639)) (node (lf 35737953542185) (lf 1144024264971190312) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101305045) (lf 81372987424776) (lf 15101305045) (lf 15101305045)) (node (lf 3293449) (lf 127557308907624) (lf 3293449) (lf 3293449))) (node (node (lf 4362346521) (lf 954875276826345539) (lf 4362346521) (lf 4362346521)) (node (lf 1441187618913452064) (lf 1008901980485582894) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 16443580645) (lf 91268860657676) (lf 16443580645) (lf 16443580645)) (node (lf 3178821) (lf 140753327751276) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490127) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905692565637) (lf 1008923970718318627) (lf 125905692565637) (lf 125905692565637)) (node (lf 125908377247941) (lf 900818886352961588) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040927463) (lf 1153049057351761932) (lf 16040927463) (lf 16040927463))) (node (node (lf 4899282953) (lf 3383707) (lf 4899282953) (lf 4899282953)) (node (lf 130303739076749) (lf 963853888912883736) (lf 130303739076749) (lf 130303739076749)) (node (lf 112713566560397) (lf 9371909876321398472788) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449976937) (lf 828753594659684384) (lf 7449976937) (lf 7449976937))) (node (node (lf 15944596496403) (lf 1144003926019784732) (lf 15944596496403) (lf 15944596496403)) (node (lf 134702591025317) (lf 9371846795140289593372) (lf 134702591025317) (lf 134702591025317)) (node (lf 12618104422856248573974) (lf 1130533261190987832) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 140753864818872) (lf 127554355527716) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 31337759285257) (lf 1144013269854871604) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564861) (lf 7822230229749414133804) (lf 1564861) (lf 1564861)) (node (lf 193520556818524) (lf 8560036922513145774088) (lf 193520556818524) (lf 193520556818524)) (node (lf 3178789) (lf 936857586492817464) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1089541) (lf 3539291) (lf 1089541) (lf 1089541)) (node (lf 127005875364007) (lf 7526974227183351070744) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023044231) (lf 9371909858729212428340) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638241481) (lf 127552879132686) (lf 15638241481) (lf 15638241481))) (node (node (lf 13624270987) (lf 810737553325326360) (lf 13624270987) (lf 13624270987)) (node (lf 97318524477583) (lf 810733698323644444) (lf 97318524477583) (lf 97318524477583)) (node (lf 7449698375) (lf 138000521592844) (lf 7449698375) (lf 7449698375)) (node (lf 7852679253) (lf 17181311008) (lf 7852679253) (lf 7852679253))) (node (node (lf 117108525670547) (lf 123156241842216) (lf 117108525670547) (lf 117108525670547)) (node (lf 93694038668630720082395158) (lf 1008900880973791272) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 778323) (lf 140754334302278) (lf 778323) (lf 778323)) (node (lf 141304358953199) (lf 101166210285606) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 101165338624136) (lf 109955995140131) (lf 101165338624136) (lf 101165338624136)) (node (lf 4094074925) (lf 7527172396562072010796) (lf 4094074925) (lf 4094074925)) (node (lf 1892581) (lf 8781541966586139164680) (lf 1892581) (lf 1892581)) (node (lf 3391789) (lf 108864805060676) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11074117765) (lf 3211625) (lf 11074117765) (lf 11074117765)) (node (lf 10920724715757726105608) (lf 6715389545532692463640) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 114912455614601) (lf 8265096208204882935862) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315693613) (lf 7305739396888977145876) (lf 7315693613) (lf 7315693613))) (node (node (lf 774704907278172292) (lf 1143997876692082712) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11879694508) (lf 7895981168451274506268) (lf 11879694508) (lf 11879694508)) (node (lf 5839151123) (lf 137999849668640) (lf 5839151123) (lf 5839151123)) (node (lf 65427854778423) (lf 134154378182688) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 7822230220957683957892) (lf 1008900880973979692) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076653869361651925158) (lf 963870381587218472) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1126021967398977738) (lf 140753326931995) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 3227907) (lf 12349472824) (lf 3227907) (lf 3227907))) (node (node (lf 14966513807) (lf 123156241842240) (lf 14966513807) (lf 14966513807)) (node (lf 8523341871) (lf 7896017207143898185774) (lf 8523341871) (lf 8523341871)) (node (lf 1876069) (lf 8781289767206029213708) (lf 1876069) (lf 1876069)) (node (lf 3359035) (lf 127556637229126) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10134560903) (lf 3162487) (lf 10134560903) (lf 10134560903)) (node (lf 59926403964965) (lf 6715425574329711493144) (lf 59926403964965) (lf 59926403964965)) (node (lf 15772262603) (lf 1144030862041055296) (lf 15772262603) (lf 15772262603)) (node (lf 8523735143) (lf 11812388886) (lf 8523735143) (lf 8523735143))) (node (node (lf 2214699017) (lf 107212853215260) (lf 2214699017) (lf 2214699017)) (node (lf 31339638464533) (lf 819740898383806492) (lf 31339638464533) (lf 31339638464533)) (node (lf 134705007206597) (lf 138000521805862) (lf 134705007206597) (lf 134705007206597)) (node (lf 9372058511608756486326) (lf 91270471270436) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 118209782161559) (lf 98960543318068) (lf 118209782161559) (lf 118209782161559)) (node (lf 11511056563710617616424) (lf 963886874261880872) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 14832803997) (lf 96766150311944) (lf 14832803997) (lf 14832803997)) (node (lf 3375377) (lf 15570698344) (lf 3375377) (lf 3375377))) (node (node (lf 1335331) (lf 1008918473160097827) (lf 1335331) (lf 1335331)) (node (lf 614467) (lf 9371846805035894243374) (lf 614467) (lf 614467)) (node (lf 15906676933) (lf 1044931879969292300) (lf 15906676933) (lf 15906676933)) (node (lf 3342661) (lf 17181769832) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335429) (lf 3424597) (lf 1335429) (lf 1335429)) (node (lf 1026919682161262724) (lf 1144031961552699459) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7822338331541218279556) (lf 1008905279020466228) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577847527) (lf 96766552965134) (lf 16577847527) (lf 16577847527))) (node (node (lf 83572078723204) (lf 3506559) (lf 83572078723204) (lf 83572078723204)) (node (lf 8707655931444491223180) (lf 8265042148516679974936) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306960662733) (lf 1130484879457419272) (lf 130306960662733) (lf 130306960662733)) (node (lf 24696963176) (lf 1071947978161569824) (lf 24696963176) (lf 24696963176))) (node (node (lf 29139004497941) (lf 95668450738216) (lf 29139004497941) (lf 29139004497941)) (node (lf 6936804533563976614036) (lf 7896161312436369653788) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116164759) (lf 1130512371275055172) (lf 135804116164759) (lf 135804116164759)) (node (lf 7852630109) (lf 1153049058962374692) (lf 7852630109) (lf 7852630109))) (node (node (lf 10330428900450345598996) (lf 918834384642531382) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1564851) (lf 819749694476828716) (lf 1564851) (lf 1564851)) (node (lf 193520556818464) (lf 11812274184) (lf 193520556818464) (lf 193520556818464)) (node (lf 3309861) (lf 13960151096) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630585349) (lf 3440993) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981061849222) (lf 774702701744554008) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8486466154191170060422) (lf 954863182198341686) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315742763) (lf 747678904554356756) (lf 7315742763) (lf 7315742763))) (node (node (lf 1946263557) (lf 107212584779800) (lf 1946263557) (lf 1946263557)) (node (lf 131403519221903) (lf 918820090991149084) (lf 131403519221903) (lf 131403519221903)) (node (lf 1504262753647902734) (lf 16845488142) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 7852433461) (lf 1071957873766367264) (lf 7852433461) (lf 7852433461))) (node (node (lf 117108525703317) (lf 139651063988264) (lf 117108525703317) (lf 117108525703317)) (node (lf 93696104730989123407757334) (lf 1008901980485435432) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 614427) (lf 17181573147) (lf 614427) (lf 614427)) (node (lf 141304358887615) (lf 108862791794726) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 18143888187405) (lf 112155286831139) (lf 18143888187405) (lf 18143888187405)) (node (lf 499757) (lf 7896125292435443646508) (lf 499757) (lf 499757)) (node (lf 1876131) (lf 1098992667415445512) (lf 1876131) (lf 1876131)) (node (lf 3359023) (lf 1044949475913433156) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221798021) (lf 3457387) (lf 13221798021) (lf 13221798021)) (node (lf 3154485291) (lf 7822194189957278826520) (lf 3154485291) (lf 3154485291)) (node (lf 128106595131529) (lf 9371954895824997842998) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315693645) (lf 108861583835156) (lf 7315693645) (lf 7315693645))) (node (node (lf 7527046286980775231620) (lf 774708756574732316) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3691421747) (lf 6715398554930970476572) (lf 3691421747) (lf 3691421747)) (node (lf 16309215443) (lf 16846028832) (lf 16309215443) (lf 16309215443)) (node (lf 13798700558169410289718) (lf 15972810784) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 47832447000599) (lf 1144021519279570988) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653868811560468630) (lf 116553870213160) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794717) (lf 140754334695542) (lf 794717) (lf 794717)) (node (lf 3350935) (lf 140749837828152) (lf 3350935) (lf 3350935))) (node (node (lf 14899724430) (lf 139646432993344) (lf 14899724430) (lf 14899724430)) (node (lf 1564847) (lf 7822239238048180518958) (lf 1564847) (lf 1564847)) (node (lf 7047258149) (lf 114358604791820) (lf 7047258149) (lf 7047258149)) (node (lf 3350935) (lf 135253218738246) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208351879) (lf 3342711) (lf 11208351879) (lf 11208351879)) (node (lf 11068532865973856059428) (lf 7896017195049270280216) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1679437) (lf 8265060189303468556360) (lf 1679437) (lf 1679437)) (node (lf 8523735087) (lf 108861718052886) (lf 8523735087) (lf 8523735087))) (node (node (lf 149535728975880) (lf 918820090991370268) (lf 149535728975880) (lf 149535728975880)) (node (lf 93089501971846011145191444) (lf 7896026204447548293148) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1098999269653364932) (lf 138001058758712) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17249001705) (lf 11812503588) (lf 17249001705) (lf 17249001705))) (node (node (lf 14429642887) (lf 954862082686615587) (lf 14429642887) (lf 14429642887)) (node (lf 12416639129) (lf 1144031961552699432) (lf 12416639129) (lf 12416639129)) (node (lf 794719) (lf 1098953083653980168) (lf 794719) (lf 794719)) (node (lf 3522833) (lf 16510222454) (lf 3522833) (lf 3522833))) (node (node (lf 417827) (lf 1144026466477916236) (lf 417827) (lf 417827)) (node (lf 1663171) (lf 8265096203806836424750) (lf 1663171) (lf 1663171)) (node (lf 15369543845) (lf 101164465455116) (lf 15369543845) (lf 15369543845)) (node (lf 3342663) (lf 17181868148) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335431) (lf 3424599) (lf 1335431) (lf 1335431)) (node (lf 30239321546759) (lf 1144037463741677664) (lf 30239321546759) (lf 30239321546759)) (node (lf 1630279) (lf 9371846808334429126708) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 1071934784021987342) (lf 16577781927) (lf 16577781927))) (node (node (lf 109961364447366) (lf 117660831105059) (lf 109961364447366) (lf 109961364447366)) (node (lf 1433647) (lf 8265060162915189489688) (lf 1433647) (lf 1433647)) (node (lf 130305886822541) (lf 1130512367248523272) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986896979) (lf 108863462883360) (lf 7986896979) (lf 7986896979))) (node (node (lf 46732801187861) (lf 100066497314856) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857884217955877012) (lf 9371909845535072895004) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 999917328870719638) (lf 1130534361507938372) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 208914457788476) (lf 114361021808678) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 101715094462613) (lf 963870386754863158) (lf 101715094462613) (lf 101715094462613)) (node (lf 2056371) (lf 8264961094718503436332) (lf 2056371) (lf 2056371)) (node (lf 1153045214564942032) (lf 140749300629512) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3260711) (lf 127555697705016) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483200005) (lf 3539297) (lf 2483200005) (lf 2483200005)) (node (lf 57727112241189) (lf 83567179005976) (lf 57727112241189) (lf 57727112241189)) (node (lf 40136939708425) (lf 7527172402059630149686) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726059) (lf 9932374036) (lf 15906726059) (lf 15906726059))) (node (node (lf 81000834017453136196747268) (lf 918841536568459288) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 7010555477762724118670) (lf 1144000075715117084) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 123709085556937) (lf 1130512368053829652) (lf 123709085556937) (lf 123709085556937)) (node (lf 16443547861) (lf 13288128544) (lf 16443547861) (lf 16443547861))) (node (node (lf 99516339626117) (lf 94568939257900) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015777091751) (lf 918833285130780712) (lf 105015777091751) (lf 105015777091751)) (node (lf 1810635) (lf 16846258284) (lf 1810635) (lf 1810635)) (node (lf 9445881521099197104318) (lf 127554489745446) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 103914386137229) (lf 116553870213155) (lf 103914386137229) (lf 103914386137229)) (node (lf 12684992669) (lf 8265096202707324796972) (lf 12684992669) (lf 12684992669)) (node (lf 1892515) (lf 130851011411976) (lf 1892515) (lf 1892515)) (node (lf 3522863) (lf 130855037943876) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1543577607) (lf 3441009) (lf 1543577607) (lf 1543577607)) (node (lf 11745468587) (lf 6641611576436974796824) (lf 11745468587) (lf 11745468587)) (node (lf 8560226109437932765320) (lf 1008916274136809536) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 130307833233612) (lf 17181081620) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 122887) (lf 810733699330375708) (lf 122887) (lf 122887)) (node (lf 12148170899) (lf 8264925057125391384604) (lf 12148170899) (lf 12148170899)) (node (lf 64327135158341) (lf 138005084799008) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880247) (lf 140753058463776) (lf 16577880247) (lf 16577880247))) (node (node (lf 10268893331) (lf 1144009973803499566) (lf 10268893331) (lf 10268893331)) (node (lf 31339772813337) (lf 918844280247222312) (lf 31339772813337) (lf 31339772813337)) (node (lf 6241820701) (lf 1152999579059339272) (lf 6241820701) (lf 6241820701)) (node (lf 3514795) (lf 140750643134532) (lf 3514795) (lf 3514795))) (node (node (lf 53328528777241) (lf 963880277192015939) (lf 53328528777241) (lf 53328528777241)) (node (lf 1441187619047702584) (lf 900815587818078254) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852564549) (lf 792723703766220812) (lf 7852564549) (lf 7852564549)) (node (lf 3473729) (lf 15839395948) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13356032135) (lf 3375485) (lf 13356032135) (lf 13356032135)) (node (lf 97318390292645) (lf 7379517368183718068248) (lf 97318390292645) (lf 97318390292645)) (node (lf 12249052438445024641036) (lf 9371909869724328706120) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 8523735087) (lf 747687700647411744) (lf 8523735087) (lf 8523735087))) (node (node (lf 10134659219) (lf 954870333855924252) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740181) (lf 918820090991345692) (lf 101716973740181) (lf 101716973740181)) (node (lf 9003002017000365523092) (lf 2056368) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17248985273) (lf 140749300858916) (lf 17248985273) (lf 17248985273))) (node (node (lf 18143619768341) (lf 963869287243235380) (lf 18143619768341) (lf 18143619768341)) (node (lf 499755) (lf 783720897457799212) (lf 499755) (lf 499755)) (node (lf 1040479) (lf 6789140484234552836104) (lf 1040479) (lf 1040479)) (node (lf 3408153) (lf 1071986465498316908) (lf 3408153) (lf 3408153))) (node (node (lf 1466531) (lf 963886874261880899) (lf 1466531) (lf 1466531)) (node (lf 97926681079912863791333380) (lf 9371954891426951331886) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986815079) (lf 1044949472155336716) (lf 7986815079) (lf 7986815079)) (lf 3375437))))) (node (node (node (node (node (lf 155653) (lf 3359055) (lf 155653) (lf 155653)) (node (lf 88255274414894044026257412) (lf 1144030864524427348) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 112713432342661) (lf 7896026217641687826484) (lf 112713432342661) (lf 112713432342661)) (node (lf 7986798663) (lf 134149814779916) (lf 7986798663) (lf 7986798663))) (node (node (lf 4899020805) (lf 3506557) (lf 4899020805) (lf 4899020805)) (node (lf 103915728511117) (lf 900803493190172696) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306155323595) (lf 9371909871923351961676) (lf 130306155323595) (lf 130306155323595)) (node (lf 131407344877742) (lf 1071946878649925664) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14161436819) (lf 1008895937198424092) (lf 14161436819) (lf 14161436819)) (node (lf 103916265447573) (lf 7527172387765978988572) (lf 103916265447573) (lf 103916265447573)) (node (lf 12617996332616565440534) (lf 138005085290612) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 140753999134904) (lf 8707745998485074772004) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 31337759301641) (lf 1008905279020490804) (lf 31337759301641) (lf 31337759301641)) (node (lf 417835) (lf 810742495222071340) (lf 417835) (lf 417835)) (node (lf 1827031) (lf 6789149491433807593480) (lf 1827031) (lf 1827031)) (node (lf 3473693) (lf 7305793459875714990136) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1335443) (lf 3440987) (lf 1335443) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 6715317487938654404632) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6912794631) (lf 8265096207105371308084) (lf 6912794631) (lf 6912794631)) (node (lf 7047028777) (lf 107761669537806) (lf 7047028777) (lf 7047028777))) (node (node (lf 11476770955) (lf 774708756306296856) (lf 11476770955) (lf 11476770955)) (node (lf 11142328850567594852366) (lf 9371909843336049639448) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8707854109071898132620) (lf 1130534357481406472) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16309182643) (lf 130853695766560) (lf 16309182643) (lf 16309182643))) (node (node (lf 99516071190675) (lf 116559171977256) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424767508519) (lf 94562295316520) (lf 65424767508519) (lf 65424767508519)) (node (lf 761939) (lf 1130533262130511942) (lf 761939) (lf 761939)) (node (lf 1720444884563509310) (lf 1107982276497424422) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 101165338640532) (lf 1144014371850010678) (lf 101165338640532) (lf 101165338640532)) (node (lf 4362575917) (lf 963864884029161516) (lf 4362575917) (lf 4362575917)) (node (lf 140752589652176) (lf 107761266884616) (lf 140752589652176) (lf 140752589652176)) (node (lf 3244331) (lf 1153051259327840312) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11074084997) (lf 3309923) (lf 11074084997) (lf 11074084997)) (node (lf 57728185999397) (lf 1143997876691861528) (lf 57728185999397) (lf 57728185999397)) (node (lf 128106595147973) (lf 7896125297933001785398) (lf 128106595147973) (lf 128106595147973)) (node (lf 893035) (lf 828759098391986196) (lf 893035) (lf 893035))) (node (node (lf 112710479093893) (lf 1008913529116033048) (lf 112710479093893) (lf 112710479093893)) (node (lf 8781505959233624260750) (lf 7379472334386467536924) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123159329734856) (lf 10066550806) (lf 123159329734856) (lf 123159329734856)) (node (lf 2023543) (lf 127557308317728) (lf 2023543) (lf 2023543))) (node (node (lf 7822122132367603810436) (lf 963864889196724268) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 105015642742935) (lf 100059853537320) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728715) (lf 1130533264412213352) (lf 1728715) (lf 1728715)) (node (lf 3187075) (lf 1153051258119880742) (lf 3187075) (lf 3187075))) (node (node (lf 120958896808076) (lf 117658683621440) (lf 120958896808076) (lf 120958896808076)) (node (lf 8523358271) (lf 6715425586424339398702) (lf 8523358271) (lf 8523358271)) (node (lf 1990819) (lf 8781695088973470040072) (lf 1990819) (lf 1990819)) (node (lf 3178809) (lf 9003074065242245660740) (lf 3178809) (lf 3178809)))) (node (node (node (lf 4764917767) (lf 3178869) (lf 4764917767) (lf 4764917767)) (node (lf 8633859947400709554314) (lf 7895990173451506008088) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 630859) (lf 1144026463994478656) (lf 630859) (lf 630859)) (node (lf 1957999) (lf 10066591766) (lf 1957999) (lf 1957999))) (node (node (lf 1006739465) (lf 85766202220572) (lf 1006739465) (lf 1006739465)) (node (lf 1482805) (lf 7896017197248293535772) (lf 1482805) (lf 1482805)) (node (lf 134704470319301) (lf 1130512369127571492) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577781943) (lf 6789149506826970382372) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429659287) (lf 878301994975412276) (lf 14429659287) (lf 14429659287)) (node (lf 35737953542169) (lf 963882476215304232) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101305037) (lf 82472499068936) (lf 15101305037) (lf 15101305037)) (node (lf 3326217) (lf 129756332163180) (lf 3326217) (lf 3326217))) (node (node (lf 6509830169) (lf 954875284275494988) (lf 6509830169) (lf 6509830169)) (node (lf 1597507) (lf 1144009971319963694) (lf 1597507) (lf 1597507)) (node (lf 15638241477) (lf 828759097855115276) (lf 15638241477) (lf 15638241477)) (node (lf 3195205) (lf 140753461969006) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1106053) (lf 3539279) (lf 1106053) (lf 1106053)) (node (lf 810742502000967812) (lf 1008923970718318659) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 117111747289221) (lf 918833285130879028) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577798375) (lf 1153051256375050252) (lf 16577798375) (lf 16577798375))) (node (node (lf 79791760605869319544422404) (lf 3408255) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 130304812884109) (lf 1008889885857677336) (lf 130304812884109) (lf 130304812884109)) (node (lf 121510062301381) (lf 9371954912317672259668) (lf 121510062301381) (lf 121510062301381)) (node (lf 202317522370664) (lf 891803990382395424) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 29138736029715) (lf 1144000075715338268) (lf 29138736029715) (lf 29138736029715)) (node (lf 134702591025301) (lf 7896125283639350624284) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038389123694614) (lf 1130534360702631992) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2089211) (lf 129753378816036) (lf 2089211) (lf 2089211))) (node (node (lf 31338296188937) (lf 1144021519816441908) (lf 31338296188937) (lf 31338296188937)) (node (lf 1548467) (lf 7896017206044386557996) (lf 1548467) (lf 1548467)) (node (lf 1585320401457348640) (lf 1153012773199069192) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3195173) (lf 108863999754296) (lf 3195173) (lf 3195173)))) (node (node (node (lf 872488965) (lf 3318163) (lf 872488965) (lf 872488965)) (node (lf 819750800901554310) (lf 7895909108658213191704) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1035945575462789314) (lf 9371954894725486215220) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 128108541542600) (lf 129751902421006) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 909820592747806859) (lf 819744752580083736) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 131403519221927) (lf 819740897712603164) (lf 131403519221927) (lf 131403519221927)) (node (lf 7449665551) (lf 1130512367516958732) (lf 7449665551) (lf 7449665551)) (node (lf 7852679221) (lf 114361557778464) (lf 7852679221) (lf 7852679221))) (node (node (lf 117110136283283) (lf 123158389325864) (lf 117110136283283) (lf 117110136283283)) (node (lf 93696104730989123407855654) (lf 1144008871808172072) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778315) (lf 1703963) (lf 778315) (lf 778315)) (node (lf 141304358953183) (lf 8560118003799113007142) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 237595) (lf 109962102112320) (lf 237595) (lf 237595)) (node (lf 4094074909) (lf 7822320301741961707564) (lf 4094074909) (lf 4094074909)) (node (lf 1925349) (lf 1153030365385375752) (lf 1925349) (lf 1925349)) (node (lf 3440941) (lf 8560181070686570725444) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13221601413) (lf 3309929) (lf 13221601413) (lf 13221601413)) (node (lf 10920940896786378440740) (lf 774702703086764056) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 128106595147913) (lf 9371900852629469298742) (lf 128106595147913) (lf 128106595147913)) (node (lf 893005) (lf 936849887495389204) (lf 893005) (lf 893005))) (node (node (lf 918820095354028164) (lf 1144021517937393688) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1450158) (lf 8264916049926136627228) (lf 1450158) (lf 1450158)) (node (lf 14430150867) (lf 16845766688) (lf 14430150867) (lf 14430150867)) (node (lf 13798732086116386390102) (lf 17181573152) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 7822230220957885309060) (lf 1008913530458210348) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9076653869361651925142) (lf 1008906378532012072) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810525) (lf 140754334613612) (lf 1810525) (lf 1810525)) (node (lf 3293443) (lf 1044936280431722552) (lf 3293443) (lf 3293443))) (node (node (lf 12751913102) (lf 123151745310784) (lf 12751913102) (lf 12751913102)) (node (lf 12819292335) (lf 8264952088618760306734) (lf 12819292335) (lf 12819292335)) (node (lf 7315726437) (lf 936830095748923404) (lf 7315726437) (lf 7315726437)) (node (lf 3391803) (lf 129755660517446) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208302727) (lf 3211639) (lf 11208302727) (lf 11208302727)) (node (lf 59926403964941) (lf 810731500105793560) (lf 59926403964941) (lf 59926403964941)) (node (lf 13758980235) (lf 1008923970718318656) (lf 13758980235) (lf 13758980235)) (node (lf 909415) (lf 1071953478404653078) (lf 909415) (lf 909415))) (node (node (lf 1224996691770441736) (lf 900809546141335580) (lf 1224996691770441736) (lf 1224996691770441736)) (node (lf 64325255864357) (lf 7379517370382741323804) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510330671253) (lf 1130504672680280102) (lf 121510330671253) (lf 121510330671253)) (node (lf 17249001717) (lf 8560036937906308562980) (lf 17249001717) (lf 17249001717))) (node (node (lf 12282159251) (lf 107214463828020) (lf 12282159251) (lf 12282159251)) (node (lf 11511025036863824265240) (lf 1008922871206674472) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14832738461) (lf 828737101985218568) (lf 14832738461) (lf 14832738461)) (node (lf 3408145) (lf 15839133804) (lf 3408145) (lf 3408145))) (node (node (lf 303139) (lf 1008918477656555596) (lf 303139) (lf 303139)) (node (lf 680003) (lf 7896125293534955274286) (lf 680003) (lf 680003)) (node (lf 15906676901) (lf 1062946278478807052) (lf 15906676901) (lf 15906676901)) (node (lf 3162439) (lf 135255768875116) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597573) (lf 3539285) (lf 1597573) (lf 1597573)) (node (lf 8412526040113556504708) (lf 1144031966183538774) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412634141899923931268) (lf 1144013269854847028) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911047) (lf 891790796242812942) (lf 16040911047) (lf 16040911047))) (node (node (lf 900803497552822404) (lf 3539327) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8707709976289488486540) (lf 9371846792941266337816) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121510062301325) (lf 137997836353544) (lf 121510062301325) (lf 121510062301325)) (node (lf 24696946792) (lf 140748628738080) (lf 24696946792) (lf 24696946792))) (node (node (lf 46731190542357) (lf 98966985670696) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857885867424759972) (lf 8265096193911231774748) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804653068487) (lf 13153894427) (lf 135804653068487) (lf 135804653068487)) (node (lf 208914994790492) (lf 1153051257985663012) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 10330428900450345598984) (lf 918841538581725238) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1564843) (lf 7527091331768779194412) (lf 1564843) (lf 1564843)) (node (lf 193520556802080) (lf 1044931879700856840) (lf 193520556802080) (lf 193520556802080)) (node (lf 3326245) (lf 1044949475108126776) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1409392645) (lf 3473761) (lf 1409392645) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 783709901133512728) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035945575395639430) (lf 963870381587300406) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13355938164705535279146) (lf 96766955618324) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 3020136461) (lf 900827138058944536) (lf 3020136461) (lf 3020136461)) (node (lf 96218744414351) (lf 954848888546983964) (lf 96218744414351) (lf 96218744414351)) (node (lf 1504262754990112782) (lf 1130485979774369812) (lf 1504262754990112782) (lf 1504262754990112782)) (node (lf 13724904574675183108148) (lf 140749836845088) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 99516071190661) (lf 810742495423397932) (lf 99516071190661) (lf 99516071190661)) (node (lf 101717107957927) (lf 819754091852234792) (lf 101717107957927) (lf 101717107957927)) (node (lf 12765570287955020955674) (lf 17181925584) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 9445881521099734106334) (lf 8781541983078813581350) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 85837127663781805736280084) (lf 112161125400640) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 499741) (lf 8265060173910305767468) (lf 499741) (lf 499741)) (node (lf 1925351) (lf 140751448113160) (lf 1925351) (lf 1925351)) (node (lf 3408175) (lf 1062963874422947908) (lf 3408175) (lf 3408175)))) (node (node (node (lf 7231862348606289805445) (lf 3285391) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3154468875) (lf 7895981166252251250712) (lf 3154468875) (lf 3154468875)) (node (lf 128107132035209) (lf 918844280247222336) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315497005) (lf 1044949472692207636) (lf 7315497005) (lf 7315497005))) (node (node (lf 918828892453707908) (lf 878296495806578716) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3557187603) (lf 783712101364776988) (lf 3557187603) (lf 3557187603)) (node (lf 14430134419) (lf 262171) (lf 14430134419) (lf 14430134419)) (node (lf 13798732086115580952630) (lf 16375513120) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 47832446984199) (lf 95668450885678) (lf 47832446984199) (lf 47832446984199)) (node (lf 1515577) (lf 117653516058664) (lf 1515577) (lf 1515577)) (node (lf 6510321693) (lf 792710509358055432) (lf 6510321693) (lf 6510321693)) (node (lf 3416479) (lf 13154779204) (lf 3416479) (lf 3416479))) (node (node (lf 122058542596238) (lf 139651063988288) (lf 122058542596238) (lf 122058542596238)) (node (lf 17114325167) (lf 7896026214343152943150) (lf 17114325167) (lf 17114325167)) (node (lf 7852630117) (lf 9395503116) (lf 7852630117) (lf 7852630117)) (node (lf 3375425) (lf 17181491270) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13355835527) (lf 3449251) (lf 13355835527) (lf 13355835527)) (node (lf 11068532857727317475340) (lf 8264952076524132401176) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 42336231399437) (lf 9371864833728054919240) (lf 42336231399437) (lf 42336231399437)) (node (lf 909359) (lf 129752439291926) (lf 909359) (lf 909359))) (node (node (lf 149535728959496) (lf 918841536836894748) (lf 149535728959496) (lf 149535728959496)) (node (lf 93091568025198314593337380) (lf 8264961085922410414108) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 990909030104334484) (lf 138001864065092) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17249001657) (lf 1044931881579905060) (lf 17249001657) (lf 17249001657))) (node (node (lf 14429905047) (lf 954862087988478004) (lf 14429905047) (lf 14429905047)) (node (lf 12416622745) (lf 1144037459110920232) (lf 12416622745) (lf 12416622745)) (node (lf 8523620447) (lf 140746615422984) (lf 8523620447) (lf 8523620447)) (node (lf 3391763) (lf 2097328) (lf 3391763) (lf 3391763))) (node (node (lf 1351843) (lf 1144026463994478659) (lf 1351843) (lf 1351843)) (node (lf 1728707) (lf 9371900848231422787630) (lf 1728707) (lf 1728707)) (node (lf 9003074085041038983332) (lf 107761535320076) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3375433) (lf 1153052362329145452) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1597575) (lf 3473751) (lf 1597575) (lf 1597575)) (node (lf 56628540153895) (lf 702645107438092312) (lf 56628540153895) (lf 56628540153895)) (node (lf 5839069255) (lf 7822338320538517733428) (lf 5839069255) (lf 5839069255)) (node (lf 15503777959) (lf 114361021612046) (lf 15503777959) (lf 15503777959))) (node (node (lf 109961364447364) (lf 139651063988259) (lf 109961364447364) (lf 109961364447364)) (node (lf 61026049777679) (lf 9371864807339775852568) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306960629901) (lf 9127026696) (lf 130306960629901) (lf 130306960629901)) (node (lf 16443662547) (lf 13960085536) (lf 16443662547) (lf 16443662547))) (node (node (lf 83417800140907063963435012) (lf 10939269160) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9002857885867424645268) (lf 9371954881531346681884) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108007568553951382) (lf 1130537660042870852) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1711431637323710524) (lf 11812519974) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 101715094462601) (lf 963877534855512118) (lf 101715094462601) (lf 101715094462601)) (node (lf 2056363) (lf 9371765739143089799212) (lf 2056363) (lf 2056363)) (node (lf 123709958095056) (lf 936849886690082824) (lf 123709958095056) (lf 123709958095056)) (node (lf 3309863) (lf 130854232637496) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630683653) (lf 3162467) (lf 4630683653) (lf 4630683653)) (node (lf 31338833174537) (lf 900803493189976088) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259986953) (lf 7896107283534492270646) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943819) (lf 1044916484389994516) (lf 16040943819) (lf 16040943819))) (node (node (lf 95118293049483) (lf 954852741401444376) (lf 95118293049483) (lf 95118293049483)) (node (lf 8781505959783715651750) (lf 6420241642551826022428) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123159329734856) (lf 16845537300) (lf 123159329734856) (lf 123159329734856)) (node (lf 16443547829) (lf 1044943972181000224) (lf 16443547829) (lf 16443547829))) (node (node (lf 117108525670533) (lf 94562496806956) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802505339063) (lf 954862082686615592) (lf 135802505339063) (lf 135802505339063)) (node (lf 2056413) (lf 16846274670) (lf 2056413) (lf 2056413)) (node (lf 9408965512754617893054) (lf 129753513033766) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 121506572181645) (lf 116559171977280) (lf 121506572181645) (lf 121506572181645)) (node (lf 103915929829532) (lf 9371900847131911159852) (lf 103915929829532) (lf 103915929829532)) (node (lf 1990891) (lf 134149546344456) (lf 1990891) (lf 1990891)) (node (lf 3391797) (lf 134153572876356) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2617319431) (lf 3457393) (lf 2617319431) (lf 2617319431)) (node (lf 11611234443) (lf 6715398552731947221016) (lf 11611234443) (lf 11611234443)) (node (lf 1044945627757707400) (lf 1144024264971190336) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 130307833233580) (lf 9003083046053221351444) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 385039) (lf 878300893853155356) (lf 385039) (lf 385039)) (node (lf 16308936883) (lf 9371729701549977747484) (lf 16308936883) (lf 16308936883)) (node (lf 64327135043605) (lf 17181925408) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114783975) (lf 140753326932000) (lf 17114783975) (lf 17114783975))) (node (node (lf 100615582834835) (lf 1144009971319988270) (lf 100615582834835) (lf 100615582834835)) (node (lf 35737953558569) (lf 954873077803057192) (lf 35737953558569) (lf 35737953558569)) (node (lf 761933) (lf 666607513789169672) (lf 761933) (lf 761933)) (node (lf 3547567) (lf 13288996934) (lf 3547567) (lf 3547567))) (node (node (lf 4362346525) (lf 1008916280780783688) (lf 4362346525) (lf 4362346525)) (node (lf 11806208975238779568160) (lf 918829986595995694) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7852564517) (lf 90169349013516) (lf 7852564517) (lf 7852564517)) (node (lf 3506497) (lf 16376266868) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1122313) (lf 3391869) (lf 1122313) (lf 1122313)) (node (lf 97318390292621) (lf 7527091320773662916632) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249124496039062568972) (lf 9371954905720602493000) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 140203773485231) (lf 96768029392928) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12013707411) (lf 963859940924637212) (lf 12013707411) (lf 12013707411)) (node (lf 99517816152213) (lf 954848888547180572) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098999269653250196) (lf 138004279984232) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16443580601) (lf 7305739405685070168100) (lf 16443580601) (lf 16443580601))) (node (node (lf 13745439023113) (lf 963869282075697204) (lf 13745439023113) (lf 13745439023113)) (node (lf 499739) (lf 7822203208151649861676) (lf 499739) (lf 499739)) (node (lf 15101321431) (lf 90169080578056) (lf 15101321431) (lf 15101321431)) (node (lf 3424537) (lf 1099008063262589036) (lf 3424537) (lf 3424537))) (node (node (lf 1351717) (lf 963886881576763476) (lf 1351717) (lf 1351717)) (node (lf 97926681115941660810297348) (lf 819754092523339828) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274567) (lf 1098992667683880972) (lf 7047274567) (lf 7047274567)) (lf 3391821))))) (node (node (node (node (node (lf 155655) (lf 3408207) (lf 155655) (lf 155655)) (node (lf 99517413499013) (lf 1144030862041055299) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111478853765) (lf 8264961099116549947444) (lf 117111478853765) (lf 117111478853765)) (node (lf 7986798631) (lf 135249326424076) (lf 7986798631) (lf 7986798631))) (node (node (lf 2751668233) (lf 3539325) (lf 2751668233) (lf 2751668233)) (node (lf 130304812916909) (lf 918817891968090136) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912724082829) (lf 9371954907919625748556) (lf 114912724082829) (lf 114912724082829)) (node (lf 139654017663150) (lf 140748494503968) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 945853788350218387) (lf 1008892084880957468) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 134702859493557) (lf 7896107269240841109532) (lf 134702859493557) (lf 134702859493557)) (node (lf 12618104422856248672278) (lf 1130512370469748792) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 135256306679992) (lf 108862657576996) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 18143619751945) (lf 1008913530995081268) (lf 18143619751945) (lf 18143619751945)) (node (lf 352283) (lf 7379508371979579588652) (lf 352283) (lf 352283)) (node (lf 2089183) (lf 936839991085285384) (lf 2089183) (lf 2089183)) (node (lf 3490077) (lf 107764488110136) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597587) (lf 3473755) (lf 1597587) (lf 1597587)) (node (lf 88859811120682653817520134) (lf 702645109048705048) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217821732469624815622) (lf 9371900851529957670964) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282128667113555558440) (lf 108861181181966) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 13624254603) (lf 783715955561054232) (lf 13624254603) (lf 13624254603)) (node (lf 11142328850567594819598) (lf 9371954879332323426328) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8707854107422429315212) (lf 1130537656016338952) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9224480056519836713138) (lf 134152230699040) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117108257235091) (lf 116561319460904) (lf 117108257235091) (lf 117108257235091)) (node (lf 65424767508503) (lf 918828887084204072) (lf 65424767508503) (lf 65424767508503)) (node (lf 761931) (lf 1130537660177088582) (lf 761931) (lf 761931)) (node (lf 1720444884026638398) (lf 140749300875302) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 828746454143238280) (lf 1144014369366499382) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362575901) (lf 1008900880973955116) (lf 4362575901) (lf 4362575901)) (node (lf 942183) (lf 8707745983091911983112) (lf 942183) (lf 942183)) (node (lf 3309867) (lf 1153052358839484472) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221568645) (lf 3342691) (lf 13221568645) (lf 13221568645)) (node (lf 57727112224777) (lf 6420241640352802766872) (lf 57727112224777) (lf 57727112224777)) (node (lf 110514274869385) (lf 8265060179407863906358) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315742765) (lf 1062946279015677972) (lf 7315742765) (lf 7315742765))) (node (node (lf 112711552835717) (lf 1143997876691820568) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879694508) (lf 7527046286976412385308) (lf 11879694508) (lf 11879694508)) (node (lf 1728595) (lf 16845553686) (lf 1728595) (lf 1728595)) (node (lf 65428660084791) (lf 129756331606048) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 7822230220957885309074) (lf 1008900880973791267) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 135801968320663) (lf 900819985864507432) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056403) (lf 1071986461069115419) (lf 2056403) (lf 2056403)) (node (lf 3195139) (lf 1153052357631524902) (lf 3195139) (lf 3195139))) (node (node (lf 990895282651824268) (lf 117653516083264) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 4228309039) (lf 810743594733699118) (lf 4228309039) (lf 4228309039)) (node (lf 1597603) (lf 1153049057083326472) (lf 1597603) (lf 1597603)) (node (lf 3211577) (lf 13960265798) (lf 3211577) (lf 3211577)))) (node (node (node (lf 4765048839) (lf 3277173) (lf 4765048839) (lf 4765048839)) (node (lf 1417261) (lf 8264925054926368129048) (lf 1417261) (lf 1417261)) (node (lf 876619) (lf 963886874261880896) (lf 876619) (lf 876619)) (node (lf 909419) (lf 792724803948953622) (lf 909419) (lf 909419))) (node (node (lf 2214715405) (lf 89620667170844) (lf 2214715405) (lf 2214715405)) (node (lf 64324987412517) (lf 8264952078723155656732) (lf 64324987412517) (lf 64324987412517)) (node (lf 117112149942421) (lf 16845668388) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577650871) (lf 7231871364596804927524) (lf 16577650871) (lf 16577650871))) (node (node (lf 100615582834823) (lf 98960341893155) (lf 100615582834823) (lf 100615582834823)) (node (lf 31339638497305) (lf 1008918473160097832) (lf 31339638497305) (lf 31339638497305)) (node (lf 15101304989) (lf 738665108095631368) (lf 15101304989) (lf 15101304989)) (node (lf 3195149) (lf 130855843790958) (lf 3195149) (lf 3195149))) (node (node (lf 53330676293657) (lf 963882476215304259) (lf 53330676293657) (lf 53330676293657)) (node (lf 565315) (lf 7896107279136445759534) (lf 565315) (lf 565315)) (node (lf 15638241445) (lf 114361021595660) (lf 15638241445) (lf 15638241445)) (node (lf 3227973) (lf 129757942218856) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1138821) (lf 3375445) (lf 1138821) (lf 1138821)) (node (lf 1026919682631049378) (lf 1008923977362178134) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 125907840311429) (lf 954862082686713908) (lf 125907840311429) (lf 125907840311429)) (node (lf 15638257863) (lf 1153052355886694412) (lf 15638257863) (lf 15638257863))) (node (node (lf 110511187370119) (lf 3441023) (lf 110511187370119) (lf 110511187370119)) (node (lf 6936768500368374268044) (lf 1143997876692058136) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323589) (lf 9371954913417183887446) (lf 130306155323589) (lf 130306155323589)) (node (lf 202317522370664) (lf 11140382752) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 29139004465171) (lf 1144021518205829148) (lf 29139004465171) (lf 29139004465171)) (node (lf 103915996881045) (lf 8265060165114212745244) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804116164807) (lf 1130537659237564472) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056435) (lf 135250937036836) (lf 2056435) (lf 2056435))) (node (node (lf 84626873552489231146975240) (lf 100066497396790) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1548459) (lf 8264952087519248678956) (lf 1548459) (lf 1548459)) (node (lf 1585320401457348640) (lf 828759097586679816) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3227941) (lf 8560181064089500958776) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1409359877) (lf 3375457) (lf 1409359877) (lf 1409359877)) (node (lf 1035927981531652258) (lf 8264843990133075312664) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 963880284776317062) (lf 900819985864589366) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449976939) (lf 1153052356020912142) (lf 7449976939) (lf 7449976939))) (node (node (lf 1155085) (lf 89620398735384) (lf 1155085) (lf 1155085)) (node (lf 105015240155279) (lf 85766202261532) (lf 105015240155279) (lf 105015240155279)) (node (lf 1504262754990112838) (lf 16845471756) (lf 1504262754990112838) (lf 1504262754990112838)) (node (lf 7852564565) (lf 12348489760) (lf 7852564565) (lf 7852564565))) (node (node (lf 86321931657349) (lf 139648916504616) (lf 86321931657349) (lf 86321931657349)) (node (lf 93696104730989123407855638) (lf 819750793317302312) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778267) (lf 2056400) (lf 778267) (lf 778267)) (node (lf 141304358953151) (lf 1153022670817132582) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 221203) (lf 109955995164736) (lf 221203) (lf 221203)) (node (lf 499765) (lf 8265042159511796252716) (lf 499765) (lf 499765)) (node (lf 1990885) (lf 13959757832) (lf 1990885) (lf 1990885)) (node (lf 3457325) (lf 9002902928456405270596) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11074183301) (lf 3342697) (lf 11074183301) (lf 11074183301)) (node (lf 10920940896786378424328) (lf 7379472332187444281368) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 128107132035269) (lf 8265105215404137693238) (lf 128107132035269) (lf 128107132035269)) (node (lf 892973) (lf 101165002326036) (lf 892973) (lf 892973))) (node (node (lf 918828891447050372) (lf 89620666974236) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1450156) (lf 9371720694350722990108) (lf 1450156) (lf 1450156)) (node (lf 16309199059) (lf 138001057775648) (lf 16309199059) (lf 16309199059)) (node (lf 13798732086116386390070) (lf 15570108448) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 1237015) (lf 1144008874291871788) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 109955995140136) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510321749) (lf 1130538762373087342) (lf 6510321749) (lf 6510321749)) (node (lf 3318163) (lf 1062950678941237304) (lf 3318163) (lf 3318163))) (node (node (lf 14899396750) (lf 123158389325888) (lf 14899396750) (lf 14899396750)) (node (lf 1564855) (lf 9371756733043346669614) (lf 1564855) (lf 1564855)) (node (lf 7852597349) (lf 96766418747404) (lf 7852597349) (lf 7852597349)) (node (lf 3473723) (lf 130855172161606) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13355786375) (lf 3252619) (lf 13355786375) (lf 13355786375)) (node (lf 59926403915789) (lf 7527082313574408159256) (lf 59926403915789) (lf 59926403915789)) (node (lf 15772246155) (lf 1144031961552699456) (lf 15772246155) (lf 15772246155)) (node (lf 7449927727) (lf 1107982275423682582) (lf 7449927727) (lf 7449927727))) (node (node (lf 149534520999944) (lf 900827138327379996) (lf 149534520999944) (lf 149534520999944)) (node (lf 64325255864341) (lf 7527091322972686172188) (lf 64325255864341) (lf 64325255864341)) (node (lf 134705007206549) (lf 1130512369261789222) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577896681) (lf 1153012775078117412) (lf 16577896681) (lf 16577896681))) (node (node (lf 14429642899) (lf 918833290969448500) (lf 14429642899) (lf 14429642899)) (node (lf 101717107974297) (lf 1144030862041055272) (lf 101717107974297) (lf 101717107974297)) (node (lf 1826911) (lf 9127067656) (lf 1826911) (lf 1826911)) (node (lf 3457297) (lf 15973351534) (lf 3457297) (lf 3457297))) (node (node (lf 319523) (lf 1008918473160097859) (lf 319523) (lf 319523)) (node (lf 1614019) (lf 8265060175009817395246) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 1071953477733564428) (lf 16443547845) (lf 16443547845)) (node (lf 3211591) (lf 17181802604) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138823) (lf 3359063) (lf 1138823) (lf 1138823)) (node (lf 1368103) (lf 1144037461594194016) (lf 1368103) (lf 1368103)) (node (lf 8412670170696942895236) (lf 7896107282434980642868) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911015) (lf 114358739009550) (lf 16040911015) (lf 16040911015))) (node (node (lf 109960357789828) (lf 116561319460899) (lf 109960357789828) (lf 109960357789828)) (node (lf 8707709974640019669132) (lf 7822338305145354944536) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306155323533) (lf 138000521560072) (lf 130306155323533) (lf 130306155323533)) (node (lf 7986913395) (lf 101166881374240) (lf 7986913395) (lf 7986913395))) (node (node (lf 46732801155093) (lf 98960543219752) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424759956) (lf 9371900838335818137628) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116066455) (lf 16845930564) (lf 135804116066455) (lf 135804116066455)) (node (lf 208914994790460) (lf 1153052357497307172) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 10330428900450345582600) (lf 954863187500105782) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 2056383) (lf 7822239236948668891180) (lf 2056383) (lf 2056383)) (node (lf 141302345490641) (lf 1062946278210371592) (lf 141302345490641) (lf 141302345490641)) (node (lf 3162407) (lf 1062963873617641528) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483134469) (lf 3490145) (lf 2483134469) (lf 2483134469)) (node (lf 31338833174565) (lf 810731499300388888) (lf 31338833174565) (lf 31338833174565)) (node (lf 1646665) (lf 1008906378532094006) (lf 1646665) (lf 1646665)) (node (lf 16040960235) (lf 828743699054985236) (lf 16040960235) (lf 16040960235))) (node (node (lf 5167620109) (lf 918823944382414872) (lf 5167620109) (lf 5167620109)) (node (lf 131403384971407) (lf 963856087935942684) (lf 131403384971407) (lf 131403384971407)) (node (lf 1504262754990080014) (lf 1130493676355878932) (lf 1504262754990080014) (lf 1504262754990080014)) (node (lf 16443662549) (lf 13153894432) (lf 16443662549) (lf 16443662549))) (node (node (lf 117108257235077) (lf 878300894926897196) (lf 117108257235077) (lf 117108257235077)) (node (lf 101717107957911) (lf 98960341893160) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827037) (lf 16846225512) (lf 1827037) (lf 1827037)) (node (lf 9445881521099734106302) (lf 13960003622) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 85837127663781805736280076) (lf 112155286855744) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685058221) (lf 9371864818334892130348) (lf 12685058221) (lf 12685058221)) (node (lf 1990887) (lf 127552476479496) (lf 1990887) (lf 1990887)) (node (lf 3457327) (lf 127556503011396) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1105927) (lf 3375473) (lf 1105927) (lf 1105927)) (node (lf 7181033515) (lf 8264916047727113371672) (lf 7181033515) (lf 7181033515)) (node (lf 1044949476249747652) (lf 954873077803057216) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 130307900154029) (lf 129752305074196) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1171471) (lf 878297595318222876) (lf 1171471) (lf 1171471)) (node (lf 7717969971) (lf 7379481341585722294300) (lf 7717969971) (lf 7717969971)) (node (lf 8929188018558074372242) (lf 2056224) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17114783987) (lf 16509747232) (lf 17114783987) (lf 17114783987))) (node (node (lf 10256632912558071889926) (lf 918841538044854318) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 35737953558581) (lf 123151745286184) (lf 35737953558581) (lf 35737953558581)) (node (lf 6241820749) (lf 8781280757807751200776) (lf 6241820749) (lf 6241820749)) (node (lf 3449251) (lf 1062957276011003972) (lf 3449251) (lf 3449251))) (node (node (lf 2214830105) (lf 918844288233209928) (lf 2214830105) (lf 2214830105)) (node (lf 2089151) (lf 8264961095818015064110) (lf 2089151) (lf 2089151)) (node (lf 7315693637) (lf 1062926485121400844) (lf 7315693637) (lf 7315693637)) (node (lf 3408193) (lf 9003056051943247773766) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208417415) (lf 3187075) (lf 11208417415) (lf 11208417415)) (node (lf 11068532865973856059404) (lf 9371756720948718764056) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 59928551661581) (lf 8265096218100487585864) (lf 59928551661581) (lf 59928551661581)) (node (lf 8523735147) (lf 130851950936086) (lf 8523735147) (lf 8523735147))) (node (node (lf 1543675923) (lf 954852741669879836) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593337364) (lf 9371765730346996776988) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098999269653364884) (lf 138001998282822) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577798329) (lf 1062946280089419812) (lf 16577798329) (lf 16577798329))) (node (node (lf 7896026202252887867526) (lf 954862082686738484) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717040857240) (lf 6641611587432091074604) (lf 101717040857240) (lf 101717040857240)) (node (lf 778327) (lf 6125057697579801018376) (lf 778327) (lf 778327)) (node (lf 3277077) (lf 1071984266475061352) (lf 3277077) (lf 3277077))) (node (node (lf 1368227) (lf 1144026468625399884) (lf 1368227) (lf 1368227)) (node (lf 1613893) (lf 8265105211006091182126) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 108861046964236) (lf 1892455) (lf 1892455)) (node (lf 3408201) (lf 1153055660998295662) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1204363) (lf 3490135) (lf 1204363) (lf 1204363)) (node (lf 30239724199943) (lf 6346382606463792283672) (lf 30239724199943) (lf 30239724199943)) (node (lf 6912811079) (lf 7896125296833490157620) (lf 6912811079) (lf 6912811079)) (node (lf 1908841) (lf 11812323342) (lf 1908841) (lf 1908841))) (node (node (lf 1006739467) (lf 734172511369134104) (lf 1006739467) (lf 1006739467)) (node (lf 11142112669538808283150) (lf 8265096191712208519192) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8707854109071898132676) (lf 16845438984) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16443662515) (lf 1441824) (lf 16443662515) (lf 16443662515))) (node (node (lf 83418980840616371656237074) (lf 13086752808) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1499191) (lf 783720896249823272) (lf 1499191) (lf 1499191)) (node (lf 1108003719927611542) (lf 13288128539) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2089087) (lf 1044931881714122790) (lf 2089087) (lf 2089087))) (node (node (lf 101715094446217) (lf 1008906383028650038) (lf 101715094446217) (lf 101715094446217)) (node (lf 1126004373065187498) (lf 900814488306450476) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 140752589668572) (lf 101164197019656) (lf 140752589668572) (lf 140752589668572)) (node (lf 3326247) (lf 134152767569976) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630814725) (lf 3195235) (lf 4630814725) (lf 4630814725)) (node (lf 57728185999399) (lf 918817891967893528) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729259970569) (lf 8265042165009354391606) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943787) (lf 1098959680723746836) (lf 16040943787) (lf 16040943787))) (node (node (lf 112710479093899) (lf 963859940656201752) (lf 112710479093899) (lf 112710479093899)) (node (lf 8781442908838841073806) (lf 6641602571436743295004) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027423944) (lf 1130537656821645332) (lf 14027423944) (lf 14027423944)) (node (lf 16443416757) (lf 1062958370958917664) (lf 16443416757) (lf 16443416757))) (node (node (lf 117110136348821) (lf 918828892922937388) (lf 117110136348821) (lf 117110136348821)) (node (lf 101717107859607) (lf 963869282075574312) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827027) (lf 16846323828) (lf 1827027) (lf 1827027)) (node (lf 17249067233) (lf 135251071254566) (lf 17249067233) (lf 17249067233))) (node (node (lf 103364630315148) (lf 116553870237760) (lf 103364630315148) (lf 103364630315148)) (node (lf 1564735) (lf 8265105209906579554348) (lf 1564735) (lf 1564735)) (node (lf 1925315) (lf 135249057988616) (lf 1925315) (lf 1925315)) (node (lf 3424565) (lf 135253084520516) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4764803079) (lf 3482023) (lf 4764803079) (lf 4764803079)) (node (lf 15772000427) (lf 783709902341521432) (lf 15772000427) (lf 15772000427)) (node (lf 1044949476249747592) (lf 954875276826345536) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 130307833036972) (lf 747680004065984534) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 11745222795) (lf 819744752848519196) (lf 11745222795) (lf 11745222795)) (node (lf 12282388627) (lf 6715425576528734748700) (lf 12282388627) (lf 12282388627)) (node (lf 12544308438262509879364) (lf 1130494776941264932) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 17114783959) (lf 140753461166112) (lf 17114783959) (lf 17114783959))) (node (node (lf 118207768879251) (lf 1144021519413788718) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737953558553) (lf 963880277192015912) (lf 35737953558553) (lf 35737953558553)) (node (lf 6241755165) (lf 792714907404632072) (lf 6241755165) (lf 6241755165)) (node (lf 3383707) (lf 140750777352262) (lf 3383707) (lf 3383707))) (node (node (lf 6509830173) (lf 1144024264971190339) (lf 6509830173) (lf 6509830173)) (node (lf 1441187619047702560) (lf 954858784151830574) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 6778560549) (lf 1153011673955860492) (lf 6778560549) (lf 6778560549)) (node (lf 3522881) (lf 16510484598) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1677795335) (lf 3416479) (lf 1677795335) (lf 1677795335)) (node (lf 103915728511141) (lf 7822239225953552613400) (lf 103915728511141) (lf 103915728511141)) (node (lf 12249124504285601153036) (lf 8265096220299510841420) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 140203773452463) (lf 828752495148040224) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14161191059) (lf 963856087936163868) (lf 14161191059) (lf 14161191059)) (node (lf 134702322573477) (lf 963856087936139292) (lf 134702322573477) (lf 134702322573477)) (node (lf 1761367) (lf 138004548419692) (lf 1761367) (lf 1761367)) (node (lf 17248886969) (lf 101166076067876) (lf 17248886969) (lf 17248886969))) (node (node (lf 31337759301653) (lf 963877534721294388) (lf 31337759301653) (lf 31337759301653)) (node (lf 516147) (lf 7895990184446622285868) (lf 516147) (lf 516147)) (node (lf 17114603743) (lf 8560027915313891016712) (lf 17114603743) (lf 17114603743)) (node (lf 3375389) (lf 140753327489132) (lf 3375389) (lf 3375389))) (node (node (lf 29140078370853) (lf 1008922875703066708) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681115943859833552900) (lf 7379517383576880857140) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274535) (lf 140751448145932) (lf 7047274535) (lf 7047274535)) (lf 3457357))))) (node (node (node (node (node (lf 155659) (lf 3457359) (lf 155659) (lf 155659)) (node (lf 125906229502117) (lf 1144030866671910996) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907571875973) (lf 9371765743541136310324) (lf 125907571875973) (lf 125907571875973)) (node (lf 6912794663) (lf 17181016076) (lf 6912794663) (lf 6912794663))) (node (node (lf 4899151881) (lf 3359103) (lf 4899151881) (lf 4899151881)) (node (lf 130304007577741) (lf 954846689523925016) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886871749) (lf 8265105231896812109908) (lf 130305886871749) (lf 130305886871749)) (node (lf 139654017630382) (lf 96768163627040) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1220629) (lf 1008913529384468508) (lf 1220629) (lf 1220629)) (node (lf 101716973625493) (lf 8265042150715703230492) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104419007622332438) (lf 16845832248) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 140753999036600) (lf 13959987236) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 31338296188949) (lf 1144013272338382900) (lf 31338296188949) (lf 31338296188949)) (node (lf 11584834534455200006170) (lf 7527082324569524437036) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1843297) (lf 91268592222216) (lf 1843297) (lf 1843297)) (node (lf 3522845) (lf 1153029269094957112) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7158066364012550996100) (lf 3490139) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 100617059360903) (lf 7379400274593406222360) (lf 100617059360903) (lf 100617059360903)) (node (lf 118210990497927) (lf 8265105214304626065460) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257865) (lf 8781541969884674048014) (lf 15638257865) (lf 15638257865))) (node (node (lf 11476787339) (lf 810731499300347928) (lf 11476787339) (lf 11476787339)) (node (lf 97318524510351) (lf 774704900767809564) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707854109071898083468) (lf 1130484879725854732) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007157) (lf 135251742343200) (lf 2007157) (lf 2007157))) (node (node (lf 99516339626131) (lf 117660831105064) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424633159703) (lf 954857684640038952) (lf 65424633159703) (lf 65424633159703)) (node (lf 761883) (lf 1130538759688732742) (lf 761883) (lf 761883)) (node (lf 14093884494345342271550) (lf 936849888703348774) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 101165338640520) (lf 1144021519950659638) (lf 101165338640520) (lf 101165338640520)) (node (lf 532541) (lf 1144008871808335916) (lf 532541) (lf 532541)) (node (lf 106994141370981130044981282) (lf 108860778528776) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326251) (lf 1153055657374416952) (lf 3326251) (lf 3326251)))) (node (node (node (lf 10000375941) (lf 3178857) (lf 10000375941) (lf 10000375941)) (node (lf 57728185999369) (lf 6641602569237720039448) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107132035271) (lf 9371864823832450269238) (lf 128107132035271) (lf 128107132035271)) (node (lf 893029) (lf 1071953478270435348) (lf 893029) (lf 893029))) (node (node (lf 112711552966797) (lf 1144003925751349272) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879694508) (lf 7822194192156302082076) (lf 11879694508) (lf 11879694508)) (node (lf 5839167571) (lf 137999715434528) (lf 5839167571) (lf 5839167571)) (node (lf 69826975031351) (lf 130855843250208) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7822230218758660702340) (lf 1008900885470511148) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 7010591510958326464662) (lf 918834384642424872) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056395) (lf 1130534364192292972) (lf 2056395) (lf 2056395)) (node (lf 3219847) (lf 114361558761528) (lf 3219847) (lf 3219847))) (node (node (lf 12819030159) (lf 117660831105088) (lf 12819030159) (lf 12819030159)) (node (lf 8523341879) (lf 7527082325669036064814) (lf 8523341879) (lf 8523341879)) (node (lf 8929278100447367282850) (lf 1153052355618258952) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277113) (lf 1044949476047650886) (lf 3277113) (lf 3277113)))) (node (node (node (lf 9597689991) (lf 3309941) (lf 9597689991) (lf 9597689991)) (node (lf 24741897609229) (lf 9371729699350954491928) (lf 24741897609229) (lf 24741897609229)) (node (lf 614411) (lf 1008922871206674496) (lf 614411) (lf 614411)) (node (lf 7449960495) (lf 828759098526203926) (lf 7449960495) (lf 7449960495))) (node (node (lf 2214715401) (lf 85766403784732) (lf 2214715401) (lf 2214715401)) (node (lf 64324987412501) (lf 9371756723147742019612) (lf 64324987412501) (lf 64324987412501)) (node (lf 134704470319253) (lf 1130537657895387172) (lf 134704470319253) (lf 134704470319253)) (node (lf 140204310192311) (lf 7305658340891777351716) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 118207768879239) (lf 98966985769012) (lf 118207768879239) (lf 118207768879239)) (node (lf 35737953443865) (lf 1144026463994478632) (lf 35737953443865) (lf 35737953443865)) (node (lf 14832804045) (lf 747672307484590088) (lf 14832804045) (lf 14832804045)) (node (lf 3244301) (lf 17181573296) (lf 3244301) (lf 3244301))) (node (node (lf 6510092321) (lf 963882483530252364) (lf 6510092321) (lf 6510092321)) (node (lf 581699) (lf 8265042160611307880494) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 11812306956) (lf 16443613413) (lf 16443613413)) (node (lf 3293509) (lf 135255500439656) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204357) (lf 3391829) (lf 1204357) (lf 1204357)) (node (lf 1026915284114751620) (lf 1144031964036055126) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412670172896167502018) (lf 963869282075672628) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257831) (lf 675618011578810382) (lf 15638257831) (lf 15638257831))) (node (node (lf 110511187370117) (lf 3473791) (lf 110511187370117) (lf 110511187370117)) (node (lf 8707709976289488486564) (lf 7896107267041817853976) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724033677) (lf 2056219) (lf 114912724033677) (lf 114912724033677)) (node (lf 24696963180) (lf 1044926379994693664) (lf 24696963180) (lf 24696963180))) (node (node (lf 46731190509587) (lf 94568939094056) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702322458773) (lf 9371864809538799108124) (lf 134702322458773) (lf 134702322458773)) (node (lf 118211661586583) (lf 140754334187576) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056427) (lf 17181212708) (lf 2056427) (lf 2056427))) (node (node (lf 10330320810210796666888) (lf 100060054945846) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 2056381) (lf 9371756731943835041836) (lf 2056381) (lf 2056381)) (node (lf 1585320401457348640) (lf 114361021562888) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3260709) (lf 1153030368606601272) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483101701) (lf 3408225) (lf 2483101701) (lf 2483101701)) (node (lf 1035923583015338118) (lf 9371648634557661675544) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1035937878814244998) (lf 918834384642506806) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315742795) (lf 82473304375316) (lf 7315742795) (lf 7315742795))) (node (node (lf 1946263563) (lf 83567380529176) (lf 1946263563) (lf 1946263563)) (node (lf 131404458762415) (lf 900805692213231644) (lf 131404458762415) (lf 131404458762415)) (node (lf 1504253957554880526) (lf 1130512367651176462) (lf 1504253957554880526) (lf 1504253957554880526)) (node (lf 7852564533) (lf 1044936275599491104) (lf 7852564533) (lf 7852564533))) (node (node (lf 99516339658901) (lf 139646432993320) (lf 99516339658901) (lf 99516339658901)) (node (lf 93696104703966975552176150) (lf 95661806960680) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 680011) (lf 130855843250203) (lf 680011) (lf 680011)) (node (lf 141304358887647) (lf 8707745999584586399782) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1286173) (lf 109964249595968) (lf 1286173) (lf 1286173)) (node (lf 4094009373) (lf 9371846803936382615596) (lf 4094009373) (lf 4094009373)) (node (lf 1876163) (lf 1044949471886901256) (lf 1876163) (lf 1876163)) (node (lf 3522861) (lf 13960249412) (lf 3522861) (lf 3522861)))) (node (node (node (lf 13221666949) (lf 3391851) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 7527046284777389129752) (lf 1400875) (lf 1400875)) (node (lf 114912455598217) (lf 9371909859828724056118) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315497005) (lf 107762072190996) (lf 7315497005) (lf 7315497005))) (node (node (lf 918828892453707914) (lf 107212853018652) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1466419) (lf 6641611578635998052380) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 138001997414432) (lf 14295916691) (lf 14295916691)) (node (lf 13798732086116386258998) (lf 15838576672) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 47830433718291) (lf 1144008871808360492) (lf 47830433718291) (lf 47830433718291)) (node (lf 9076653869361651826838) (lf 112155286831144) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321741) (lf 140754334629998) (lf 6510321741) (lf 6510321741)) (node (lf 3326211) (lf 1107986675215024184) (lf 3326211) (lf 3326211))) (node (node (lf 14899724438) (lf 139648916504640) (lf 14899724438) (lf 14899724438)) (node (lf 17114325175) (lf 819750793988456494) (lf 17114325175) (lf 17114325175)) (node (lf 7047258181) (lf 828739301008474124) (lf 7047258181) (lf 7047258181)) (node (lf 3522875) (lf 134153707094086) (lf 3522875) (lf 3522875)))) (node (node (node (lf 10134610055) (lf 3277175) (lf 10134610055) (lf 10134610055)) (node (lf 11068316684945203691532) (lf 7822230218754297856024) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1053954476615417994) (lf 1144037459110920256) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1040495) (lf 8707745990788493377558) (lf 1040495) (lf 1040495))) (node (node (lf 149535728975884) (lf 918823944650850332) (lf 149535728975884) (lf 149535728975884)) (node (lf 64324987297813) (lf 7822239228152575868956) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470204565) (lf 16845684774) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577896633) (lf 828759099465728036) (lf 16577896633) (lf 16577896633))) (node (node (lf 12282159239) (lf 918841538447507508) (lf 12282159239) (lf 12282159239)) (node (lf 12416639157) (lf 1008923970718318632) (lf 12416639157) (lf 12416639157)) (node (lf 6510338135) (lf 1044909887320227848) (lf 6510338135) (lf 6510338135)) (node (lf 3490065) (lf 16376004724) (lf 3490065) (lf 3490065))) (node (node (lf 352291) (lf 1008918479804039244) (lf 352291) (lf 352291)) (node (lf 1630403) (lf 9371864819434403758126) (lf 1630403) (lf 1630403)) (node (lf 16443547813) (lf 140749300662284) (lf 16443547813) (lf 16443547813)) (node (lf 3293511) (lf 17181818990) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204359) (lf 3408215) (lf 1204359) (lf 1204359)) (node (lf 30239724216359) (lf 1144037459110920259) (lf 30239724216359) (lf 30239724216359)) (node (lf 8412670172895966150788) (lf 8265042163909842763828) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577781959) (lf 9529720846) (lf 16577781959) (lf 16577781959))) (node (node (lf 900803497552822404) (lf 116559171977283) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8707709976289488437388) (lf 7896125281440327368728) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306960629957) (lf 1130511267736879112) (lf 130306960629957) (lf 130306960629957)) (node (lf 7852679219) (lf 107763951239200) (lf 7852679219) (lf 7852679219))) (node (node (lf 29139004465157) (lf 107214463729704) (lf 29139004465157) (lf 29139004465157)) (node (lf 9002839869819446395028) (lf 8265105201110486532124) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108007568553951430) (lf 1130533261996294212) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 208914994659388) (lf 828759099599945766) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 84122774184073) (lf 954870335600754742) (lf 84122774184073) (lf 84122774184073)) (node (lf 1466539) (lf 7896026213243641315372) (lf 1466539) (lf 1466539)) (node (lf 141302345474257) (lf 1071953477465128968) (lf 141302345474257) (lf 141302345474257)) (node (lf 3211559) (lf 140751448506424) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630618117) (lf 3514795) (lf 4630618117) (lf 4630618117)) (node (lf 22542605918217) (lf 819738698689347608) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259987013) (lf 1144014369366474806) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726091) (lf 114359141662740) (lf 15906726091) (lf 15906726091))) (node (node (lf 5167751181) (lf 918817891968114712) (lf 5167751181) (lf 5167751181)) (node (lf 131403384938639) (lf 1008892084880736284) (lf 131403384938639) (lf 131403384938639)) (node (lf 12322920488879004368910) (lf 1130504671472320532) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 16443662517) (lf 114362497417248) (lf 16443662517) (lf 16443662517))) (node (node (lf 117110136316053) (lf 819749701120606252) (lf 117110136316053) (lf 117110136316053)) (node (lf 135802102669491) (lf 900818886352863272) (lf 135802102669491) (lf 135802102669491)) (node (lf 1810643) (lf 15838576667) (lf 1810643) (lf 1810643)) (node (lf 9445881521099733975230) (lf 1044949473900167206) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 85837127663780156267462668) (lf 112163272884288) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12685058205) (lf 7896161321232462676012) (lf 12685058205) (lf 12685058205)) (node (lf 1892547) (lf 129751499767816) (lf 1892547) (lf 1892547)) (node (lf 3506479) (lf 129755526299716) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1006706695) (lf 3408241) (lf 1006706695) (lf 1006706695)) (node (lf 90068884478223274941366282) (lf 9371720692151699734552) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 936859236700815496) (lf 963880277192015936) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 130307497500845) (lf 135249863294996) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 3154239499) (lf 810737553593761820) (lf 3154239499) (lf 3154239499)) (node (lf 12282405043) (lf 7895990175650529263644) (lf 12282405043) (lf 12282405043)) (node (lf 1744981) (lf 138004547862560) (lf 1744981) (lf 1744981)) (node (lf 16577880279) (lf 2097184) (lf 16577880279) (lf 16577880279))) (node (node (lf 84023517546404981246148614) (lf 954870335063883822) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339772813353) (lf 139646432968744) (lf 31339772813353) (lf 31339772813353)) (node (lf 761941) (lf 8781289765007005958152) (lf 761941) (lf 761941)) (node (lf 3482023) (lf 1071964475265761348) (lf 3482023) (lf 3482023))) (node (node (lf 35736342732825) (lf 963880277192015907) (lf 35736342732825) (lf 35736342732825)) (node (lf 11806208975238779568160) (lf 9371765740242601426990) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315693605) (lf 140746883858444) (lf 7315693605) (lf 7315693605)) (node (lf 3440961) (lf 15570960488) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13355901063) (lf 3219847) (lf 13355901063) (lf 13355901063)) (node (lf 11068532865973856010252) (lf 819738699360550936) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 12249124504285601153092) (lf 9371900862525073948744) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 8523735143) (lf 17181098006) (lf 8523735143) (lf 8523735143))) (node (node (lf 82814444134824463330082835) (lf 954848888547205148) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 101716973740197) (lf 900805692213428252) (lf 101716973740197) (lf 101716973740197)) (node (lf 1098995421161226388) (lf 16846028976) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17248985321) (lf 1071953479344177188) (lf 17248985321) (lf 17248985321))) (node (node (lf 1253401) (lf 954870335466537012) (lf 1253401) (lf 1253401)) (node (lf 516157) (lf 6715398563727063498796) (lf 516157) (lf 516157)) (node (lf 8523604055) (lf 792723703497785352) (lf 8523604055) (lf 8523604055)) (node (lf 3277079) (lf 140753059053672) (lf 3277079) (lf 3277079))) (node (node (lf 1400995) (lf 963886879429279828) (lf 1400995) (lf 1400995)) (node (lf 46734412161093) (lf 9371909855430677545006) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449944167) (lf 1153030365653811212) (lf 7449944167) (lf 7449944167)) (lf 3457353)))) (node (node (node (node (lf 1335435) (lf 3359067) (lf 1335435) (lf 1335435)) (node (lf 56628540203047) (lf 6420169582758764707864) (lf 56628540203047) (lf 56628540203047)) (node (lf 6912925767) (lf 8265060178308352278580) (lf 6912925767) (lf 6912925767)) (node (lf 7047274569) (lf 1071953477867782158) (lf 7047274569) (lf 7047274569))) (node (node (lf 2885787659) (lf 702645109250031640) (lf 2885787659) (lf 2885787659)) (node (lf 11142328850567594852390) (lf 9371900836136794882072) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8117504253868195217548) (lf 1130531058946473992) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577880275) (lf 127555160834080) (lf 16577880275) (lf 16577880275))) (node (node (lf 83418980840616371656237060) (lf 112161125400616) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 31339772796967) (lf 810742494416699432) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108007568553853078) (lf 16845946950) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1720444884563640414) (lf 1062946280223637542) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 828746454143238280) (lf 1008906378532118582) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548349) (lf 918828887084367916) (lf 1548349) (lf 1548349)) (node (lf 1153045214564942032) (lf 8560117987306438590472) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3457321) (lf 135252279214136) (lf 3457321) (lf 3457321)))) (node (node (node (lf 9463472261) (lf 3228003) (lf 9463472261) (lf 9463472261)) (node (lf 57727112241161) (lf 963853888912687128) (lf 57727112241161) (lf 57727112241161)) (node (lf 1477220814650114056) (lf 9371846809433940754486) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 9224444023324234301610) (lf 140747420729364) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112711552835723) (lf 963853888912908312) (lf 112711552835723) (lf 112711552835723)) (node (lf 8781505959783715651726) (lf 6715389547731715719196) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15034097868) (lf 1130538756333289492) (lf 15034097868) (lf 15034097868)) (node (lf 134705544077493) (lf 1071965570347876384) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 117110136283269) (lf 954857689941966892) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802102669463) (lf 1008905279020367912) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827019) (lf 16846340214) (lf 1827019) (lf 1827019)) (node (lf 17249059040) (lf 17181229094) (lf 17249059040) (lf 17249059040))) (node (node (lf 120956816359564) (lf 116561319460928) (lf 120956816359564) (lf 120956816359564)) (node (lf 4362592311) (lf 9371909854331165917228) (lf 4362592311) (lf 4362592311)) (node (lf 1925283) (lf 17180983304) (lf 1925283) (lf 1925283)) (node (lf 3359031) (lf 17181474884) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1543626759) (lf 3506545) (lf 1543626759) (lf 1543626759)) (node (lf 11745452171) (lf 7379481339386699038744) (lf 11745452171) (lf 11745452171)) (node (lf 1044949476249731208) (lf 963882476215304256) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1067481769849749676) (lf 96767089836054) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 11745222791) (lf 819740898585133084) (lf 11745222791) (lf 11745222791)) (node (lf 16308953267) (lf 810733699129049116) (lf 16308953267) (lf 16308953267)) (node (lf 12544200348022960848916) (lf 138000521789476) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 17114783927) (lf 140753863868448) (lf 17114783927) (lf 17114783927))) (node (node (lf 10268893319) (lf 819754091852234787) (lf 10268893319) (lf 10268893319)) (node (lf 31339772715033) (lf 1008916274136809512) (lf 31339772715033) (lf 31339772715033)) (node (lf 761885) (lf 936830095480487944) (lf 761885) (lf 761885)) (node (lf 3211529) (lf 1704112) (lf 3211529) (lf 3211529))) (node (node (lf 53330676293661) (lf 954875282128011340) (lf 53330676293661) (lf 53330676293661)) (node (lf 1441187619047669792) (lf 963865983540789294) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 15906709733) (lf 792724803277864972) (lf 15906709733) (lf 15906709733)) (node (lf 3547567) (lf 2097360) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2751537159) (lf 3441021) (lf 2751537159) (lf 2751537159)) (node (lf 97318390243469) (lf 8264961083723387158552) (lf 97318390243469) (lf 97318390243469)) (node (lf 12249124504285601103884) (lf 9371900864724097204300) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 139654017663206) (lf 1044925280483049504) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 12013723795) (lf 963877533110681628) (lf 12013723795) (lf 12013723795)) (node (lf 134702322573461) (lf 1008892084880932892) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426780905495) (lf 130853695766555) (lf 65426780905495) (lf 65426780905495)) (node (lf 140753999134952) (lf 8560118002699601379364) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 18143619768329) (lf 1008905279020367907) (lf 18143619768329) (lf 18143619768329)) (node (lf 516139) (lf 8264925065921484406828) (lf 516139) (lf 516139)) (node (lf 1843423) (lf 1153011673687425032) (lf 1843423) (lf 1843423)) (node (lf 3391773) (lf 140753461706862) (lf 3391773) (lf 3391773))) (node (node (lf 88255274378863047984037892) (lf 1008922871206674499) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 117111747322053) (lf 7527091336166825705524) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449927751) (lf 127552744914956) (lf 7449927751) (lf 7449927751)) (lf 3490125))))))
set_option maxRecDepth 524288 in
private def p34454 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x156c05b8e990ca609d48a5c8810f5b21743d647af8fbe1eba8a4c5fb0c49451e12882a2a28b17c4109514389ca15228a0c66f0ea544fe2a89134a27b0e2489dc57f03a144e62b19112a26f159488951358c9a4072899c3cb068d44c63fd887d100940a681482a2909b1f4442641ff83d600d413681fea25f04f418a512d81420382895c0a1019944a63378f7ea24f15041ce51259ec63d943448f60a0b7416c2a442338c3208ca891c6731cb94486070825b01420a5288fc3ad1cb944761f685610ac6105a2d1c64b1fc116862d185350b411f3e1c387df0f9d446e2c18516a2330cb488bc88d0f8321cc3e04e139c2644560f381e303ba2892889c57f0b35444605080caa21f1334352510d83ee096c013510b86460892884c0190b8d441e1f380650849219642988648f171e2c43b875e9a1b1a1c4234cbd9a1a0ba465e510589ba21fc408c8731021440e0f5908b040544061e083d8a1ff0e9c38a50fd8aa21c4a1fcc3e507f143ee43a87eaa1f339ec74f82391d0d43de1918b44a1eb07ac0ff50f380d2024a878c0e91bc943be1d687148d371c3434d8548a1db0ba42e8803904011f0e1b5879510ea1f0a875c0f9028543a60e783d507a21a12873c1630b06074a069c58507aa1ce2067c0cf001a034a817c3cd205d43562b383ff093d426e1e090d49d330ec432987189d1b0e9c2a8856f1d17079c730c58f07ba11fe41a88370fb511ee23d852508fd397e2a685889cbb156c325901c9c27384c51681db1515384e0ea81e115fd052e3378fe2828b0514007814a813707cc02185ef0612084204cc09b00160262707c06901311d1e02784108e8b1d7c00487470e89333e31d846e9467029424280cc839301dc0e4477b8e161b5439b853d0d4910ce2c787250687405c416422b90e61dea0e4c3ef0a2a185c219407f87a6432a03ec5e3081d015e2f2862a80ab016402d805d00ae01f403f80e91c1e384c7308e991d16015415481f5199e397430c86151d7e08ac1a181c88e7717440ff41c98392058439d8a330cf2290a72ec055045f07d41174e0f81d2016402d805700aa0fbc7468e0f1cba397c154861b0866426c2c190e5879a073a746c0e900b6439474680552136186c1f781730865439687280e900b6015c74682a91c2d43960748e9ca1c7138c2748548a1c3183c11850df83ea183c11750dd8ace128a86dc6bd0e09436616b8348a1af013c0a350d5874e0f723e2d0bb0f89434e43a8846a1a3099416450cf81f205d2866c3a32015432e385873a8f8f214c3e350c983ea08aa863c441216d43161f681f300a2009a861c4cb0a9143062f48497082d219e24684bc8e9b1d3443350bf8be2014420950bd90561f9a85dc8770f1528d61aa8a34a173111c3c9c60d216d1d463a88792885b0fbc21650b787de10ba85ac6130c360aea858c3ef2161409e17e85ef0d3a1b02403d027100d42ce38582330c2a186439d50b18c3610ba857c619046142b60fa8232a15712e42cd50a98aca4012853c3b907c1200e40188891059429609d8129004d428e0928135004d0f862b483e0a143159c279509f87de10ca846d08d0b1d42761f7861b0865426e0fa861b0465426626584f88fcb02e43f2876790da1d9a84bc88910051dd64298774a12b158c24f47e390ee1f8a849c61b04614246416881591122052847c77f105d1d5e3ab88068f5321f43d4508da03220ba40ec83710391d563aa8818a1171f9c4158790a00f15ac80350898f7a21cc3c047358e161cd2843c6350cb5221e443868ea10b1ef4439887ea107096415d50818b6a16ec33f507f8b5216ac33f507d8f0a220a83dc0ad0c82419a83cc66f20de41de3488887910e222442a5075827e102c27d5073a0961934440868f10b71d5c42d504b875e412a838d01710f141be2bc866f0e3d41b61cb82c2a0d7030c0e1506983ee07e41ce5063a0c60f6a833c2590525419606a81d0a0c74024392500b8cde402a81ac3bf2069418643d83daa0bf1f543bfc87d0efd1e8643d83d88edf1f6c07787598eb21dba3a1c7430f42095a82ec0df03a1416e08081cea0b31f543ddc87d0f75415e1f883f30a9141561d8855f1ffd414e2638504a0a303141028294a037406c349504f820e1a9c27a504d8c9a09d2825c55f2093193438c504785ae411612c83b50739410e0d5855f036521ee80c87d48ebb13142a4475387621934347885510ae1d743a9880310f61c642909010a0830edc81fc12f038140f61da903b85960a4a81cc1e103b6289a81bc1c3037e0edc0a3503585a20cb2819c55f0e2d40c609b81a8a05f05840e7502d8bda1052343c8750f291a1634285b30d0d40ae44987dd87b21d6e3ad87dc8f731d6c3dc483b8e8620ec2d35029a04a1c92813c85d111d409644787b590ba1ed2811c2a310aa1ec644487b0a04303e4013501f899613d280ec68f0e32406e42b901990fa21ea80bc889110d40560568292a027221c447875d0eae21e4403871920231494259500f876a0a3a806c5a7108e21d441d500b878615e439283dd2013221c44487d2a00f031c802c3b90385400e1e09001874a06ac1ee80b30fb606d43c2c7590f093ffe0d580b3036a3ff6077877f10fa1daa7fdc5710b1d0f8609881c087bf0f841bb83de9ff306ac2a983a503be06ca2c9c6730d2116462c985210b213fde1ae83bf07bd) (ReplayFast.packedGroup 6 0x10c105518780da461a8fdc3cd073947e60228451012947de09783b723eb15ac0e051f3856203828f8c7890401129e2fe823f044512862508539094d1fbe30380650d0e1fbc11150ad856e1854856487d856e21f28f7c3cd069547b62c687a5105d47ae16b8310a3d3186411751e785be175a8f2c2610b8d478e35e86bb082d13be2778416a3c316cc32c40a38c7a028c13151df8c1245d28eec3cf0739476e84086e88fd701843f551d98c26427a8ebc56109e547561ea91d38b0a07428e8c5630939473e0958104a39b173431251cb8bb20fea8e4c2d90209471e0358094a38b0b740824edf9dbe3bba8e1c56b037d47062b391bf89e6127e2a1849ea37b14fc2cd488980d622228ddc371069946e62bf81cca36f13bc81651b580da10b28d8c06d10ed46262c281d2a2fb11ac0554ce399c615223cdc74b0f3545362ef862aa16702942448cce8a3f147c8a250758c1218ac39e907ea0d701a404a505da032412a826c3cd227540d639e85a0a00715940df4fff8afa1cf42b1859e9dbf3bcc11e8ee091130aac43ec615045d10c630d843090ef183421848758aa61632439d05722f91d8621d876090df0ebc7ff433b8bfa0cea3e1c05b0f8521b61d8914c90bb07d4859485387624132428c1db2005213e1f691b0908b00fc048484380ce0242420c06523111cee0f5873a907f062c76f48378ace41d20d9c1ab036520d62b5906a840707ac101420183d608020dac1ab036906de0d581b687fb0f941fe482b86aa40d2212c3e70849088e0f68222844307b411047df87a241723c3c7df0f0d1dc63ef87708f4f20dc3d34809906e20d23ffc83710111f4641b87fe8e931f443a4474f8fa21d3a3a5c82b0e9518ce42e86328ffb21743fe47f790ba1fda3cfc85d0f3d1db642e876c8f7b21cc3de482790fa209a3d2c87d0f491e8e43e87a281ef21f407b47fb90fa1fea3e5c8890f951efe44487be9053214c437477390da1dca3b2c8770ec91d0643a87408c6721443194827909e18ca2d3c8450b4d209642185a6904321042d3481f907e169a299c8290a651f3641285328f97207c29947a7904e14ca3d2c8210a650e1e3e683868f471f2c1c342578f4a095a3b9c7a304ad1d263d3825681ef1dcc07b40098e9200223a0c74100111d2e3a580088e9f1d3c00451718c2610aa8a2c06522e10c6e1f7831aa21f07cc8a245d78e1a443a0ffc5d703fd333e1f88ccea1db090c876474787da1d1a860c3ed218101f61f6807ca367183c02b46a58e1a1a92131c1f704c51cce38587328e6f1c2c39b47398e161ce2116c1f5045911be1f8846e842707cc109421183e60842106c1f30419083e0f9820e88230fb4208441787da105a31fc70f0c7d10c61f7843085c307e417044d587e61352105c1f3041540ce1d9903288270fb4209440f87da103a1a2c0750689465630b9194a1bf01c486f40d38e16034a85fc3ed217d46c62478412a35f132c28b51ad82b2009a8d0c5870e7d383e0cd8e0e852f01a40208197012108962fe81ed23420892148c291071a0a5a8d5c445216d46a6036909ea1a7184c85b47958bf61e548699148a34f0b2c82282cca08f0f2c82348238c2a19fa3cec7d10f391fae11e88228f2b07b41f387950fd60894212831d09fa05d28d2c3d103a10cce199839ca347160403f44338ae610ca40cc5331032141219dc23d067646866868624a33f0244857c00d01c10d160fa8345215d19862b58660a33b20bc407c87d101d466e82f83d6a2fb1a6c2a4810109a9427603c909ca28703f42a444eb89d6450a1fdc3e507f5208e0f685fd22f908ce03a81f5068a08ca40cc81910e6208a8ccc073213d465e26f880f10fa20bc2c4484d8c6e15223b1c6350cb1144e42687628a1b144c286519587de01dc28a8430a327159c27a442f8c1a0fbc036842ea3231824315518f8bb2136c35947c384760c8c3e1833a8f9322243e48386a31b0f440e5518b8b761a0a8c4c32122e1461e1f7860d089610ba849c1f5212520f6368883d0f394386372834c812f065c04b44fb83ea438227bc4f70a6e13ea8c2c6e50a3910561f68414a30715a40df51818b561a0a8bfc5430a7e145a8bec3210449442e18182f907390cee0f6910a866f0cdc19d916c82af03d40ab50df8552437a3f7c29901c1147e28f87ee8a1b14342a4517b82d2069a8bcc6d50b8d21a6221862a907b1f4443847e790ee20f42d3423183ea08c23a6c74d0fcd218e431887510d1442e302910aa2ef0f9401883faa2eb18d434150cf8332433a369c7290d091b3e130839c8b4b1b4c2d286cea2e707b43028327044945c60f68607044945be1ea8585039d45b6141827b0739147e415879a8a3b147429e851ea16301e4858516b8996146a816c3ed2059459e19391668ec3452402e884b01160d3e4158760869b0d341c8834ea2d300fc89550ed83d643b28b3c1ed0bfa0184112442b87de10aa3bbc8530eed0c6e039842e862f0c6c1c58316a2cb15848b1c57b0b35424e03c9092a2c3058c2c1851aa2bf04c42b484f4a2bb12e48a7486b8b4e1b2c41e887710d5456e1d383b11705456601f8091002a03328abcead1dbf062471c4d719dbe3a141778e3e9ab7356c6b882ef1ac945560f980490415454e1b2835706c229da8a8c0f90281453e2b0859a8cc3007405e90368cbb19842d5865ca29b)) (q (ReplayFast.packedGroup 6 0x6d28bcc6db22f146261ea9188892f010c9814487890e125c2a4433182e642b2197c33106fa0cba9dac575098e4d469a88502a76700bc2e88760894f016c25344ef809e13ba9d8c06901f2065c0ba53af8c2619fa9d6c2ef04014eae00590b6a753123432e53a7891a1962845c5dd007a422a9d2c03d0bba43d2884c01b2211422e1fc908b21e94e8e32c80c50cb54e862e783f8a73f423438c539d891a42fa9cdc6130d050a260248288a7330144981518f850e1254067474d8e9a463a144c5eb0512083a9cbc5df24414e563088682a6070a04981523d8bde48f2434c60d10d14e4e19e90c8a723157c1d98718a71f1eb43ec538d8dba145a9bec5e9008a113c9be538b8c1e45329c4c47f1ff54e1e1b78314a70b013c8a8538380ba10929c0c3ed07de116a9bfc5f90c494df62468412a6f70c8c5995379a2060fe20abc05902f6055a9bbc30904194dd62f485e709e14dce2c186e502e6146a9b8c3bf06524dbe1ed936d8f821f5a9b5c70f0c7615229b4c569015202842a4838f03854d9e2a9927ea41f04fc907536582da05c40135363899613ca9b0c54f25c14d7e04280f2a69b094406d934ca6bb0f342c18173039d4d6e2b7857318d94d6622f84570c1a427a9abc55303ba4cf29aac3cd02c2072a9a9c58302c607329a8c4af0eae206a9a7c58302c6073a9a6c3c90cf240a29a5c3cd02de072a9a4c571268f154c0ee933d268b423c2c753438b2203bc9a0c77110714cfe06181c484ef150c29f851a84e709dc1bc8272a67b0ebc05981b4a67707744724fc7898212827d8cfb11b5e10e47e35339898e138299bc73d0e714cd60978316a6670e8c97642c18dba160439b42bd85820e4c15e53318262460a982c3b726093a662a7928d1d314cbe26387caa65b4b1c38c530b8dce4c2a995c13109e54ca60b381a6a64f15f439e932587a61ce2991c56520814c864468722a63f4024391447d815a11f298ec7b105394c6e30c822ca63302b40de531784a221b298ac6b105e94c4e97485a10ac612f2988c04101294c3e03890c8a61b085c14f4431a32a10c41a452dba5b621fa985c16906954c262be859ca60f198c72e50138cde404a982c12f03794c0e2f5820e8f730a8c3dc84b2a533041c94c53018ab61c6297fc07521911eae1d482d106ae07f417887ab04ed4bf63268ef91efa17ac10652fb8ac249ba97cc6710e414bde82592f590f2405c979c3c7254d4bc63d882a2a5df0f1c39152ed84a209d238dc6530ab61c6a975c64d25bd4ba62be873d0b394b9e2ad8e98a5cb1d6c40047ab8f7a1eaa971c6f30a394b86231847ca5bf0f0c96ec66f0af2221a96dc81109c14b661ec91338fa6405c9534227844e44ca96bc74b10494b561e18722a54f15e49534e2d81b638b240ec3ad0d621c5a282c81d0a094a2e443868f0a564a2c42b52d38c820a52968c36107b14b3e1fa84f0a59b21f41a652cb85ae0c52964c5e908294b1e3d38882a58b1e8438b52c387b24b0643d8718a57f150c25152bd8e324aee3e88476a5731ac484252b7826e13d295ac5652152070402380bb0242009a842c3ad210a1c5a959c61504594ac643c909709654abe2b281c0a55b15f42cd52ab899e0412954c2371e39204e3c38812a54f19bc39252a5851a17ac10852a38766157c950c6410e314a7e0978314a53b216c348529b8996146294cc6a706294a5e10b832aa52b118c2595293a37a128a948c107062d4a3e3388886a4cf16b49335013a0261c92946c88310121622443c8870e494a2e3fd847ca3b718448ed52898afe40ba1c3c2d1042e0e1c3da829ea50f185c21552858af24a0e231927ca50319e4392527f822206ca842d08505e949f63928807096549ee1cb828ea4f3132c2785277827a070293ac7a7112149ce2bc841b0d8e131c28052718d8e1c8a937c57b0b3949b62b0859ca32341fc8c847b98f72202a3bcc7790319207640e8890a4d71b0c39147d18fa2220a3bcc77f0ef149a6146825d0cb1499e2dd8658a4cb013410552638aca070a930c0770859497e2f291b18086083a7e1c44b23611f1691482eb0f8921ce2f085e31f85139e29b84e710e540860379020a4bb181c11140fb81f60b82856c0712159496e1d482d1078a094492cc7a30f660a8a92bc57d0e6d495603990d2a397136c8e5525389661d5c3e6487d80e221f2928c34f1096493e2fe8624a31716d48c5524d8092083a434c5e310d148ee2f8923aa4630134918469d8d3a0b82925c22f208e08c2187c04d0bde0c3c1085249902e1402923c04b082149162f88051082d490e31e8262a48300c4045523f8bee189291ec309042148ee0288414a47312042a4429b8536129a91bc441109d48d62f1844d109d46de02791b6909f012c427523388fa1ff43e644438bc6110a918c5e5245f0c1c108522985d648a2916c0770f2548ae2ee83f8888f183422352298bb60802913c4690c7d489616b834a8f8b1f141b552238df613da223c44706354886306862a8887110c209521f84f20e72908c03d086e4844100521d8a6a146a90dc5a9216d48662d4820ea0cf0ed4833521782b6443290ac5e5041d484e1b98704a42342ec4249148a41f1af427b520d8c1e1794905c231045e0844823820ea41317c4108520787260a4a902c045089e0252901c5f1041d480613f820ea3ff01a40cd8090a3fb) (ReplayFast.packedGroup 6 0x1a9c08384f71846136c3398fb8a8572f2c30e8592a59b30449669429971a1934a13c2cd1d414b361d392cd0faa40641d39421183e4b343ec885b0faa1dfc12c9417130226148038ae50abe06d40d990330e3202b408386a7284a509c37891790e52100427b8c2309b63ed43448fb8a84f0f4c382861d0d22198c86585350a7e129422684a2a84b1c24381862922f1508e35393f8a59b0f7c1ee83bf180a1b7c59f92cd06ce29caa10c3a70c964c04440888510b61d6c1ee83bf180a161436f86fe8497092c50a541d8eb60f6a414d033020e1a9c27b424b86a630441d383df0faa1f6480c885b2602307c12586410e321c542a585570d4e308c1ff84f10a7a20a45e590c58ce61a3a414c3d30dfe1bcc36687388dff01fc366c6630d1d092e60883a706a60f7c3ea90192602307c3ec885b0f521bfc37c86f304962e3432687190a96155c61183ff09e214f42a184a5015a4bb43478bcb0c43198c03f424b98220e9c1a983df0faa40649808c1f0fb21e7c3bf87d30f6243145e583c10c420dc48038b3f0596301457282170abe06d438c80ad052207ec124824b01c61a241524621a18a1bfc37e86f30df20dd44c1897f063a2cfc1658ea11d4a3a7c75386470c86188434a86cd10522082862c6ff0dfa1bcc608835307be1f643b6941d06e22cfc1e9858500fe19f49a787df21d20744118909f02b2066c06e82b121f2431422d541d87a65072a0fc3b9018e0a4aa0eca73167e506e04280f127ff03548e946ff8dfe4ffc5c646ff8dfe500e1658ea88dff30441a983df0fa60e9c3ea90192602307c3ec885b0efe0f4ca0d8259282e0f4ca0186fea837187437a86910cc61cd2a01c981130a14d42a5856b0ace1cdc38b8ae5184645e40d984db08023efa37fc259282e26044c2900715ca06ac2af81b5036640cc05681070d4e1bfc36e9179184e10042ba9402a82f19ec913540389ee12946118461265d4fc636f93bca7ab198c0694a159856500c9ea941718de1cfc9f88a150cba2f042b58d0f1635500e9ea9417280550661d392e710da22141bf94158eb60f72a01cc6f0e7e500c29d83a7076a50541ee87d520324c04642856b16364a6416b8c511f420d6c5b954178a9631bc1d394130faa1dfc80c8719282e192c64254178ad6159c58d8c8b27be0dcc552541587820efc5fc904718a1504e1a983dea40301249005411876e49da80dc64b20364c02a07c543093950361da813d018e0712980c64b2601502e09b84f6a81304f49fc54078fbe009aa02c55f2679500620085f2a7f30ffc27b53d598de1cfc9ea93f927e228545e08d0f16365004552940518a20d741668f50a80b0edc32083a705ae4e1c1898c8b0bd6155c32d87190e1e18e4442839d0eb60ef41ee5401876e04bc99a82890389343e825855f20fa4cf250acc6f142a2a946878c5106ba3aca9fec36707bd285632083a70e121c0c2ef8b73142a31449e2835b0faa3d4480c82810e324cd42af8b1a942b0ed450c8a1505ae1b64a00870f0faa411c84d8bf8a7e30e9c50c8a150d7a1aec35b93f11916220c44287850eb6426c1ee8bf9077a0efc62882d704521c3c31c9047073a2f041db93d9163508a62e386d904520d229fcd3fd27f1500e5e093ff8c9a3b6a9fecc6f27fa3aca9fdc3970529343e6378b7306ce343c7a8904705954fe69ff8c6f154a1c243148b7327f6500c1c58389071e0ed49fc53fb98de0ef41e083bf17f231440b093faa8072a941d383dd0faa500416b8c5106b63e82a00d27f25322c6a9ffcc6f074e1aec9f888850eb6426c1ee83df17f20ef41df8c5127f6058455293fd86ce2dca9fdc2d7143228541a586d90e1e411c9fcd1a717824fde3268f7ca7ab31bc1d3835306e60dbc1ef8b73154a31443ea80850efe40649ea8c8b0aae4a849fb53d5874e0f7c3ea901927e21f5c115877f27aa32340a88192a7ef31bc1d3855727ee1c643268bc0a7ab132c27a93d5020e410c58d53f7876a31bc1d3855727be1c6458d864b190a031c0e2830727eb0a4414a825905954fc635386bd27e21c5a36cc6d90dc6171a9f9c0b704e947be16b91eea7e3155c64553ef876e07029f6c3c9251d139e2a184e6a42317749084661801a19829c3c6bd270d4fae1e49280a7ab15a49ea53e98ade414a9bfc5cd26fd4eb62ed93aca6170f3c985536783b24d9a94fc579269949fe1db929e85370eac93f41ad80b60a6a07bc1ad01ed095e0f782568e9307bc3a4474383de1d0a3b9c1ef0ee549c61e39270a7730ecc9dc522b807a48aa92ec06524b94dde2f7937690e7177c439481d8aae20728e5c03b23951c6e1d8871aa4ef15a493b53e78f4243ba277c5ed09dd480e0289202a21f014488753e58afe16729f1c1c10386028485253e1827607129c3c2d7027a4e1a94cc3b30abe1dfc80c81b3253240ca9efc55702260ecc0d952718aee49c29eec57d079e1cda9edc3a307ad4f662ac933ca607157498153d78ae616329eac13d27a71af427a52b587724ad29e8c53b03894f3e1e682d702c20db49e6c6df06954f2e2b78874a79332b42a453c787aa07429e2c35b07bd4b362c283d521960dc40b092cd23114f0e0f28590a78316341a18722a77f0f0c94753bd8b0a0f5439b52b78a6a14f435e92b6a77705841e68346a4f70ed493d8312a773157c0da53b795ee02d46295303816a))) (q (q (ReplayFast.packedGroup 6 0xe9c4d089ef12564c0443d93c4a90b12fc8d4946d082d520616c80268e5f0f4c38586630cfa19eca4294810e5e524c320865728fe415c2b5948ca927523c1e99493292f0ac40e85495a53a1f62a49c70b07a619ec33e8e95208e51fca48c9a106b624aaa40d4852902195ca47c2070c521aeca0054818cf619f4a40548d874e241c2af901ca9030f4c385904728fe2684a40892aa91709641da856b018e411414a82fb0389521633d867d07a61c2ca1c8729290952262f385df0e09521e2a5901ca90b198ca3e94850c5251faa42d47f29071aec382548186b63aca380c6bb0e0151fe1da904520d20b6c2e3547d874e51f2a03c04707a61614a03911103a1501e02380bb280d51f672e89eea8f7092c14f8a14a81f159c1ff940f09e151e61d8855f280a41f438c54778ffa4b82a3ac56b038951ce3538318a8e304dc9fc52778ad60edc93b883503821f7c330946f824e009aa36d1a90016011484f845c8eb31d643ed546b98fa4b9c5dc54698576517415f546788d211ac131546584be0b0aa31c04b08bd516e0e0945b0385479683491e5073951860249214a8a70f04a29545f80e6116aa2ec0710461516e02380cca8b3070c0e080472255515e82f83de9c2338445aa8be1186a4c3ca2ac2171d0d514e1df8bd4a8a344242e3802101c1513e16d839ca89b4fec18c544b873a41a412e85c6a2b30ed48ac544796ca4c0c55b5427839e074403780e0a43f0ed417b921e8e6b012c20b46ff803a05d214fc29f0dfe2e9432694270cba2e9416694468dff0a7c39a86fea8371a7c2e3473586e60dbc5aa8a8b186a021439a941a90b3019c8c4473596aa0dcc5458085139227341a9870b07a61cd482286f90de60b6c17c858500fe18d433e85c70cae31842318c610ab6190433186350d1e196442b88590bd21fec80c822b09ee11dc3898c6709b6065237fc29f0dfd512610b8f248b47168c63046ff86e60dbc5aa8a8b186a0214a0d825907a60dcc5458b55010a0ed4385904505ee0a5405680f30ed61dfc9dc86ff15fd511ea238aff01663a6c24a8dcca88f0edca10c56b0386125474d541b85962f8410b94099ad24f8c74347359392273438583d3208a0b6c17c940915fe506c32a86570b8e45e433e8734a837318425f80b51d360a1c6e8540987a60ed43859409097e12542b59448a353117c8d48454a81306f41438e9aa7c701ac864520f8766157c9ef81b32842319a4a2c76d0f3e03cc12680ad03f60a5237fc3d30e164f8c63084bf0c963b1214fc9450c820e9c1a9837306de0f7c3e987d50fb21f5c3d8901910b608ac38a87190d4e152c2af8557288e1bcc907865d0dfe0a7c1ff940909e213dc5168ab715e6132c0838085162e05440c6429f874e50f45dc8c4917e20efc128821728860a7a9afc6632195483e32083a706a60f7c3ea90190e2a1a9c38c855b0abe155c2a587d90eda0dcca0d82cb26be28b455b8b0d162602141ff84f1241e35a429e83d523fe073a9afc3a706e60d4c1ef87d520321f643b69007076a190438c85570abe156c2a58c7d027a07141ea935ea8371c2c1e9935f283651261da81c505f241129afc0ad26be031ca0d535fa8564d7c5b25447a87e500c1da8641074e0d4c1ef87d520321c642af854b0fb21db41b9870b07a6411417c8ea9050e0714a0dd41b14593d9e25f8f66a88b0b24754543f859a3aa2a1cc4bf1d95456614790c585ee0e724a2c3a706a60dcc86282cd07be1f543bf901928723aa437c86f30dfa45644a28ea0a2b30e9c1ef87d5203245641db9409287a02142b583df0fae08ac3ec876d07aa50faa21c6631d4b16141ea90ca928b193432386431d4a3a9c74f8949128a2b2c34a85f927be1acc4328820a8831934750543f81e203cc06a80ad038a16140e98107029a0632a1ecb6b165241262ab9048a2b34c045d98b650c9a343c04287191b2a2c342a5855722b20edc63e943b827a0712a1cc373285629543268d0f1efa1c6451686f90aae502454e50c5874e0d4c1ef87d50fb21dfc80c876d218a50de1658e9ca86b0f7c3ec879f0eda1f5480c83a7285650cc5b28c4517da021410b824903f60a4405680f2a8670f7c3ea9431a03250be1d39300a8574c0454c50c58e160f4c980942b27c650bc862541ba8362adaa17c25907a60ed4385904505ee0a5405693b926be2ada862c25907a60ed41b9870b145a157c86281b4a85b19f42e3542b84b20f4c1da83730e162a645b2808501e6431605690c4a843041c35e93f8a7c709641da80c7218b411417b82948497285412590c4a59b15a49f145a3897e168a862cc11259a50845e586411822426c3ec885b218950a605b92e0a84319041d39421183e50b45c68d0f15ca50a436e86df184e30141df83dd0faa1f5c80c822b0e321c542ab86a718460ffc27b8107026229cc1ae8151031a021459f5429a842307ca168b8d1a1e2b942b583d30c820e9ca1587190e2a50a42ab86a70bbe308c32d83ff0cf613c429e90caa85b508460f8641074e26044c286550cae45e4a1587190e2a50a42a585570d4e189c61185c707fe1334278542b9102216c37fc5850dfd50a638a86a70e094fce32993f2a59b50a460883a7259a2f2c84d87d520324c0460f87d910b61dfc4c08985200e2b942af81b320661a9ca1587090e0a1ca4a16840122f2489e12e9226a85b) (ReplayFast.packedGroup 6 0x526e10386bb062d50061da82d728014aae0ac92aaa90b106c2574e278836389a986c7bf0f62085c1ad930ca8f306a4835d06b034551de05690dca84b157c38c424b8466092c50a947b284a2e94a4286630c9a0ec4a3c8e5d28ed5216752948507a650945d2864d0b0a034c375947915fe0edc09791f7266a06f4a4cc1d1009244aaa42d425174a19345f0825128f221b4a3bcaff23ee3182a35c61d0d2151a616c9044a893157c1d99381036550962c2902f284950a61659448a84b0f544e489cd0e1650a482282db234619f433d85c7290e19f44e489cd07aa1c2c82282db0cf6171c3949424a3470f54385904505b209642c280d31d4a1baca1a943d2346074aa1ec0df293550d61028133062d50a65f080db059638423e8d2e70fa2098a99fc139267d50061e7870b277605841ce918904b601c40705381a0fa40ca999c0d523114c7693d9304a61b4a5c1c1829ca5670814888527b83a20284a1351e58b0a40ba8d4c3c12136094498e87d2a25f0e740e8885d814e509a396c1270272009a395c0b528ed18de82f83dc88db1f541ef4401876e44ba131c55b0ca650a2119c46d28f6092c50a863701a63a9437586db0dbe21741648233074e514c1ee87d520324c043d4822d285651c4a1e82630c9a343c38c854b0aae2c4c5f883b7025e0714056933284c72dfca348b988467034c42e82c91d4a1cb439586eb0de21c2ca4286df04660e9ca2983dd0faa4064980877f28564c342009435076e0c4c901949525320e742d585eb2932098ca3380bd0949100638590570daa1b741d382d923ca0c5c08384010a92135409e90432931100636d86dd08d245e42009401090646a28f2c2d924060bec27b84d50a924426235942690bb3a94396872b0dd61bc41659108846708cc42e80712311442675286df074e514c1ee87d520321b6c9809109045a50ac36f86db045a0ed41d3945307ba1f5480c877f0e1641a48f2927b283e081c1cb825d253249fc4839178a2133a9436f83b5074e514c1ee87d520324c043859069076a0e9c36f945307ba1f5480c877f0daa1b6c116942b23ca49eca568205040e09748bc910901224e028f2c70b0c82195c32a91e4a303217403891d28ef716a48c04637942a092ca3d846d28061cc43948663074e18dc16494a728a60f743ec885b0ef6187434692b30c9a2dfc5cc946916511dee1d3945307ba1f5480c877b0e0942b6856885d00ea074aa1ad4991d2a5014a47530d874e152c38c864d291e3a52824c3a7209222143ad909b16fe50645f65049a6022ecc824946a8c6f1cc43948663074e0ed4a53945307ba1f4c3ea87d90f62425c3bf901910b64c04a5594b10c3a189c34682cb2566190431b942b283e093c1cb929924fe2bcc56c930d156d507e14980ad2772507c5798ad928d22adaa15cc4517da51a45b2463785960e9ca2983dd0faa40643bf83b5285618dca56542ba85650d2a58c3a70cc6514c1ee87d3212e1f5480c94ab0e0952be320868ea95b507c1499499015a4ee2a55c6a70d7a1c5c29285210aae2fc4a54c0db0965529e16b834b0692529630a8075045d528e12e839ca943093c1ce54258d765092a4fc657280150ae1d3942b06ba3112a34c21706b63c5a31bc25d0d0511b631b8a15049651ec2368ea4a3cb1c648bc854b20ad2ee61cb838d23c911b606986df0db61bc4375872b0c7e11b45dc82cd28d152761cb838d0625526e06e8026a8d30f4c3ef949b28d216c42d78397071a097c18a8313009a048c013549b87a651a41cb838d062a0c4c0269203213e024422d4bb981a611b437582cd0dbe1b6c1e98bb8a913073c82d8174977351a41cb838d29291dee35386bd0ef51a9616d86a48ef71c5438b864d0aae2ee231bca15049651ec33d846d0c6e1ca43bd94890cb5526655b8a2d06ce3a52a49c2b723a51dee50a824b28f618dc394877b290f18a4a41474d8e9a472a4a3c02d0312091c3b0477b942a092ca3d86370e521dec33d867d0cc611b41e9870b2926251ca438704a92b0c4c18a804d041d521e1d3861d059a521ca3894950c9a1a3442b886120321d6ca1e8719278a155c624549597322ca4a4a93c4928f0e9c35386b7128e193438a9485110a171c3ad89a1077e0f724a3c9471296171aa49c72907a60b5c1a482ab1d39521ea208a5516520d9c0428f4708a6363231bc3d30c6e19ec33e866308da521c31486bb0e11523e5cc835d14a9521e1d3870b0b0a52142e3894b20ae1934a435485928e41a468783b712051dee331846d074e197425f8e5d176619341668f628e5f19345d9463785b61adc3bd446d8e5e11b41da80d30c6e195c32a863f07a61c2c2c28ea520d21bc436d917907da415c24891a88c6f523c1d3863701a5501e35386bd0e2e40cc2ab8b128c6f0964a0b83b507a61c2c752904720d21bc436d86d522f244244d09381077e01ec1ee924b0fb20b0c3b680d501e111b6397846d0c6e16a42f485df0c7e12fc8d446378e5e11b432c85b30c6e501aa36c55b0abe2c32a03d4390c7e09641e9870b0b0a3a9482386eb0de212fc8d4948509d60c5c1409468a3470d14161446d84b20ed423685af0b62081c14a86bb06260c5c16c94068c7f1b748d1446d8e5e034c38583d304b20ed4823904520d2523416c83d31d4a1bc436d86dd22f218fc23684bf28da009c06f91d2a91b)) (q (ReplayFast.packedGroup 6 0x419a1a3c2d7068d056e0ad8d8b0b4a2f840ad82cb2a260dbca2a8c3490b301a442c5505815a5412a8cc1cf00de0742a8bc3b5027203040de55158122211402081bcaa2321e480b9270a94f14f40e752178c16432a735c3b5062e0c541029480845b0c84735415b8b4a0b2c0ad83b5139a2d546658e95045a0b5c1ce92172a215026038934aa42f3a5411682d700ea08bc3078e9f0486091c73d8d69040a485ca1b422d842a08b4a04860f048e3a7a0adc15b17c1432601f809282b727345aa945519963a547438c3504760b5c1a38d6900d250dc0ad94a69b170dbc8644d7f9afe362a9e8c3b5243e09fc18393d0a81b15a4a0655138b4a2d52a88c34b0396543e30c8071045d543626a85489993542c13c839d192608ec664550baa16090411d8e78aa17359c11a8d64aa13542411e823b1add542674782471acd3ac63378eb08ef30ecc3bc9042a4d70ecc0d7944720fa49aaa6cc6710c96221c72e868f0ada0de442a81d10f625362a83c2fb0739467e033919ea86f0ed403494370121540e1e486792a0554163c293b8a86f0814a1b55038e42223c3da94e0aa030b5c36f8348a9a32f84338873f29a153fe0348174a83f0ecca0f54fd8eda03c2a7dc03f0519529e1da839d294e04cc88653a3840a0a3c9d1828ca9f3003c0ba512f8b0a44baa7bc2bf05721854a7ac06b04614326864930f00ea072aa79c4350c4953c60208316a8ff0f4ca3f54ef829a4622a76c3d1208953ae04c8d68a9d305340e954e18cf25382a73c6e529cb05cc1a5543b8ad250eaa71c7d3202e4a026e2c085010e2d7a6bfcd7f04723712a70c0db0549533616b94b3208e1c34a6654dd877e0d741ed45a5a95e1692a6dc3a5201551ce0839472853b0a741c18328a86f01041884a15810a022454845a5884e0b8c2d28a1529b61cfc04c8d728b4b169474e836f286e1c2c1e99469084e3a9e1e985850fbe073c0e88175056218fa2d2d4dd286e1c2c82394370e160f4ca34842707a60a642c287df039e07440ba84fd0c7e1b7419882b11d4e3a1c74a83230b4a181453f887106ce1e7411051818b0a0f548c054df945a0d7457954dd884e0b8c5528a1516e6536c04c83671ad5536e5528a15010e31eaa6cc0d50545535e1d38716a9ab1b9c86554d38aee4faaa68c6851db9533e1c8927aa99b0b5c82383cb0e1e08a2a65c1630345532635e8137062d474e30886e8a3470f4ca34837323461aeca1a91d2a3470f4c8d1947f8cfa19eca3f54c7842a198c15254c58c6e4c0aa61c3d30cfa0aeca60c6191d4952fe1e9858520ae171ca1e867d058552f625f8eaaa97702b414a54b9816a3ff29ffd3ff01dd52de12a8667054552d61c98294a9330e94981548d8cc61b0c752442786e6109aa22c5370a314a062bc9280a803336c83450ad809613ca4cec3d50b0a4c724a2c06700de0682213c427128a0e9ca0083c307ba1f5480c83a72931109e85683a7084e0b5ca0083c3133a0f72a00c945059a0b8ca004427874e402c21351d3a87a474a213c2e30466251426083a7084e52341df83dd0faa1dfca029445156d52366878af2884f2e64a228b28823f059c213851c823b047c001811c933b1f4c80b899ca8fb14dc2a184a4a88b0d6c75552a183f25202935d30116c92516a578944a07f0ed41e89305207e02ec06085350a761f7ca348026933b0f2c0b0834b0af249aa4a2c3b5215a0e9c1718233133a31ec4a2812f2856321480d862316e52516171823318f61cfc12c83b51636157c9508c5116e6188c0448944a543336c8234945874e4f141ad87d50fb2251480c92a0933b0b8c11983b5133a04bca1584c31d360ed44ce812f28561c2c8569047291a1c2c1da83d320d21614a4b91a29f8f41f49dc499da15a3f1c9e783bf07a61c2c12c83b5074e267457989a10abe468c82286630cfa19ec16d901d0b8e1904103828f0562474a7e3d3cf074e0f743ea90ad1f8e419c5798e9525f30d6c55b5067a0321dfc2af93b90e3202b432090669f8f0e9c1ee87d520321dfc85683d30e1651a41da83a720d2501ca1a8fc7020e474c821890728793f1e85683d30e160b8c119949b062e09fc1408fc70cc619f433d947f098251f41f684a09f8f1c2c1da83d320d2468c1f68fc7291942b6856873f25f25112a0fd0190efe0ed42af929927721c641cb80ad283d4be697c94af874e402a97cc3b5215a0e9c5fc909b0faa40649808c8525f204bca1552f9a15a2fe484d87d50efe0e9c97c8b1b2086041ca5754a38e1e528aa59c3b5040e1aec18952f987820ed416b83a707ba1f4c3ea901725322c6c16b83cd02c24be41a55499876e47dc982903f0a6a152c38b86a724fe4cd41c894988eb31d6407851ad82be46b2a57d09b0fb21e7c3ea901905c6285458d94af206607ec3538316a963019c04a54af98a231ec5b9835b042e022412452f98d864be2856d0ad05920b8c38e940184665002a56cb7f1a1e2b62a3ac64d04a209c2a00c4c11d3542b6a0090aca857031ca3a541f8c8240ea856c58507aa4194a2982e30e3a08cc1d390ad17ce0f743ec876d01e2022459850ada95a42b484d4eb788363ada856c3d50b0a42b433194530fa61f543ec87b10efe406442d82a3049e0ed41d382cb260250aca57941ea95b19cc171871d046613041658f64a9570f549ff54a7876a0e7418882052219) (q (ReplayFast.packedGroup 6 0x2684a378c44aaab230ca378a98aaa727344e4946f18c15546a8a80df2a9f01a40e5551f8a6a0744a75d1690351531e428815b076e545436794c71ad23a84326951ea49b04bc9269304942b525c38e815b05c60b3450a94eaa92f056c1669496aa9b417c9ed54df9a1e537aaa5cc6f06ba2a92a63d533298d55260ad8ba52a8f1934aa2c3c725b9550e12f80bd22f955061df83d684d309a438a52918d4e4a42a9fcd0f156d54f63118692aa77132ca9cc3ff2141089e0b78226aa6f1cfc7a855358fa23182a99c5e70cb554c60fb81f5057517be18885ef041d54be2f5865aaa5b1b1c393422985ae1aec35b82288d9f1c3c367552b899654a62b383ff09e1549e2d9865aaa2705bc0b58026a89f371403a82b8a1871c34a274e11808e012418b4dc5857e0ae46b7c61504612146428836f02b60b14a898e110e3a21441718dc49acf159c8614d659ade359c11c8d64aa4b0f5493d547b801603826e2ca151ad251ec04c4a15a8f628546e28a40a487029c921551f94aa02145944e1182b6109c1628e109c37363c70d80e31bc953a606a94e8a6670534999548f90b2024a99fc56b076e4cfaa10d48f17494fde192818ea0930e8c1ee485182b650849fb870b10a20edc2c283d520d25044a8c952504a221b4a8f946f20923182a92c15b174a109c0ad871d076e0b8c5d28a55074e08cc84d8bad0faa1f643eb808720321db411580f301e24c0405680d5176646242b5814d038a041c0c7552384560642a37d411076e15ac8fb88350cc251baa10c851076e056c5bf864d28220b245f08ea1284241229fbc73f27ed51bea3793eea9cf0f34a7349eb93d627bc01355218aee1b1c93884c702a21412a8fd0570ad627ba09ec6bd0ad204f2926c5ef249a0c429fbd51302b6547c21382c901a64ef430893f71ea24fc4a4745ef862217bc18a551faa26056c06993bd0c220b245d293f7a2ea4fdaa8ec3cd0691546e1e480db0cf215e423187b8a3f70b5c8fd551382b6530a09ec13d203d531e18985eb292952b605b865304e5519ea33839ca7a309448a551a98082050a428c15b10a22b2c56c8aff084e0b2474a949729be52ac8d483cf042a5402428d3d1295a157c42893d1084e056c1648e95295a0f041d2948f07ba3aa43e9873f0f620f3ca5586df2a02531c752550987860f72a7dc21f043a4b5a137c25104dd52b60ad94aca9cb02140c653d182b62f849e88ba4a9a321ec1ee54c38592525e39f8ea8a92721ec819548b85ae5392a3fc0db0ce61d4a9e8c0b304a24f428a5c3b10e36452c9f954558b0605cc0e95437878a0f24628431f863e1f22a03c78511211d163a2808aa7a350143c187ad10a54e069c094049b13090c78e4d83aa1e0d2a6bacd831aea090c6c453a38a8a14ec2794eafaa1235ac744823f1d5d4aa62c29056a42f182490b528b8f061db48d1c0db01dd3bce1e4867125153b862ac91a29c232f8406d8e109aef35dc77992a91b2535de6bb823f048a3b8293ec57924f9492e16b83cb0739483e2ac83a52347044c0d95159897e3a6a0b2c165044d419e6cc8f25046e3be26bbcd77047236027d8c417248a012c1464e6b876a0814a7d46818c2a1a022d2c58302e2074a0adc15b07a216926c5c53f017602aa664c3b3260516960ad83d50b4a534463746a58766410a2d1c4d10dae1adc35240098ee600220adc15b199239ac2d194931d4d168e735836f1cd6168c664815b04b2362c30a94550cfd362e2d28c6f0b4a056c2d18259057e30d41e38d8a9cd7056c66485a3249616944e489cd02b653342d1815b04b216946378c35078e362c15f873f139227345aa951d1ea240fc1af8a8a9b17168c0ad85a50cde362a2d1ccc902b60aac7358ea702b639ac66482a90b460cf4823854103a5168e39f85a518de39ac61a83c70cde168a735ccc902b60aa41558e6b23120d147524e6b8b4a056c66489c9139a533439f8c6f055630d41e3866f0af24a9c7f18d4f110e222c44784bf0c82406442d948b0d222bfc30e83b3280e1c22664c15b04b239ac15c9083199216944e489cd076a0b8c06f945520ce1c2ca61829f28fe51a48ac90b718b2130410385df0bd250f4146803f1f62188c5aa5067939a272484182590572198c637867f1b16184483383c7287a30d416c816b06a139ae0ad8cc91cd61614a4b8ea781a61bcc7524e6b8b4a3324637873f2a26198c2d183c706de30d22d1c5a502b62d5412c83b50af24a9c443888b111e19043bf876d10b6168c348862318b20dcc5458085241e03cc57f80ad27a20a52664c15b04b2332415c90830b4a27244e683b501be0374753870b28fe51a4103943d051e0a3402385e71cd53a9e2d289cd1392056c664908304b20ae43318c6f20fe362c1e38c3505ae0d2430893a29b1715e406a89c9139a0ed4953927d1116118c6c58c6115fe50ac09c8127287933268d185a502b62d541da951b1d4e0b5c1a39047277650dc6648ccc9d4f056c2d28ea70b4a30d40ad8b5513922734a8e903f15160d7c759551d986a31bc1e3866315fe0ecc953888b111e406442d94070d221874384551ba34616940698c6f2a2719bc76e51a38b4a056c39f95011d4f1c2ca3489c9139a1c2c8d18ea6a8ab1c3c31a9158a747411c386870f0b8d492e12c870b2986411c925945d00ea4622833c5b30b520ed49d14d8b8766) (ReplayFast.packedGroup 6 0x408aa1fc66f1cb950ae0568ef2a04b4094150540382ce019c0d352fd807e067a821c3b928550cd697e904302b60cd46158b7318de0d841d083df0faa4064ade5043866a2dcc58d815b185631bc1b083a107be41f4aa987d50fb2322c642877f20321e7c82195592066041c35393f918f6188c126c08904994bf619a815b0c430b346158b7325fa2f0219ac15b066a50fc3108c1107860e9c1ee87d520324c0497ad007183d18860ad833515ca0eccab64335a87e56d475494030c4250fc0ad833529be55c4aa4957915fe471caa883ab20864c0caab855f0c820a0c97a810718c2319c38b95c3ab3e1a9c2a19192aaa3096457f83ab2aae4bcc2af92f518ce222c38b86a72aa10cd619a83710c423e841b08aff2aba15e4337888b10ae1c7c34886c30c3a1c1a19ad43f2b6a0cd2ac4ce5d16c94f862b483b901824f8219ad43f1d520b2c1e8815b0c42570c759837504b2336c3378edd2b123b2c1589587097e13040e581d1066a14d429f839d22da02ac142951308061292ae1c36106ca2a2a6d7c2391b5d57061e3952cab030444ac052fd83fa4bf2adfd3bb05524d52aded301200e321217ac3a105e956ee3429128ab7317f4300868cab6f030c0df55b5a00e50e2ad9c7d3202e3adaad8c3a70e3156be40a8502a21314fc884551b84a2546a9ffc67925294c561ac82f4a4d70ee41d69301103a3184633813128553f8e80c930085cb1ea43d182e504e12cc625f864b1fc62ca67f0907f0ec51a6e34d86c08e5f192c397462196624c54594858516aa2adc1d2892b1252056c59f83d30abe41f49358b6b0ace511c52091e516960efc1ee87d50fb21dfc80c876d10b6410c81993ff0c42041c353959f0a8613d2a23c36328ae0a6a9b6c2d1077e55049b6832a96632d5459883c1156e056c59f83ab16520f743ea877f2032511c59f955716d60eac9dc9043284a40cc05681070c821a9c119840908160b2c1088290ab5b464c2a1959eab5702a4acf55a99cfa5566aac9042a6df0d549b7559f8ace1294acf84a2ab4f17ac32c55a5803a005c07055a38dba45aaad0c6df2195567e1ff84c0ab3b0d64196559b85461ee43d9852d0f4556662b38549091213e2acbc641052156561d581110f7a0a6aaa9c3b32aa556460238140a62b56445b950898756555c8449314ab271a8c26982e0ab23056c59f8ab716aa0f0ca0e8eb716a9563e08382f085e70b4417950638786418a9b8c2d126e1563627984f50d72104aac5c4c11d9554c61e885b90b7e19fca98557182b630145798c35075655c29b8c35526e156264c289cd0af20f0c392941d120d561e2dc85bf0cfd561600e800f0195560e3588557022a4212a96c5772a5953161d294c4aacb410c81981072ac9560608a8b12aaff0eb4980507daaae41f440e557d8b0645aa945c3a5016a4a2c981541d87665072abdc36323360a6aa0ec88b11265574a0e5579875a402aabbc03f019555d60a89118aae70b741a5479b87ce1e6a3b7c76f07bd55c68058c50aadf034c15891d4aadb402c60854d5879e5352ab5c60d0b8d55a606d8673096551561e69454aacf0f041e48c6ea86f50dc5ea83c717f11e6e032879b24b95596353901eaa47548c3c0556397320d545d2555d87665572921c2b105910ad615a9242aac3193496e5119878e1b1c88c9270aa7f043408b874e965354fc5944d83a6aa05846c193baaabf0a342f5955e8e571cac44045d78bca084216fc2df0d6a175aaafc04304210a96088877885430a941bf82a0aabb1dfc80c904305da40caa77d4ef06594dbe9b7882aa62b046498a555b8d721ad4443555985de40ca310c6410cae1954310868eaaaf0eac2ac811903655536aa69404a7ff02b49ff55518766157c0ad877f2032332482193b90e32318408380ad0c82554427b407f80fe51ae382866328d518868bc8620a573157c08c92b8a0f70ecc2af877f203241eaaaac0410281554e664907d260141ee9dc907b0e31554614a840b08120842aa5c15905c155263be877f202e1f541ef92f318dd482602892088f7b1e043de82f0a9f3019c07054dfa9be30141b08c34a9bf0d5c1ad8c10a98f003c00b8090a92f1ae42e3542d87e60fb427854218092011c18851c7986a551463750558d860cb275bc3c3254d28561d18270910f19eca16429f853e53e40664275874609d2428c315009a0c4a14fc01500160332125c03f238d056e0ad885107a20b8ca4b871d0b0a073c14f824b142910c604380f0884f0f44aa842338ace12942a184f882b721441718427292e1c748ea815b0466130474d83d1055254020adc431084e21441e8949723aa03549e7815b05ae089c82a82cd298d10c642883d1292e16140e7871d084e0b5c113935d02b60b8c5d28bbd046613042188eb71759109e42883d1110e1c74385858523aa1f7c0e7824b084e50841db9553054e0ac41ce863f05b205d2a10c427110e1c7442883d10b0a073c12591d501aa0b8c82a82330982537c7555055a0aa2bfa213c8870e3a21441e88585039e092c0ad82e3174a508411984c11d55092e42883d105c64d3c213824b18d6316426092611d6d221e39f8eb3110e5524aa58c50aa93056ca1083b12016552461a488782b621441e8934f084e31ac5d28c3518de15dc1e3866f0c9a221aaa9ce95076e21441e887d12aa6332c834955506ba))))) (q (q (q (ReplayFast.packedGroup 6 0x10e40c18fd3232a39dab0ed2890dd1586e3258fecac33158493c53398ac213c429e859ca33b15342b79339233a162a9f3c3a10c9a4f9ab0bc561203d4dd6006800b011e4ffa426d3750cb21c3c426557585a255d2b0ac3530e09584e1e8858523aa073c0ac943cac230e9c32692c12091583e347885b10654b661e192d8ac1b0d541ec560b8c1a10aa96dc81d0d624b6ab04c3ab0365581e3ad83deaa030dbca80532b8ad24caa9d9c24527654aae09292aaa82f0984a0b546d8aa251b2940c3c925014e1e1db9386ac0b15849f253ad80724eb29b3c3ab26cd1e560328794870f0f141c356038aa24e7ab00c3b70e5a4a8418c55ff878e2f3aafbc3a52bed57f61e183c1077e2f5aafdc3b10e2d0ebe1d781b4a30b05a48c255f98dd21c12a64c373299157de8cd81b49b1f363c11b8f18aba3178cae855f58bda105aaf9c77f277202b41da95f185260e5c94c5015a5324ee41cb90148e6b186c2e3449989321cd2af7c3450a2d57b612282371e6d57ae35d82070be557a63ea83d8ab973ed46d195cb1b69579e2a1853909e957968ca81ccabc7538c44855e187220e2418955df8ae60f0c73055dd8b22576e23f83deabb303f40a155cf83e6573aa12c1e728494ace1da828f25660a4a729c0a7073937e672981b11bf10b6600782d9025617baa1dc3b72875473e26791ceabaf021c0c94e9f9ad23a7c11f8e86abab10f47d755d38e5a0702ae8c04b082957261d281b49f6b57247da84391f91573e0fb828eab9b57246d195cb886e369aae4c43b087a3ea2ae3c54f0a9a3172ae2cf491b2209047785509874e5422adec5e10bca0c4aaddc5e3082956de0278316ab6b0f0ca68544d80a251329e0c573278143c68788e9aaa1b0b64a8655978df20c62a86c39905b65432ac7c373035156261db92a1062a0c4c0f9872caae315ac24e5567877e39828e7c2d9239d197e2d885bf0cbd558e90184f8aac3079c0ee8af6a897079c0ee8aaca3bb3a941ea9195039d43161da944a9e573f147eb843b1b591cd62f487349dff01b4771c0430129367e02194b086030c048624d7d8e160b5c8ee4d79832e073a6bacd7d1b3e35e411c82451ae9367e6be8247047a35d26bccd79047e3b8a6becd7d1b3e08d41208d749b3f3cac11b8d9e9afb3bfc775823b1af95546aa89561047209146c355619af608fc77455519e1236d411b8f38a89b0ed4025804f289955261cb838d06313c76aa48f171e3a091c6c05549aa92364c11e8d8caa9308fc11d8f4aaa6f058c28c434780de01c41a3552d846a39eaa40d06929020e72a71c8090b1d537e43d83dea9a30e9ca6894d6a9b3379c1368ef0887f021c21f54978eb20f7aa3dc56f0a0150de1d88b788dff005437f542583c622c2a0dc6b5292d4be697c81d2a7ff428c0d453f187661dfc80c93b9284a02b4acb5071a0e24c029b7d0710e314cb62b481c2a5f30d041ce4335866a3dca5a5d4df16962cfc1aa8b54a58f15a427943359a660cd294bc0c1025a06f2310c3d527e20b040ba434186821882935c3bf26dd43c68788d8e9b6303a46d849c99206076c4e451c7920e076c4e65117801a51ea7cbc19b039d3d9ea6394fe9e8b010c0484dfda0ae506c2a44d33aade0b2a698c45b0981322ea1e93948d432b940ed8c108c4303fc213c6a105c10cd6213833518de076c0f083a716362a943109007214e3214645855b0c9639743398bf907a24d3c25f8c8d08c615d469884c726591886213833518de078455281db16362f043e88c8523ee1882598c57901b64ffa3e0c3c70d8e54b488b9296884f109c1a98dfd286e15e43e08b3124d6471ca6c80d526a92cc63e0866f2ac234cc8038b308f830cd4a1b83d1084e384c9a78c6b15fe0ecc33783531cba31841b88c35078e4bcc363888b111a41e43dd90190f8240cc3538b550c4631641b98c1105a24ae41958c670472563c9fc4dfd87860e9c96c4d33866a558480395708fbb538c1ec44279bfa109ca1b83d1258e0e9c3ee83b9200e12fc7b38d331f2e41a47a29491207e537c33795889e8b4d54158814a8fbb0f0c19a81db084e2adc9538f4511264be43ee52c7a86e109c1e8934f0af237f4635926b15fe2d547a28c3525e61b1c44590792032187481986a70e113d16337816126aa3d14a9b8f7f10fa3c94963834c9e8b19bc15482b11e8a0d347d292c7847a1b0c83c526b87a24d3c63589c9139a401c853903f18c212fc6338c110ab6118c69884c7258e49aa97cd2f915e550de16595baa25315ac09695b69bfb109c19a9129238e076caa483a707864a9c96e88931bfa1f72815d02b24e1471e5d2864d238d44a619a9437084e4d5481780d501ba14d4a6c81db2a92558c894838b2aa2516a894d355277656fc15b9128aaa307e4aa85563a5d6252aaa4d2eb159553668a08ba4a86f0b24add4dfd8c9a1cbcab191f71719109e6fe8426a50715e43379282884f0cd47099561200e55c432584270c96156cab394370ce255226fec3351c26558480395710c960f34a6c8427897e3f847b383b9050e109c6fe80e91b655366a6c956797c2078453254d9aace5362ab8cc6103c22a62ab0c3352ae22e94ab0864d0cde0dfc347875310ae0394429c7a910a555c60f092eb14a95586ab08ba4aadb0e9c1aa881d10f64402aa8c38b05ba20d4a1e55499de6397434780e506f2) (ReplayFast.packedGroup 6 0x1a0283cd23119413466026922e99f7350c8228cfa92ab215469a86891a72411467c485599f21bd48228d1920f2179430e84190e1e1c342a083990a8a07cc31385c70026175c9e9866f274e192c490808511721a441b98855202e54dc4f395c129a6264cadf8954a74f1c3c38593a6a7a71c2c4fa864b1a7148c68228c94a0f332742298d19897a1bd467c4cf7a0f233dc7c3860b0c1e48241718435247634649e992311a7e3274a97ccd51a0e33bc0c587c299ef346467b8fa68deb151c29d90450dea12929e9c53b0a8a4f4a83cd0791a3233dc7f78d20a0f333dc68c8c9d0876347a68cc3951a32019c2a08ee380d2074a68cc4351dc51e6e0f6879a99ef527483c8d191f0e184c69d85f10d1233dc9cc8d389a3342f468c86891a2e41146795079a93a10f40f9952f086a3bfc386870f07de171c3098ca320f23252a97d49d087a10d490d806d1939527669a946183e617949bc53d580b2060c7fa53a78cfe351a39ac70f0e1a0fbc39a4cf78e1e33f49d38cf6a39710dc8e5451f8a3e10ba9bcc70f0e1a0fbcab55339809209fc895531b805610ec3b081770f2a038c0378cb0a483062c66a5145831232ea653c5cb0ec100b6015802d194d1fbe83c8ca28c0f01bc21c860700b6211c425868721f61fbc1a79145084a00747fa831d09fa05dc0ba51078cde2fa2685c6891a15440e23a83f8a08b1c3c82250bd8e1e1c2c9d750798e1e1a246509045850254ba7fac43d24813fbe69a843b19393e9e64e8d1f087234527d2cd1f086e34527c7c541072a073a7c3c70f0e1a07cc1f685f10b8d3dbe69c937d1a593d4691d84b924893cb62f696169e2b1bfca134f018c96580a744c5cf086e452217dc2fb01f5127e2b3849f09f139e66b28245047e39e273ec1db260539de33884329c970ec4326960290eb1f6c40488749c43044c0ec86a51877423c9e545dd8bba440a101c0390bb6080a5fec3b5208a528c341409780d2010404b4b5996b23f4a2ffc43507fa17fa5accdbf08723efa547c4690945289e48c891b06aa244a444c06701251e4613f92028deb09fca3045ff8c1618aa2e4c4530c5510be303910687fb06dc21783fd0de23f4a1fec6f10dea3e8437886ed1fe21bc42f283fd036e182c31485e31f7e17243c486871ee63c3c01e8099059605dc14c87c524ba0c74a7a8f3e8b931bc437686f50bca178c1fe8fbf0b923c3c01e8f5124523dba2e4c6f10bca178c1fe8fbf059a09949d28f0e836f178c3788fbf0de236fc37886f50c5206dc7d083fd0bca1bb401884391e1e587c7f887c5063a39da1fec5e50dea1bc4b1086f10dda177c2f18fbf07ca289c2f285c90c163c3c7f88fed03d608d401e82eb0c96190c3268f731e7e080c44494f50f121e447f786e5217a3f0c1fe8fd30d5217fc41d4a278dea1bc47d049d98836369a4ebc2ef1c951c8673e8e89046e35aa217c629085d086e1ea81ce836f178c2ef85e50c52172437a86ed0c161bc430e81b7144e275c10d8b3726f20d6c5fe421b93ae1bc430586ed0dea18a42f285df0bc618740db8a27074e172436189d906c2086c7c38fa71f463c041e183e50d56192c32181eb25a248ac3e987e1202e20ec334872093b32d141aa8f871f463c04325864d2115086e4eb86f10c161bb437a86290bca177c2f1861d036e289c2e483611ea23e1c7d38fa31e020f94355864b0c8607ac91587e110762a3c796821b13b213f461d4a8fa8ba424c98d8e211f1e0aac2558fa493b308dc3038da11f863e3a4ebc6f10c161bb437a86290bca177c2f1861d036e289c36186df151e275c5b083611f41275e30e86c30de21bb437a85c90c5217942ef85e30c1606dc51386e50dbe2a3c1d383c316b22d744eb89d906c24b447c38fa71f463c043e986ab0c96190c80b922b0e421f84645c66910752d66378860b0dda1bd431485e50bbe178c30e81b7144e0f0c36186df151e0e9c2bb92d511162244449901910121d6c40e930125a22d6c5ac93390ace2d7c27893c30a7a40bc51d4a8fa0f23062513cc09144e1b7c2d585c9151e316c83f866f1e2a0bac7fa4a8f98b626b44d48f871f4e3e8c78086ab0c96190c91587e1107619a433f8fa4944f2d346048c2d06ae3e820dbc5ad0b92289c5478c2d169a0c5c083949d05c61b0c9bc835f15064cd457b855f07663fb43268b9d076a0a5405681b70efa1e0c80b885b19161b748378c5a99171ba49ea8690951f0b5ca598b9d0c9a3fb2513c2e30b921b0c64593792c3a58bc1b38a790dca1b7c16b8a8f152652cc18983c30aee29341db87230c9a289c4459019272158be3618a3b168a1b9436f82d716ba2d84189931f076e075c557561d86b60d7451d53799f0e3e8c780864b0c9a00f49bc4c8b862e041caf085ab0b6216bc2d68123266a04ccb0e831d269e1ba48ea8c8b01a518de7fc81df0c6d5876b0e962f1fda1934b198ac315d60b5ca5956338aa23fe40ef96318efe20bc7fd4c3b98761b9436f8c78987730ec36e8c3eac5f30f416b8fed296619345d6561d8d86587437286dd20f230fab0ec5ab0b6216bcb0e857d0e72322c9e3561d8b5a587298fc3c30aee4c7ca84562d8ac64ba273bcfd3232a424c73b83211e7d578eaf192d4ac5715842785629846a3612b13c10709ed58962a1853909e1588e2b384f0a207440c1fe56219f423c3c1208dbeac3f)) (q (ReplayFast.packedGroup 6 0x171601e85dc87c70fbc1f683e32b9a1d346da44938c9627ba1f1c3ef13b21b8c24983ef1b4e36ec2ec87430fc228344fd84d90b8a15c420e871d092628342a6889907da0fbcae68db519360f8c2ff8e5f1b7a20b441789c70d2a21ac3e59019074e18bc38c47e583ba00922e2ca130b7a16dc2e247e18b6e0fbc6dd8da70dc616f41f987e11b7a145c2c0867f1b721a5430185d907c619bc44d866510d51f861f683ef2b9a17fc6da47438b5e0fb41f795cd1b6a16f41f9885509e214d432c8db70e8617fc28b474d8dee2d623a1c64b13cd108e2c084228dc70fb46d1449387da0fbc7d3849309d22d622e2c67f0cde36e2249cdad07de0fb47d784391f8912463619160806f1b8c01285eb120e152c29d85c50b7a16dc2d785c1097e00dca2885670ae23fec47c8e4b105e20e446990190eb6207446d9047119e23849e288e8861353f44194037804a17ac483843507da12fc2388493092215c47258eb51d9e374c70b8037013a1f9418446e3804a17ac483854b0a6a0fbc1f684571ff620cc3b686e31c2a036c8d288d48dc7035403d80f089d30fc41f985950b2e1522012c4e9004a1b8c3a184371d991d0e1f78eb88dc710d42db85af0c551a5e0f781f10f451a2e84d89d281b3216c345402581b200942f58a0120fa208a2f5c5eb1d82165c76b45eb99aa1b8a012c5eb004915b61e881ce804b15b406c80248adb0fb41f990a10c722152211c3ef07e64e3206cc55f1ff620642b684e907c60fc41f6882d105e20cc41c87b1212e1dfc80c87ef0eda216c35293b920664e4408380ad06121a9c32087e10fd208cc25288950a76343c32180af0ae20364355869712ee249421180db0ce60a84078823f0d21108e4a083b30356255c3a190470f9e26fc1df899681b317643a6883b2a7e19ac06c8423096920662748819105e1dfc80c93b908ea4e4240cc55f1ff515b62af88190b1e15b44aa481989d20fb441787ef1032278a4aac3ef07e6163c2b7857313ce4e344fa4025804a006c00980212aa627aa42ac567285920a61e183da9047056c4c248198efe406441486a48fdf1dfc80c86a509b640ca3c8c64b1d9d1bd63378ed08dc715fc82b45eb87da0fcc2b085eb09e618e63538107289117ae1f683f32c551756385857d20ad13a61f68eb489c702b425dcfc7272112ae01f9462823b06c40c3811c86733dc427f8e6886670ce419944018c6a18e415f43fb9c3a36440738e9c87f30ec432685510e310c262ea84aa85133d841218f46848f12342f3840f09d2138c42685950975060e01e83fa805b00b46964031a4121af491d402d806248240c186bd006248240c183091a0e0c3c91d9245089e1134220848f091a327469a8d1f1a7200b48a28247194d060e01892092406060c2f88d190a76151427a8f51248a410c385873f06e6384c66d41838062060c91d844d1a6a00c40c1923b089a113c7c3828920f21c143088822851300c40c19245091e123491d8441089a3e1c14482471a7a347c65685cd005649043b042899a121bd438241839a0e00c41fc83ff08821134227838f24120e6418a812b026e10047c3828919f21e4469a8c9d048e186438585eb030634f468f8cef195a33142e6931a8bd728f45218a1b0dc61b841d98a37147e41c4938428980620fe4226828887f300c4904838f07320c5409b8f87273a17ac69a881921b600c404c8f8719ee1fbc38586c30dc20fe23f7c0311f0e1844901939d07360e3c2f8884f0fde0a4a411c6891945206669a8d0921b61bd63088d0a8bd700c4904838f07320c5409b80991f0e33dc6838399072a182c3078349193a17ac5a28a3b06ba2d322f5c60f047633ba2aac3b320c24e4219dc59b0e7d0a2686d9208844b501c9404031806234b42f58225067634841448c9e8677518464c84530aa908962f58d2d0062206469082250dfa34a2112c0310676189c0188d050bca0894387870d03e6171c4118cf50bca00c468886f52402248423a8caa90471794018823b19ea33b486f9201195e038c655433b99ee015c68283950732182c3078d27067633b240cd49d0bd717ac0188d1e8bd717ac85e8d3a8bd734b434482248aab010c2a0839529623b8c04a422580620894691904519e90896a308cfb0e1e1c2c9d78225208a34e2112c1f3044a155439a85eb19f91556674823f20f20a262248efe844b33cc11285cf19ee48fc680422599ee21243f18cfd051232a401b93a108e20892018c0311a5912ae01b9102844b1c3cad3409b8a820e5404b81ce806333dc04d885512aa208c68a8d071a7e00c4123823d09563272018cd071a7e323c2e685fb239a2124423884b0fc61a1c87d834f239600c465d8c9d044a12ae677806b0c3247a4387870b0cfe34ec2558cb1055233e2112c0650fd608942178cc5063a13f49d843f9848e2d845ae8b4d1476062c98f40318bf600c48bb93d527060fe4263857508c6155440c4955813634fc69e86eb1a81215604d8d3f0de63502303cb5b0d622cda254c4a90f95026e68a8823013625542a0839503a2367c2a0839503a2073c69d8c9d10fa33bc11f86071d11208e42a8d3486770d2411d90f68137255442a841919ee1c2c69a8d151a76116c021833b013634f434a907f1a32084465d82e30e990cee2e78cf70e1e1c2c683833b104633ba19dc06506751a06387870b0556) (q (ReplayFast.packedGroup 6 0x2484a1249259fc61f52490c81301d6079c0dd44e989d2034a483c3bf1d1912462c3849091ff1ff4419421b8c42086a401c8030b1111fe23f83da91e70f5416048cf8aa6077443748c38ad6415a411c56709f1008601089cc84270f340b092248043084c01091c689c31af4a054021904613844c294111402155c01090410a6a40bc47989a080431a9c27089850426208c8e39411025e008450048238426078446144e1842613848e348138e164aa2270c21303c2230c270813111fd138627083611255138650086b10aae233c842837d0f41124eaab881309c1084e249894b10460b8c00985af042616f432d864d1d0207f44954493804a241c2de85af200e19642498917897e3b12486c1d7288d233e46788c3020e245c483890d022a23fc500490d922e241c4c294111219245e46788c302220754411490d919e230c5008115104607844e648ff87da0fcc96348f987aa4d3a23dd3010c9622043fe847a91b70b5c1e793cc919f0fb41f980eb119e4cac8e348cf820e28042ab88db034605844d088cf0d4e2734479d491077e2382476c3d5284d23861d392c4919f041c01089cc8a0b1b1c282402181d6236c0d18161134224ac009802129220efc8e388cf130a47dc9829335019a09fc7a448db86a60dcc1b889851342273446ac3bf0f430eb43d0881c919f0eb496888b390f62072390d05f03651a2e2b88e988b83423c2c84491916623b44ed81d900490fc66b982371d2503ae075847d139a15441f883ed07e60094474932b137e207444188091ff627321f8c0eb004a0fc2211d50b0e410fc60dd896b208223a2075c0eb074e11f41f883ed092226142a880250846236c4be856f0b1e20bc80c87190c823c04326896f126a15ac06384a4892317041d380250922233c1b0954107b623841e1868a917320bc80c881c8b830e9c07584910b82154421183ed07e64cac44c8927124a15bc846881c91330d841ef45c188fa261449583612a820f6c4d083c323ca2862248c0eb08fa0fb41f987d5203212442e089852656207450045c189221f6c40487d5203203ac21183f30aa2535c353915f0b1e15bc4fd881d12f912463ed88090846009423e890711fe15442f740eb8846009423e80eb120e23fc2a8856f0b8203ac01288cf074e12441ad954081d70dcc45c88990d4e49fc46a807b025e0e442a883b7260a0704056853503a203547fd88330eda03aa46ac12f2b1d22e6171847d1045226621183a70aa2535c441888510121d6c248954106b6249c2f7c56f0b1912461b984912a1200942f7868ba3ca24322f7c2d70b6e16bc00d8013076e04bc2f78311005a482c82387e10d1625723f0c3cf2a01124621183a7004a11f42d78013134223844cd8551025e15bc2c6882f2032535c3539335041e410c780899288470e9c01283ef0846461424889a707860f741f7918507e60fb4470932b132e1f543f09019103a258a248c3ef230a108c1d3802507da0fcc44c8491121a4cac4988a0706b655043ea9019103a262c2f5c3730bd522661d3802508fa0fb41f989072656524450095410faa406440e88228923124444c835506b6245a44cc5730aa20e9caa085c1a9c61f6a248c5730aa2108c1d3802508fa0dcc24894d70d4e1704aa087d3202e4b5444ac6c30fcb1cfc38145c1804a0d6c1b985eb119d12461f79185084621e4442875b0b821f841ad8931202e0fcc2b9849125a91f861f7918506e623842f5c12f29951706aa083db0786269a239c57325a90d0e1a18588837711cc0dd44e98de23a92239c47d139a15ac3f288e8837711f44e6854b0b7a16bc1f689b70cb2192c7db8d371fda1cfc21189c70ade1624416882f203243f49c888e90ad226fc26384db0f96395423981bb1c01039e2e08dd481cb03946aa80e71b91039607480e51aad11f623e903508fa58b427445c19b2a03a46f544e98b8212f4229847d0baa1c2c27485eb0026008406587e123aa006c01080e12ade37ba3f0c01b004203a40728d5901c255bc6cc45d58aca175223ec5eb0b7a16bc44c86590fc216dc33f85c107c611f400980210aca165c44a866f1fe6192c4ea84531b8e032c0748e0c912b159430e89f5112a243223ec57f0b7a16bc44c86590fc216dc33f83f107e6152445c89f50c9611f447948b98cde34ea44cc7e10b6e17042d784b90c551f8689b91130b82158c30e87e1136e23a444ac3b320351f862f581db117224322e0c3e3112a26bc2db85af003617042f581e103b61f842bf88b311da4a249918565226e175482b8899072a0f840e081cf269e1b0486795f8912b16f42d783ef00260fb401084550972196446a89b70c9623cc38585d509d21594065889511d123ce2de85b70cfe274c3378ff31a8e13a246ac4b911aa11f445cc5eb03c2076c1d383c30cde3adc72e889311e622e43ad857f205e4c8c1ec899312de0d5c490447d93ea0e9c2f5855b0c96118c98087d103b622044a8890d0ffa11f485448d589721c2c1d385eb03b61754274856511e6234e98380d29137192c96f47e187c6076c2bf87e111d922661c784e8912b02d4705433986723d6a42ac57b0a31206634180e10ce61fbe06d8e1e8fd315fc3f0c5650b391d3637580d28e870f449a746e38a6a0702317c73f1dad177619187c487c7004c00d8435012a10d42db85af07de0fb41f1862b1f69) (ReplayFast.packedGroup 6 0x2e1e2e7805b047e49447fa4b5b8142011c0094b5983a20e240e14b45a8ae4cf25a0c6df27b92cee039842c8c6b18d430985c6966f15342c64a3b87320e3c01683110d8128662bd91ae8027004c8104a138026584a506c01326e9281e00995d29403004cac449fb802658024fac013218927be00992a093d7004c9ff49e780265202396c0130e59278e009941a93b7004ca8949d9802646b2114c0130451221e009888693ab004caad49d3802651ba4e6c01324ed271e009943c937f004c5dc49b7802640fa4d7c0132999261600992cc923b004c8bc491580264ad236cc0130db1219e0099364909f004c85147e380264292340c0132219171e00985c6804f004c0134607a16e16cc23745e780d2019c0e644d780da46aa254c5510ae64e7a23ed0391506075457b4247898e06b62ab92da83070114208409b8bf217dc6a64097922a331a000c097035a026c000802d071e0e646728d070ba2090c1238d1f2292212485d90ed197646dc189891d166d025e0d680970136000468a90b1005a339468382430ba21c3468f921122920b8c48e88490fc642ec0c1922b274a135c36085e70c9e34e2123d0b1012d06b604b809b035a026c04b90b10c3a347c7f78f6f0d1234ec3408cf8835b42c47d24097813600046a081ad012e11f46968cef1a0e12a464e802d0736151c1c785410a760e642a2843d19ca34f468a85ed236e091c4278311197634e414a93c905d209b458f44a9993a00b41cc838f0d4e0c4c0d6843b19ca347c017891d2452181c3c491950d0e1fac662447d813600040168097035a35046838c9d19ca33bc254847d10cd06b60168985035a33824c2c02d048608f466e45d5a0d602621b4c3552a81025e04d80011a82175449a8f8f012e06b46838cef197643b4174878f0f8e0da419188678dd634fa1b4cd0706d60da40f08cd48bab00b4672800101363e3c0d6861d0a761c2c2a28d0719de24742fe8705232a347c03292111a2a0114879819709ea32ec96490ed1a721e2434382230d120a643428d3a835b090c11c8cea813700046a08d350baa1bdc433809b0359247668382eb1a79245666682eb19b1219e69a8d410baa1bc400086f710ce0e64016838f062624d4303c399072a0d246838cef0c0e34fa433c02d07320e3c189839b0a8e0e5429d860f049653d49c5862b052a0d2c2f18097094a06b469c87978c9a192c5c345d58baa3272303c23526f5175669a8cf91a8200042ea44a9805a0e641c783131a0e34f412084a88bab00b467286f7036e17542f1862b0c1e341c69e8d3f05d654ba2eac02d07320e3c37b83130e1e14ec2a284f10f2e17542ef93970cb2196c7d3847104ca181c8458d1a8f2f15041ca8241046e33ac86f81d08bab151437b853b09e200b41cc838f0626341c69e802f03d61c2c17585db2452181c5a0891516761e247d386a9217a34e469d864319150cee0168cf119be0bac68141ad805a06b46708ce705da32d20d6ccbd05d60bbc65b41558bbe196a038c02d19be32a41368cfc80732c2460c907d18ed000e30794f48003000448e8d34800333e46a0833b126a261437c86f300e217f411c85d50006000464e4003847217f4016838f00b610ec017843d1a7e347c68a90bd1a76000c0d6822322ce32c414c8cc500de0b24433912080071e5c85d90f50d1209949d48d38800315042a2809902ee066c0ce82cb059a146c14c8265135e1e5c3cc90bb0eee43d40008003007232fc659832702a926be92e822300c246d466045d5802608e42fe8541072a1c2c3128849108e42ec34389af03a2073c0378e0f194a4eb464880f903321e5464c90bd0636328c2dc85d51162325c027943c935f08e401784a70e76269e14c90d080e333bc2a0839503a2073c03882a92725261637c896b805a17442e68ce69263129c686937e867735042a0853b0e160cea48ec6fd1a8123a60168ce919be08dc64a48cb8ce619bc5fb48b18ce6441a2eac03d0fc642ec0c186b1040112a61758b3688fb0e541cc86c3069243da1f9c0fd20b60fb61c481c087c70e5c1c68310836f182c0db862a837707f413940eb89fe3ae2012c3a125a100861e6816106da4892009c02101d6004a010c47d0042079c012801307da0fcc1f189d308fa06ec0109041265615cc4b589bf07df153445c8588806f15dc263854d0b1220b480b88150e461c7c280838109510096474802503ba1752009c0130ba9009601288e880371874b0a4013a84a232c01b85870e7e22c41f7801b0026024448e8085130a371a465c993006e232c2a88ffb10721d6c1ef8367126126861d0836307b5266e1a193ea932f15f439949938aa210ce1e1866f0865262e2a8858e90530e9441449858cde274a4bec53b0a82167a4bbc08501e125be2b993ea92c70f2473b495d8ae2392a4abcd7f046e09147a043f187e23a12409cedf102608d46c449558ae64fb24a8c66f1ef1252e94683f8928309b47b14935805a3392493cd8f1e0d24862ab84c7022a4b6a461c02d0519204e78b82391e95175623e80208b7b0f1c21943af8efe0eba2dbd007097d0f8e2ea83e28b5f0f041ee4491ac1e16421f7c5bd0b6e19fc23e83e3804200de49383e3102624841f7803709210fbe1f1858512421c2c2c385bd0b5e230c32c84bf07de2754495c64b1fb10fbe1f7801b00260fb40488456924f)))) (q (q (ReplayFast.packedGroup 6 0xf548344819903222d445d48199a3620644b94bb99a0625844c68363115527c61d88f00864b27c41928bb91ccd0c9619383251e2d27c67a783251cd926ae2a895fa9257112c28b48eb8de20d2246aceef1b1a08dc78b48b59152046444e483f907e36740c38d60907f20fc0c28e4c90f721ec0bf81851c5d21ee6b081791ac5206608888f48f4f07d400c802303f254740ba475d910222143d6875b04ea0dfc1ec439fa012440210dc38f0381025e40c85bf0b62007c10d873d0afe025c1cf88b503c221ec4e7856519f619642cf89df2b0e11bc2ad864b110619bc2bc84631a8e35143ae87a6916b22a445688c70742076c44e8cfb287e167a1cfc8190436025c39e839f115a231c0ed889d226e12f480392eb11450e7e40c80110032024c04b81e10b7216c40fa81f30c56554448d40978afe086c39e85b9003227c42cd80970002322c25e90b7073e132c91c88ea873f086c39e89f1012e20640088019012622d42d880230b8607cc360814711aa40dc0e080ad073e44f406a80ef12561db46ad87d9107e021c1ef89aa9917206404b857f04361cf44f8859b0002006401184bd191605d41e68ced20d2401c1cf8d551b9e233204bc57f04361cf44f8859b103222d400c80230972025c6458175079a44ec06a8d731ab20d8c1ef94970fa6021480b8eb71259322e2bf8019003e46e40e783d101c1025e39e89f10afe4d7404b49f18ac2159446a40978e7a16fc0fa81f3003e166c25c846f012e27c493c84cb11d61be437b8549089235d45138ccc93e320640088023003e051c46a903703820ee406648eba4f21bac50c40978b3612e42d881f5002207cc69f844f089a105c50c8d6509961bcc3758549012e244a45ac8a9115a55e4463459f9366078445a421b843615fc2b2926f1032004401185c324da167c0a3903709aa07041c783b91466152210dc81904361cde43d8737115921ee0f081d511c9086e2bf926d1032086c0118011028221ec4758d1b1c7d24ae4b3900b130d235601188190022050443d88d511d726ec6a6897291ab346c71c487b9032348445d47338b7e16e4399421b8032008c2bf821a8e6f076c44e47338e6e34a4399481990323724475887b0fd216fc2d8865b03e6235c6c488d103fa3c4a43dc8eb1032372446a88e511d621ec6e448d591aa21ee8038c8b10f5235646b83612512581446e88d511e923ae39e892b103237242dc85b103ea004400c81f310f612e404a862b11d6401c1668d7691d7561c48488eb0cde02243118dc290f735cc6ac83a71baa27c4944930110f634526eac3a7078656cc9684d7392ce273c4d9866f223d35562dc85b103ea004400c81f3012a18ac6b2492b8b421cf440c8dc922723554442875b12560e9c89b88d712120f0c968492b8b7e16c432c892b136535564ef83a7226e35524efc9672afe26ca40ccdc91ae61cf440c89c31baa261c1b0907d07be280c3ea856113be444a6eacdc91ae61cf440c94db1385374e2b1929293bf20646e48d730e7a270c3bf9499203207d40f986a52066041c4ef81a90dfa35924efc6a70022006404a9205097213dc4ef4d659cf2359474782371cfd270e2dc85b103ea004400c81f3139e554c4d995870cde3b1c7488e83097208dc04a862b1ac920666b9873d1b92076c4b389cf0afe4a244c68d1105a2270c1e882cb1031270e9a781cf1386053488c4d739b9216842e481db1ba517262dc85b103ea07cc7428e93047208dc76c85c91ae5374e4b38dd306a60dc44c682d12c0a4ae44dd4dd39b924a246888fa09b93244c6e488cd1ba6246a691ce851d660ba46914dd3875a373c0ed907d2c0a248a6e7c73d123624b40ed900a9b931594974892d12360f0c489857f2512289c3d08923214e4cc41f082cd071254c493d4dc78efe4064aae95a89a2b261c68a89a3077e0f626d1c9530b7e16e400c801f0ac6444c070868309724d4c06d8673135642dc71389c29033254c2df85b90032007c40c4d8f8e7a4c4a6c4c64d11a135664c3889b12d9355e2b092e89aab4c044774d4d91ea32645014d418e7a23ca69fc5b90032431a69bc2d1211134b60fa81f9079a05cc37283509a530f4c3414d27903a21ec4d04d2385d65122690c8a920fa227268dc113022a235a68ac9cf06aa268a688c35706c226320b4c16921c134361d581d72af5342e22285169a131f4c8804d058b02568a681cd0306b20d544564d0391520d744b34d018022008c0fc81f306260c4435e814299fb12e42d04cfb897244da67bc0c91b9d33d6008801f019247d40664ceb99d63a52679c2c51d3933c68ea8019003e03824efc96d0d62277a676c2cd1d3933ae0fa81f32a5a3a1a673c2d12b3933964e391d499c318348cc4cdf816e02d45664cdd81e24d042c74cd9aa461a92663c1372c2d33060ed855d016a57da65fc3d1227532f62ba841b096923b62c288ec996f0f446484cb589be041c9f74cb38e7a322a28fc087010a147a4c2c1d12a322612658c56f166d32be269816d0a3532b600e8017140132ae1d392c107b932a61d28721105132963bf90192ac9328e083877f0d49327e27a938509e1326e2bf87de99330f0c64bc1d70742157cabd4c918afe44ec00981ce991f1dfc80c86a5209e1c5a645c5652611124e2ac811909250c9619283211e452ee673683231cc90236047808d004d) (ReplayFast.packedGroup 6 0x22f2011c2671a5a0f3400480d103ea07e436f834906a6581c41c83df0faa1dfc9b393cb11790026004814301a207d40fc8d451302008c019882d1072405c3ad8d2d12f215bc1e68059130e1b7ca09834880b307d40fc92d510521b0c1a983488067008c9e58d2d12f1008e2a983a512c20efc0198353177253441ee86370d4e1f543ed81070efe4064404802300b100ce1d295410faa1f6c404803312da159c6528059a79625e2019c3a5124a5502011d5650a6a16e40b181a509ee135c94d40098b62170c36080d10582077c0048973004620644548ff91c421dfc4bc87d51fee34b44b0402384ce25841df81df074a008c1ed857110e9008e133896106b6244a004c1df004600440a4907d0066077c0f980091ae100ce2a981df103222ec7fc8d0d0efe0efc4178995279634b44fb400983be41f40fa81f9001200cc1aa80588067077c83e83a503ea07e4019954100b34eec4ca403383be0e940f98dc70fa900260ef907d112e154c1d281ab03ea07a40f983530dfa0dc44918995077e550416885551a2a57dc3e987d50fb21f242e986ab0efe40643cf826b013e18c47fc955900660434004936d26e2092477580590bf24b5a004c21704320022160c14301a226044fe81db20f9050e068830303ae025c0a1839f1a020ed41c4832d03e60c141608475113a253223ac0d111ea0c0a182c09703e61cf444e87a7077e34b44d14303812e050c1cf8d01076a0cb406881db0abe11d41df935d1155050e1cf832d01a2025c1b7830511560efc0ed809706de0d4c1d28011004624dc68a81430d4e0c0a182c6ef0d860e7c19680d103ae025c1b783530022008c49b814306061a9c18286f92892237439988ee8ddf03440ed86ef073e0cb445280d08e6715ec39948a5812e0dbc1a983a50022008c49b814306061a9c18286f91a2a35441de90688607025c0fc81f306320e24452809706de0c0a49bc0970abe0e942b086bd203e329408387d519523504aa089a292131a9c64546ef873e0cb4068809706de1b7437788fb0607157c1a981f703e6242418189a312060efc4a68cab2bee0ed432094ba86070d4c1e188dd1052340c1da83030faa585c80c904b127d24262af88ab118e0efc46e83b508e9240ea6f904a91af157c1d283dd11ae53421cfc8fb065a034404b8373269e0e241cf47a783e622743d348fb83b60342452c73d0581228e1da839e88eb5844451432d865a0f542e180970e1616c42dc81f913ea03442af85bf0022007c32d80c903b61cf406985b10022006400f91d501aa4ba42b1911d23e621bc74b8ea11b9a11d449e432d914a0cb246bc6a70faa328c18b432d812e0cb41a988d71a020ed406888c7129a23d60eb8d0e91af0cb406888a503b64a241a9809713460efc3d3c55f2c221e9c1cf48a581a20cb41a981db012e07cc44ec89d0d4e0c5c08386a50efe1f54a84489d8abe56d21cfc1f903e60c4c31c8310865b034419681db073d1e9e1da894c873f025c1b98eac865b025c06885b90022170c00f832d0dd20dbc68083b503b60e7c4a680b319ed0e7e04b80d103e60f0c1d2855f11390cb604b80d1074a0064011832d02ea235c0eb87a7118e22ac45e83d124e20e7c45248d7812e0cb406888d7076a025c46e88c711ea283a46ec3c311b923d64d1892d02a223bc042877891df07e40f9810702260c6435e8a0291af025c19680d111ae23bc1e183a50abe0f6c3e9901724e2400449b48ef934625341df954c91bb0e940fc81f30abe3454a398ca891af025c19680d11332250c2af83bf2001227668a929119511e9e2bf81ce865b07d41b787a706990346068889d03ea07841968903278620e43ad8ff707be542446e836312121f8446b432d81a20cb444e81e1074e16fc2d881f5012e34041da865b1b12402c48487e10e7a23741ae8fa2865b22740f083a70b7216c4008801906a60f7c3ea87db2032202498088ef2786240c4668091010a0cb431586fd097236ca196c011003202440fa81f31ac9034613380d10b72170c0f9832d1206025c1b9857f11ea1bac39e95e1269e1ba247ac5bf0b6216742b188ef0cb2586a196c26711ba034419688f50aae0efc1d381e711a34e241ee432d8d860efc1d381f32992025c46b890306aa0b441ec87d3202e1efc239832d121205348b740d184ce237406881f32992025c48183a7077e235c1aa83d90aa21f6c40481e71ff5197e0fa81f319d634a487c40d181a2099c46e88f50aae1a9c1df88e106b62332068c8f504ce2374068865f11ae0dcc381465f877e0d543d040d191ea099c46e83bf01a20d4c1b987a111ad034632f80d1012e1cfa068c26703f207cc18995e1076a2344481934f01a123468d0865f91ea155c13388dd077e07e40f9865f0d4e1ac446b837306260ed446893bd0e7a240c0f396108cbf23d42ab826711ba0e9c38b88850eb64ef41df873d12060c7e0f383dc84cf07d40fc83712775034646e83bf11f623d42ab88d1074e07d400881f3003e351c1ec8d4d10f2405c93889090e7a4ba42b180d10cbe23bc3298e0b1e863c4c6a48267063d35366c495b09a8f1f4c3ea9017203249c497389092c5a23ba6a2c8d703be260269fc551271134a637e8ea89a4f349c1be95829a430b44ac14d1b8aa2535a68ad49307b5340e1d2919b241d33362bd85989917041cb0b48b58e16)) (q (ReplayFast.packedGroup 6 0x16e200fc0090b86007c7a48059071200240fa802303e6170c40985b903f2025a00fc059003e170c0118009076a180467540598b72007c2368220803f00240fa802303e6170c40985b903f2007c02c838907720edc49c896703fa3bbc04bc8eb08e9016600481f5004607cc2e1881300b224e42df8155001207d401181f3102616e40fc86f70c9a0c4c7a68ef51ef60bac4b34059803e00240f985c303ee0164ae7828b0519007e00f80110b860e7c31b80cb001207cc0fb88e5012e228c80786ef092a126c88940978012008c2e180970dde33aa145c5b90516025c11046378012008c0f981f7051a0ed404b86ef0cbd0e7e01180090022007c49c80c911ca02cc1cf45c386e6170a300cc3b11f5170e2dc8023001207d40f985c30b931bf46bb45c38336025c2dc916f0e7d07fe01181ff131a0d7c45645b980123dca1f8c3a12bbd0ebe36e8ea484d70f2481441df8aca458a0a1d5e11af20c5a011c00903f20fc448d8ccb03be23340a183af12520efc1e08919122233b4a76802283bf00241f88ccb04d60ef40ef8cec84d7246c2e1890f0b72401c13545c384ca0fc467643af835e246c1f8800903e6157c0a185b91252243c8248e7b16821f5413683ae8b730e9c1f8800903e632ac1ee86410faa573c9f883b911990fc648d83f103c211b445043f19252079c48d41e983d20fc22d8c55f1219167e2a8901c88db025c991814286a30ed48fd43039e7e3c3c11b8dbe850b255c6bf8eed047e3c42135c55b123d08661e485511ced0166097805883ff0d6c1b388aa83bf0ee483440d1876a35f2004c1df03fe0864004873f028623941d989c31b9d002610c81ff059a1c2c67883d301a2239448d95531aaa26cc47285b90b62170c0fc906922da27d4142800920fa26ec2b383ff094a51f485086392c49034667882cd043207fc0ef88b501a2157c1da8009121a09ac1d381f323aa479415889951d4e11b2160c0d5292d08660ff82cd0b7e16c41dc90070cb208644d9864b19ae41a41de88b50581086616582cd200e0ee40ff81df04321cfc38583d320d108660088019012e1cf499180910432247c49682af8c96156c1e18caa83ff077c16681ff03b603441dc90070442076c06881e1116a025c991859f0c960d42110c8b50e7d07fe16685bf0b6207fc4a982210772401c32c89b31772192c2ad80ad1de622d44e7422183fe254c0ef86ef0e6e368c472855f1366192c05a8ef30e7a273a0ffc1df059a088437781ff056232fa110c2cd0b7e16c48038659177202b44d9855b0c964b8411087fb10ae1a3a110c9b30ab6192c0fc92e10cde1ff44e788810e160f4c8d389de83ff1bbc1e8873d139e19bc2dc85b10b8607e444b8d3b13e9077e16685bf0b7216c42e181f90c6e077c0a181ff044255bc1e889cf0cfe225c3378d4f13e908862df85b90d06254c00c801f01a60c0c0708e2c83ff3b2c2e4891a83bf0cd43778ecb0b92246c76585c903e63a1466d81f51d2616e42d885c303f2034439882af20d245b44fa82851bae002476d81ff1a46077c3c48353077e1a1c1ef82210fb217f4300929c8c6f0b342df85b10772401c32c87e9066a18dc0f38731055e500231bc3351366192c6a5863720d10cb61e9832c88db371c2364c3b876e04bc67a9304977307dc0f983b905292d062a88caa9477278c5074a279a523a7a507c5690fc6407a3a0d0932bdd08be10289ee81eb07cc013825f0d024864117405f81ea017c3a046e38dc6073a503c2ef0b89071e03781c6940717c468c4445808a11140368094838f03840e38e5293fb019c8fc49f7814a121466745ff8e0617fc38449cd801e002c0ba49c98762537c38c428985123c1a4dfd6312aad25064a08de492470e84491422986de08a24d7c3c52619268e3868a3a933307649e5499588ea289a4c3c3592ae9139e29e84e6930300b490649798ac233320b4c37102d125ce2c18cae92db003c656496183ae483a46dc36f11b525661d28e7c84070bbc101489d872622724a6c73d16811cd60fa87349287195491342e587520b9249fc1ed29f524f6a8c9488926f47dc4e649258af2404a491c35526d90f2e1d59558853f1bfc14f4229879608a2489c3b7140d23d61d0926a91df0e849b848dd8aea5212468c3b127e5231e016921e917b0f24a7048bb876251d2454c36f135d22962c291dc860300b4180489d873626fa405c4cf09e51ee61e085210a4a12cc3dc880b06f2505223fc47f0b19225e04b86ee90eb0f4c1ce4731853216fc2dc86830ce63b72157c2af07aa0f4443a42af9da20abc3989586855f3aa42df85b9055e1a0a43ac66f12b118de1e883d50c6d0bd61aa82d105e920661df88d08f4f154c399c3a52bbd1bbe4e481e7267518de4e7895512a5155606d88ce89af0eac98144759a22259c1ad8960873f07d40f98dd91bbe08d46f14351a5be231a196c57d0e710c16a5c94988607254c33889ce85834b744e7426b8022006404882191141099e3389281042e409210cc1f503e607a66b286fd0845077e1d985510c6e0bbca6840098012259a04fc6af0d56169a02cc1f903e60ed4188403386b60f6a011c00901a2099c1e68d2d004600cc02c86c3013e231c1e1941d08e5027e64c93671876283a02cc1f503f20d241a88353029a20a4463811119b100ce2a987d50fb61dfc40493670bde) (q (ReplayFast.packedGroup 6 0x285c8ea80d522de05341f383e9276905f60f1817c87b705e426f417d82fa093450b856f0aae0fac1f389df07b632c44c486c3105a2054281814d02a226941e6836f24490f6e1f583e728f64244658417d8aae277c1f283eb02fa137c407882f196209341ed898282fb155c4ef824d07d60f9c1f4817d12d2260c1d3856f166e47b44168839070220543ad88b682fb0f6c2b7817d166d0f6e126815a82fb0fac1f383e9105a20e440a87cb0eb6140c1c0837b029a05440be83db11b6263a126c937049a0fac1f389c50fea22bc23d89d10aee4a244c787a5878e1b1c2808755264111ee3fc83e708f6229468e447b88f6155c1268937138a45bc0a687a48feb093449b89c50fea239c0d5847b0ab2044c1f283eb09be20341f485750f95205e1f583e90aee1f2a3fac47b07ca0fac4b387f5102e203c2ab84de8feb24dc12689c5135a27442bb83eb07ce140c0a681510afe1fd24d6c96708f624dc12689c507ca0fac1f3916f029a155c26f880d102a15d428149678aca11ec1268107022a4fbc4b4447b849a11ec4e88d57137923961f583e711c91e962ba892e88f71e9412689bd11ce0934a0889690afe259c45783e1266211ec1c4913d014226d40e791290691259e2bf8937049a27142bb83eb07ce0fa44c3898f079a073c89d8939829a03549a847f5a1ca263a3d2c937049a27142bb87f9135a06ac1f583e90abe1e944dd87f5131e4a244e788ae88f7192c23d896711ce429c49d47cd92721f324eac469003d259e1f283e90ab64aec973495b815a11e249bc24d26ba263c6a089d1078e24da497c3eb07ce259a452d1d524aa2292484d0190efe1a94484903291af016400c840b09e522de281817d07b51fce0008548849b26343fc824d07ce15fc45b87f3129a1cf46a0892e8fe723244d289dd26ba0f3450885750fe522de3fc824d130a235c4ad84bd116e1cf40f08eca92b70934b1688d78ff223244ee81e1010e0d7446b9496925f0f548ea916f01a6546437f926123e63d72126c57f205e26143fc83e91b1e26344f989a513ba0efc1d3824d13120d543d083d9140a1f4c4ea90971422237446bc0d501b632fc4ad424d874e0efc8fb83731216076c46b83dd03f61f64497879f0c460d6c12647f387d60f9c1f489cf0fe6425c40a84af29d2140a507c42b085a16a40058412941b104cb0c49fb80ee42da431c8630d6527569a9816322d6132c4ea49f58c2e0c6a4f5c3b9215202ec0e080c10db1278e208840f13c3002c90d49df87ca0fac40e86b12209276e25e913693b345844eac5190dc20c6a472c8e52491274e8b7893d0dfe333a4e7c3e507ce10fa4e3c73d01a526ee1f583e90aee49d493849b7874a55ea4c8c3a72245075e0eb8d0291ef26cc0e748f182a223d23fcc7f9131a23dc25c83eb07d226dc4f983a7137623c40d5855f03b635044a689e51322270e2ba83bf282a14ca4ddc7f9131a23dc25c89b7196627ca4dbc9850ff126ce2b283b92152265637781c0930b0e9c2ad8984923f10149b148f791ee247c3fc81db295d247e47b91390b421cf448f491585ae539a47bc91511ed26361e18937a54e201c4a949158ac2444a47bc8f7122a077c3fc857b074e24dc4c2c3e507d2192c95e4915a26e40d43fc83a7121623f42bf8915113e4a2446f891d24e241c44784915a06a242c2bb87f903c234ac48a48b585ae0db498544e387fe22d4353940f2c4a190427190d491ef157c2ad855713c233ec47b496791ca205c28147f992ce1fe4473857d123a11ec4da47f98ff244da4b3c7f913a2259c89b88e692cf15e40d5855f12af239440289538af20f9c1f4866f09591fe625c87f907ca0f9c1f489d1136a156c325866f0af211dc89884ac8ff312e41f283e707d226d42ad864b08ee1fe484b91d501aa12bc2ba8d411389251e337927c92731d5c2564937923a23c2496c55b1253192c655491f93e611ee1d983e5016a11ea48ec5632155246e1908f309233192c9c8491587d60fa4299875b2a11244e06d83c103ce15c43dc8e611ff60de4978882c922307dc0e9490f8902450c86b48fba11e135a475d28111261d6c7fb48e587d20fac3d248cd8766580a45ac567289240cc08388832a0a46fa456c81d035a220c2948809166d22ae2e68946915315fc1cf81ce91470e8c1ec43f387e615222e0c5c127bd22861d195de912f056c60b4887910e367411b8efc910f08d411d8d7a828300640a0814701764cb2433c04d0bad213e12c82c28fc70e4483640d981b2220239bd077254d1cc62e686b28013002451d472d8012283a377c00916b50236004808c8c6b002431a46d9801232da32fc009192118de0048ce48c0300244c240138012004a2e4c0091425171e0048a0c8b8700249bc45bf8012244a2dcc00913f5126e0048dfc892b00244f5447580121cb2236c00913c50e7e00489da869300244ec4229801208a2145c009110d088600489d483ff00244e941f9801224da0fbc009138d07d600489b683e700244544155801252fa065c0091239025e00486d880c3002443340598012213a013c0090fc5008e0048914803f00242e340198012009a008c06122e500260f98019002207d400480230b72007c02c80910b91016602c801f03ea07e4065834903fe025a065c01f012e0f340ff409780123d2202cc00903ea008c0f988130de2) (ReplayFast.packedGroup 6 0x1bfc0688591105e20e43bf875b26ce426c5e44989a3aa45bc1ea8585284e029c37f8591105e1dfc9b380d1181d26162a893449307154457e8433163125ee1d985511746577c5df4975939a279a4b4c5711021259e0ea8d0e900f2cc4403928092b702146cc4957876244fa4a9c95d177d253ea028cc9176125262308945815a567a49bc1e30ae2155406d8591105a554c33988cd212e19042598461126d24ee2c880db105a1ec4150493996c62cf483e82d106b22da4aca846d081207ec2f9493783c62ec42c8882f0efe4ee49ef80ad2b3e2eda48fc3ad1e01242e0f18e4b0ae6343c58c490583c62572124c217010a092247fcd3f213523f616b929891cf0b5c6c148df87a232fc0e7815903ed236e2b292630382011c45448d9876e498c2b293ef027222a4a2c829f237122a61e688a9014244ea460d517260a02841a448bf8d624f9a45bc0cb1d4922be3bf93b9015a0ed41b982cb2be1227e39e8ea889c703fc271487f919202f41a4481187823982271c07502e912de25c84e2853b1efc3d883bf042e0a721f5c61707d50c9618e9181064909362b88f0082f305e41268553035615c425b47cd8d7a54aa1f5d09f03920fa6039918887cf1b8436b801e849b05e42af824d07ce285c0bc81ab12ae09341f38579142d0f9e12689cb02f20ecc2af81ab07d60fa40ed83e71d4a1b7436f8a0b1386267a1f3c663049a05e44e581db02b6260c83e89ff0abe06ac1f583e707d22434460880d141615d43e6480d82c63412401d129017a12bc1a488da8ff3036ca4b47f58b0601840e942f5a0b20bd23d2c6bd28e1162e0f18590895f02f4061801887cb15a40b88061004e247a18fc64d1391006e41788331072406442d875b29ae1a441ef86a7003505f61f08389269d05e60bc84af063e162c3d287f502fa1544457857312b505f62a8857307d60fa49a7838907c225242a883e507d226f445b8969260a47dc056817d13691fd60f185510ae61fe23d2c7a503ce27123d2c5730f4a27942a883eb07d247b41bd8f008f4b15441f583e90f4a22fc0f187f48f4b47dc4bd88b711ca27e22c5c31f049a26344e544dd89964dca1c0c3d50dce522a18fc4af02f2093426e83811396271436e85511d4a475433180d50ae20c7a1c0c9850f4a15442c583a707d60fa449988390eb60f741c0857123d91e962c5824d13da282c0ad89830dba16042b5870b049a3a9445b89ff0996341428b936b0a921cb60b8861308da11ac396458b849a079c0f08a0b11f2230226ec4dd13e6093450b855107ca0fa432584770ffa2204ad889d089bb05e450884af09ba04f44c484cb049a285c4e881e726e626941aa85710b1513762b5824d142e15441f283eb140a137435889890f4a21fc4088cb489a7134c0b6812723911376502824d142e15441f283eb09ba204443f87a5849a285c1fc9007129d12be257817911fa254c3ab888f26ba4bcc46f44af921605e447e88e70f4a093425789048f4b093448281e511f2227a257c591105a425c8ea80d507ce0fa42b884ae896f0fac1f487cb105a162218fc3e707d2200c25b417991fe239c49b824d11fe241418f890b02f21f6c0f3880927ad0c7e12688ff120a15bc1f583e707d245bc49c91d482f323fc49b824d120a05e448583c3101a1e9436188df02c20dc41e6922511b20e8418f493791fe09342a889049267079c2c848ff82f223fc49989450ade24dc1f283e912ce26d42c48e99105e24ec3fd83b9263211e24b3c56f12b70fac1f48948928b09344f6898513951e962bb83eb07ce1e92499c12f026209344998131020e24dc1f583e90ade25144de894983ce1fd24a2c56f07ca0fac8cb4933926627fa49bc24d0aa2156c4f64933916e260a47fc17911fe239609883e12252239247fc8ff0ade24cc8fb8975075a26f42a883eb07d2079c8f683811cc124ce47f856f200e47dc49988b712d124ce2a883eb07d2079c4c589df23da20e449983810eb64122497c1e72acd23fe12691f72252260c45b89ff02620f84472d331071602f4955834900320e2446dc945039523261e881f7039522de2ab89de902f0d248b74179849a05e44608551049a23041f383eb102e1b0ca3d87551062206e2b78588902f205c464916f029a0f5412688c10ade0fac1f383e90a06206c3ab85851d4a074433180d5096d205e12688c10ade093446083e707d219bc40184ac901b15bc1f583e728f623943aa83812641162e2a883a70b1505e60bc856f0aa2078c3fcc3eb07d21fd666991ec8b170fac1f4847f070247b20bec58911fe11e20bcc179049a24144ff817d142e09344e581e1049a16141ea860107722524a08898313960d8c8b7814d07d60f9c32683df13921f4c29095ae88f7009c8c143db8e7e0cd20bec24d2822260c4e58987133e0f341b183c302fa401c4a4857707d60f9c1f481e127b61f4c84b88150a0605340e580d5095d05f612689ed2822260c2b489cb0ab609341f283e907860784a0c89a112921f5480287fb12b505e60be8179049a155c1ed81e113950f6e12683e507d6334c0ad88171306203408a84de82f315340be857707ca0fac23d8179102e24bc40683da82f30f946898d2b07ce05e42208d1c82f311ec0be854d0aee13f41f283eb07ce34748cb817924c2330a23dc17d0a9a15dc2c5882d19a6205a0bec24d02fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23ae2b289ea913f1cf40f087edaade3aa2157cb0b055e2c620bcc17905820b240f080a70fda1a144658ea28fdb0b240f0889e82f323ac16080a703c20e9c803817915ae402c2af890d17ee2f241da87ed0ff62f923f6c08707aa078439e894d01a64ef45e986c3272a0d741df8ff72946525c3e982cf01aa1efca77417982f2232c34287ec9307402c64447ed83c218f61658ea282f3401c0bc873d0ff6034c9de93950caa18f42af81e121361f543ec877f0eda5724056903d03c20f044db8c1501b610c20bcc1e1074e402c06d909b16321f643b680f1010e1fb202fc17900bd027e0bc809e8e8b05e43a2497b82f254fa49fc179127d1d3e0bc874e903f05e440f482582f220923f3c1790fcd169e0bc85a6904305e4410483b82f220ea3a5c1790e9521ae0bc886a92d32c2ca0c8ac8920b096c1cf48eb8582029c475865d0592078444f83a708ee1f5480c930128822ec2475c1e1074e23ac48295530782426c3e987d50fb2402c06d86730f621efc3bf876d12260a8c07886a5129a1cf49de838302f6062482a8c428e73156c3258e5d1956198c1de873891d723ac56b8b0b126f036c499c6730a3d23ae2bf85650772236c0e1927b07aa232c0f083a71cba2fac62188eb19050b061608a889227554c641490baaa6310a482d55317d51fb63fd8b048fb715e42319295128e20141bb8fe28ef319c428fc64b1cba1a3c1bc837720450b0605382c115fa1f6c62f81d50afe147c1e889671746326c0e7890518da1fb42bf83d1039e053464d81d518ae00040438733181e04443bc836516a524163858733181e41f439e926d18c91fee2b184b925591fb625b8c6527be41f43be8c0f202e07cc9798c328a3f2bf43ed8c5f03aa2f7c3f68c6d079219c406d8579254e4b744a38819111e190423080ad0eda1ed43ab87fb01e222f428f84b48fdb2f7c3ed8c5f0ac6075439e894d01a64ef461986630c224e548ba80db0c76206405687ec90333ff49dc47fb8ac607543f6c4a30972315c04380f10ed21ec4150821716a51f6e0ea95528583029c1608cbf0afe0f440e789b3174603543a991410cc64c9c63644a7876e236a160c0a717be0b04172d47f17450b062b283b9200e40140e08c5f015a02ec060855b0c96197c77983d518d9029e0538aa118d607840ad8c2705ca0b042d88b16858305e414c8c6b03c2056c6138363074e28241ed871d1a4e0f7c64387d30faa1f643df87bb2032216c9808c810fb62ef432690ff0d261a3c35586af0cc619943358ea510d6027c36f879d189a0efc1688ce70656053425382c123111f6e2c2870b07a20ee412c93e1018e410c1ce810702520b3c17881f703f64be414a8ea50c821b32389c55f05350b960538aa105ca2fd2068d0192b62034487f42e582f231ac1d381e10782056c613836307ae1f6442d87d30f62282433980db0b261a3c3dc9497054252dc2e594d1010e02142fe924f0d5640320aac3a707820f5c3ea96110c9a09449f380d18a4e0b92053c0a702aa2a241d381e713262a8c2c58a630ae216447258f011072294c54b875b01a20f7c5388361147d11de84d950917ed09361df8bd282ab0554126837b87f2220c4048932849b0554053837b074e078c2a88993049a254c2b885911cc220e41df875b130a0f7c0f9847586c630a2126c1e306f60e9c2a8824d08ee2ec42b885911cc220bc41c83bf20321d6c5cb8d1b07be1a9c1b18475171511de0f1824d0aa20e9c23b900703c610bc60e44778e16411c0688819188509361d3824c86f70dec2c58b7c885f16441b195da86f70dec803858b17d50dee0f1837b0aa2192c4c98cab06fb0f045fb437b874e078c2a8864b203a32ac33183c1077e3a9436f8bd282ab029c0f18571085e0f444828ba3077209642c8882d105e405c3dd87fb20320df4636870b073a0b3c0aa8c0f075a580c780864118be031c8218295020e2d4c0fd87da82ab15c42a880d118be192c780846326c21c4c23b837b015a1f2ca1d84d918c903461e8870b28d209641dc90c301a20e742c280c7208615aca06933f05f654340fb829508d611a48c4865713ce01d40aa437d84b20ee42b892a725e60ddc1be8c332c063c043208c5f018e410c14a810703f600b45a99047181e1f6e1b282f08ecb19dc38f8603095911d699f83b705ae0dbc965822712da11d4233c1f72a8510be2b881e3035e2f7c06d8591105a20cc84b876d120a468c078802b010e19cc49d9295096612d421784670fda1d9405c458b8ce6244a053ce130aa2029c5448a2b074e343caef8a5315461c2c2c283d522de546447f8a630e6629c42c88433905e20e4aae9606814f384c219870b0b0a0f548b791d52a320354053858b0fb61644417883310721dfc3b6875b01e20f7c0c48ff88fb7259c2c88ba3105e1dfc9b38c0f0e6751a482381748b17154457e83a70ae216447258e6110722b241df875b15e20f7c823836315c5029e2198e130b161ccc053893726922df2399c96713122e8a2c5c55115fa2b5c1d3896888671544709873f1216336c39987db130625ec2c5882f10721dfc3ad93671fee26148238433185126162198c4e8fb7242c2a88afd17464d6c63689850cde4d9c2de8c0f208e30ca399c5511306258c3ed873317ed1f6e84d87db1012162a4b1cc6d12c62f7a053d1d522de0f542c29427014e) (ReplayFast.packedGroup 6 0x172458b87ed22522ef43e88c80853f0a7c1df91e518990a7e14f8b170abe056c61383a707ba5344655907d298a1f543538641190e32043bf93b90d4a0abe05681072b590a7e0ad8c270b0a0e9c81785c9189a1fb489483bf06aa2ef464083d725ca098a129c8c90a7a04848e2424d849a087408481e70aa20e9c39f8cdb2bbe3fec7658953105a20bc41c84bf0ae2405c3bf90190eb6401c73082fb0d4a346c1ef865105da411c614424d814e1614817821d0b9204240f3824d055e44a43e5852d077e0a7a126c585205e17240f387ed0f960efc129824c82130874053874502110a7e9a48b9684a715448f28af10ae23fec466882f107219043bf875b282e1a941ef810706a655743888c02849b242c578421d849a0b940538bf507b608740ed8b1704a651fc5de425397ea0e9c8039123190108762c2902f189a475406a916f029a0f541e08a09074e056c496909b184e32043e987d511de0d5447a956d0f621dfc302821d0d86321ca5b8ea50eca198c58b82a31a2a1a94129829e849b0b94053824d08ed0df61e1837c88ef079c69f8476849b161481787cf078209323f6c3b9252d1f3e0f387cb874e34fc1ee479b927e0caa3b9cbbf0fa2320a3a2cc6b03ba1d1457e476587c204c4998838b2556200a3a2cc6b0e8a2e8c4ab87d10cde317c63691290b911d16635857103ea429c60783ef18c90b960848c6b17be077457e82e5200e317c325895518da475406a89328cd31d2c412452d8ae2392c56442cf86922322084c52d059e04222ffc74b04ad0b3e63582cf12ba2e8a167cc6b0aa2029c8038afd059e0dcc60785711ff641f4466882f18ca19043bf901927721a9481980ad020e570a167d00715fa31ac2a887450e7e31b49ad858f105e1dfc80c93b90d4a40cc05781070d4e0b3c607881d18ca4fe42ff8c56859f15442c7882f203240cc4169017119a190c3238839076606ac13289c1053207cc1da8c3325320f1c2de82cf0e461f3c33486950cd91d168038afd18d615442b88ffb119a20bc320877f2032505c9dc86a5206602b408386a70e22303c40e95ad18c91c4612c83d1076a430ca4d86d1851622da296c10918be31acaa98afd014e12fc2b8852d1e0207d41d68c0e8d671dfc80a45318a624962336c773103d187e320959e821331ac053810917be1acc57e855112c62f7c339861f1276085c8f28c328c3f15445ef80db0c3e3fea13ec27904fa0e7230fc819015e02c46878ba317be27040bb882f10661dfc80c876d10b61a94819939101e219043218055115e303c4bd810d013e1d14336861f0d211ace80382e482130424053452d8cba05e476242c18d063a92157c65d122e05e6325864d176104266358bdf18be154498b955312c62e8c57e870b07aa16141dc90a7205e07440e78c651866035446083c50a3e303c33183ad103a0b447528f01110a0d0429694a10f9d029e0538109058205e454b82af03b628ac8038a530d662a8c94f8a63197e03548a046b382f22a5c8038a5323aa03543598a63096f12dc3a946b382f22a5c803947f14a50abe08480a705820abca578aa2855f11d453180db21361f6442d876d0fa61ec433982a10d2203c411f8a3e853f25ec04f417982f2076c51585650fa2294c85483b911d602ec06081c114c6197c1ea8807154505e6a0c8a5302f2298c4759553145505e62ad83c112510426053829f021205e416081e1113e1acc15786d10fa61f5480b877f280a0bea368c1e12a12259c58c42af8afe07e43ef8cbf01aa03740f082af0fb21db43ea901901de02b423d83a70c9a260c2ab95b08d672efc1e1913303c2542225dc68f096f198c99344758e7a1fb214fc10902f20b0405381e1053e12dc1e1847512d2157c80084bb176112de6419419177d11d614f88d903c20abc3ea9019074e4c048058c82855f0f7ca848474853f25340f0829f12d2253c3bf87870faa22147fb93910c96310a14fc57d0fbe45bc0ba829f01f2400a084c0a7058205e415781090d66401c1d386d103c2157c48684b7078607cc61444b78abe24341d383dd0faa1dfc4b083a7130612dc0009047201630a2368c1e120162c62359c2c1014e05e415781090ca20e9c0f083dd0faa1dfc3e9901707a2401c17d89610ca20e9c1ee87d5203240cc353877f0d4a041c2bf8563130612dc0008699abce24f2328c3c3077e313a26cc6b3065f219441042fb9d6e2c62104c3d30e16096482180c70772082414a85ad2186013410842098772031c821839d05f60a52084d00707a615f4385856304b21cf44a69257264a1b5414583fd0cae04241df8af10abe243460183b529da081caf5829521661024a86410987a61cf492b86d50afa4c94145865707fa19ec30883eb0d8625343fd900703c20e9c1ee81091efa08242af85570e222c441108f808413078432b894d0ff61cf4803847129a21a9c1978209040e523c4ad8ab512722d22197c657052217cc2478ffe82130a6415882ab0132074c0a6832f156a157c084432f810a0d9c6bf8da1040e0dd2084c7d50efe1f4c3df81e1156a2d745a495c90d4a021c1ae832f015e02c4084879b1b5512ee2bc855f1a1a06ac0f08959016a3304231877d0f061e1c25d835d202e425c3e587fd110a19443b292d50d3211e481986d109b2218a157c0a702f223ac160889f03c20abc489d4af1225)) (q (ReplayFast.packedGroup 6 0x99c00d85530ae23fec416882f1072425c3bf875b12b23fe49b38369020e0fc4265953b26e629ecaae85d31052311a1f8c5531ff620bc3bf88390eb60da49b39557203220b484b85710b0e11342e983f118961b941b88932889b4d7453e401b8aa2099c09e832d1ff6006c7fd88390eb60da44179019105a405c40e844d09964dcc75b8af4889b0fc458a401b8dba3a94331801a865b225413385531ff620bc3bf8ff9020e25644169097202e160c2b88875027a11940b185d3065a132c8b595390d8611cc610432d8aa63fec41785530efe3fe480c94d70f4e1a9c61284db0b0e1cfc7ef8fbf2bba113419645d3a3aa03544a944658aa63fec417877f1ff2041c41c875b203220b484b83a50ae2426ca6b95b10d4e174c3d384652a5613dc4318405104111964538465184a3b8453a446589fa1c7436e91d51d4a3b5406a86630d2a12cc25a84650c0621aa453c9711dc2229a44ac551027a099c7fd88390eb620bc80c882d212e405c2b885872136535c56786a707a2253c87380d512a62254573495382c61b74752851d0cc6106425a494f94424d747fb8adc912b0f0ca0988950e450f9eabe86e107cd251e6348c132aae2c02492c5732bc521fe0b1858313b121d62c384c104ce3b02431cbc712b22b3a40fcc631826135c5804681880a116a2dbc6dd0e7d110e1aa8d3685ff115c2f1841684bb1c2c12c8874828f192cad841418ae24a5209ec8630772051c2b493e11a0a04f4098881f0176071209ecd050dba1604265851700ee15a409e93e107720974094814084bb0ee40e04147828e23e4431414790c61b742c08ea5028e097443f817121a6249212ec9470a39051e43183b922de21fc0de88630dba3a942c083d50b0e45bc4a786130b6e05c443f89730e160ee4803814709de435c02784430e0a0be45fe41478dba25cc75283d50e16051c314844b04ba16ec2d1865910ce4fd20a3c45f00821a040a3910b073a0bfc382494f90fe2496492851684bb117c31488cb0c6a0a2c12e903a928f3a9492a9188927302a42374169a30a42c40b449339266535a48ac36f122924ce35387e48c5f161c31749298a6e4872492c5372009245e32b8655003d175e2eb8913a412116a488c0db17c5242e016950691b30f0c1e495fe90ff02ec43f48b7916e2a041aa8a749197189c314801e91830f4448844d189a2146a45bc35d06c6301a456c115115922be3038548913f4dac4a143e7899611b41f3889b8812588a43fc0c100c11b8e37190af028d0da61d08368903f059c40f463d817618f2432cc5d103a302a431d00704ce161c39f9438904b0e4ca8c86809043160c1e881d1039e05b40fb471185963a6a08fc019023e1bcc388481f82ba0062401c68107391c4600c808d2651101e84b840684cf160c9ae87110772401c13383d104b207440e780dd00c20304a8b81bd200a013429d8295073a499c07d47cf8cc60eba3e5c3591a41099e13381e303ce29743889007150a1f2c4038a8c8f97475436e80d51d4a198c28f4773900e2a12133c71103ce23e42c3873f04cd1d963f6935302c614744b9916100e614dc00c80a120091d26039801884cf4d4c9ae930f11f2099c5f18c3716ae085c79f4267a00e17ac3a4817d26a64d7406a8765185e2f6c1338b4e8ecb15cc40383ef17b91d26605880717891c462c3871107a24d3c70947458ea2169a388d35d222a512c47c935301aa079c0ee8b0115d21c44569472b8cf240949404711842e15cc9f5867120491b8e00b800b028d1a7e25c83ff08ad194641d884689c7138c15c463d81820062296c6d5051512ae8c49543073d11de34f810109a9101e2b880db0ce64a5217dc3d104b20ee43f682e5119207dc1a48d8b03a10b960ac81210dc50a7e1d581b4843b158c2ca84b90fe507d602281a882f31904a3e40a7814e07d410e82e5053e05e417d81db074e15fc1e8928903a2247432880d507ba1f4c3ec90170eda03c475b8c7901122dc217dc1790afe0f4494481d1039e247432880dd069244a458c8b050cde0bea0bcc17903b6244a0bcc1791632226c58541798afe0f440e880d5251219441d388eb0ee605e4492429f98da101c337857f251224746198c57078e0a7a203d28918660f1c62f84630afe0f440e880d5128d0df61d9855f0c961cac980432d86a61c22172c3d30e7a495c196867b01960ff42e483eb1b1e101c047845a859f0e2493d424d8956444210ec1f5043a093416782e503b60e9c58c8ad70ce23974585857f06fa247458282fb8e6e188c55a42e5849a1a14465863c859f093410e81f517be31b457e86710766397462f857f17be31b41e48671123a315c14fc7370c462d4a126c21d03ea093439e83a725d2158c76b81db11a62c2a126c1f5043a2bf41d9873d25d2158c4698c5e843b08740fa80a7049a0b2434288cb1ed90936011857f02be43a446582cb1ed9087665981f5849a042410e80a7053e32341e182e503b62c5c0fa8bbd0fa232048fb9129184e0bec3d08c8707c24cc41c580bd25560b3a17dd1f705f6309a0fac1f5214e309c64387a105f70d845b742e5878628241d3829902b6542461387d30faa15e480b877f20321c9440e86770cea321c1728b170356157c80093b90d4a40cc05782e7013e1d243e442e5a14e0f849988bbd071650649558c81225221fa14fc29f03b6) (q (ReplayFast.packedGroup 6 0x276454244b78976293c32684b725be2a6a25bca4f0c9a475406a875d096e29823aec65d0532282a25dc64b097628241d393011102216c3d6864b0d2602dc43694ad0eba0dfc12189ea93af192c4eb44bb8cba0e9c980888110b6192c25d864b14170b245054959929a2562508c1db145d28265048a5693a7274c9764a0b8e7a3df2504d2df1495274e9c7896292d3160c4b44427953222145048a0b1c260f6c1e88a8b04ba16148b791d501fe07dc1d38e5d13a6545c33184272195282e5458a6513222a62504ca550fa22a62502ca1b06c228824ffc9ff06b628d24ffca3706c229a24d7c56109e900ce4d787d3078200ca249c6b1092527e61d98c8e93e70e3412f945a93cb279421549ed81b61a1470c49e5967627924f5d2dd1485279e5128a87023229aa4f2c61321620af24ebca5d25be299a4dec0b7016a287247bc0b501aa2062442c9d711ee221454c89bd13a70e9c72e86df288526f62ad864b14fe0efc655488591ee275c4a68885137927461dc8600937b11d48c08a7b0e7a2984a148a3c92b31cf40698d410aca274212ec3b904b922164a683a7260222143ad909b2832274c4ac89bd14b5274e4de8a4892b30e9c98088830f0a192c2ad88eb19560efc4ac8a2291ef275c5458a8513a6277c47b8a4a93bf1f4454248f78afa0f5447b913a93af275c4ef8aa5151a2a6c1d39301110a1d6c84d8a6711d6506452b49df93ae52bc5458a850ab6192c4ec89dd8aca23ac802942b14b927663e88a4a93af275c54d9553145d275ea578a8513a7554c51249d18b0a0f5438589d28c2b1934562441f883e108433445238dbe3a943f0861505ae0f3c3858bfc8a0b15cc1e386c70a0a148c9e049c38cde1a3a282d27102a2141247ec36f11f921464bb8ab8880f05443639052861b0ed41e6836f05ae4b2c4288313294652cc1868097080d21761cf88c08e6316141ea885d23a90cbe2e6832f0e611e9e0f187a6934702b423d4905a03255fa461c3a307422e3a312c3b504b2230ca764315872e0e3418a4407920a47ba1c1c3a103fa28541c182f0840b101c416418f8ca218920b7cc3713862d5a07ac3cd06de0b5ca5983b52946025c912816b02de053486c8085031e041c96583110d7a268c10280f523f5270e0a889c2938b20bc3bf93b88f231b1c01b41e58f220794542801b06f6293a0f2c791138a079400d83a726ba27441ae8d3f2a8127461bd8b92939f0f0c1df8c46938b1e4400d81e31389272eb18936693930efc0eb49c592ba2e7a4e1c08506be064a4ddca4f268e28a23c8c9bb0f221f4400d89c183ce292a4dec3bf125926ee0f18790936f0f0c82449b58ce6255a4d6c1dd14411c7e2b983430e3d1e4600d865d0f2116de337867314cd07660ec85b6853b0d6c14e45c183b21702485c3631a4d1b2e41f86ca84070eac101430d861a242a4d2c1db251526860ee9552933f006c053498f80ce2112273c54509cd1d761d1875c931b076c5a2498b83b640023e2c2430f89262618c864127f51ace1da86b2930b3adc56d49838d2a13624b8c113181925a603081ce92c70e8c880495b859245620b8c17121a5255621e8b8692a71bcc28d46e782e61b9cabe46b3a0321aca453c8a71d3d253e021804107c639aa4a3c2451df1244e48982848d674a8c35940579d5e015c2114803884e200a499c2eb13ad0d36a2a8173056e0d32453cf4521f1226e29b85350a3122562c094d4910f51f4b114875899621c403680928157096c0554871808a0104279406d80d201b494d48639e923da411e8f1a905306a4277845a89333c1c24c8d9b046e3c9a24cc2412c5108ee4148499048208ec7744829910e3ca2370c6e107fa18aa40fcf91046a3cd23f2d22d0a2d1e562e587948f4f161c3a8c4bf1d811b2e8ab8d6c8d7f14d429f84a48cef16a48f046758b5a16d43154617a4421472301d47d0a2d175e71c8ed309b63ad22e9d269052112664438d86851f1bc422d426788b6175c24c828e840f1514ac9839c84070b440889314838f423c664401b84ce3b5c8d081c707a61c2c38e82590036099c13284fd0b4618fc36e828b040e1aec43a8629290e3b54a4f8587097e3c1c7648ec322161a542fc8e370d96080c3a888708b6f2cdc84793de838f161c00d873f0b021c2c2db81c688ab1154022845c8b7b0ed482842fd8b0e562a0e3c3b523aa0f548b78ea5038e49ec1658397076a0a3414982f705fa477c38244d7874e3c02239c6170c161172232c6bf11350cb6265851700ee45aa173c3bf14b504f6a4682a0803721d417384cb065a006c09e82670ae211942a98ffb105a20bc80b90970efe135cb049367020e54ec54291610d864dcc2e98c2f25de207a232c87505ce0cb400d813d04ce15c42a88591075a20bc80c87170d4e54ac7808af885cf099c09e801b065a15c4132858708ca06ac2a983ab1ff620b441790970efe4064b04955726ce06d44dc8a87015e174c4a382190e2e1a9c35586af05ce11cc61886e506e21f92239c3c70b7a1f2433a86770cd91196133813d00360cb457d844d8a9a22e47fd432d803604f456f855304ce15c42c7882f0efe21d4226832d1992302a226c01b181a006c133813d15be154c2b8858f105a20bc3bf9097202e1134609935d25e62fea226cadf0ba64f7c53543f18faa16ba196d52b0c7254ea00dc32d10ea) (ReplayFast.packedGroup 6 0x1db441690970f62036c33991a319ba0a84348868f096a02c42e58761847e1d820dec58507aa1c2c07dc7ed07720b9481795192a4a209440181bd073a3a948c580fa892310c41098021003612423b9c8ab0d211a8e2b7899a8923304c9ad896f0922224456f88090aa607742c74491a00e201c60544318042084c4da8b82838f1a8c17040378042084c53587730042084c01b87cf038e267c56f89991066216c3b6882d212e1ec48ea80d507aa1614a8c916f0ade25dc21880d52b4a19cc25a84910d221e5415047cf94d6401c3d347738042084c3b980368f4b392c55e477394d62e0c8ad81e30aa2392c326856f203a1f3c607443f883610fa01bc021042600da2aad11711110f8620d8fc484ab204c8fe8f1c838f078c4d640379826285c535402b87d6476475240218056084c01b8255076a00848c081c707c20dcc16587730aa615523b9cae911da2ab20e3c8f9014e0dcc9e7819f0aa2071c2aac1dd06f33feca0f882e838f15442b788e315f62ba406d8673078a16240e3882d11061edc42f9097054252dc151868f0d2212d465e8217043e0de42e591490e2e212435487e68057095401b82130055008616b836d02c200849dd950f231100ae9e788f9014e15bc0bb858507aa4c743b981dd0ee6154c2aa83091ff6036c40c88cd0ce62e44015882d1066191c49d909710b622d23b9c9b5158105e69dc9391015a05e22f7cf1d102621647a24255806e084c2c283d5059609548c091d522de5464ad29117233e05d400d81e503fe44542b885ef114e289c90a84228bdf392c5914391936a2eea0b7c217169900de0b78213072200dc0bb9349174e006c04b935b186e07742a9858f1066216c3b6882d212e1ec448891a30ce60a8466e84b501621a443478217194d0e461c8803688e711cc374439183ba08620e3c8090ffe40442c44037838e2c041c8801b012e2bf45749271111e1d5c01b8b3115f100de04b8ae924e2223c3ab86c70cf2036c01b8cbd15f61e9457b4391a53e2b020e3c12f27de14d41db8373033e4c741c8924c82df071c109816e8613036c1848ffa82df05bc5128a8d0ee6401c94f8a4a82df285c3d38b0103c605bc00d895d174d05be2a881e3014e4d6c2f78e4b10622e9c1159043281a041c634919d0d4e0c340b74347868e4d2a50bc1e3043123fe2a3946683b349c453b41c7842607643d3855303ba08647fd81c7153507660ee85531ff620cc42d882f20321dfc41690970f62086406d85550ae2076452b83b5076623f49dc87190c8e19cc54080b119ba0a8445ac4b50d22085c3b041d983ba154c7fd88330eda20bc80c877f105a425c10c80db0aaa15c42c381d9133e19cc9a184b3092202b423086412b3e22d20ecc1dd0aa60ecc0ec88190d4a1c6438b8431177602b408386410d4e2ebc1ff823291db085c78d48b59c4231a236ac16b239d09be1d1826e84b7096c8be458b8d7a11fe267812b23250e0688b912a8427079c1094325a2de05648ea88f90b0a1c2c2b588e511da0b06054854909aa16d42dd86d505810b9e5669271157d084e1738213064a267c2c589931d1a2f341df91e517850c9617382130b1625745ba421386e6084c04b819f074e15444cf856f1d16580c2c78811077e19044178ad1059657ca18fc3bf05e7154c1d28e8a842711fc9e782c9042623fc17980a70ade3a3472583bf16ed0bce1b988b502c61b741d783250cc62ddc8398ad084270dcc1794097876a0dcc1e682d7042652cca518096833f04bc98293ef018202ec29a8349039a53e40cf42f3a3ee04bc98294eb23a90b9e0f382f30b1629644c98a67063e29144cf852305ce3a3218fc99314ce1544b088e4b063e0efc2b7835314b60e0405342f3874e1544aef858b19e6267c17993c32bba20bc419835306ce406442d8d1b0d4e285c2c28a2317861b7ca3587ae94470c345964a1797ae0c345e6425586de1b7c12a447f8b0e530a179c56f077e0e9c2a8835d08fd00262c0863f0dba19f4196800884d30b441d487d504d21eec17948d78ace235a134c7d30faa1f2480c8268942745d42d490869423157cb0849d58c8251da250c4a121ba10244ea40d181a21f52082c38b0209282e0278412941343ac0e749eb939a454227fc4ff0321101e2bb840693bb0dc48bd49d988160e7a4ebc1a703921c124e9c3a313a521fe43f93528977118c25d49b3874e0d5406895e891a30f0c815488582c6069a14ec29d06b63422400c55b25851ebe1e795a08653048c0d44255879e436491294a52195048e0918133003107c61d982d1021a1aac17686af0f460ca412a893e83df07bc0f887c88ebb15d4929455d87660ec450e44b788c612ec43c426388c6156c32980b704c648cc40083850f5e2342213c4cb0ac215fc3ef8cbf01ba208401390ad08f5051e2138885096e051c54281db1452159447590a90772070446d8a610176030453d865f07aa2a6c06d872b042e28f20a3c427096e051c2ae8a8d0ab6192c1be89dd144915762bf91d522de1cf46a089b324da029c5128a870356157405a864b098e118c2ba9232828f221421384b71322051c3ae83d113ad051e8ea873d1a824ba406a80d3014e152c331814708c615d4958475d8afe44ec0e789b30eba2842436c57f22de0f544a68d411e291d761e1866f2276035494244bb8aea4cba25bc427096e)))) (q (q (ReplayFast.packedGroup 6 0xb9e099808f0351059613082e300420f449a7816505cd0c560ee81e716010bfe8b4822685cf029c17380a707f2220c404881a85cf15bc1a182e685fb0ec489a42e783ba0b9a130c2e304c2008216dc64b17690b662b983c305e50b5e9a48ae88573424c118860f08b909861e880570c5e0dcc8f2814123aa037406f8123062e0c54130925f0e0a1c2436d872929ea0a2616682ba84c3015c1b9862f044e4752114c2cd1b89050635b8140844f037406f832882cb0b5c0b0836d02ca4d5406e8123034507660e8825f224d06562c788390eb620bc3bf882d202e06545959271164106569ab8aab155a2a9c55c83c7209104fe9fb81948257424ca7a86190a3903362b586610b7d015e2c3875105c6008406681f300ae1af41e8812b027e162c0fb413f8d7a0f442c391d503a21cfc29e952905f904ae2b3840b027e426427c89cd294d033606681e5014e15bc2ae941100ad033602b9411059a015c35e82e300420f442c380cd06de11fc41b88c903ee076437f81d10b5a032429e853f04c2119432d959e819b015c35e82e300420f442c380cd02560b5c36a8227119207dc31b80190e7e097c15c83450e0504ae02b80cd0ace1af4171802104520e342d681f7099e04ac248422985c6008402b8587019a076435e83d105b223240fb863709c60b6c39f949508461c020ecc6bd07a2160c3e6847f000207dc37a8d66819b1af441b405780ae1e9c0f28571019a0b8c0108229076a07cc4cf85510b1e20b441c90170eb6076438587e682831aec0a041d983b20e9c4c9880f07b908a602b8587097e1e9c1448571072e0edc2a884310b1e20bc41c83a7132640643ad83dd0e320efc1148d7d05fd08a63d38228872f1e9c3fa42ff8c9629ea144c2e30042033412c82cc8453295c3d389f1153505063ca828b01a5033602b85870452015c0f2814106de0b8c01083d10b0e033425f828901be210c7a2804105fe552415f839708a90bfe2c38057028212fc37c8eca85133d9c8c640cd80ae07940a082e300420f442c380cd01ba037c25f828905fe0f8c15f8ecb0dfa11721f1c58703ca1e9c25f828901aa09641599359248a16e449385a685ff0bfc15f845d072f1bf47ef42ffa6b20e341cb924510b10a2637c8fde819b05041b7805703ca0b8c0108587097e0a2406685ac85130f444e681ca8283015c2c381410453130c7af414180ae1e9c0f282e30042161c11480dd01be12fc2b88141108627bc1448a01222218944dd89bd1bc90a26afa93588283015c3d382e3004208a42b88587097e037c0a0898f1e8a253c42f8f070d4e154432e858f128220bc52790190c9643f20a0c0570b0e0b8c0108229097e037c0f2814105124d6215fd0b523310a2692295b68283015c0f282e3004208a42b88587097e037c35d86b70aa2163c416909705120afc0a086f71fbd0afe25f83b51f624d620a0c7a70cba449406a8663056e050478e8a3c8513096413082b50cba232c892422985c600841e882290512553c048428980ae0b8c01083d1129e010c02083e30ae253dc28291ea8453015c0f282e300420f442c38229097e033415f82b9213a0bfc3318587097e1e9c22c9245082e0a242f4900f0b81033612c825f019a386a114c0570b0e12fc1148e111c3508a602b87a703ca161c17180210ae212fc1e88551014e163c4169017080207cc16b82290d9e14161db855c88031adc00583d1139a37148c48397071a096413085051006508420088cb08b225049228f068bdf14dc95f405780ae3b5a2d6c3d1289e072a2d1cf77128e366216dc4a9292a0e5c16d91d3057d108eade949480af0b8c010858700ae1cfc2c291d50fc20adc3d7405785c600848d0870b0b0a47548b781f90fbe035439980570dfa1d3c16688a70b59015e171802123421e542c281f905c60084385916f0b0a1f7c39991d501aa0f443a782cd0b5a17bc27492170cf6015c42f809080af108c02b92151196168c4e6473387a2006c39947958d761adc37587948b5b16b42d3485f9e8a53c242cc04f0631203e1df8a80900729249388a5683b3076454645c192ae28c22d6c7cf0b8216b23fac0cf137626f46e84505a13a141415e455d8f4e15743d385510b1e20bc80c930112ba293a3f3c58507a207443ef916f01ba0a9c8fd89748b4f169c50d47cf92ba2a9a271c39709c51e561458ea48e9f0adca60945c8deb11ac3fa45ad92ba2c9a2d3c8cf1461141615c908120fe184c44e4401880254ca26fc0770055134e1e884d3267e07dcaa187f4895316b42d486e88923558c18b44319c96292a1bcc6ef034d084eade870481eb131c08786a9083e1d3ca3d86c90b4d00de2a8894a804300dc0108213178a03d45ed854f06f22f8c1b984310036025c0cf80a7179e236456986c703ba4f02218cb7906f22f8c2b980f51d322f6a1bcc0f517b626744d08ad2868f1a1437a40f586e647dc56981dd0aa60de49a48b78806f00841098bc514ba00dc0f1859110661db48ea80d512ee2cba01bca5d17c61e9c0f18347014e1644418822b105e40644078505179e00dc07a8b2e868f15cc00d8e4b16f100de1b782d7079a15442b98b79286e4d1c4d584a915a61a9c32083b70ad64e1c4b692cb11fe2f7408384c709be0fd42528347095d008621880370042084c24881bd133e05dc56f856f0aa607742c7883310b6) (ReplayFast.packedGroup 6 0x16141ea82b3101a028a159d331020a49ea147c2210e9905f6a3e90a0814705f402480a302660eec8b783d50e160d04897417d8092028c1f5817c84bf159c27a84f7099e102c460417d82660eec02483d50b0a1c2c103858722de159c0af815906820494367839d0a86097c02c8349081613dc37695332b3e127401f8d308147012410381330b0e05f475283bb07aa1c2c509918b014608a48c495a523ca0b82114c1612a95028e1ce88ff0146567a0bec0491d4a081c1108135862e1722092c5670a9211ac46b4049840e0124053858302c645ac0be81250452154436186e5026908a61038049014e05f40ee81e70e860e1a09ac92527820f1c16b8b90824b08a402480a7040e05f40928571026a2b32092c2290092029c103817d26920492114c2070092029c113c5670b06058c265851922d60f9c38784690a1904d62a98133176a2e3c0ee88fb0b1d01262c380490cba1cfc25f8ecb1fc2079c09a81d98c962e7a09ac64d1fc1049656687d1161d012610388e5024a01242a982070ace161c7fd882f138a40644fc80ad2722150c30f412583ba01260ec8049044e0584103858706e204d409294c2844f2bd455f90cd15d1076602482070b0e079c574838702c20dc409a8124832b072414740498092161c39f81950592089a0cac20707a206540e781cb0a7a037c06e805911ae0684a9c800f01290656099820704520eec2c3873f0092154c18e856f03b204d40cd93770df60b342d1944b032908a6024858704520b2439f8226850b12347af422783ba3aa2024c2e500920c741138386824b232409281a2826b003400581350816171c24a84c1007e4702024c207063a04cc2c382290e7e0eec02481d91192005c09284cf034254e404a41d987a205641a481f70d3a0762024c133040e0eec35c86b507a2159c2c3800d001e002c09a840b11ae1a749d1853d0a861b3c1ce81d10cb60acc24e947d0982012401f88cb050a512c3e74229840e0c7427e831704520c7c4648125099e464a18fc3d102b24ec40fb91930a7a0742114c207062e08a44648125034108a6103831707a20c740af8159069207dc12f8228862f04d420584f685cb04cc573954715790b661ab87c0856b132c43f421987420c5a103c2e5040e086447c8263056a4794053856f0aa20c7c1fc82d9075a24ba18fcc41120e3172172c2b5040e0864131813305c90b663458ba0856b0ad416c42ff8ade0fba15ac207043223e4053856f0a9a161c131916f029a475425f8589105a20549f486c31d4a0ac48b7814d0a9a15bc2c4882f2032475406a8133068621940f38e9a84c704141924219863e0ad413182ff03ce10c410c431f856a098c1c88bf285ff2f7494f8ba0856b098c10381050e86029c0998551056a0b941d6825305fe15c42c781e7063e0fe4938890511150fe63e88b94863f041462e42ff905a20bc80b901924e21c64620865317290b965c487d118350ad65dd87d118fd098e15a82630ae615341f782e484a740bc0b0837104a614d409692fd037d0b962b981330b1220cc42d879713850ad61038263020a0bfc0104105a25204140ac8467069104161e888c9039e0484172853d0209098e15a831f04c61d0c6318ba7262e2f8a131c2b504c6029a18fc13311860c7c053934f0e860ef401081e711660f7218fc2b504c7131c2b783ef02662e3c1318c20856b081c0998571056a0c7a16cc57105b10c7e1f78c12856b15c489482b504a60b661f78020856b15341f78133118624bc6034253a05e0584129426187422fcc18b8bd0840f0b6409982610ade081c0534261856a0c7c1308ba0863f0b64099831f040f081c8ea426184c2392a18fc0a70ade0ad416c826123ca0fe49a3831f17290fe67258ac6856b0fe416c91d50266081e1ea86dd075e0eec8b082b523ca081a1fcc26107f21154053856f196220bc3bf955708b11156130813308aa029c232c8b919611156571856f0f490fe62a682d904c2029c2b78cb1105e1dfc1fc9557074a4d1c09991e5125e2e021fcc261014e32c44179019103a09840538cb110721d6c16c8133157a41241df91e515b90b6622a83f908ca0b649a48ba0843308645bd4465a6922eea22ac3f915f60fe458a8ac704c210c61e18d3f20910fe6130854d07f211544df84310ae611660999347170511561fc826105b210c62a681332c62555c9ec8b8e870f0e1c580442387820f0c56d43f98a9a15c4130858d105e406409983f9103a2b7a1fcc26102660fe41d0842320162b32211c13304c20fe42b8858d10721d6c4db889915710fe61fc8abc88032c049388ae887f3228457343e392ba2e821cbd5570efe20bc2a68ffa870f2b0494f8ad28687118c2c4882d212e2054259948d27d10c5e1aa88d084c315440ee8260862b19bc38f42ff8ae60fba130c32904c223e4053856f02660fbc163c1e715bd098618a85730b1220bc80c81e707f22b02113c3a12bfa0b1c113826111261d6c1ec836106aa2aaa130d2811309089e3428acd15722bd456d867304a233fc1c341338aa204cc13082270f4e27040f389de844f4454a0882e3004207e406684d30b0a037c9a580a703ce078c5468a770f222a1a0b2d2f3185904ce09991f7260a410429a837305c600841e882ff03a104ce1b982e3004205940a091d50b9204cc18b8043044d0ca60ee81e715f5)) (q (ReplayFast.packedGroup 6 0x15bc80387a705f6135c53640cb806e01642c380cb0ae216444ae882d105e2e0c84b88150efe40644cf80fb15be23349dc90330d4a19043238643015a02c405786a7020e03d425691d52b3e08cc06a846107fe237460440f5820e1a9c01b89650b0e47945fd80f52b5a303207ac571098e03d421081530a0503ee01b8059019625748038b82819700dc3d38c0b14d6554c02482fb15bd01660108037806e01640bb80cb222a10ba065c03700b205dc88a8551139600dc02c817723aa035488a859110661db44bb8aac80b300dc06591150196079c06581dd006e032c1d688f9014e16141ea951923aa45bc2c382ff0652137c07d80dd0b92088402c831709ee12fc20283e12ac103ee2c38ad3284e49ec33989370152167c30f8af88197032c2a8843301f5032e065803701f60b8c2c888390eb628141ef40fb819600dc5128553075603ec8b791d501ba0e5c2b88591150e580c0b88583105e0884320801b0efe582414f8107015a08cc4ec848a81f700dc0658a250756154c1ea858723aa035443784f9149602b405a899f150a15bc88484930c3e580a065c0cb01f6154c024899f0ade11fa07dc0fb23ca01244cf8551074215bc01b891f1d16163c1df82e1026a2bb207dc049133e15441d0856f006e3a2c40883bf23ca2b42065c0fb019601244cf856f123e071c0f28135844204d20f2c0fb0092267c23283ad0aa215bc00d89b90b22580c416882f0c8e190c84b877f20325574b04829f0e2e045c08680af0d56107c8ea80d501be12d401586630d123a9c2748f8c838f01248f280fb133e11942a8856f0b0e12fc62e8c2f0b1e0884168882f0efe4064aae83cb09863c1a065c3ad0aa20794024899f0ade161c0e385670195071e024899f0ade247c0e38bda83cb01244cf856f08b2071e2c880db0ce6580c41688331032337432387b1212e216c05882a1096a1d8434840fb8092267c2328037075a15442b7858715f6247cb01858f15f2190441780fb20321c5c3538317102d04a636481530cd103ee12d80a12b55032e7fd9603105e19043bf89f9053e150c4a24037806e079c01b842f0b0a1c2c0e385690196029c36e81e50996359c68283af26d61cb428b40cb8ade071c07d80cb006e15441d0891f1c963a2c4088a4f077e29140948a48838f03ec06581c7014e0ebc3318957089a29420e3c56f08ca392c52841298442161c36f846723ce198c1458409025219042ef868f10c21d6ca0987048197071c9f0899f0ade03ec2c280370742161c2a8842f0612031c2c7882f107240643ad87170e3216bc35386412b3e1414234846b08120ffc24080cb1d4a0f8c12e82dd04110f8e3418a5f0c260f82184c99f085e15442b7858f10721d6c48f83df06c228f20e3c0fb133e15bc23290070f4e247c54a417192ba292a01bc171006e006c8ea83af0cc6035402481e30ea6270201bc171014e16141ea80fb038e18041dc81e3006e27020e3c0a70ade078c1f78a8682e31c2c2c281c70dba0ebc0f283091ace3414235917f07ca05c2184c1c701f6006c1f18551075e198c17e88ad1495071e2c580a70ade03ec17185870b060c2411081c7075a392c2c89603149620cc32087f702520fd41ff843f173904a6110850501860fac094863687d7208c9fc8543098255c20e3c5850e16410c12e93e1025207dc25581c70412121cb114309814e15bc07d85830b1615a42c2870b07d6392c2a8859114962de4184882d10662e7484b876d10b615321f5c0a70ade03ec2c1858b0b0e410c06381070aa20eb42c79603105a20bc4188641212e4064115959f0e2e118423486a70a0a102424080cb1d4a198c34186090c261c141a983eb1fba13fc7e243eb87d629722a6c3ff0a99162e053856f01f6160c803846507c503ee1ea858505c61c2c02482fb01f5160e3d3891f15091576803804883cb079400d80488a9f04cc4ae8a4685bb0b7442e454d8ce6468c1f5868f015a1184320947d0a9107c61e281f08a7f1dcc25a4531a86a1722297c373286a18da184c08706111416b12959e89f33ff414f44f58d86339a261c3ab05c607ec90496270985138e06d825109a714c4acd41bfa2aa49940df44c38f7a5822256c9e7022a25c224ec42d24c201cc0e544958692073208ac111022a2bea249ca870042131c24941fd95822b7c0fe8aac892314bc256448b8ace0f542c2870b0d3110ce2198ffa88ff10cc2c744678b0a1eba22cc02120fa2f7222ac059092a101491186808863058c0d043f998d22f743bc8c5c85b30b4416c41678e1616042658d0502ba059c09242e1905e20e480c875b05ca0b821f5c57129510f9e43d8e3886db0f341b6428f8a9e0a3a066d411019909f6016827c877707849fe439d83ce57721c8c551028d0e1e0108bca838f040c0e3425b817e096a1bfc3c50f350de6245890e86db0db447343578cde1cda1a0c67315b50b961d082e4806f15bc01b43259f0a3e7426d8e4c863f0de40d442f585ea0b961df960c85c3207457742d786fe2852147c5710b11081e8a181488147372c1778dfa8093028c0248587097e0b247af40498092081c16b81310b924cc4025828e85af028c2c384bf05ae037c10380dd00b2012417085c9008a0a3e27b8221851e088475242e181be081c06e8059014601240d48ea72486033c87842d7a3aa0122051c2070092) (q (ReplayFast.packedGroup 6 0x495a10cc52d264d08261c49206840b006c35041e78aca4fba0f2cddf036239020eec01b160e41f463a41d980e64762075c0eb1da9071e4ee8449230906f601080a70af615ac2ce935302c64d3c3a195a5071206f493141b38042029c0d9857b0aca1674011935302c64d3c3a195a50712498ca2c81bd895e01cc97194028367008405388f9024106b600d8ba518c24c5c5f0411f891e491a082cdad2baa3f5a011c021014e041436e87ed200e04842b291630046005400b857b0b3a047c25e412180360f6a082c0210eca029a02cc3a105e9008602c8373025e008417d91f7260a0f44a8f904080b301642b293e50042041409041318aae5842090c05902421bf42b28021026227cc166802109fa15fc1e88cbf039e04b44ed8f97057e066422d804b2005048602c89db00b20084090808f025b15fc46f4121804201640d4812d024207dc65f419f877e22fa098c05911d6008202cc0590042006c17d8105171a1f4460f405982620164010810500360f6c01082fb23aa197439784bf01aa067c3e88c4506aa1d4c7ca86631d4d067e00d872f075a2e645d98355077e20020b0c3ad07b22384293826880b3016401081050267006ca9a8ba48263094c010405985f6008602c9323004204c45e28cb3179a02349758b74826301649918021026215dc944808d026605844728cfb0aee4fac9df888d0c9a1d545c48b8124e62e120b0c3c90f2e4a3a099c3c917061934947413180b232cc9918021011a51fc5c740598036008402c838706e647dc8208bed0a6a152c817819f133a2f545f08b7f17f21b1ca2983a70ca615dc9b7872280b30164098837323ee4c140cf90410a6a152c4ce813302c21a9ca67927e82c30e9c0b081c70297544438b4133803647dc0998c6e8263006c0108059026230ac60283c50296006c5c6929f1855052e00d9007183e036c94141318036098c0de8c1f262e2e3202cc01b004240bc8f280590a6a1b0c8208c110782006c615857701b619e4393888f0f6a1d5c8a38b3125ea2e32010c1b3251200840d68cb303ba04c41308bdc804306cc94484fd0296076401081e503ba04c40f3821925d62e520f3d47f1775079601081d909fa06cc0a59289103a55b443c901729a651fc5cd402183b213f40d9814b035a07740988c690aee00820d6c1b3098e077408381ac83c746e40e7838928b107762b2857f20060b3c0e041d983660b8c04641b3803606cc5f081d917aa077410c8bf883bb006c0d982e323aa16141ea81bd16fe07745f8933105660e020eec01b0d62155c1318bed22961c6c1c284b683b3006c8f283da82c3006c64293d117810166817853506e24d540b083cd00b1071e00d8c45262e2e6202cc059069650241c5912d038506ce00d81c707b60f0413191e522de47540a680d5036655b417287d30f621efc41586c31d4a198c8a3851f003631f48538bb2838f006c1ed801b04c624dc63041b3803624dc622408da26e15949f2857f0772008c85490a70fda02ec0d9801702be1254046882500e6069c37e82cb04cd06ce80384bc829745bc0ac83d523aa1c2c2b2857f24f6509c99882c082673184a8d8ba4811710d404540f58d0a1fba024c64d03b100de19a801b8266079c09981dd006e006c88a8132806f04cc0f1801b006e2a3433785510092401c17e8a4a8093006c2c380370e7e2a3454284bf0c962ca40a5402197424d345ee401b8aa200dc0108b01062a0084024801b014e00dc58080f50cde161c39f86c30d8e2ba49aa805905520adc7bf40f58042161c01b8b010e7e2b4c338868505963dfa010c04905f6012480381b3214e006c0538021038e036c07a41c78b0e12fc01b86852b8e15cc1fc85890d4620b45ed866f1a5e12ea0d9c13303c600dc546804905f615745f18c63040a0a3a0c4c259076a1894117828c82e30374aa14133806e18ba07dd4490d4e327a07ac2ff17b901660b091ba80af1dfc1d596090d2e25ea01bc0370e16015c02c81330b0a0f54010916f23aa1f7ca34904703ee006c0ba837300ff0504a1a405983ce00dc02c807f0092078c535407fa3aa03548b7814d006e00841ea8585200e006c1dc82fb0f4e029c2b88601072229b41a18a6e80b30774163405780b201fc099805701970dcc0a0853080ff00dc2a880cb00fe01248ea854f01aa0dec2b88cdd010a2c7a03fc03701ea1544065899f0ade163c417883310721dfc3b6875b00fe4ff48ea80d5074e0e74078818903662aa203fc03701ea15444cf856f0196163c41c875b1066216c41790190efe20b484b8d1b00fe28848ea8ff905e603541df83df19ba29a423386630a7d01fe065803701ea15444cf856f00b2163c41790191a361a9c1d396030c86191c32088390eb620cc42d877f105a205407d85871d1a0f7c1df835323ca2b744af93b91ff202b405880af020e01fcad68c0080ff1a9c2c284c70d52043c20f947b0d8601fa07dc99f0ade00dc07a8551019601642c387a7097e3fec416882f1066425c3bf885b074e3c04b018ae10c8e3a349dc83bf01622ffc23391d50cc6035415882b70d22337425a87611e3103d60658059006e03d48ad80fb014e1b7431f855106f615c4745839d077e0d4c1a68b80801318fc33d870b1ace11ac00440fb81ea012401b80cb0a9e4f0c41c875b27fa15bc7258b1e81eb032c02c8037133e) (ReplayFast.packedGroup 6 0x42e0f094e481ef053c169810b099203da29fd2a5041114be2748217059d148e8b7806f23a9097612e83eb074a0bfa12ec3a107560d0a0a0c1db0459048e2c2852308ce0ac474e40ff930e12da059c0b3070a048c1a1812100fe09742c2916f0fbe401407f863c8247048438580b3070a0f440d7812302b651a40a0852f1c25048e090837d087e157c0d783eb02460a8c09a844d053647543c180d50eda25dc1a64123824606cc1a183eb02420df48f285c9087e12dc168854b08ca14fc95c454b84420c5a091c3d107d61134709854b26ba04244908465024216144e881228a9711342c1854b0b0a04822a5c3d10c020ee429ac0b30709148e8178e1288f3118c23c41ad82b60a8a03fc535024201fc0d685690ad6148c2268133079f10fc09083eb0b060eb41e7867a826710fc0999517126e20841634523824201fc0d981ad835a0a4e47c8e12835b056c345407f8242042434183eb02b606b42b583431c260ecc1b980b322de0e140ac83b5052601fc31b429381660e141ea854b0a6a0b1c165873124f619cc2b98292835b042434183eb024214ec29a869700420f548b791d502665464291865b096e05d4a3481ac8d2f10fc1be83428d071a0c0d983430d2e0df421f46978ace119408c82468d170d0caa982a30ace10fa341c44d124211942b485670686384c340d553087d19ee09086dd26be3972327d0b5216d17ee32786148adf19343258b24840b08141b0856e8bd700842f580a68b1309942c444ad8bf6283208ac4ad022a2b7a2fdd619009e585a2fbc5f70bf617f4799467183c2525a334c35d06c6135a2c1c3eb08ca1f2c25b448b86c61e84abf848a851f0e7414783630865116628f858308b116be6fd8db11d9102de08983ee816b02d405b822c8697056c0f08e130696051a151c3eb068641f423241bb874a076c39085ae835b0b1c1a682cb11d90336938867120ed02ce090858523aa02cc06a80ed0f5d02ce1ea85852a3202cc2268265096e259c1a181ad08ca1f2c1f580cd026506b62c283d50e1615a409181ad2212359c49e412387aa1614a8c916f23aa037423d80270b0a1c2c0998221095e0404acc40b38242475406a80b301db198c3a940b3824223e405382a3058e475401091e507aa1614a8c80ed07d60d0c05981bb069903b675280dd014e00841a180b301aa00dc09186690ed603b403d86f3035119a6053802120ba0d0a151c6730242479425b83c504a223e40538021068602cc8ea80d50546214c3d940d187820944068896281b303649c8465b868a21f48654309a85e0c22329c3b529a232ac35389888c7f3c1caf68daf1b0906067cd81811ce918e634a87448c5f27fc8a98a6a8c5329ac3588a868abb0e24a5a4319a48a0c642f4855c87cf0f9c1b3835f185d0f9e5a7835d168d05ee43d817a845f08bc13e417b87ce35b40bd8e628c4b16a484f461f8cde19cc5f746198cde19cc5f145ff8a7246f22efc92922c517069a794cb0c7257822dfd36b273516e61cf9573003116b697984b68b4f19bc19a45a38a6e444a2cfc68511623a8a2c8cc5312322bda1ecd3230afa0f544ac834baa320332116cac10b3e222c447889320321d5c3ad942f158a2b042c88acd074e0f0c1a5857f123a2b0c337900b03c20f6450e822d159232f406a80db197e2aea116c34b25122afc2c88acd0cde1d0c0b1935315761a1416480d5045a1caa2cfc5911d6e2b322c8cac10b2228740f0834b1a821cf44a68ac901a62afc331815106ba3fdc3eb822b074e397456287fb2bae2b0a1ebc3bf06ba07841eb4591869615fc1ea81d101aa4d3c564873d25d2034c2b18663158a118c2ba84b3286220121d8cd0f079506ee32683b103761ea43d68857110254f487787192096164419486a728da13a41ff84f7020e1eaa2c8c3b10e32412c2ab82fa8b1f1bc4495458d8ac64f922c5c5a92a4d162666f80b3161d0b6e32682da86230e6401683108b0f391475081851b29160e27c87cb070d15ce320901c8ae3401c709456f869a076c172455d809e105a0eec1dd051d154e1d392c28aa317fc3e4454f88a2011420a401b803656020a3c01b028d153600d88968a7f006c5a5415b8036056a298c01b28a514b600d8a548a3f006c5324505803627a227cc01b17a913a600d8af289af006c60244c38036311225dc01b187912de00d8c348957006c6284493803631d2245c01b18f9121e00d8a9c88ff006c62444658036319a22cc01b17e1113600d8a8a887f006c630443380363162217c01b12fd108600d8c1e87f3006c53943ef8036308a1f5c01b18210f9600d8c2a87c7006c55043e1803629fa1edc01b15490f2e00d8a2c873b006c548439780362e621c8c01b17650e1600d8ba48703006c520437b80362cfa1a6c01b16a90d2e00d8aca8687006c57f433580362c6a194c01b160d0c5600d89008613006c58642ff80362b9217dc01b16250bd600d8b7285e7006c5b542e580362ada170c01b16bd0b7600d8bec859f006c56c42c780362f82160c01b18dd0ade00d8c848567006c63d429f803631c2147c01b182d0a3600d8be68517006c5d6426980362d545b2942f03c2537a133c06728bd098e050957684c315fc89d93690cbd096e386870f003d094e1298aa7016e2ac2129c0b3016a2c9210cc62904321cf41658f7284331cf410c823387a6))))) (q (q (q (ReplayFast.packedGroup 6 0x15e4066800908660164194866f25122a0c38981110efa1e0480b9097045641bc0eb83651699075e004843325122a0c1e6857f09fe12d406a81d3029a53945a6418f8af20164194855f02961a9c0048433021615840d58c53276e332423187830f0e14cc3fe84c5259e11e2098c13102e2042c00484bb078e01641948c570d8e033476a85790e3a10cc391888b2c0a55748ed86f31d61033602c83290756052c35380090866042c4d481ab08fa4a2415a84bb18ae0f1c93882d11116223c3d190190f6a1abc35593910c6204c418b812d0cde2f6416c80db019a0a8492785fd0ca1052e004843300b20ca41d9855f026205c462b818f08fa4a240a584ba831f0024098817118ae15dc02c83290abe0ecc819814b270221e444184bb173a405c3c2800908660164194928915061c4c9f58c0903e62f620b8c10b001210cc02c832909964dcc113847d1212222c0b2413180120164629837d0651042e004843300b20ca462a85590216315c1d98171251212ec0a5800902e210cc62a86b118120dcc3538131173a50d40968bd90d5a1aa40858c57251212ec36383c713525514a8183570c86085c10f818e826300242198171251204c425d417180b20ca400483b30216315c62a847d15063b843be8815080e12ec02c832900123154089810b18ae2484a248d0f18121a9c1868b9c829f0024219805908fa4f9429b887e8263016497b83288217002402c810b08fa4d743a184bb17b24a0444787b502de22f2085c059065200241d98c5502160f449a78a831dc21df480b907d181224540b2410b80122f6402c83290766315483e8c090262042c541413180b20ca49a983730b82367c44240c7ab0a564202cc00900b2031c004813118b610cc8a0864d01aa4b741de913a82630024219857d07aa4cdca55800900b2198c3a980c7a00e2e7202cc059001210ca02cc00918a6016449b8bd880b30024629800911d61f445ce40098012031c0b8805917d2426c3ec885b0eda1f4c3d8867301b6164c15080f1047e2d8201cd109127900260eb8171018e0024112803903ba0ca4213935d18ee053c09841dd844a05c401c83d1269e2a4c0eb81dd06ce2d820eec0c71205075e0ee81fb03ae089600480c708e9075e19483d102e200e49a78a9302e200e400083a5018e00242af890d1832411c25d814f06ba0f5c0eb87d5121231da0fdc00902e22ebc0ee8329018e554cb168ba883bb00240b880c7036623ac5268baf193632fc1ec80d501ba2e141b1890b0ede268c5d54191a22e52c20c6c2cb11d60b320b8c3a7018e402a085c2251dc1031e00480c7021621fc2d184bd037a1322085c009018e350408581e11525031e02c8039018e042e23e81e1028e401c9758a4c818f15cc05340599b1e002600481db02e206cc19440098a9a077412484bb077e24b414f854d02b606440d9839d1216124c1d094dd0fae08ac3ec885b051e1614063828d0012029c0a888f111de1b0c75282730cc60164085818d12621a42063c24909760efc496829f0a9a056c0c881b3073a0e84a6e87d910b61f543dd82d1051e055414583b92086031c08382f101b619cc269868f03f6093c9694249832209240ad81b3051e15341ef87d30faa1f6484b901910b655fc36f829f05660b7c13c42b3849209cc2a6815b032206cc14783df0faa4064abf829f0f761ea4063828b0c9a0e0c17042798982119c3738663014e1a3c2ba86410942567c33e84612ad20a32139c54d02b606440d9828f07be1f5480c957f053e1ea408390430516193487f86a705de13041398f07015a443c24f4249832206cc1ce854d1216124a0eed579056506460c883bf07860f0425d82b3051a048c8ea41918a9a0ca42af83a102b624b40ee829f19560f742b386410faa27e43bf8543128a4ee20b8c1e1073900e61248329032200e4a088c1880730acc12483290322167c01c8a93075a15fc62d836307be1f5480c930118e6401c5d7815517d20f440b88c9b20ca11ec056876e832300e45498c7918ee06444908c18832331e401c8a930b3e09241948c5b0566129c1db83a70566159425d815106ba0704083819104561f5caa0424998b6167c01c855f152616c460c836f029e262c5d7827904910dbe54985b11832157c1b78b6101320d9c042898d1b1a09e45d74249876a0eec3ea87d911fa1acc9f8907b0f3e12ec1a981fb17d209245b04279952609e43ea83bb87762d8213cca930abe243460c83b50efe23f49dc86a50976053c056810706ba194c5b08099059609e404283d1060235aa2cfc0391526078462d403998f2316c01c8573804213260ed83288073316c1599289029e0084194892d0abe284465594d118e62ebc32086a700720b2c2cf4039856604b412c83170b7a00e21afc35f17f502de05b836706ca0faa05bc34d06c60dea00dc01b07960fe408c84868037006c05b82fe86532bdc264832908fa4d7447c93530e8612ec58480d515aa1cac10b8aae865352bc58484c91a820ca2264cb0509922c24a5785731612132619484c92c5a2c0a2b9c47d065215fc81784bb074e15cc1ad8aae8ae711f4194857f205e234425d44c98e7a2bdc1d388d2897730b41d384c9097615cc2be873d0c021ce461c46018976158c26492e90ae752bc61f44c983c2076c53c81b315d50b4e2098f2d0821053e1df83c3187d) (ReplayFast.packedGroup 6 0x3d452b9007145e076c1ed8cbf14ce16dc4f640f584ca0f6c65f8a67059216dc07a43339b220b7c7a942839ed23d4c16c8f5a84f702146498d6904fe0a0c13d83331ac90f3e0f08e1300fe4012160c2c1087d0d7e289808a8583201c1604359833e0d7c5a1835916690d7e8a9835e878700fca5843bb9c46389416c8e28875f06bc05343ab811a00fca3c439d9bfe0d9e6f982d91be9008601080a6814b02941b3404b8096123c88843939fce0b647de40d18ac2132c94d80d10a910e1e3378b56870b1cf411941f58652013c0fa438389ae41f423f436f835e369a1b3c48508dd0d9639493ae86c715ec6b3434180220c9c41e421b8af615842ce84cb2c2e13cc2f686f90dd6086c685834086a3022404383808683104c8db887104350cc62b2802124de029a188c687108e53ca186c4b921a9066e28e84490bbd04661c9955f04110236186819b011a46e408c94b0811b066c1868311014e023c0468ed70de603ac224812d0e210ca61948ecc865b06bc75c43299d720b6475a431185b615ec0f289530892168a16dc57b0b421674224944483cb15ec28c92e30a6e167205ac5612b190236186819b0afe46e40e78389016a4c8c2b2808d037a516205ac1e5061a15fc0cd91b9016a0464a58891d039e0f440ed82db06e6264457042db83b60dcc56741e583360c342bf81cf07a20b2c0f242498cf21cac9428217185d079608c819b061a46e40ce857f296224748889289039e0f449f181cf07a245bc87486191c8e37b479081b1155a2ba410b8ad28233066c186857f039e0f4488b91b8816b066c186857f039e0f448dc82cb0232445c186819b237215fc0e782e322de52c448e90e922220ca40f280b50cde37b205ac65d12a2076c05a861483fb19746ef8dd91bd637a411c856e83cb197416d82491bd504661869289033615fc0e783d127c646e48b7819d03fa2d5c61b8b0117c6085c1658e4103ca046401f911118d24574a5841fd861a0b8c0cd857f039e0f448dc8191061a066c2bf81cf07a246e40ce891d011e4444165866f21d20ca48fe8ef7062207f2194c393071214fa188c66f21d2391c0d88dec861b066c8b7812085fb10d421240098c460022178c43d0011022604480088107020c00442e18876002216fc43900110b6621b8008856b1074004408d91d60232130c3cd0b7107ee0fd8ed0827704ec13042b3822a279a14fc51108ed0a4e1c7831084d3178c2a7425b877e26ca113c55f13f107b612d849a835b0d9c1b1835d1665067e4ff862f147104be2f18a0a8037350400d40fb824651b4486401b803604bc40684dd06ea04bc00d880d01f6137409985810dba132c28b832d075e434c0cf9539097e3e420cfc4cb0a2e184c196819f08da13b49b5419fa1a61c14a958867089642e40a38d6f093209a20b3c4b50a5612c200dc0fb11e60f541d7812f269e47549ae916f0a460354099801b02ce051c25f81e10ce23a6c755807b05621bf4082877b222e105a00dc12f07aa4d3c07d935d026645bc1d791d50662035447986dd09fa1c74149814500363b541ef8e311c6a38cc3e981ed0c0a1bf437c82b10f6238ec71e853108b2173434a94b710d5059e0b6935d02660cc43309007095e018492191c3008201341ba8e9511aa07841c040fb825e160407d81b3089a059c2c18465079e22542ab8663200e0bf41c2416780fe160436e870b0996089c1d780b30b7d03ee1a1829301f606b40b3868081f70a4c09782a3025e0fac1a1844d02220a4c2c086dd22d6132c03f80fa82e304cc1fc852d090e067c1f041338cd205c2097cd41025e0a7c0ad93ef0ad601fc0f085eb028d04be6a08133025d084e35d82128267160414f83d52a3207fa097c12f1a82051c14f815b03c204ca150d16b09961f92097cd41025e0a7e149815a82bb35dc2b78586824b132c196916b02ba0492073c2911aee15bc12980e684630dc4118428f8dae1342075c0eb1cc50a360f08618851719bc1a042798cde2db2043c087001109ce65e8008849302d4124426ba23a458a124c5891769089e265917f0a91089634286191b2d087e82694fe843706a4365814683f739d40bf8db88227044c5804105820a117c0044113822631a20eec02d217e48ec2408d66835f106c004412383aa056c1f581af04ba402c1f2812307ba1f643b691d501aa25dc1bd412382b60fac0d791d5077e0f0426b8123070d075e1e890b50c9e279418d85a4822b05dc08a41b5a3aa45bc8e189cd0025063e0ad81f91c2503260e881cf127a0324377821a81931bfc4e680c882e30f841aa83f882df12a4a41416588ba3cac004410980ee476207fc3eb021203fc160414fab9600220a5c2c703c2147a098c3f70011042e28485290a0d03460548748819b193406840598ace157c1d9877f203227e40da93910a862752004c00902160164aa983288013002462984330ac603349748c5a8217002421980cd18b61cf40048433019a316c2be93c701aa0164194855f0356034c331962d27ca314c2b08c5508c6042c0a78c568217131c3ae40cd800200240668c090af219bc0988b9d02162f6406d826b0e56093c1a8816f097504c6337805920e60ca2085c00900b200040668c09208e059444590190b2200240668c0900020f44a34814b0d4e10cc085883703ee44ea066c0cd001204c40c7817118ae)) (q (ReplayFast.packedGroup 6 0x48212ec07f04e2070a112c53502970ee480382250046051c1e781e104ba052c1608271a3aa45bc03f899484bb401c0a381e10165089613890a9017603041dc85650382197c1ea80230afe0974803814711d6078404282cb044909c685480bb01820ee42b281c10cbe0f540119007028e23ac0f08b4f165e201c5ab426f8aca15fc1ba83071aee097e37e859c84bb263c14b81cc84b702cc165425183aa078457c424f8ac2024c43a89cc836b1824315919120ea0ff40da42479f6e3f9416c8fca847335b475a82df1d7108ce05480a1094908be6ce8f8505be3e2a113c2df1fa5086e7dd8fcf05be36ea10bc605068108567d78dad05be3f12102c3331eb507fe286928683f3165c3f941b5932e08cc3bd4193941613ac085c5a90216005485b418f8af6086c97d84cb0332254a0bccfe51f960b846db41758af6424c3a0885482e336dc09ecfb705e23f92091cdb71f6e0b7c7e54111a3fa497c0b791b0821716ac204846e819717ec1164097a3ca020e0b880830e3a02dc009408382e20094709916f029a020c22683eb054a02141a6408387be1f543bf86a501be04440914033835e042a012c121068600940ad82ff05ca0d841ef87d90eda00cc27491d501aa25dc8f283ca806700941a1815b05fe006c2c28033059e0f4c1b487d520320d541df831d0e160c243d082fb044204d42b3893d22de150c64f4033868600940ad82ff06d21f4c3d880db05ca0d0c14c831d004a056c12e80330a5e04f2012ce130106097409091d501aa45bc0a691e509d200941678343053a0b92041c3431c26009416783c105ca0db41d384e906b6020c3ee83348107384c012836d09d20d0c1d382e5059e45bc8ea814d01aa0a72012c083045a0d0c04b84e9004a0b941d3835b02ea032c19a40258686025c27483bf05fe09741aa82e502ea009419a4175a5b20d0a012c3430b9200943d087d505f640642a58308812f020c11691e5012e0d0c19a825d040a4b62041c083024105c60ad91e51c2505ae0438192810705ac274808308cd05ae1a1816b06b60b920b5c64d06860efc1d188a30aa61f542ab90190e2a05ac1a183bf11461f6442d86cd06860efc45187d910b61a3c1a183bf11461f6442d87d30f7e0c542d38ea50d861994335832b0d260b4416a832e82d70d0c32683bf11461f6442d87d3202e154c2908265062a085406682cf02d6093c36681750b4e08540b841758e4a0cd40b8c3d3051105ae18a83430c9a0efc45187d910b656e41d187d520321c543d487d30aa6155c293852504ea096c3e48271006a0b542ed816b0cca13620b5d5b9104e1a3441d823923e1033632683bf11461f6442d95b907461f5480c87150f52154c29385250fa6274c06682511176085c01a87c90bb60b5410087891076199c319416182460bfa099ce13054604cc0b0816b05f611fc1f783bf192d05ae48584d713920bfa0b0c3cb07c2121c22183f88057137c1f4802a81eb37e476140ef99fa00da076c58d006d037e38e801280b31204275401380aa016402a94ab01be051c2c2818f07f2004c2b8844d07020d841ef94970ede1f541a880ad2032207424383ff0442588c44384cd0caa195c36840df90da051c28f80db00360f8c2ba80130b0a0f54339844d0ae20d2c84d83c10f720fe43e987d91956534484b876d0c821ac425980ef1292121a009c01300b214b2009c0590026056c1fc864d089a037c331868f0c9a0ea442b88610f5240643ad90ff07ba0f7c17582d681bf051c01b844d0c9a004c1d8815b07f216141ea87af1d4a0f840b881330d861bac12d815511ea248c127851f029a085416180dd01be009c12f4013810601640a3844d07aa1614a8c8e1303fe15ac0e791d500361c2c3d789cd02ea1bfc49e81710026202c24481b48107475406a80ec80b358b40a34055828e0f6c546857f01ea01541e6805903b6073c9ae9519145e05ac5519007094e12bc52b8a752386041ca3f8a6701ba11ec0b04059810629d402a83cd01ea0f6c2bf814700b228bc8038a57039e4d74a8c947f02d62a8c53384af01ba470c23d810702c3091c54f4059951a020c53a80f501aa051c1ed856320fa2a7c0b087d30faa1f6484b877f2032557402c822710b612e42678179292e102c0fb82b482c32a340418a7507be0d845214083951a0f6c02a84a7145e0e940418a5703e60ed453388fd07e1020e1ed8055094e343c517405581ea020c06f80dd07a22a3454083bf07b615fc0a3856300aa076c517900703f2295c53a88b702c21ac43538a9f084e009c23d95e70191015607a8083151a037c06e8a81077e03541ed857f028e0154517900703f2295c53a88b702c21ac43b789a3153d015607a8083151a037c06e829915020efc06a88c503560e94508855f10320f7452b8cab015a02c405787d30faa1f64321877f0eda1a94078810700aa08bc53a82d1021a1542117c3d1031208bc3294083950203d406a8a8d14ce0f5c0418a2f03b609bc3e987d9212e1db442d80f1056b299c07a80d50b6e164c170816684df426c546408387ae2a3453383bf01ea03544628147200e15542db868514ae0b248a38d97074633fc75187b30f6e138c07480830112496c3d487ff05aa4bb413781670c92191410082b50e890f5e1ed814709722a342db86851eca0b248038a2f03b63b1a07aca8d028e) (q (ReplayFast.packedGroup 6 0x335404f8cbb05c607e449a817f031600bc6628d07061634f42ed86fd1a6a091410090bb109202bc6778075067a05d486740af8bfa53ca00ec0250a8e15142a0853b0b3a08740a3802d0736007404f8cbb018e0514426829519aa07540658d38813f33540c28c9c803b00942a385450a8214ec2ce821d028e07e4227801d274633540f081151975007601283952aaa010400e865e812f03ac0cf4083804a0ee4957408188b6053a03fc69f0049015e0f585db0c7248a201cd0670dfa00de77888d5046a09046c04025804a00dc05982c6806f048414c80972302009425b834d04b623b2012c039006e1cfc061871d014e004c04b8021004a0e940ed815b00ae10bc26b83bf2aa6157c1ee94d1195610843e987d50d4e19043238643102a1dfc35293b9020e02b405880af2b5a0fbc26386a9021e15d420f85030252140202bc037018600e439f871d0026008401281db02b6025c02b83832aa6157c0b681350a620574a688cab01b606ec35382ed0c820abc3b74057806e030c01c873f0e3a004c0108025014e0e940ed83552a821f5480c877f0fa61efc1df82d1035640cc9c88d0f0abe1a949dc81ef0f461aac3578643022e0434057807f02a6015c3a5809f04ae1b241bf407f822e1abc35582d1074a0efc0d587a3105607c4364866c8073030c0538081012e12dc0a881bd02b603fc2c283d50e1602cc16383c507d605dc03f83ad010600e421f4083aafe397443c86630f7e13d47524081810606f40ad8037016e020439f80cd0442035c9fc802701f6009206bc3df0fae08ac043816b266619c2066c097037a056c0bb8027026502060de815b016e0f7c3eb822b019a05ac04081610faa1eec041809701ae009c0bb80250266508c10140d78a62056c0ae813902aa410c1cb40cd8186029c0a8814d037a056c05b81bd07be1f4c80b916f037102060de815b016e0f7c3ea90190186029c0408151285e05b2040c1bd02b602dc1ef87d50186029c0b080f720321f4c80b8083037e05b4282813b05ba0efc47888ef0d861b1475286630272122c066856907220ee40e280ad07be1f6442d876d0d1e1a443b780f30c86172c06b8081127d06fe0de815b016e50ca0b0c1bd02b6009c0b041b9812e06e42554083804e06f40ad80c302ee048404189eb22dd06f60ea802503c214d41dc825d024106e675b85ac835b1e2c045418d88ca06349448c31035a31a41e3835700122d420d6c4651b1e063623281b315f615fc48e837d18b9061e7c682691f050606034824e82db025c261415d812e13e20a5c0dd28c9025e0908027012d04ee16e94d3056d04e60128c9702c1049e0d78fc881bf06bc7ad40c380360482060c1811da102f675b866f20ed01be38585850a9101567a486f30671009e013806f01be401c676402780de06f403790070ad6009c0e0883524c602f436c82c50cbe0f5406482250afe44dc51984b9091e0fcc257859d00aa46e403b820480ab01cc0a780550471009e03790070afe15ac1c49519039e009c0619112804f15fc1c481cf076e44f41c7806f200e15ac8e180f9051244dc25c818d004e198405482331ace162c8a6829c804f01bc1128389071a44f41db91c30afe073c07c8289226e12e4a8c80e10182197c013865b057606d409d40c18afe5464327823880df06cc03780c101be056a060c15d018206341128275028d03060c6822500de079c25383b70aca03040a5816d28b232fc97f865d04de15bc7b540c180de44dc0c68225028e061c0f3830705f20c2c09c812728220edc93185650afe18f4412900f063212f42ce86fd08b6099c03b91b880df01bc060815d831a3a72075c1ad06b103060a380b700de03041ba94bc8183051c05b815d00de030474a80eb1ad602140ec40eb931e4d2c42240c1879a05740378147037e06e40ec80c1059a0214649935d014e0f3405d833704f60e7c0e58ce101d507661a6837b0742078c0ec80c181820b320ecc39f03b1078e05d82cc83b30d348b7900b05e906fe4c7803f23fe072a0dcc06f22b105760ae90a9044a01bc0a38187859a19746b48ea1010a15ba0aec06f028e02dc09091d50a46006c06a80a702ba24840c3856908f6401406e895a82bb02dc1bd815d07d5061e179846502bb0214a4b40c98aca0e541c7865f038101be06f8cb30296037c0b682250aca06fc0a381d900de516401381b9030e03241ba833d059a19740ae418781be08942b2857f0296097c166818683b3052c06f8225028e44f465f88db058a0dd413a416d8aca15fc0f140c982960b3413a40c38aca15fc06184af090a22a407c816d07da0322013c0df200603e413880270fd2037a013c0df2006498c1c48289071a15fc2b28b59044a052c0df82cd03b2015401386e283b3037c0a582cd051208940fb80550277052c06f82cd044a04ec327814e8277037c112814b08b612e488b82cd028e0afc13a935d06e9009e06f9263071215fc2b28b59200608940a5813b004e150c26580dd058a0a7422d830d03b242740a3865d051a35dc2b78f78853b12741414289a1ae139409d40558dfa09d40a38055097206d414442978902013c27595ba851319bc7b642759e92062c6c84271a26e037a112c22500d20a5c4229002844b15fc8dc81cf00ce0e24a8a4187844a062c0c38d5c844b36340c28e4281bf08940d981e101be) (ReplayFast.packedGroup 6 0x3b341788eb4825735b41708eb882330e2408c406d80da029a05ac07d141e000426580f301d6152408584131416002c05a407d80fa103c0c184110b524eac0b240f581e603ac43a406d835e3f12007c12b097a02c4007816c80af0b7c6dc400f80021bf437b812b016e0b340118265059618243058ea5097a02c4036860f0b6a17d430e902f07a204b43a181cf001e0c5ca1a80a709aa03d4114854904fa120c0d7812d062e00a4238816902463f34316823b043608bc02b8f0482d3065c0ba818d02d209e455981db1da105d67d48e5109b63f3a0b4c18d02863e740c38efb140e39220a1c36106b63002095c60f0c1616d406581bf2236008437b86fd05960b3407380fb07a204b407b80b1039e50d407a82291fb6085413e81971e0e24cc40f80ae81eb56ec134804f035103b607684bc80db182c7e8806d1b7a04ac16f8fbd246a03d4702406d8c16183c79e814300da1474053406d813202347cf81971daa0eac72b94791c0a045c0d880431e1a08d40368ab48287182c0d78fd08257182c7ee40f581d23b5204ac0f3031600d2035c06b1f3100d60b18015083200d497181a3008252c49a9406b85b23e1201ac035019500f675d86891d7d00d609c80b10979005600a806b007a025430e8034812b01ac01e81bf10fd0056079806b007a032c0df80150b1e00d604694cb0196050c0cb819b006a1b4c1659124806b023c096401580d600f40de80350286079c0df81d9011a05a400a8095262205d4abb80430346070c28a91871e0e3e4c79b80f50255070e06581bf01e6145c3788fc880d70234a019352807b0234035803c825708d455583231fcd01b6046806b8082532a01ec163006a02542298449011a068c01e830f025601ac0368f8a80d701ac04a412b82563eac2ec8fd48257173c2e68fac80db3cc47e485fd047a39c418887ea807b0254224845300da3f2410f8449006a02340bb806b1f1614747d4812b007a1f143758fce8257246c738406d88923c12035c1c7025500d60798035021e01b49024035808a00d42f88151038500d6079804500d600d42278f06806b111404680350432113c7c4421981e60114035c0152962125201ac269088a01140bb8fc9048239440cb82191ce206fc2279205023e40b40358df51f9e00d47984241888a0114046810728f2113c7e242338dc2088430b422581e6150c29c82770c7614641b280c284271bc428e4015801a005404a41c58ade094c6f540b581d602d400688ae833b132c1094143829e043c1198225019607641208105032e0714375824f028500d601a83210f89050e0cb819d01e6010441081cd028656940a4424f829e043c11982250482041424b8f5e8483032c37881bf22c108ce218808d2995089602790c0844317841fe8702836b3ebc7e282d91fad00960da802483f307e4012417582ea00920c0c1810049063e0c78024843f0b6c012421d866200920f2c1e50049066e0cd80248433215401240b5816a0092109d1d70049080e1b1802481a303440124201870a00920f8c21f004907be84a802483cf474401241e3935e00920efc2d3004907660ef8024839712b401241c58bbe00920e1c26b004907064e38024837f168c01241bd8bfe00920ddc219004904b6096802483734c9c01241ab843a00920cfc7fb0049062e48e8024830b374c012417f998e00920b6d3e5004905ae50c802482c3326c012415d997e00920adc97d00490556b0c802482a7585c01241519ea200920a7d163004904ee9318024827349bc0124135a4da0092099d2e9004904a69448024824346e40124117a006009208ad1370049043e8b28024821b457401240ffa23a009207dd113004903de8a7802481e715ec01240eb8ac20092073c57f0049035e25c8024819b1cf401240cb8b420092064c59d0049031e2cd80248187166401240bb8b2e009205bc595004902ce2b280248163158c012409f9ea60bc46c8409b804a15ec4bc86f1054101c62d48414803b00942a0853b0b3a151c2a2821d00e20074a2c8395227501c6012853b003a07040e180470176032200ec01d00e200942a085470a8a14ec2ce81f9011a0dc40bb821d0e1e1c3446586f90de60dcc7c78199013e02bc04d8d35193a02c49d98934816300b42a385410a7615146718cb905de349204dc70f0e164ebc8498c9d02ee34d44b5809b29e6212442590bb069e24d4017873b0116099402d82cd19d1027e69a8c9d048a24d2038c025003a15042a385450a7616740fc821d072a01c404f844f1af24e8a04fc0250b8e1c3438788cb0a8214ec2a2884d005a0e54058809f025a49ec16580e6816300940d385c70e1a1c3c465802d29921c141a28d75015e04b4165833a813f20a430d846c80e3009400e85410a8e151429d859d03f20874016870f0e1a0e541cc88cb013e069c058807703921c1405982e70426196439a8d75025a44ec93d82cb224201c458e822d1646269459240b38e1a0e5436085a9269e427a058c1a9034e03e40408829009e0c4c0a4409f804a15042a385450a7616740fc801d011e027a057caa906fa2ce204fc025025a0b2c67c401d8a820e5400e809f015e0a4c0208a09005a0e6435e8312815f00942a085470a8a14ec2ce81f9013e113c00e802d0732531cacb830b09e246a204fcc9d004a151c2a285410a76167410e8147003a)))) (q (q (ReplayFast.packedGroup 6 0xa1400c912500b611148588f1d246e019c0a88051041e48f4501820903c6054c29e8b3b24c2074a033c445216235da02dd0b1088a17c46bb4019803216ac8b88613003619fa00cd0d30016005c8b880f32162111447484150032359a020c5e90c6900c622b8214805f03a46f4400d8c3a05dc01f8067001a00c40418079020a022c0208ef11aee1744017805b1e3101069048051248a0dcc8f1813702fe01040d2408b80ce04a48494079811600fc0338031088201e404181771e4a25547ac408b807e019c018844100f2020c0068177013e184c33b808b0d123d5c4aa8f20813f019c04f909f233201dc090409f801a027c1b986f3031e019c00e80b7017600fc8b085430a1e0684013874326a6445c103409f807e2212045cf5512aa3c7a03cd09300f2186c84e823122f5020e01f8d90806302cc006c03f03e2022c7af848d001a019c45290b1091e187404f8c951aa6020c05492090062484a054c03f1de20a446bb826d16462cac0d983a70282402a04fc03f03e2022c7af848d001a019c45290b1091e33e46f38f1b010608fc7b8809f24120a44a6c8b23165603a4a57409f82ee0b8c1b987c31e91016e2fe805b06be53ca045c61d013e035c082406f81ae03ea033c06f007e019c442816325c5019e01f861d0102087404583732412019a045c03f0c3a070c0b280d7046501be01f861d02ca0204037920901d60542037c02100cf019c778405d805e01740d6873a80cf00fc30e81c302ca035c0bb8d911eb60914017805d01161d7c85d873b04ca033c1298de6807f04a407f802100ce3a7401180df011a3d7c06b808f0222218c0968349007e03ac09c8f6d02323a948ea80d3053e02a405d806e82731a143bd91d50e621d8c7b592b30add00fe06f808f01fe00840318067011a0444431812d1ebe035c09c86850ef647541088763007e0a440e2413981be023c07f802100ce3a74046811110c604b47b681c102330a2c0ed83868223037c047812d27c503fe04680632995037e0598095236a037c05340b3897a3d7a033c063011a019ca6580a680cf019c27e8fc301bd019e2298f5e80cb11440b84063832e008a020c07701f6189407f40238046039c0c581210ada0642011c12101ce073c1c480410166008ca2c404180c602340d1804129620482031d16f011a068c090826301ce15b40e7812905964f8c874806309fa064c0884063811a019c053819b002a1bc420c806300ca0bf433585f71ee901963f8879d1cd2218c78d88411e91018e03280631cc904469f182cb011a04640b78111071208242e992670cee0c3cafc4111822208ba08cd3e3059601040468119027207f412a82528327029c0338fc30de2090209cc30f0e0a12a4108406780ce039c2b6406782da048403380e7039e0e2409493e322de0b2c0468139014e087405882630196068c988844908a609042548709061e174c40982530325090616583388273005409c8419113508de05880c6846720a4384422f9026094c0fe40eb845e03ac1b992b709c240c422780c6825704ac766422f89c204dc1b98178842f45bc2b6828c83e3039c0c5409381ce222404981cd002e07c200ec38f003902d608280b502c907fe1b780a683cf02c406441df8b6a27ec14741d9830e4e5c102414b8162076409c80c58dc200940ef80f30dfa0b2c16681e707a2047c0a58969018a180c140823a83cf111c91681cc83b3077c0cec19d02aa006c000808121620b2c0ec8743028b0b3480382cb04b203cc2b683d1027a052c4b48173028a03141ba830100a50766382919513ea04820cec1e70102076485886f905960b346ba830f033a409c1e8827c83cf1bec37b8233245a071a0efc095013107760de81e6827b04f434241cb8abe156c5874145a21605120c9c2c51bcd060e10a8105034e01dc43b417983520114a3c417182ae060c07580fa82af02c407d413d85620572097c1af2769048e07390e4823f0aa40ae410f839a073c1e891168217042c51c81d5004e2ab2085c02703b6078450d40fd8596061a00cc46908d6007c2148018818703cc06140e3859a213c165400d9fb200340bc80e3001a048a071d2351b6e38040748ece81370a5c0974011809e03f481b95d8801b004400683f502e10046306831b245a0482006c0111fca026c00680110216582c3c9800b2b76080c240810e813700447e0860d245a39bcb0584fd013642c4797800d0162042c071850d1fd618ac2f288731e061a5411b821681c703cc147846904ee0ff400f400d8022042c00684bd1f65003650780f301c6077c006800b216e181c2d4840f21c6072a085cd431a2e178c2e1409b802236946e085e30c1a026c9d584128137178c650960b0f26002c20a82030902026a008c0111b6d020e058848103fd0046008808281c7064c3a340119fb200445078b3b091e38ac0718e0080233f6469c80f303ba3c2c122801101d6132c2a484810216104c006800b0c0d00464f190b11e76047c70080f309fa34e405884810a9214342878feb1ce60c9c00887990eee055c0718e551c56013c038c0710635020e30e813c807f00fc888808322d1089e1c98fd0843f0e94831421981ce1bf406441d99b7e3fa41788fbe80af3f3402b8fb8838f3efc1138dbe83873da46c882e11eb501ae0358f8a830f027c7b4417585de0ba47ce41699ada) (ReplayFast.packedGroup 6 0x3a46f3402f805e364a03ac0e70162031c000812b02d2143c91c406780ce029a038ced701763b02037c0e7125a0ef421188f703a101ae3778263035101a60b1803080cf127419640658d8e06bc248850a80c3076c182405f819a1882011c0230341016e00e8cd080b300740ad404994ee0754574403b8cde192c96e83771cb900e649b8ad2806f029c33782728063008c0d340118062318c06680cb097a06ec6998010806300c45ed8129185e0f1c06d8249169d00c60d98af90abe0ecc0948c2f078e4a9c44590190e2e1a9c38c80490c82223c3ab815d025a1d0c0b080d501ba029c337835702ce09cc30e8419011e115422d944d10c900560f08014802f445cad280d100e100460068f76800f00c40088017000e059200bc02700620044003812b002e020401b815d0e86012c05381af1b4e03a46fa4017806e05740088031000e00e425e8081002e007e073801e8073004401880070102012c01b84bd091a00e401d81c3055a0b3446393f48077005c1c58389234e070a01cc031002200dc00380812412070c1549551021604aa01bc007002200c416581c28023004401acb3b24c2048200dc2ef1abd00560ea8afa802300d4379803700220dcc0008419002a03cc25e8125036603cc2188163021e25cc0a44011806a00dc00086f90de6106400a801b00620d4c00590b1097a00440aa8145030d004625e80bb0002106400a80f3003e123c240803b007203cc28d957d002205ea01dc0131472286c2bc866f0216087a01cc0f30a1e07e2005c0f303be002c25e403781e608dc0188419002a02d201ac419002a03cc01881e7097a02d2018c6fd01da032a016c0e7040a070c04d8f5e8043018c082401f891e04ec08b83b700b20de200bcd35193a0b8468f40058102001c035800500c60262003c08d013100160538127003e020414181b5002e0ebc7d4802d1e0a07ac87682e904861e243c6878f0d0e1d9c3ba87c7006239c403480351e6217f419480051fa60d9c8648021231e091c0da80bb016e3c14121836b0d120c741918fcd044e1844375872913ee1ba42f985bb03d9001601d81b1023a046c0988005000e088c4d380b8806b006414140318d0e3ea401d80810fd63cc4125839d05960aa41dd809d00bd00b61a980810086175200fc08102ee026200bce4f05b23942005c05b001600d406b81650062178c31380b100ca00e407786fd002e02fc01b88cb12861a14201807f01ce0f4444f802d014e018400f402d82ca232c38784fd09aa0404081916d005900e60b28031059a480c01c4065801600d402d80d702ca00c4032840300ce01d44c0806f059a5712037c03501ae016c03a82b90016059431383450062178c0328403002e02fc1304067801600d402d80d702ca00c403288cb006e02c403389430d0a0aac016c1650062571401681f32411019e16692032b89019637e80ee806f067c01ac067004a016c0db80370016022403c8013010601bc032800b00b6019c0db8037004a022403c8013010601bc28e816b006a56ec6c882cb059a09642de8173012e0dd46ce4083814e06bc3378da880f3022402d800b03fe022402d8067036e002c03780650016016c03381b72236151428e816b01e600dc01a809b2b76364416582cd04b216f40b983750d9500d602d800b006901be02d80b1029e12340a581d880cb0194018406780b6022403c406582d6446cae885ee80b700dc0ab80d7013100de058806f000500b600f80a708e60ce200fc2130185000e001800b003e367c01680810bca18ac102800f0101007e001801f005b4824075923a803f000c005801f006e00b404085e5236618ac00782bc806f002c0018025010200b6021808d00c651e200fc2cb007e0812001c01f005a00dc0948002806f00b401f802d003e002c01b80d70082003c8a6404181ae009402082cb059a09641328095014e018c04680b108e2016c06a94b1078605b42de84a502fa008c37b8461029a019477e83251c9a3e140ba85c480cb04bc09481430319016e06b8025059a018c07183ab0ab90106166848f26fa27f42ae80e2806f019416681dd050e06f40f7402d805a055a01ac14b040900b600f80d7001600b401a81c70dfa04a40af84fb047500d60588219034d00b6058821901ae178c315860f001e00da00fc1f10016007c031808d02f201ac01f8019005a090c11e8ee705b23b92016cf09046a3ce200fd55102ca035c0e18019823e0b2a00bc0b1003e245c547400b83e200d40208019005a42c477f8f1d020a03f4166828104fe1afc0a5842d24c2005c00588c0805b00d477f80410032041407e805b005a019c0a580fd04b2075a033c20d13c2082a016c0fd005a0bdca7682cd030d016e01690b1085a2cec8b8842b13ca002c3f185a9059a53b41084015802a026201ac041216200d48da9550806b010400c8035033a00d40208019030d00d601a809880830064858960b230e183431585e5008200e407980b1018a0322020c019272e077200cc8690032010402d80670162128c8698077044a45c2033c001216645c407980b1037e152202dd0bd0902434c00591710406105400d907e80331114858955100b6120400c802d02a2080c0334079801236d2033cb3b21620b2c1e880e280b7006402d80670be248040c24067888a42c431f405b888a42c49cc863e8033)) (q (ReplayFast.packedGroup 6 0x20424684810356416c0fb840b081a16f414f869b0e09002605e80090215004607381470316000405880c700261c7400f8205027a19bc008400f801a003a008c115097a007c02b400f802220fc07c810b04ea0b2c0ae81f7023e013411d400d81ce003401380990122531c0c5810f00be051c0f081d504a200ec580400d81ce179a002c0070006003400580e700e200fc0318069014e00c40ac814d036651e4165801902f2010c0ae800501aa19d4007862b229a08842f084f709aa01b425e804103f2118400a81db025e063200ac12f156500360738007035205dc001800b001a0004032802d01620b2c00c80c902ba04b418f8029009e013404086f10dee086c00d801c801b001c0d4803102be04a40bb800300160034014804f008e013404084fb002e005437b801b1b7600766ce823b1b0e35ec2ee8dbc803703a46f88e03047637846ed85dd1c09005600a8dbe802f00c40ca8dbf000600560748e06801b039c0c58031036604b4165807900d60fea003c0e70006002c1a98007031600540d9808d001a043c0e6856d03ca444416580a700aa01fa006c0e7000600541b9808d036605dc003818b0016066400682cd05960064132815d002e1be437e845b02ca4824025801d1b7655446b0801b1af500760748df52aa237fc02e8dda802f039c1668265000e062c001800b019636fc07480170df6381c99c83031fe23964787801b85de02ba00bc081122648240258df71c1201746ee400d801a3dcc37e8f68802b009c0738017000e062c0a381d503c200ac12886f3067e00ec01c87d1026a01640248b0107a21f7c116801500be1f2ca348ade802f039c003818b028e043c0e690e9042e210c0fd400b81ce002c003818b002e07340e7856d00e603841c480a10276006c0a381e103aa00e4128401b81ce073c1c481cd00e615b407080a102765694087802306e6052416580f7001a42e47b4401781ce01dc00580070316005c0a38163033202341b98109213a427c2da85a90c4e08a4010801b059600347b4401b81ce06cc0c5815d07a204b4841827d0036093400e916c8037014c22084050c7e3c1c36080af014616bc074801a804306cc06782cd001a00ba00bc0e70392002c003818b0069002e00b81c90042002c01ac027005707540f08251007200ec1008b008017039c0bb80b10316031c00592608043005c01380e700ee072401b814700d200d4084802b213e01c42d986270352275c38384ef09ce008400e80bb0a9224e4052815d01ca0a2c0ed8618806f039c058818b018e49840b1800b8016042a019d1411495005e0738031021e07340e7856d002201cc1ca8147031600d44448793002e03f2008c0e721d2085c0604003804e039c008804500c20144aa98c630162062c06480c7000e00cc0bb80690106029c01a803f035e04f4001803d1d7a1234002403381ce0144030955318c6062c02d80130066019c76a8c37006e01f4073818b01ea45ac1508074806f021c6348113006d01860288b00808b039c008804500a20e9c030801302522bd41df892d161e02c40c5800700f6020a030c0e700a20184587818b010e019c57a835d0ce21fe406a815d15b5019e9ae83cd00cd0186a17806f110205743b680d510a101460668d331d510116008805101ce01140c580890596016c0ae80d5054e0ac403081b90abe343c4868bb518420ed492583e716ce0214338408981ce01140c58ea9019a02240ae87df01aa0374030855f1a1e20644868bb5015a062461040518022011400980511d390226342806f0c3e3a8a028c2cb01ce01c4094818b074a0574096811f01aa0ac403081b9139e072ca6883dd0d4e1f543bf8b670d4a07a408380510bae13dc63f4071811e00fc09682ca808b0e9400380450026020c038807b81ce00fc03d800700d200d401881290266032406384bd00060ca40fa848f090204b41a482c92bfa02ac1ee80d50eb1000e0318007001e1bdc0bc8675229a0eac2eb888700062db2041c0e700d200d402d8065035204ac11c80b10136031a022c0871d8212f405881331ada039c0438177008a15b40ae83d101aa19c4078835d0ed61dfc4b0808326ba019a041c0e70302312a022c0e7010e05dc1d2855503a207341de83cd03020f743ea87d90efe1db44b080f101b62fca01bd3df0f0208ac09f403381ce02c4064818b0de200cc4fa95e48067039c05880c7031604ac1948481008a152444480930a220732008c0e70066536c01b818b06fa00444d88147010602244bb8b4e8113035406d815d17b5020e2af83b30cde407432186470ed21dac3b890170efe4064430906f27be0a6c81986910bf2260a01bd4db000e00dc0448087147201a403ec0a7006a0cb2032c0e7028e12f403480f700fa060a01bc00729b6020c38e806501e21da43b8909710c2022c0348036811719bc34880091471020e0038177010603c43b5877f0d4a041c04c86ca81071c74032c0d502ba0d1a019d4af00ca28940418ae926ba048c053814d0065020e07383c72a8a0d5c3258af903160024556403381ce19bc27e8033079a074403380d503161f6c57c403381ce1c7457484012a8a5484363888d0c962bec3aa8af9021a00ca032c0e70af219bc0948ae925e65514446888f0c961d543ab80110316001c0188069029a0194053407f9b3203a46f740799b22) (q (ReplayFast.packedGroup 2 0x223c3ab816705c236e2000c0e7001e004c005800d002219bc0a3871d0316057406a8009144a00cc00a861d01b21904000919100ad000607381470162032437b815d01aa004c019825907a2062c00080c70136120482d81f7081616f401286290566396a00ac0e704b20f440ae856d0316000405880c70192) (ReplayFast.packedGroup 1 0xe70006002c0038005001a003c0a380130162062c38e80c7002219bc000868500ae123c07280d50012287c0ed8a5c801319bc1e4928106ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34454 : (runProg 6 (evenMask 217) (s34454,get4 s34454 0) p34454).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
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
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 43] [12] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 53] [12] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h24 h39 h44 h56 h62 h64 h72 h79 h80 h84 h96 h103 h108 h120 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u56 (R u39 (R u8 Z2040 8) 39) 56)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s34454 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3679,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z907,Z4656,Z907,Z907⟩,⟨Z1750,Z5591,Z1750,Z1750⟩,⟨(R u49 Z2588 49),(R (R Z7017 u44 44) u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u8 Z152 8),Z3877,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1134,Z5001,Z1134,Z1134⟩,⟨Z1951,Z5802,Z1951,Z1951⟩,⟨(R Z2835 u120 120),(R Z7406 u80 80),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u65 Z447 65),Z4169,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1344,(R Z5147 u96 96),Z1344,Z1344⟩,⟨(R Z2210 u44 44),(R Z6480 u24 24),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u124 Z3100 124),(R Z7521 u64 64),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z571,Z4450,Z571,Z571⟩,⟨(R u29 Z1475 29),Z5431,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2420 109),(R Z6806 u24 24),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3454,(R (R Z7686 u24 24) u64 64),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3735,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z958,Z4908,Z958,Z958⟩,⟨(R u39 Z1783 39),Z5624,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u56 Z2635 56),(R Z7127 u64 64),(R u56 Z2635 56),(R u56 Z2635 56)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4058 u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1171 u24 24),Z5042,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1973,Z6012,Z1973,Z1973⟩,⟨(R u113 Z2934 113),(R (R Z7429 u24 24) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z486,(R Z4280 u84 84),Z486,Z486⟩,⟨Z1368,(R Z5315 u84 84),Z1368,Z1368⟩,⟨(R u45 Z2297 45),Z6580,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7574 u24 24),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4496,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1501 29),(R Z5457 u96 96),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z6838 u64 64),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3517,(R (R (R Z7717 u44 44) u64 64) u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3771,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1003,(R Z4947 u84 84),Z1003,Z1003⟩,⟨Z1845,Z5673,Z1845,Z1845⟩,⟨Z2734,(R Z7215 u24 24),Z2734,Z2734⟩⟩,⟨⟨Z290,Z4103,Z290,Z290⟩,⟨Z1199,(R Z5091 u96 96),Z1199,Z1199⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6260,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R Z2997 u126 126),(R (R (R (R Z7461 u40 40) u44 44) u80 80) u108 108),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z506,Z4344,Z506,Z506⟩,⟨Z1402,(R Z5351 u84 84),Z1402,Z1402⟩,⟨(R u109 Z2320 109),(R (R (R Z6652 u44 44) u64 64) u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3317,(R Z7622 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R Z4529 u96 96),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u29 Z1555 29),Z5502,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2518 113),Z6869,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3575,Z7754,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3832,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1083 93),Z4970,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1871,(R Z5720 u96 96),Z1871,Z1871⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z7298 u80 80),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4144,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1304,Z5118,Z1304,Z1304⟩,⟨(R Z2159 u44 44),Z6360,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u124 Z3033 124),(R Z7489 u24 24),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u79 Z544 79),Z4422,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1424,(R Z5381 u84 84),Z1424,Z1424⟩,⟨(R u109 Z2356 109),(R (R Z6757 u44 44) u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3357,(R (R Z7661 u24 24) u40 40),Z3357,Z3357⟩⟩,⟨⟨(R u8 Z794 8),Z4595,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R (R Z1632 u24 24) u64 64),(R Z5537 u96 96),(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R u113 Z2550 113),(R (R Z6964 u44 44) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3632,(R (R Z7811 u40 40) u64 64),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3686,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z928,Z4673,Z928,Z928⟩,⟨Z1755,(R Z5598 u96 96),Z1755,Z1755⟩,⟨(R u113 Z2602 113),(R Z7026 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u8 Z160 8),Z3881,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1140,(R Z5006 u96 96),Z1140,Z1140⟩,⟨Z1957,Z5842,Z1957,Z1957⟩,⟨(R u56 Z2841 56),(R Z7412 u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z460,Z4186,Z460,Z460⟩,⟨Z1348,Z5156,Z1348,Z1348⟩,⟨(R Z2214 u44 44),Z6516,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u124 (R Z3104 u108 108) 124),(R (R Z7546 u44 44) u108 108),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨Z579,Z4467,Z579,Z579⟩,⟨(R u93 Z1484 93),Z5436,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),Z6812,(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,⟨Z3488,(R Z7697 u40 40),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z35,Z3741,Z35,Z35⟩,⟨Z980,Z4912,Z980,Z980⟩,⟨Z1811,Z5642,Z1811,Z1811⟩,⟨(R u124 Z2668 124),(R (R Z7152 u44 44) u108 108),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u65 Z233 65),Z4070,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1180,(R Z5075 u84 84),Z1180,Z1180⟩,⟨(R u39 Z1989 39),(R Z6056 u24 24),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u62 Z2952 62),(R (R (R Z7433 u24 24) u64 64) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z492,(R Z4294 u84 84),Z492,Z492⟩,⟨Z1381,(R Z5322 u84 84),Z1381,Z1381⟩,⟨(R u45 Z2302 45),(R Z6600 u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3242,(R (R Z7581 u44 44) u108 108),Z3242,Z3242⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R Z4513 u96 96),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1505 29),Z5464,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2506 113),Z6852,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3528,(R (R Z7734 u44 44) u108 108),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3794,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1010 u24 24),Z4954,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1851,Z5688,Z1851,Z1851⟩,⟨(R u56 Z2747 56),Z7239,(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨(R Z294 u72 72),Z4119,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R (R Z1251 u72 72) u96 96) u120 120),Z5096,(R (R (R Z1251 u72 72) u96 96) u120 120),(R (R (R Z1251 u72 72) u96 96) u120 120)⟩,⟨(R u45 Z2096 45),(R Z6300 u80 80),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z3019,(R (R Z7465 u40 40) u80 80),Z3019,Z3019⟩⟩,⟨⟨Z510,Z4351,Z510,Z510⟩,⟨Z1408,(R Z5357 u84 84),Z1408,Z1408⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z6685 u64 64),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3321,(R (R (R Z7636 u24 24) u44 44) u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z768 79),(R Z4534 u96 96),(R u79 Z768 79),(R u79 Z768 79)⟩,⟨(R u29 Z1568 29),Z5515,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2522,Z6897,Z2522,Z2522⟩,⟨Z3589,(R (R Z7776 u44 44) u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3850,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1102,Z4979,Z1102,Z1102⟩,⟨(R u109 Z1905 109),(R Z5737 u96 96),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2792 56),(R (R (R Z7336 u24 24) u44 44) u108 108),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R u8 Z364 8),(R Z4148 u96 96),(R u8 Z364 8),(R u8 Z364 8)⟩,⟨Z1321,(R Z5127 u96 96),Z1321,Z1321⟩,⟨Z2179,(R Z6404 u24 24),Z2179,Z2179⟩,⟨Z3051,(R (R Z7494 u44 44) u108 108),Z3051,Z3051⟩⟩,⟨⟨Z548,(R Z4427 u96 96),Z548,Z548⟩,⟨(R Z1435 u60 60),(R Z5397 u84 84),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u109 Z2362 109),(R (R Z6781 u24 24) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3392,(R (R (R Z7667 u24 24) u44 44) u108 108),Z3392,Z3392⟩⟩,⟨⟨Z830,Z4601,Z830,Z830⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5550,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2554 113),(R Z6976 u24 24),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3641,(R (R (R Z7822 u44 44) u64 64) u108 108),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3710,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z933 u84 84),Z4691,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1760,(R Z5603 u96 96),Z1760,Z1760⟩,⟨(R u113 Z2612 113),(R (R Z7070 u24 24) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3885,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1144,Z5016,Z1144,Z1144⟩,⟨Z1964,Z5964,Z1964,Z1964⟩,⟨(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R Z7419 u80 80),(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨Z471,(R Z4258 u84 84),Z471,Z471⟩,⟨Z1354,Z5172,Z1354,Z1354⟩,⟨Z2231,Z6536,Z2231,Z2231⟩,⟨(R u62 Z3175 62),(R Z7556 u64 64),(R u62 Z3175 62),(R u62 Z3175 62)⟩⟩,⟨⟨(R Z588 u44 44),Z4479,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u93 Z1489 93),(R Z5443 u96 96),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R (R Z2460 u40 40) u44 44) u64 64),(R (R (R Z6822 u24 24) u44 44) u108 108),(R (R (R Z2460 u40 40) u44 44) u64 64),(R (R (R Z2460 u40 40) u44 44) u64 64)⟩,⟨Z3495,(R (R (R Z7705 u40 40) u44 44) u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3760,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z986 u84 84),(R Z4937 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1815,(R Z5656 u96 96),Z1815,Z1815⟩,⟨(R u49 Z2688 49),(R Z7189 u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u8 Z258 8),(R Z4080 u96 96),(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1184,(R Z5079 u84 84),Z1184,Z1184⟩,⟨(R (R u39 Z2000 39) u40 40),(R (R Z6144 u44 44) u108 108),(R (R u39 Z2000 39) u40 40),(R (R u39 Z2000 39) u40 40)⟩,⟨(R u62 Z2965 62),(R Z7440 u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z498,(R Z4312 u84 84),Z498,Z498⟩,⟨Z1385,(R Z5335 u84 84),Z1385,Z1385⟩,⟨(R u45 Z2310 45),(R (R Z6625 u40 40) u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3246,(R (R Z7598 u44 44) u108 108),Z3246,Z3246⟩⟩,⟨⟨Z682,(R Z4517 u96 96),Z682,Z682⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5475,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2510 113),(R Z6860 u40 40),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3536,(R Z7742 u40 40),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3806,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u29 Z1044 29),Z4959,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1860,Z5701,Z1860,Z1860⟩,⟨(R u62 Z2751 62),(R (R Z7258 u44 44) u108 108),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z298,Z4130,Z298,Z298⟩,⟨(R u29 Z1255 29),Z5103,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2121 109),(R (R Z6320 u40 40) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z3023 u60 60),(R (R (R Z7470 u44 44) u80 80) u108 108),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z522,Z4368,Z522,Z522⟩,⟨Z1412,(R (R Z5366 u84 84) u96 96),Z1412,Z1412⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6712 u64 64),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3328,(R (R Z7642 u24 24) u64 64),Z3328,Z3328⟩⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),(R Z4551 u96 96),(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5525,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u49 Z2526 49),(R (R Z6938 u40 40) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3613,(R (R Z7780 u44 44) u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3857,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1117 u24 24),Z4985,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1924,Z5756,Z1924,Z1924⟩,⟨(R u56 Z2796 56),(R (R Z7363 u44 44) u108 108),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u24 24) u40 40),Z4155,(R (R (R u8 Z378 8) u24 24) u40 40),(R (R (R u8 Z378 8) u24 24) u40 40)⟩,⟨Z1328,Z5132,Z1328,Z1328⟩,⟨(R Z2183 u108 108),(R Z6452 u24 24),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3083 124),(R (R (R Z7505 u24 24) u44 44) u108 108),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u79 Z556 79),Z4441,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u124 Z1449 124),(R Z5407 u84 84),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z6790 u80 80),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3399,(R (R (R Z7671 u24 24) u44 44) u108 108),Z3399,Z3399⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4618,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5567,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2558 113),(R (R Z6985 u44 44) u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3651,(R (R (R Z7831 u44 44) u64 64) u108 108),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3719,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z944,Z4708,Z944,Z944⟩,⟨Z1765,Z5616,Z1765,Z1765⟩,⟨(R u113 Z2616 113),(R Z7078 u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3950,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1148,Z5024,Z1148,Z1148⟩,⟨Z1969,Z5996,Z1969,Z1969⟩,⟨(R u49 Z2907 49),(R (R Z7425 u24 24) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z478,(R Z4266 u84 84),Z478,Z478⟩,⟨Z1358,Z5182,Z1358,Z1358⟩,⟨(R Z2237 u108 108),Z6556,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R Z7570 u24 24) u40 40),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z594,Z4490,Z594,Z594⟩,⟨(R u93 Z1495 93),Z5449,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2482 u108 108),(R (R Z6828 u24 24) u64 64),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3503,(R (R Z7712 u44 44) u108 108),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3764,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z993,(R (R Z4941 u84 84) u96 96),Z993,Z993⟩,⟨Z1822,Z5663,Z1822,Z1822⟩,⟨(R u113 Z2714 113),(R (R (R Z7195 u44 44) u80 80) u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z272,Z4088,Z272,Z272⟩,⟨Z1195,(R Z5087 u84 84),Z1195,Z1195⟩,⟨Z2067,Z6200,Z2067,Z2067⟩,⟨(R u124 Z2986 124),(R (R (R Z7454 u44 44) u80 80) u108 108),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z502,(R Z4326 u96 96),Z502,Z502⟩,⟨Z1391,(R Z5343 u84 84),Z1391,Z1391⟩,⟨(R u109 Z2315 109),(R (R Z6636 u44 44) u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3261,(R (R Z7612 u44 44) u108 108),Z3261,Z3261⟩⟩,⟨⟨Z714,(R Z4525 u96 96),Z714,Z714⟩,⟨(R u93 Z1534 93),Z5489,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2514 113),(R (R Z6865 u44 44) u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3543,(R (R Z7750 u44 44) u108 108),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3828,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1070 93),Z4966,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1867,(R Z5712 u96 96),Z1867,Z1867⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R (R Z7277 u44 44) u64 64) u108 108),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u39 (R u8 Z307 8) 39),Z4139,(R u39 (R u8 Z307 8) 39),(R u39 (R u8 Z307 8) 39)⟩,⟨(R u93 Z1286 93),Z5110,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2144,(R Z6340 u80 80),Z2144,Z2144⟩,⟨(R u124 Z3029 124),(R (R Z7478 u64 64) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u79 Z539 79),Z4418,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1416,(R Z5373 u84 84),Z1416,Z1416⟩,⟨(R u45 Z2336 45),(R Z6747 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3337,(R (R Z7651 u24 24) u64 64),Z3337,Z3337⟩⟩,⟨⟨Z790,Z4567,Z790,Z790⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5532 u96 96),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2530 49),(R Z6947 u24 24),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3617,(R (R (R Z7798 u40 40) u44 44) u108 108),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3873,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1122,Z4992,Z1122,Z1122⟩,⟨(R Z1946 u40 40),Z5778,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u39 Z2807 39),(R Z7398 u80 80),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u65 Z434 65),Z4164,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1336,(R Z5139 u96 96),Z1336,Z1336⟩,⟨Z2187,(R (R (R Z6468 u24 24) u44 44) u108 108),Z2187,Z2187⟩,⟨(R u124 Z3091 124),(R (R Z7511 u24 24) u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z566,Z4446,Z566,Z566⟩,⟨(R u29 Z1470 29),(R Z5420 u96 96),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6795,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3433,(R Z7678 u24 24),Z3433,Z3433⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4651,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1735,Z5580,Z1735,Z1735⟩,⟨(R u49 Z2577 49),(R Z7010 u40 40),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3680,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z908,Z4670,Z908,Z908⟩,⟨Z1751,Z5592,Z1751,Z1751⟩,⟨(R u49 Z2589 49),(R (R Z7019 u44 44) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u8 Z154 8),Z3878,(R u8 Z154 8),(R u8 Z154 8)⟩,⟨Z1135,(R Z5002 u96 96),Z1135,Z1135⟩,⟨Z1953,Z5806,Z1953,Z1953⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7407 u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z452 65),Z4170,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1345,Z5148,Z1345,Z1345⟩,⟨(R Z2211 u44 44),(R Z6484 u24 24),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u124 (R Z3101 u108 108) 124),Z7526,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨Z573,Z4451,Z573,Z573⟩,⟨(R u29 Z1477 29),(R Z5432 u96 96),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u79 Z2421 79) 109),Z6807,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z3455,Z7688,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3737,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z959,Z4909,Z959,Z959⟩,⟨(R u39 Z1784 39),Z5633,(R u39 Z1784 39),(R u39 Z1784 39)⟩,⟨(R u56 Z2647 56),(R (R Z7130 u44 44) u108 108),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u65 Z226 65),Z4062,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1172 u24 24),Z5046,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1974,Z6016,Z1974,Z1974⟩,⟨(R u113 Z2939 113),(R (R Z7430 u24 24) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z488,(R Z4286 u84 84),Z488,Z488⟩,⟨Z1369,(R (R Z5316 u84 84) u96 96),Z1369,Z1369⟩,⟨(R u45 Z2298 45),Z6584,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7576 u24 24),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4510,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1502 29),(R Z5458 u96 96),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z6841 u44 44) u108 108),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3521,(R Z7726 u64 64),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3773,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1004,(R Z4951 u84 84),Z1004,Z1004⟩,⟨Z1847,Z5674,Z1847,Z1847⟩,⟨(R u62 (R u56 Z2736 56) 62),(R Z7227 u24 24),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨Z291,Z4104,Z291,Z291⟩,⟨Z1200,Z5092,Z1200,Z1200⟩,⟨(R (R Z2082 u72 72) u120 120),(R (R Z6265 u44 44) u108 108),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z2999,(R (R Z7462 u40 40) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z507,Z4346,Z507,Z507⟩,⟨Z1403,(R (R Z5352 u84 84) u96 96),Z1403,Z1403⟩,⟨(R u109 Z2322 109),Z6656,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3318,(R Z7626 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R Z4530 u96 96),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u29 Z1557 29),Z5509,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2519 113),Z6870,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3581,Z7760,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3842,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1091,Z4973,Z1091,Z1091⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z5724 u96 96),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2787,(R (R (R Z7300 u44 44) u80 80) u108 108),Z2787,Z2787⟩⟩,⟨⟨(R u8 Z354 8),(R Z4145 u96 96),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1307,Z5121,Z1307,Z1307⟩,⟨Z2170,Z6368,Z2170,Z2170⟩,⟨(R u124 Z3034 124),Z7490,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u79 Z545 79),Z4424,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1425,(R Z5384 u84 84),Z1425,Z1425⟩,⟨(R u109 Z2357 109),(R (R Z6772 u44 44) u108 108),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3359,(R (R Z7662 u24 24) u40 40),Z3359,Z3359⟩⟩,⟨⟨(R u8 Z795 8),Z4596,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1659,(R Z5541 u96 96),Z1659,Z1659⟩,⟨(R u113 Z2551 113),(R Z6971 u24 24),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3633,(R (R Z7814 u40 40) u64 64),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3688,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z930 u84 84),Z4675,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1756,(R Z5599 u96 96),Z1756,Z1756⟩,⟨(R u113 Z2603 113),(R Z7030 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z165,Z3882,Z165,Z165⟩,⟨Z1141,(R Z5007 u96 96),Z1141,Z1141⟩,⟨Z1961,Z5846,Z1961,Z1961⟩,⟨(R (R u56 (R Z2861 u40 40) 56) u64 64),(R Z7414 u80 80),(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩⟩,⟨⟨Z462,Z4187,Z462,Z462⟩,⟨Z1349,Z5159,Z1349,Z1349⟩,⟨Z2215,Z6520,Z2215,Z2215⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7547 u44 44) u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z582,Z4468,Z582,Z582⟩,⟨(R u93 Z1485 93),Z5437,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2457 u40 40) u44 44),(R Z6817 u64 64),(R (R Z2457 u40 40) u44 44),(R (R Z2457 u40 40) u44 44)⟩,⟨Z3489,(R (R Z7698 u44 44) u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z983 u84 84),Z4915,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1812 u103 103),Z5646,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R Z7153 u44 44) u108 108),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R Z244 u77 77),Z4074,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1181,(R Z5076 u84 84),Z1181,Z1181⟩,⟨(R u39 Z1996 39),Z6068,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u62 Z2953 62),(R (R Z7436 u40 40) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z495,(R Z4296 u84 84),Z495,Z495⟩,⟨Z1382,(R Z5326 u84 84),Z1382,Z1382⟩,⟨(R u45 Z2303 45),(R (R (R Z6601 u40 40) u44 44) u108 108),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3243,Z7582,Z3243,Z3243⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4514 u96 96),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1506 29),Z5466,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2507 113),(R Z6855 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3530,Z7735,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3799,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1011 u24 24),(R Z4955 u96 96),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1854,Z5692,Z1854,Z1854⟩,⟨(R u62 (R u56 Z2748 56) 62),(R Z7240 u40 40),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨(R Z295 u72 72),Z4120,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R (R (R (R Z1252 u72 72) u84 84) u96 96) u120 120),Z5097,(R (R (R (R Z1252 u72 72) u84 84) u96 96) u120 120),(R (R (R (R Z1252 u72 72) u84 84) u96 96) u120 120)⟩,⟨(R u109 Z2110 109),(R (R Z6304 u24 24) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z3020 u60 60),(R (R (R Z7467 u40 40) u64 64) u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z511,Z4352,Z511,Z511⟩,⟨Z1409,(R Z5358 u84 84),Z1409,Z1409⟩,⟨Z2329,(R Z6688 u64 64),Z2329,Z2329⟩,⟨Z3325,(R Z7637 u24 24),Z3325,Z3325⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),(R Z4535 u96 96),(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u93 Z1590 93),Z5516,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2523 49),(R Z6909 u40 40),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3591,(R (R Z7777 u44 44) u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3852,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1105,(R Z4980 u96 96),Z1105,Z1105⟩,⟨(R u109 Z1906 109),(R Z5738 u96 96),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 (R u39 Z2793 39) 56),(R Z7339 u24 24),(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩⟩,⟨⟨(R (R u8 Z375 8) u40 40),Z4150,(R (R u8 Z375 8) u40 40),(R (R u8 Z375 8) u40 40)⟩,⟨Z1322,Z5128,Z1322,Z1322⟩,⟨Z2180,Z6408,Z2180,Z2180⟩,⟨(R u124 Z3079 124),Z7495,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4428 u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1437 u60 60),(R Z5398 u84 84),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 Z2364 109),(R Z6782 u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3393,(R (R (R Z7668 u24 24) u44 44) u108 108),Z3393,Z3393⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4602,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5553,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2555 113),(R Z6977 u24 24),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3642,(R (R Z7825 u44 44) u108 108),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3715,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z934,Z4692,Z934,Z934⟩,⟨Z1761,(R Z5607 u96 96),Z1761,Z1761⟩,⟨(R u113 Z2613 113),(R Z7073 u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3886,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1145,Z5020,Z1145,Z1145⟩,⟨Z1965,(R Z5972 u80 80),Z1965,Z1965⟩,⟨(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R (R Z7422 u64 64) u80 80),(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨Z472,(R Z4262 u84 84),Z472,Z472⟩,⟨Z1355,Z5173,Z1355,Z1355⟩,⟨Z2232,(R (R Z6541 u44 44) u108 108),Z2232,Z2232⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z7560 u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z590 u44 44),Z4480,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u93 Z1490 93),Z5445,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R (R Z2461 u40 40) u44 44) u64 64),(R Z6823 u24 24),(R (R (R Z2461 u40 40) u44 44) u64 64),(R (R (R Z2461 u40 40) u44 44) u64 64)⟩,⟨Z3496,(R Z7706 u40 40),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3761,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z988,(R Z4938 u84 84),Z988,Z988⟩,⟨(R Z1817 u103 103),(R Z5657 u96 96),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2705 u61 61),(R (R Z7190 u24 24) u80 80),(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨(R u8 Z261 8),Z4084,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1186,(R Z5081 u84 84),Z1186,Z1186⟩,⟨(R (R u39 Z2001 39) u40 40),Z6172,(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,⟨(R Z2970 u60 60),(R (R Z7443 u64 64) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z499,Z4319,Z499,Z499⟩,⟨Z1388,(R Z5340 u84 84),Z1388,Z1388⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z6628 u40 40) u64 64),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3258,Z7601,Z3258,Z3258⟩⟩,⟨⟨Z694,(R Z4518 u96 96),Z694,Z694⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5476,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 Z2511 113),(R (R Z6862 u40 40) u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3538,(R Z7743 u40 40),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z87,Z3823,Z87,Z87⟩,⟨(R u29 Z1056 29),Z4960,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1863,(R Z5708 u96 96),Z1863,Z1863⟩,⟨(R u62 Z2754 62),(R Z7266 u40 40),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R Z299 u72 72),Z4132,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u29 Z1260 29),(R Z5104 u96 96),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u109 Z2122 109),(R (R (R Z6321 u44 44) u80 80) u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z3024 u60 60),(R (R (R Z7471 u44 44) u80 80) u108 108),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z532,(R Z4378 u96 96),Z532,Z532⟩,⟨Z1413,(R (R Z5367 u84 84) u96 96),Z1413,Z1413⟩,⟨(R u45 Z2333 45),(R Z6719 u24 24),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3331,(R (R (R Z7645 u24 24) u44 44) u108 108),Z3331,Z3331⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),(R Z4552 u96 96),(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u93 Z1594 93),Z5526,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2527 49),(R (R (R Z6939 u44 44) u80 80) u108 108),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3614,(R (R (R Z7781 u44 44) u64 64) u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3861,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1118 u24 24),Z4986,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1931,Z5760,Z1931,Z1931⟩,⟨(R u56 (R u39 Z2797 39) 56),(R (R Z7378 u44 44) u108 108),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u24 24) u40 40),Z4156,(R (R (R u8 Z379 8) u24 24) u40 40),(R (R (R u8 Z379 8) u24 24) u40 40)⟩,⟨Z1329,Z5133,Z1329,Z1329⟩,⟨(R Z2184 u108 108),(R Z6456 u24 24),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3085 124),(R Z7506 u24 24),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u79 Z557 79),Z4442,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u124 Z1455 124),(R Z5411 u84 84),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2385 45),(R (R Z6792 u64 64) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3403,(R (R (R (R Z7672 u24 24) u44 44) u64 64) u108 108),Z3403,Z3403⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4619,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5571,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2574,(R (R Z6994 u44 44) u108 108),Z2574,Z2574⟩,⟨Z3652,(R Z7845 u64 64),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3721,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z945,(R Z4905 u84 84),Z945,Z945⟩,⟨(R u39 Z1770 39),Z5618,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2617 113),(R (R Z7110 u24 24) u40 40),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3970,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1167,Z5028,Z1167,Z1167⟩,⟨Z1970,(R (R Z6001 u44 44) u108 108),Z1970,Z1970⟩,⟨(R u113 Z2927 113),(R (R (R Z7426 u24 24) u40 40) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z480,(R (R Z4270 u84 84) u96 96),Z480,Z480⟩,⟨Z1359,Z5186,Z1359,Z1359⟩,⟨(R Z2238 u108 108),Z6560,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R (R Z7571 u24 24) u44 44) u108 108),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z599,Z4492,Z599,Z599⟩,⟨(R u93 Z1497 93),Z5453,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z6831 u40 40),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3505,(R (R Z7714 u44 44) u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3765,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z997,(R Z4942 u84 84),Z997,Z997⟩,⟨Z1828,Z5666,Z1828,Z1828⟩,⟨(R u113 Z2719 113),(R Z7196 u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z281,Z4094,Z281,Z281⟩,⟨Z1196,Z5088,Z1196,Z1196⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z6208 u44 44) u108 108),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u124 Z2987 124),(R Z7455 u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z503,(R Z4327 u96 96),Z503,Z503⟩,⟨Z1393,(R Z5345 u84 84),Z1393,Z1393⟩,⟨(R u109 Z2316 109),(R (R Z6640 u44 44) u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3263,(R (R Z7613 u44 44) u108 108),Z3263,Z3263⟩⟩,⟨⟨Z715,(R Z4526 u96 96),Z715,Z715⟩,⟨(R (R Z1552 u96 96) u126 126),Z5493,(R (R Z1552 u96 96) u126 126),(R (R Z1552 u96 96) u126 126)⟩,⟨(R u113 Z2515 113),(R (R Z6866 u44 44) u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3564,(R (R Z7751 u44 44) u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3829,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1076 93),Z4967,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1868 u108 108),(R Z5716 u96 96),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2782 u120 120) u126 126),Z7287,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z4140,(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,⟨(R u93 Z1287 93),Z5114,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2156,(R (R Z6348 u64 64) u80 80),Z2156,Z2156⟩,⟨(R u124 Z3030 124),(R (R Z7482 u64 64) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z541,Z4419,Z541,Z541⟩,⟨Z1418,(R Z5375 u84 84),Z1418,Z1418⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z6749 u80 80),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3339,(R (R (R Z7653 u24 24) u44 44) u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u8 Z791 8),Z4572,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R Z1629 u64 64),(R Z5533 u96 96),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u49 Z2531 49),(R (R Z6952 u44 44) u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3618,(R (R (R Z7800 u40 40) u44 44) u108 108),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z141,Z3874,Z141,Z141⟩,⟨Z1124,Z4993,Z1124,Z1124⟩,⟨(R Z1947 u40 40),Z5782,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2828,(R (R Z7399 u24 24) u80 80),Z2828,Z2828⟩⟩,⟨⟨(R u65 Z440 65),Z4166,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1341,(R Z5141 u96 96),Z1341,Z1341⟩,⟨(R Z2188 u108 108),(R Z6472 u24 24),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3093 124),Z7513,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z567,Z4447,Z567,Z567⟩,⟨(R u29 Z1471 29),Z5424,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2409 109),(R (R Z6799 u44 44) u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3434,(R Z7679 u24 24),Z3434,Z3434⟩⟩,⟨⟨Z883,Z4652,Z883,Z883⟩,⟨Z1736,(R Z5587 u96 96),Z1736,Z1736⟩,⟨(R u49 Z2578 49),(R Z7013 u40 40),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3682,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z926,Z4671,Z926,Z926⟩,⟨Z1753,Z5593,Z1753,Z1753⟩,⟨(R u49 Z2590 49),(R (R Z7020 u44 44) u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u8 Z158 8),Z3879,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1136,(R Z5003 u96 96),Z1136,Z1136⟩,⟨Z1954,Z5810,Z1954,Z1954⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R Z7410 u64 64) u80 80),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R Z455 u77 77),Z4171,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1346,Z5151,Z1346,Z1346⟩,⟨(R Z2212 u44 44),Z6500,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R (R Z7532 u44 44) u108 108),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z576,Z4452,Z576,Z576⟩,⟨(R u29 Z1480 29),Z5433,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u109 (R u79 Z2424 79) 109),(R Z6810 u40 40),(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,⟨Z3456,(R (R Z7690 u44 44) u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3738,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z960,(R Z4910 u96 96),Z960,Z960⟩,⟨Z1789,Z5637,Z1789,Z1789⟩,⟨(R Z2652 u60 60),(R (R Z7138 u44 44) u108 108),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u65 Z227 65),Z4066,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1173 u24 24),Z5050,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1975,Z6020,Z1975,Z1975⟩,⟨Z2942,(R (R Z7431 u24 24) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z489,(R Z4288 u84 84),Z489,Z489⟩,⟨Z1370,(R Z5318 u84 84),Z1370,Z1370⟩,⟨(R u45 Z2299 45),Z6592,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7577 u24 24) u64 64),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R Z615 u108 108),Z4511,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u29 Z1503 29),(R Z5459 u96 96),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2496 49),Z6843,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3524,(R Z7729 u64 64),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3774,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1005,Z4952,Z1005,Z1005⟩,⟨Z1848,Z5675,Z1848,Z1848⟩,⟨(R u56 Z2738 56),(R Z7233 u24 24),(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨Z292,Z4117,Z292,Z292⟩,⟨(R (R (R Z1248 u72 72) u84 84) u96 96),Z5093,(R (R (R Z1248 u72 72) u84 84) u96 96),(R (R (R Z1248 u72 72) u84 84) u96 96)⟩,⟨Z2083,(R (R Z6268 u44 44) u108 108),Z2083,Z2083⟩,⟨Z3015,(R (R Z7463 u40 40) u80 80),Z3015,Z3015⟩⟩,⟨⟨Z508,Z4349,Z508,Z508⟩,⟨Z1406,(R Z5353 u84 84),Z1406,Z1406⟩,⟨(R u109 Z2323 109),Z6673,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3319,(R Z7629 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R Z722 u77 77),(R Z4531 u96 96),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u29 Z1564 29),(R Z5510 u96 96),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2520 113),(R Z6873 u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3582,(R (R (R Z7769 u40 40) u44 44) u108 108),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3847,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1095,Z4974,Z1095,Z1095⟩,⟨(R u45 (R u39 Z1885 39) 45),(R Z5732 u96 96),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u56 (R u39 Z2790 39) 56),(R Z7320 u24 24),(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨(R u8 Z355 8),(R Z4146 u96 96),(R u8 Z355 8),(R u8 Z355 8)⟩,⟨Z1316,Z5122,Z1316,Z1316⟩,⟨Z2171,(R (R Z6376 u44 44) u108 108),Z2171,Z2171⟩,⟨(R u124 Z3035 124),Z7491,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z546,(R Z4425 u96 96),Z546,Z546⟩,⟨Z1427,(R Z5385 u84 84),Z1427,Z1427⟩,⟨(R u109 Z2359 109),(R Z6779 u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3373,(R (R Z7663 u24 24) u40 40),Z3373,Z3373⟩⟩,⟨⟨Z796,Z4599,Z796,Z796⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5545,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2552 113),(R (R Z6974 u24 24) u40 40),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3635,(R (R Z7818 u44 44) u108 108),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3707,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z931 u84 84),Z4676,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1757,(R Z5601 u96 96),Z1757,Z1757⟩,⟨(R u113 Z2604 113),(R Z7033 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z176,Z3883,Z176,Z176⟩,⟨Z1142,(R Z5011 u96 96),Z1142,Z1142⟩,⟨Z1962,Z5856,Z1962,Z1962⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R (R Z7416 u44 44) u80 80) u108 108),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨Z465,Z4188,Z465,Z465⟩,⟨Z1350,Z5160,Z1350,Z1350⟩,⟨Z2229,Z6524,Z2229,Z2229⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7550 u44 44) u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z586,(R Z4470 u96 96),Z586,Z586⟩,⟨(R u93 Z1486 93),Z5438,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2458 u44 44) u64 64),(R Z6818 u24 24),(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,⟨Z3491,Z7699,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3758,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z984 u84 84),Z4916,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1813 u103 103),(R Z5653 u96 96),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2682 49),(R Z7169 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z247,(R Z4078 u96 96),Z247,Z247⟩,⟨Z1182,(R (R Z5077 u84 84) u96 96),Z1182,Z1182⟩,⟨(R (R u39 Z1998 39) u40 40),(R (R Z6076 u44 44) u108 108),(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,⟨(R u62 Z2963 62),(R (R (R Z7437 u44 44) u80 80) u108 108),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z496,(R Z4310 u84 84),Z496,Z496⟩,⟨Z1383,(R Z5328 u84 84),Z1383,Z1383⟩,⟨(R u45 Z2305 45),(R (R (R Z6604 u40 40) u44 44) u108 108),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3244,(R Z7587 u64 64),Z3244,Z3244⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4515 u96 96),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5468,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2508 113),(R (R (R Z6856 u40 40) u44 44) u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3531,Z7738,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3800,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1015 u24 24),Z4956,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1856,Z5693,Z1856,Z1856⟩,⟨(R u62 (R u56 Z2749 56) 62),(R (R Z7241 u44 44) u108 108),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4126 u84 84),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R (R (R Z1253 u72 72) u84 84) u96 96) u120 120),Z5101,(R (R (R (R Z1253 u72 72) u84 84) u96 96) u120 120),(R (R (R (R Z1253 u72 72) u84 84) u96 96) u120 120)⟩,⟨(R u109 Z2115 109),(R Z6308 u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z3021 u60 60),(R (R (R Z7468 u44 44) u80 80) u108 108),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z512,Z4366,Z512,Z512⟩,⟨Z1410,(R (R Z5363 u84 84) u96 96),Z1410,Z1410⟩,⟨(R u45 Z2330 45),Z6696,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3326,(R Z7638 u24 24),Z3326,Z3326⟩⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),(R Z4536 u96 96),(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5520,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u49 Z2524 49),(R (R Z6934 u24 24) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3594,(R (R Z7778 u44 44) u108 108),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3854,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1114,Z4982,Z1114,Z1114⟩,⟨(R u109 Z1917 109),(R Z5742 u96 96),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 Z2794 56),(R Z7341 u24 24),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨(R (R (R u8 Z376 8) u24 24) u40 40),Z4152,(R (R (R u8 Z376 8) u24 24) u40 40),(R (R (R u8 Z376 8) u24 24) u40 40)⟩,⟨Z1323,Z5129,Z1323,Z1323⟩,⟨Z2181,Z6416,Z2181,Z2181⟩,⟨(R u124 Z3080 124),(R Z7500 u64 64),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u79 Z551 79),Z4434,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1442,(R Z5402 u84 84),Z1442,Z1442⟩,⟨Z2382,(R (R (R Z6786 u44 44) u80 80) u108 108),Z2382,Z2382⟩,⟨Z3395,(R (R (R Z7669 u24 24) u44 44) u108 108),Z3395,Z3395⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4603,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5554,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2556 113),(R Z6978 u24 24),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3644,(R (R (R Z7826 u44 44) u64 64) u108 108),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3716,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z936,Z4706,Z936,Z936⟩,⟨Z1762,Z5611,Z1762,Z1762⟩,⟨(R u113 Z2614 113),(R (R Z7074 u40 40) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3946,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1146,Z5022,Z1146,Z1146⟩,⟨Z1966,(R Z5984 u24 24),Z1966,Z1966⟩,⟨(R u49 Z2895 49),(R (R Z7423 u24 24) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z475,(R Z4263 u84 84),Z475,Z475⟩,⟨Z1356,Z5177,Z1356,Z1356⟩,⟨Z2235,(R (R Z6544 u44 44) u108 108),Z2235,Z2235⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7563 u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z591 u44 44),Z4486,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u93 Z1492 93),Z5447,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2469,(R Z6824 u24 24),Z2469,Z2469⟩,⟨Z3498,(R Z7707 u40 40),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3762,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z991,(R Z4939 u84 84),Z991,Z991⟩,⟨Z1818,(R Z5658 u96 96),Z1818,Z1818⟩,⟨(R u113 Z2708 113),(R Z7191 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u8 Z262 8),Z4086,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1190,(R Z5082 u84 84),Z1190,Z1190⟩,⟨(R (R u39 Z2002 39) u40 40),Z6180,(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,⟨(R u124 Z2975 124),(R (R (R Z7446 u44 44) u80 80) u108 108),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z500,Z4320,Z500,Z500⟩,⟨Z1389,(R (R Z5341 u84 84) u96 96),Z1389,Z1389⟩,⟨(R u109 Z2313 109),(R (R Z6632 u44 44) u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3259,(R (R (R Z7605 u40 40) u44 44) u108 108),Z3259,Z3259⟩⟩,⟨⟨Z695,(R Z4519 u96 96),Z695,Z695⟩,⟨(R u93 Z1531 93),Z5480,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2512 113),(R (R Z6863 u44 44) u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3540,(R (R Z7748 u44 44) u108 108),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z88,Z3826,Z88,Z88⟩,⟨(R u29 Z1057 29),Z4961,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1865 u108 108),(R Z5710 u96 96),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2770,(R (R Z7273 u44 44) u108 108),Z2770,Z2770⟩⟩,⟨⟨Z300,Z4136,Z300,Z300⟩,⟨(R u29 Z1267 29),Z5105,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2133,(R (R (R Z6324 u44 44) u80 80) u108 108),Z2133,Z2133⟩,⟨(R u124 Z3026 124),(R (R (R Z7472 u44 44) u80 80) u108 108),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R Z533 u15 15),Z4388,(R Z533 u15 15),(R Z533 u15 15)⟩,⟨Z1414,(R (R Z5368 u84 84) u96 96),Z1414,Z1414⟩,⟨(R u45 Z2334 45),Z6727,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3333,(R Z7647 u24 24),Z3333,Z3333⟩⟩,⟨⟨(R u8 Z788 8),Z4556,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5527,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u49 Z2528 49),(R Z6941 u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3615,Z7784,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3866,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1119 u24 24),Z4990,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1943,Z5769,Z1943,Z1943⟩,⟨(R u39 Z2801 39),(R (R Z7379 u44 44) u108 108),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u1 Z408 1),Z4162,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1330,Z5137,Z1330,Z1330⟩,⟨(R Z2185 u108 108),(R Z6460 u24 24),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3087 124),(R Z7507 u24 24),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z562,Z4443,Z562,Z562⟩,⟨(R (R Z1460 u84 84) u96 96),Z5418,(R (R Z1460 u84 84) u96 96),(R (R Z1460 u84 84) u96 96)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6793,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3417,(R Z7674 u24 24),Z3417,Z3417⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4620,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1712,Z5572,Z1712,Z1712⟩,⟨Z2575,(R (R Z7002 u44 44) u108 108),Z2575,Z2575⟩,⟨Z3653,(R Z7850 u64 64),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3722,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z953,Z4906,Z953,Z953⟩,⟨(R u39 Z1771 39),Z5619,(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨Z2628,(R (R (R Z7111 u24 24) u44 44) u108 108),Z2628,Z2628⟩⟩,⟨⟨(R u1 Z195 1),Z4050,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1169 u24 24),Z5037,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1971,(R (R Z6004 u44 44) u108 108),Z1971,Z1971⟩,⟨(R u113 Z2928 113),(R (R (R (R Z7427 u24 24) u44 44) u80 80) u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z482,(R (R Z4272 u84 84) u96 96),Z482,Z482⟩,⟨Z1360,(R Z5313 u84 84),Z1360,Z1360⟩,⟨(R Z2239 u108 108),(R (R Z6573 u44 44) u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3211,(R Z7572 u24 24),Z3211,Z3211⟩⟩,⟨⟨Z605,Z4494,Z605,Z605⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5454 u96 96),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z6832 u44 44) u108 108),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3506,(R (R Z7715 u44 44) u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3767,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z998,(R Z4943 u84 84),Z998,Z998⟩,⟨Z1834,Z5667,Z1834,Z1834⟩,⟨(R u113 Z2720 113),(R Z7199 u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z282,Z4098,Z282,Z282⟩,⟨Z1197,Z5089,Z1197,Z1197⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6224,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u124 Z2988 124),(R Z7456 u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z504,Z4334,Z504,Z504⟩,⟨Z1394,(R Z5346 u84 84),Z1394,Z1394⟩,⟨(R u109 Z2318 109),(R (R Z6644 u44 44) u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3296 124),(R (R Z7616 u44 44) u108 108),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),(R Z4527 u96 96),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨Z1553,Z5494,Z1553,Z1553⟩,⟨(R u113 Z2516 113),(R (R Z6867 u44 44) u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3566,(R (R Z7752 u44 44) u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3830,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1077 93),(R Z4968 u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1869 u108 108),(R Z5718 u96 96),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z7294 u80 80),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u79 Z340 79),Z4142,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u93 Z1292 93),Z5115,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2157 u44 44),Z6352,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u124 Z3031 124),(R (R Z7485 u64 64) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z542,Z4420,Z542,Z542⟩,⟨Z1419,(R Z5376 u84 84),Z1419,Z1419⟩,⟨(R u45 Z2338 45),(R Z6752 u24 24),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3341,(R (R Z7659 u24 24) u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u8 Z792 8),Z4587,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R (R Z1630 u24 24) u64 64),(R Z5535 u96 96),(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u49 Z2532 49),(R Z6958 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3619,(R (R (R Z7801 u40 40) u44 44) u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3875,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1132,Z4995,Z1132,Z1132⟩,⟨(R Z1948 u40 40),Z5797,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2831,(R Z7400 u80 80),Z2831,Z2831⟩⟩,⟨⟨(R u65 Z441 65),Z4167,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1342,(R Z5142 u96 96),Z1342,Z1342⟩,⟨Z2189,(R Z6476 u24 24),Z2189,Z2189⟩,⟨(R u124 Z3096 124),(R (R Z7515 u44 44) u108 108),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z568,Z4448,Z568,Z568⟩,⟨(R u29 Z1473 29),Z5425,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2411 109),Z6800,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3451,(R (R Z7681 u24 24) u64 64),Z3451,Z3451⟩⟩,⟨⟨Z894,Z4654,Z894,Z894⟩,⟨Z1737,Z5588,Z1737,Z1737⟩,⟨(R u49 Z2579 49),(R (R Z7015 u40 40) u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3684,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z927,Z4672,Z927,Z927⟩,⟨Z1754,Z5597,Z1754,Z1754⟩,⟨(R u49 Z2591 49),(R (R (R Z7021 u44 44) u64 64) u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u8 Z159 8),Z3880,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1137,(R Z5005 u96 96),Z1137,Z1137⟩,⟨Z1956,Z5838,Z1956,Z1956⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R Z7411 u24 24) u80 80),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z459,Z4172,Z459,Z459⟩,⟨Z1347,Z5152,Z1347,Z1347⟩,⟨(R Z2213 u44 44),(R (R Z6508 u44 44) u108 108),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u124 (R Z3103 u108 108) 124),(R (R (R Z7539 u40 40) u44 44) u108 108),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨Z577,Z4466,Z577,Z577⟩,⟨(R (R u29 Z1483 29) u61 61),Z5434,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2435,(R (R Z6811 u44 44) u108 108),Z2435,Z2435⟩,⟨Z3458,(R Z7696 u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3739,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z979,Z4911,Z979,Z979⟩,⟨Z1800,Z5638,Z1800,Z1800⟩,⟨(R u124 Z2662 124),Z7141,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u65 Z232 65),Z4069,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1177,(R Z5073 u84 84),Z1177,Z1177⟩,⟨Z1976,Z6036,Z1976,Z1976⟩,⟨Z2946,(R (R Z7432 u24 24) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z491,(R Z4292 u84 84),Z491,Z491⟩,⟨Z1380,(R Z5320 u84 84),Z1380,Z1380⟩,⟨(R u45 Z2301 45),Z6596,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3237 u61 61),(R Z7580 u40 40),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4512,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5463 u96 96),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u49 Z2505 49),(R (R Z6849 u44 44) u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3525,(R Z7731 u64 64),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3793,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1009,Z4953,Z1009,Z1009⟩,⟨Z1850,Z5679,Z1850,Z1850⟩,⟨(R u62 (R u56 Z2745 56) 62),(R Z7234 u24 24),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨Z293,Z4118,Z293,Z293⟩,⟨(R (R (R Z1249 u84 84) u96 96) u120 120),Z5095,(R (R (R Z1249 u84 84) u96 96) u120 120),(R (R (R Z1249 u84 84) u96 96) u120 120)⟩,⟨(R u45 Z2084 45),(R Z6296 u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3018,(R (R Z7464 u40 40) u80 80),Z3018,Z3018⟩⟩,⟨⟨Z509,Z4350,Z509,Z509⟩,⟨Z1407,(R Z5354 u84 84),Z1407,Z1407⟩,⟨(R u109 Z2325 109),Z6676,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3320,(R (R Z7635 u24 24) u40 40),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z767 79),(R Z4532 u96 96),(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u29 Z1566 29),Z5512,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2521 113),(R Z6880 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3585,(R Z7770 u40 40),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3848,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1101,Z4978,Z1101,Z1101⟩,⟨(R u45 (R u39 Z1886 39) 45),(R Z5733 u96 96),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u56 Z2791 56),(R Z7332 u24 24),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R u8 Z358 8),(R Z4147 u96 96),(R u8 Z358 8),(R u8 Z358 8)⟩,⟨Z1317,Z5126,Z1317,Z1317⟩,⟨Z2172,Z6392,Z2172,Z2172⟩,⟨Z3044,Z7492,Z3044,Z3044⟩⟩,⟨⟨Z547,(R Z4426 u96 96),Z547,Z547⟩,⟨Z1430,(R Z5389 u84 84),Z1430,Z1430⟩,⟨(R u109 Z2360 109),(R Z6780 u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3375,(R (R (R Z7666 u24 24) u40 40) u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u8 Z797 8),Z4600,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5546,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2553 113),(R (R (R Z6975 u24 24) u44 44) u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3639,(R (R Z7821 u44 44) u108 108),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3708,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z932 u84 84),Z4690,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1759,(R Z5602 u96 96),Z1759,Z1759⟩,⟨(R u113 Z2605 113),(R Z7053 u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z182,Z3884,Z182,Z182⟩,⟨Z1143,Z5015,Z1143,Z1143⟩,⟨Z1963,(R (R Z5926 u44 44) u108 108),Z1963,Z1963⟩,⟨(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R Z7417 u80 80),(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨Z466,(R Z4254 u84 84),Z466,Z466⟩,⟨Z1353,Z5164,Z1353,Z1353⟩,⟨Z2230,(R Z6532 u64 64),Z2230,Z2230⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7551 u44 44) u64 64) u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4471 u96 96),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u93 Z1488 93),Z5442,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2459 u40 40) u64 64),(R (R Z6821 u24 24) u40 40),(R (R Z2459 u40 40) u64 64),(R (R Z2459 u40 40) u64 64)⟩,⟨Z3493,(R Z7704 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3759,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z985 u84 84),Z4920,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1814 u103 103),(R Z5654 u96 96),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2687 49),(R (R Z7181 u44 44) u108 108),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u8 Z249 8),(R Z4079 u96 96),(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1183,(R Z5078 u84 84),Z1183,Z1183⟩,⟨(R (R u39 Z1999 39) u40 40),Z6136,(R (R u39 Z1999 39) u40 40),(R (R u39 Z1999 39) u40 40)⟩,⟨(R u62 Z2964 62),(R Z7438 u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z497,(R Z4311 u84 84),Z497,Z497⟩,⟨Z1384,(R (R Z5329 u84 84) u96 96),Z1384,Z1384⟩,⟨(R u45 Z2306 45),(R Z6613 u40 40),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3245,Z7592,Z3245,Z3245⟩⟩,⟨⟨Z671,(R Z4516 u96 96),Z671,Z671⟩,⟨(R u29 Z1508 29),Z5472,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2509 113),(R Z6857 u40 40),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3534,(R (R (R Z7741 u40 40) u44 44) u108 108),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3803,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1042,Z4957,Z1042,Z1042⟩,⟨Z1857,Z5697,Z1857,Z1857⟩,⟨(R u56 Z2750 56),(R (R Z7250 u44 44) u108 108),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z297 u72 72),(R Z4128 u84 84),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1254,Z5102,Z1254,Z1254⟩,⟨(R u109 Z2116 109),(R Z6316 u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z3022 u60 60),(R (R (R Z7469 u44 44) u80 80) u108 108),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z516,Z4367,Z516,Z516⟩,⟨Z1411,(R (R Z5364 u84 84) u96 96),Z1411,Z1411⟩,⟨(R u45 Z2331 45),(R Z6700 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3327,(R Z7641 u24 24),Z3327,Z3327⟩⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),(R Z4550 u96 96),(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R u93 Z1592 93),(R Z5521 u96 96),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2525 49),(R Z6935 u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3596,(R (R Z7779 u44 44) u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3855,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1116 u24 24),Z4984,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1920 u103 103),(R Z5746 u96 96),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u56 (R u39 Z2795 39) 56),Z7357,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u24 24) u40 40),Z4154,(R (R (R u8 Z377 8) u24 24) u40 40),(R (R (R u8 Z377 8) u24 24) u40 40)⟩,⟨Z1327,Z5131,Z1327,Z1327⟩,⟨Z2182,(R (R Z6424 u44 44) u108 108),Z2182,Z2182⟩,⟨(R u124 Z3082 124),(R Z7501 u24 24),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u79 Z555 79),Z4436,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u124 Z1443 124),(R Z5403 u84 84),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2383 45),(R Z6787 u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3397,(R (R (R Z7670 u24 24) u44 44) u108 108),Z3397,Z3397⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4604,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5558,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2557 113),(R (R Z6981 u24 24) u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3649,(R (R (R Z7829 u44 44) u64 64) u108 108),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3718,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z941,Z4707,Z941,Z941⟩,⟨Z1763,Z5612,Z1763,Z1763⟩,⟨(R u113 Z2615 113),(R (R (R Z7075 u44 44) u80 80) u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3947,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1147,Z5023,Z1147,Z1147⟩,⟨Z1967,Z5992,Z1967,Z1967⟩,⟨(R u49 Z2902 49),(R (R Z7424 u24 24) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z476,(R Z4264 u84 84),Z476,Z476⟩,⟨Z1357,Z5178,Z1357,Z1357⟩,⟨(R Z2236 u108 108),Z6552,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z7567 u24 24),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z593,Z4488,Z593,Z593⟩,⟨(R u93 Z1493 93),Z5448,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2475,(R Z6825 u24 24),Z2475,Z2475⟩,⟨Z3500,(R (R Z7711 u40 40) u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3763,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z992,(R Z4940 u84 84),Z992,Z992⟩,⟨Z1821,(R Z5662 u96 96),Z1821,Z1821⟩,⟨(R u113 Z2713 113),(R (R Z7194 u40 40) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u8 Z263 8),Z4087,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1193,(R Z5083 u84 84),Z1193,Z1193⟩,⟨(R u39 Z2003 39),Z6192,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u124 Z2976 124),(R (R Z7453 u40 40) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z501,Z4322,Z501,Z501⟩,⟨Z1390,(R Z5342 u84 84),Z1390,Z1390⟩,⟨(R u109 Z2314 109),(R (R Z6633 u44 44) u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3260,(R Z7606 u40 40),Z3260,Z3260⟩⟩,⟨⟨Z696,(R Z4520 u96 96),Z696,Z696⟩,⟨(R u93 Z1532 93),Z5488,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2513 113),(R (R Z6864 u44 44) u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3542,(R (R Z7749 u44 44) u108 108),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3827,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1065,Z4965,Z1065,Z1065⟩,⟨(R Z1866 u108 108),(R Z5711 u96 96),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2779,(R (R Z7276 u44 44) u108 108),Z2779,Z2779⟩⟩,⟨⟨(R u8 Z303 8),Z4138,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨(R u93 Z1281 93),Z5109,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2136,(R Z6332 u80 80),Z2136,Z2136⟩,⟨(R u124 Z3028 124),(R (R (R (R Z7473 u44 44) u64 64) u80 80) u108 108),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z536,Z4396,Z536,Z536⟩,⟨Z1415,(R (R Z5372 u84 84) u96 96),Z1415,Z1415⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6744,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3335,(R Z7648 u24 24),Z3335,Z3335⟩⟩,⟨⟨Z789,Z4565,Z789,Z789⟩,⟨(R Z1627 u24 24),Z5531,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2529 49),(R (R Z6945 u64 64) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3616,(R (R (R Z7797 u40 40) u44 44) u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3868,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1121 u24 24),(R Z4991 u96 96),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1945 u40 40),Z5773,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u39 Z2804 39),(R (R (R Z7382 u44 44) u64 64) u108 108),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z429,Z4163,Z429,Z429⟩,⟨Z1335,(R Z5138 u96 96),Z1335,Z1335⟩,⟨(R Z2186 u108 108),(R (R Z6464 u24 24) u40 40),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3089 124),(R Z7508 u24 24),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z565,Z4444,Z565,Z565⟩,⟨(R u29 Z1468 29),Z5419,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2394 45),(R Z6794 u24 24),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3427,(R (R Z7677 u24 24) u64 64),Z3427,Z3427⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4650,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1723,Z5576,Z1723,Z1723⟩,⟨(R u49 Z2576 49),(R Z7008 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3733,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z954,Z4907,Z954,Z954⟩,⟨(R u39 Z1782 39),Z5620,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u56 Z2634 56),(R Z7114 u24 24),(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨(R u1 Z200 1),Z4051,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1170 u24 24),Z5041,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1972,Z6008,Z1972,Z1972⟩,⟨(R u113 Z2933 113),(R (R Z7428 u24 24) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z485,(R Z4278 u84 84),Z485,Z485⟩,⟨Z1362,(R Z5314 u84 84),Z1362,Z1362⟩,⟨(R Z2240 u108 108),(R (R Z6576 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7573 u24 24),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z612 u80 80),Z4495,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1500,(R Z5455 u96 96),Z1500,Z1500⟩,⟨(R Z2485 u80 80),Z6833,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3512,(R (R Z7716 u44 44) u108 108),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3769,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z999,(R Z4946 u84 84),Z999,Z999⟩,⟨(R (R Z1840 u40 40) u44 44),Z5671,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z2731,(R (R Z7201 u64 64) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z283,Z4099,Z283,Z283⟩,⟨Z1198,Z5090,Z1198,Z1198⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6228,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z2992,(R Z7457 u80 80),Z2992,Z2992⟩⟩,⟨⟨Z505,Z4342,Z505,Z505⟩,⟨Z1396,(R Z5347 u84 84),Z1396,Z1396⟩,⟨(R u109 Z2319 109),(R (R Z6648 u44 44) u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R (R Z3314 u96 96) u120 120) u126 126),(R (R (R Z7617 u44 44) u64 64) u108 108),(R (R (R Z3314 u96 96) u120 120) u126 126),(R (R (R Z3314 u96 96) u120 120) u126 126)⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R Z4528 u96 96),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u29 Z1554 29),Z5498,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2517 113),(R (R (R Z6868 u44 44) u64 64) u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3572,(R (R (R Z7753 u44 44) u64 64) u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3831,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1082 93),Z4969,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1870 u108 108),(R Z5719 u96 96),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2785 u126 126),(R (R Z7295 u24 24) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u79 Z343 79),Z4143,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u93 Z1293 93),(R Z5116 u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2158 u44 44),(R Z6356 u24 24),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u124 Z3032 124),(R (R Z7487 u64 64) u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u79 Z543 79),Z4421,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1421,(R Z5377 u84 84),Z1421,Z1421⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z6756 u40 40),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3352,(R (R (R (R Z7660 u24 24) u40 40) u44 44) u108 108),Z3352,Z3352⟩⟩,⟨⟨Z793,Z4594,Z793,Z793⟩,⟨(R (R Z1631 u24 24) u64 64),(R Z5536 u96 96),(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u113 Z2549 113),(R Z6959 u24 24),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3620,(R (R (R (R Z7802 u40 40) u44 44) u64 64) u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u8 Z147 8),Z3876,(R u8 Z147 8),(R u8 Z147 8)⟩,⟨Z1133,Z4997,Z1133,Z1133⟩,⟨(R Z1950 u40 40),Z5801,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z7405 u80 80),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z446 65),Z4168,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1343,(R Z5143 u96 96),Z1343,Z1343⟩,⟨Z2209,(R Z6477 u24 24),Z2209,Z2209⟩,⟨(R u124 (R Z3099 u108 108) 124),Z7516,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z570,Z4449,Z570,Z570⟩,⟨(R u29 Z1474 29),Z5426,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 (R u79 Z2412 79) 109),(R Z6805 u64 64),(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,⟨Z3452,(R (R Z7684 u24 24) u64 64),Z3452,Z3452⟩⟩,⟨⟨Z906,Z4655,Z906,Z906⟩,⟨Z1749,Z5589,Z1749,Z1749⟩,⟨(R u49 Z2587 49),(R (R Z7016 u44 44) u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3677⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34454 ok34454)
