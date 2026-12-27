import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s38438 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408225) (lf 1044926379995037734) (lf 57349)) (node (lf 15637880997) (lf 8264925054926368129048) (lf 15637880997) (lf 15637880997)) (node (lf 12101532530700077023300) (lf 8265105215404137693238) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 62129722466349) (lf 118756382998536) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1188963496369373188) (lf 900827138058944536) (lf 1153029269094957112) (lf 1188963496369373188)) (node (lf 3691421747) (lf 95663149137950) (lf 3691421747) (lf 3691421747)) (node (lf 12396716473473078755400) (lf 1130504670667014152) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16577896691) (lf 1098955282677366796) (lf 16577896691) (lf 16577896691))) (node (node (lf 1204243) (lf 1008913530458210348) (lf 1062968272603676742) (lf 1204243)) (node (lf 3825655861) (lf 9371756731943835041836) (lf 3825655861) (lf 3825655861)) (node (lf 2056415) (lf 1130512369127571492) (lf 2056415) (lf 2056415)) (node (lf 9445881521099734106334) (lf 972878684514353172) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 101715094446217) (lf 1080973872671359048) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953575599) (lf 8265060175009817395246) (lf 12953575599) (lf 12953575599)) (node (lf 7852630117) (lf 1130537660177088582) (lf 7852630117) (lf 7852630117)) (node (lf 3178801) (lf 1153052356557783062) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597579) (lf 3162479) (lf 140749836845104) (lf 1597579)) (node (lf 1417261) (lf 7896026202248525037592) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 9371864829330008408128) (lf 1663051) (lf 1663051)) (node (lf 69826572574827) (lf 972885280778911752) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1646729) (lf 94562496643102) (lf 8707908139066776682552) (lf 1646729)) (node (lf 64324987297813) (lf 918834384642424862) (lf 64324987297813) (lf 64324987297813)) (node (lf 12544308434414017740820) (lf 137998104920076) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2023543) (lf 9076861010750892507148) (lf 2023543) (lf 2023543))) (node (node (lf 10182981059645083369476) (lf 864790088998453300) (lf 17181638736) (lf 10182981059645083369476)) (node (lf 106115288703129) (lf 7527172396562072010796) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510338135) (lf 1130533259983028262) (lf 6510338135) (lf 6510338135)) (node (lf 3195139) (lf 9076861015148939018260) (lf 3195139) (lf 3195139))) (node (node (lf 14765490316) (lf 1144026468625399884) (lf 14765490316) (lf 14765490316)) (node (lf 140750441922748) (lf 7379562419573154644020) (lf 140750441922748) (lf 140750441922748)) (node (lf 9003074085041038983332) (lf 17181925592) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3391803) (lf 1107975676205858852) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10000343173) (lf 3219847) (lf 14496170032) (lf 10000343173)) (node (lf 1062952877763674252) (lf 9371846792941266337816) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 59928551661581) (lf 1008916274136907848) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114718443) (lf 1044909887320621064) (lf 17114718443) (lf 17114718443))) (node (node (lf 1155211) (lf 112163272884254) (lf 9002902928456405270596) (lf 1155211)) (node (lf 9002857885867424759972) (lf 1008916274136809502) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116164807) (lf 1130534357884059662) (lf 135804116164807) (lf 135804116164807)) (node (lf 1144050111280365782) (lf 8707691943194918322190) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 47832447049751) (lf 100061195821110) (lf 1108015265201700972) (lf 47832447049751)) (node (lf 1564851) (lf 9371909854331165917228) (lf 1564851) (lf 1564851)) (node (lf 141302345474265) (lf 17181925424) (lf 141302345474265) (lf 141302345474265)) (node (lf 3195149) (lf 140747555078166) (lf 3195149) (lf 3195149))) (node (node (lf 1351717) (lf 1144046257687216240) (lf 1351717) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 9371864822732938641460) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577847527) (lf 140754334679156) (lf 16577847527) (lf 16577847527)) (node (lf 3227975) (lf 1062939679261327396) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4764852231) (lf 83567380250648) (lf 1099008059235991600) (lf 4764852231)) (node (lf 105015105872015) (lf 783720896249823262) (lf 105015105872015) (lf 105015105872015)) (node (lf 16040681671) (lf 9371954907919625748556) (lf 16040681671) (lf 16040681671)) (node (lf 62129722499121) (lf 1153051256106614792) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1215997190170861578) (lf 810742501865848876) (lf 8707908145663846449220) (lf 1215997190170861578)) (node (lf 93696104730989123407757334) (lf 1144037459110920222) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1008925627905540248) (lf 1130494776001740822) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2056435) (lf 675621313334919188) (lf 2056435) (lf 2056435))) (node (node (lf 1253401) (lf 963877535526600768) (lf 9076897093423981297774) (lf 1253401)) (node (lf 1581245) (lf 7896026214343152943150) (lf 1581245) (lf 1581245)) (node (lf 1876131) (lf 138001863278660) (lf 1876131) (lf 1876131)) (node (lf 3195173) (lf 8560181045397803286550) (lf 3195173) (lf 3195173))) (node (node (lf 10846928735012479320070) (lf 6715389545532692463640) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15503794375) (lf 8855301946572114755638) (lf 15503794375) (lf 15503794375)) (node (lf 1080992019110461640) (lf 8781325793804024987656) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3375445) (lf 1062940778772693030) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 286739) (lf 3195235) (lf 9003074048749571244070) (lf 286739)) (node (lf 127555698213028) (lf 7084360455804573614104) (lf 127555698213028) (lf 127555698213028)) (node (lf 110514274869385) (lf 9371954895824997842998) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507057873069) (lf 1098953083654111240) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1188989885655097350) (lf 89620398899224) (lf 8707755016679445807160) (lf 1188989885655097350)) (node (lf 12282388627) (lf 1144009971319816222) (lf 12282388627) (lf 12282388627)) (node (lf 12396716473473078755400) (lf 1130512367248523272) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 9224480056519836713138) (lf 972885281047347212) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013707411) (lf 1144008874291871788) (lf 8707908146763358076998) (lf 12013707411)) (node (lf 35737953542169) (lf 819749695819005996) (lf 35737953542169) (lf 35737953542169)) (node (lf 1126021967398977738) (lf 1130533259848810532) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 9408965512754617893054) (lf 882786896194338836) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 828746454143238280) (lf 1144024269602144328) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 17114325167) (lf 8265105211006091182126) (lf 17114325167) (lf 17114325167)) (node (lf 7852564517) (lf 138004279394384) (lf 7852564517) (lf 7852564517)) (node (lf 3326257) (lf 747687701318516772) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1089541) (lf 3408241) (lf 1044942872669356080) (lf 1089541)) (node (lf 26941055082509) (lf 7379562404179991855128) (lf 26941055082509) (lf 26941055082509)) (node (lf 15772262603) (lf 1144019866924777536) (lf 15772262603) (lf 15772262603)) (node (lf 69826438291503) (lf 9002893888271801679880) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 80396297311661228071944203) (lf 98966985670686) (lf 9003074058645175894072) (lf 80396297311661228071944203)) (node (lf 93091568025198314593222676) (lf 1080963973643681822) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 65426780905495) (lf 137998105182220) (lf 65426780905495) (lf 65426780905495)) (node (lf 8523800679) (lf 6789077437138304417806) (lf 8523800679) (lf 8523800679))) (node (node (lf 10268876933) (lf 98966985932852) (lf 140753058463824) (lf 10268876933)) (node (lf 499763) (lf 8855337969871575646252) (lf 499763) (lf 499763)) (node (lf 6376054815) (lf 140754334040102) (lf 6376054815) (lf 6376054815)) (node (lf 3449251) (lf 738672807629848598) (lf 3449251) (lf 3449251))) (node (node (lf 4362330137) (lf 123158389325908) (lf 4362330137) (lf 4362330137)) (node (lf 581699) (lf 8265006135112823734324) (lf 581699) (lf 581699)) (node (lf 7047274567) (lf 1130538761970434152) (lf 7047274567) (lf 7047274567)) (node (lf 3375425) (lf 8707691955289546227748) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074117765) (lf 3441021) (lf 134148203872304) (lf 11074117765)) (node (lf 26941189316623) (lf 8855355973274968883224) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827939107644646129676) (lf 8855401035659521736776) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040911023) (lf 1107960283043332104) (lf 16040911023) (lf 16040911023))) (node (node (lf 13758472331) (lf 117653516083230) (lf 1044942872669454404) (lf 13758472331)) (node (lf 9002857885867424645268) (lf 963882476215304222) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061571222) (lf 1130485979774369812) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1144050110474928310) (lf 9002893891570336563214) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 118207768879251) (lf 1144021519950659638) (lf 140753998905462) (lf 118207768879251)) (node (lf 2056371) (lf 6715425586424339398702) (lf 2056371) (lf 2056371)) (node (lf 140752589668568) (lf 138001057972280) (lf 140752589668568) (lf 140752589668568)) (node (lf 3195157) (lf 8707691947592964833302) (lf 3195157) (lf 3195157))) (node (node (lf 10773348927598900822020) (lf 810731499300306968) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1026932878649893058) (lf 1144013269855010868) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16577781927) (lf 7305577260705321746440) (lf 16577781927) (lf 16577781927)) (node (lf 3408201) (lf 140748494864420) (lf 3408201) (lf 3408201)))) (node (node (node (lf 9597689991) (lf 878296495538143256) (lf 1108016358136594480) (lf 9597689991)) (node (lf 1071952929991475342) (lf 900814488306286622) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16040648847) (lf 1144037459110920276) (lf 16040648847) (lf 16040648847)) (node (lf 13577312604388730732592) (lf 7231799293808627335180) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 11745222791) (lf 864785697394393132) (lf 9076861041537218084932) (lf 11745222791)) (node (lf 135802102669479) (lf 7527055302971760164908) (lf 135802102669479) (lf 135802102669479)) (node (lf 761883) (lf 1130512368188047382) (lf 761883) (lf 761883)) (node (lf 208914994659388) (lf 738671708118220820) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 1677910025) (lf 1080969474624847936) (lf 1677910025) (lf 1677910025)) (node (lf 1564735) (lf 7379562416274619760686) (lf 1564735) (lf 1564735)) (node (lf 1892515) (lf 1130533261996294212) (lf 1892515) (lf 1892515)) (node (lf 3326245) (lf 1071939182068891670) (lf 3326245) (lf 3326245))) (node (node (lf 11745419399) (lf 774702704428941336) (lf 11745419399) (lf 11745419399)) (node (lf 8486466154191170060422) (lf 8265042165009354391606) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040960235) (lf 7305649318299359805448) (lf 16040960235) (lf 16040960235)) (node (lf 3490133) (lf 828753596270444582) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1204357) (lf 3178857) (lf 1153055656166457382) (lf 1204357)) (node (lf 1400875) (lf 7896017195049270280216) (lf 1400875) (lf 1400875)) (node (lf 128107668906181) (lf 7896107289032050409536) (lf 128107668906181) (lf 128107668906181)) (node (lf 130307497500845) (lf 828737103596027912) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 13490004103) (lf 1008895936929988632) (lf 1062950674377605176) (lf 13490004103)) (node (lf 1482805) (lf 918833285130780702) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 1130531058946473992) (lf 14430134419) (lf 14430134419)) (node (lf 7852433461) (lf 118756651696140) (lf 7852433461) (lf 7852433461))) (node (node (lf 945853788350218387) (lf 864786796906020910) (lf 9076861042636729712710) (lf 945853788350218387)) (node (lf 11511056563710617616408) (lf 9371765739143089799212) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 794717) (lf 140754334023716) (lf 794717) (lf 794717)) (node (lf 141303419248833) (lf 8560181044298291658772) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 253979) (lf 1008918477656555596) (lf 253979) (lf 253979)) (node (lf 4362575929) (lf 9371954891426951331886) (lf 4362575929) (lf 4362575929)) (node (lf 15638241477) (lf 138005219033168) (lf 15638241477) (lf 15638241477)) (node (lf 3359031) (lf 882795691481890852) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630585349) (lf 3375481) (lf 140750642249776) (lf 4630585349)) (node (lf 90673421238059478307651620) (lf 8265006119719660945432) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1679437) (lf 8855446067257749012544) (lf 1679437) (lf 1679437)) (node (lf 13503584177088541573166) (lf 972886380290555912) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 11476787339) (lf 100060054863902) (lf 9076897063737167347768) (lf 11476787339)) (node (lf 134702322573461) (lf 105558753935390) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311441748167) (lf 1098955282677194764) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986667575) (lf 738668409583337486) (lf 7986667575) (lf 7986667575))) (node (node (lf 810731505810817156) (lf 1008905279020490804) (lf 140753326932048) (lf 810731505810817156)) (node (lf 516123) (lf 8265060173910305767468) (lf 516123) (lf 516123)) (node (lf 17114603743) (lf 16844980272) (lf 17114603743) (lf 17114603743)) (node (lf 3178761) (lf 828744798566744086) (lf 3178761) (lf 3178761))) (node (node (lf 158333969612824) (lf 1008923977362178134) (lf 158333969612824) (lf 158333969612824)) (node (lf 1630403) (lf 7896107282434980642868) (lf 1630403) (lf 1630403)) (node (lf 7449927719) (lf 1108015258624950299) (lf 7449927719) (lf 7449927719)) (node (lf 3547567) (lf 972885282657959972) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221798021) (lf 3359103) (lf 130856380121136) (lf 13221798021)) (node (lf 25841409253391) (lf 1080947480969510936) (lf 25841409253391) (lf 25841409253391)) (node (lf 121509793800333) (lf 9372026963314640552008) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856946281) (lf 1108004264716713992) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1417357) (lf 123158389325854) (lf 1107993268392165444) (lf 1417357)) (node (lf 65424767508519) (lf 117653516222494) (lf 65424767508519) (lf 65424767508519)) (node (lf 123709622509769) (lf 1130511268542185492) (lf 123709622509769) (lf 123709622509769)) (node (lf 7986815033) (lf 1044913185855504398) (lf 7986815033) (lf 7986815033))) (node (node (lf 118209782145171) (lf 900827140743299136) (lf 1153055660595642472) (lf 118209782145171)) (node (lf 4362575925) (lf 810743596075876398) (lf 4362575925) (lf 4362575925)) (node (lf 827459) (lf 1130534360702631992) (lf 827459) (lf 827459)) (node (lf 3359007) (lf 7305793441184017317910) (lf 3359007) (lf 3359007))) (node (node (lf 15369347237) (lf 918817891967811608) (lf 15369347237) (lf 15369347237)) (node (lf 1026932878448541828) (lf 8855446060660679245876) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13282160193960349040712) (lf 9002677715489687502856) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3391821) (lf 9003074047650059616292) (lf 3391821) (lf 3391821)))) (node (node (node (lf 10134610055) (lf 810731500307120152) (lf 140753998102576) (lf 10134610055)) (node (lf 62125695688749) (lf 1008900880973791262) (lf 62125695688749) (lf 62125695688749)) (node (lf 130855441318030) (lf 9372026971011221946454) (lf 130855441318030) (lf 130855441318030)) (node (lf 141303419347177) (lf 7231862344203410636812) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 11745222791) (lf 900814488306475052) (lf 118760544010310) (lf 11745222791)) (node (lf 9076653869361651925158) (lf 6715425585324827770924) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 680011) (lf 1130534358420930582) (lf 680011) (lf 680011)) (node (lf 1720444884563640382) (lf 882786895388868628) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 3825410069) (lf 918844286085726280) (lf 3825410069) (lf 3825410069)) (node (lf 8523358271) (lf 8265006131814288850990) (lf 8523358271) (lf 8523358271)) (node (lf 1990851) (lf 1130538759554515012) (lf 1990851) (lf 1990851)) (node (lf 3260711) (lf 1071975468637208598) (lf 3260711) (lf 3260711))) (node (node (lf 8486322024707295297670) (lf 9371720692151699734552) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 40136939708425) (lf 7896125297933001785398) (lf 40136939708425) (lf 40136939708425)) (node (lf 9224444023324234301610) (lf 7305658325498614562824) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3490135) (lf 882796791798988838) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1335431) (lf 3342697) (lf 1062950674377408560) (lf 1335431)) (node (lf 15772000427) (lf 7084369463003828371480) (lf 15772000427) (lf 15772000427)) (node (lf 972888033719779464) (lf 918839882737614912) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1080994218401956012) (lf 9002839845076273135624) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 13490004101) (lf 1144003925751349272) (lf 1062968271664152632) (lf 13490004101)) (node (lf 33538930286629) (lf 1080962874132037662) (lf 33538930286629) (lf 33538930286629)) (node (lf 64327135043605) (lf 1130537656016338952) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443654324) (lf 140746884251660) (lf 16443654324) (lf 16443654324))) (node (node (lf 46732801122309) (lf 1080959579020197934) (lf 129756868477008) (lf 46732801122309)) (node (lf 12953526455) (lf 7896071249239915102252) (lf 12953526455) (lf 12953526455)) (node (lf 15101305037) (lf 1130512369261789222) (lf 15101305037) (lf 15101305037)) (node (lf 1157564758318907584) (lf 1107966880113098772) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 14832279693) (lf 1080976068271767619) (lf 14832279693) (lf 14832279693)) (node (lf 141300197728441) (lf 819754093865517108) (lf 141300197728441) (lf 141300197728441)) (node (lf 15906676901) (lf 138004682965102) (lf 15906676901) (lf 15906676901)) (node (lf 3227961) (lf 1044925280483147812) (lf 3227961) (lf 3227961)))) (node (node (node (lf 2483200005) (lf 3473785) (lf 1062958370958917680) (lf 2483200005)) (node (lf 130303739076749) (lf 900803493995544600) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551710789) (lf 8265060189303468556360) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175194343) (lf 9002902895471056437256) (lf 16175194343) (lf 16175194343))) (node (node (lf 42334217674763) (lf 109962102112286) (lf 972886384317087812) (lf 42334217674763)) (node (lf 134702591025301) (lf 1144019866924613662) (lf 134702591025301) (lf 134702591025301)) (node (lf 122610110881943) (lf 137998239399950) (lf 122610110881943) (lf 122610110881943)) (node (lf 135805995245751) (lf 9076545759876487626766) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 30238650343447) (lf 864791194952532022) (lf 140753998102608) (lf 30238650343447)) (node (lf 1564861) (lf 1080958476085788716) (lf 1564861) (lf 1564861)) (node (lf 1843297) (lf 138004547862576) (lf 1843297) (lf 1843297)) (node (lf 3293449) (lf 118757322522646) (lf 3293449) (lf 3293449))) (node (node (lf 1351843) (lf 1080987063388209219) (lf 1351843) (lf 1351843)) (node (lf 46734412161093) (lf 918833285667848244) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040927463) (lf 1130538762373087342) (lf 16040927463) (lf 16040927463)) (node (lf 3293509) (lf 972886382169604132) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2617319431) (lf 3473791) (lf 1062977062656868400) (lf 2617319431)) (node (lf 91277957943850287122169894) (lf 9371909843336049639448) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1062962225558880396) (lf 8265105227498765598796) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129856913457) (lf 1153049057083326472) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 13758472325) (lf 139646432993310) (lf 1071975471724216388) (lf 13758472325)) (node (lf 93694038668630720082395158) (lf 1008923970718318622) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123159866687688) (lf 1130534358286712852) (lf 123159866687688) (lf 123159866687688)) (node (lf 206716105818168) (lf 1107963581578215438) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 963870386017198226) (lf 105564055699520) (lf 1153052362329145452) (lf 963870386017198226)) (node (lf 499765) (lf 9371756733043346669614) (lf 499765) (lf 499765)) (node (lf 1892581) (lf 140754334187576) (lf 1892581) (lf 1892581)) (node (lf 3178785) (lf 8707745990788493377558) (lf 3178785) (lf 3178785))) (node (node (lf 99517413499013) (lf 1080947480969068568) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027736542807803314182) (lf 7527136373262611120182) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 132506789388489) (lf 7305586267904576503816) (lf 132506789388489) (lf 132506789388489)) (node (lf 3178833) (lf 828753594659766310) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13355901063) (lf 864780748853870616) (lf 8560172056890246201400) (lf 13355901063)) (node (lf 1369155862660497452) (lf 819750793317302302) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 53331750395977) (lf 1130493675550572552) (lf 53331750395977) (lf 53331750395977)) (node (lf 140753663541480) (lf 828739301008605196) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 9530605704) (lf 963864889196724268) (lf 1098987168514834502) (lf 9530605704)) (node (lf 9076653868811560468630) (lf 810742496564248620) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810635) (lf 1130494776941264932) (lf 1810635) (lf 1810635)) (node (lf 141304358953199) (lf 1044916484390125588) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 101715094462613) (lf 109964249694280) (lf 101715094462613) (lf 101715094462613)) (node (lf 4228243487) (lf 7896107279136445759534) (lf 4228243487) (lf 4228243487)) (node (lf 7315726437) (lf 138003206422598) (lf 7315726437) (lf 7315726437)) (node (lf 3391789) (lf 1153049058022850582) (lf 3391789) (lf 3391789))) (node (node (lf 12416508041) (lf 7379481339386699038744) (lf 12416508041) (lf 12416508041)) (node (lf 57729796874309) (lf 963870381587464246) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315742797) (lf 828737101985349640) (lf 7315742797) (lf 7315742797)) (node (lf 3473755) (lf 891803991053746214) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 90117) (lf 3490145) (lf 1062940778772955174) (lf 90117)) (node (lf 15637717129) (lf 8855220865286147522584) (lf 15637717129) (lf 15637717129)) (node (lf 12101532530700077006856) (lf 8855401025763917086774) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 7315497005) (lf 1044909887320358920) (lf 7315497005) (lf 7315497005))) (node (node (lf 9740205143286557491204) (lf 918823944382414872) (lf 891813886658396216) (lf 9740205143286557491204)) (node (lf 12282405043) (lf 963865983540641822) (lf 12282405043) (lf 12282405043)) (node (lf 1513271052884082760) (lf 882780298318929928) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 16443662547) (lf 7231952416195958210572) (lf 16443662547) (lf 16443662547))) (node (node (lf 1543675923) (lf 1080958479508570156) (lf 1071975471858434118) (lf 1543675923)) (node (lf 35737953558553) (lf 7084369473998944649260) (lf 35737953558553) (lf 35737953558553)) (node (lf 1728715) (lf 137999715794980) (lf 1728715) (lf 1728715)) (node (lf 9445881521099734106302) (lf 8707691946493453205524) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 119307280490633) (lf 1080973874818842696) (lf 119307280490633) (lf 119307280490633)) (node (lf 17114341567) (lf 963865983540953134) (lf 17114341567) (lf 17114341567)) (node (lf 7315693637) (lf 1130538759688732742) (lf 7315693637) (lf 7315693637)) (node (lf 3211569) (lf 9076897045045469675542) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1335443) (lf 3285391) (lf 891820483057057840) (lf 1335443)) (node (lf 26941055131685) (lf 8264961083723387158552) (lf 26941055131685) (lf 26941055131685)) (node (lf 7181279307) (lf 963875879145603136) (lf 7181279307) (lf 7181279307)) (node (lf 69826572574823) (lf 8560172030501967134728) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 13490135177) (lf 107213926793246) (lf 9003056044246666379320) (lf 13490135177)) (node (lf 93091568025198314593337380) (lf 100061195714590) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762974726246480931749908) (lf 1130511268005314572) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8523800691) (lf 1153051256375050252) (lf 8523800691) (lf 8523800691))) (node (node (lf 10268876947) (lf 878307492533633076) (lf 1062977062656868432) (lf 10268876947)) (node (lf 12416622745) (lf 900814489111822380) (lf 12416622745) (lf 12416622745)) (node (lf 8523620447) (lf 1130534359494672422) (lf 8523620447) (lf 8523620447)) (node (lf 3219847) (lf 1153051256911921172) (lf 3219847) (lf 3219847))) (node (node (lf 120958896734348) (lf 117658683621460) (lf 120958896734348) (lf 120958896734348)) (node (lf 140750441922744) (lf 7527136372163099492404) (lf 140750441922744) (lf 140750441922744)) (node (lf 1892455) (lf 1130533264412213352) (lf 1892455) (lf 1892455)) (node (lf 3473723) (lf 140748494602276) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11074084997) (lf 3375485) (lf 127550328799280) (lf 11074084997)) (node (lf 1062952877763625100) (lf 918817892505059352) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100344827939109294114947140) (lf 1080973869248577608) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 140203773485231) (lf 1062924286098538504) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 11610988683) (lf 10939432990) (lf 9076689904751377694788) (lf 11610988683)) (node (lf 9002857885867424759956) (lf 1080973869248479262) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116066455) (lf 1130537656418992142) (lf 135804116066455) (lf 135804116066455)) (node (lf 1144050111280365750) (lf 9076626824669780443150) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 84023517438318590189256710) (lf 963877534855512118) (lf 140753327816812) (lf 84023517438318590189256710)) (node (lf 1564843) (lf 8855446056262632734764) (lf 1564843) (lf 1564843)) (node (lf 123709958095064) (lf 1130511270958104632) (lf 123709958095064) (lf 123709958095064)) (node (lf 3244301) (lf 7231952421693516349462) (lf 3244301) (lf 3244301))) (node (node (lf 55528894341157) (lf 1144046255204073539) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681115941660810297348) (lf 963869282075836468) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911047) (lf 140754334695542) (lf 16040911047) (lf 16040911047)) (node (lf 3260743) (lf 1071946878650286116) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2617434119) (lf 107212584501272) (lf 1108015258624950320) (lf 2617434119)) (node (lf 131403384938639) (lf 810742494416699422) (lf 131403384938639) (lf 131403384938639)) (node (lf 13624729743) (lf 9372026965513663807564) (lf 13624729743) (lf 13624729743)) (node (lf 62129454063665) (lf 1153055654153191432) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1215997190170861574) (lf 810742495423397932) (lf 9003056050843736145988) (lf 1215997190170861574)) (node (lf 101717107957911) (lf 1144046255204073502) (lf 101717107957911) (lf 101717107957911)) (node (lf 123159866572952) (lf 137998776008726) (lf 123159866572952) (lf 123159866572952)) (node (lf 2056427) (lf 8707538824106122330132) (lf 2056427) (lf 2056427))) (node (node (lf 1677910037) (lf 1008911880586788928) (lf 1153055660998295662) (lf 1677910037)) (node (lf 12685058221) (lf 8264961095818015064110) (lf 12685058221) (lf 12685058221)) (node (lf 1925351) (lf 118760409694235) (lf 1925351) (lf 1925351)) (node (lf 3227941) (lf 8707754997987748134934) (lf 3227941) (lf 3227941))) (node (node (lf 10847144907794593103878) (lf 7084324427007554584600) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13490512007) (lf 9371810780636921724982) (lf 13490512007) (lf 13490512007)) (node (lf 1925227) (lf 9002686722688942260232) (lf 1925227) (lf 1925227)) (node (lf 3391829) (lf 1098969576328527910) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 548883) (lf 3228003) (lf 9076861025044543668262) (lf 548883)) (node (lf 127554490237064) (lf 7379508360984463310872) (lf 127554490237064) (lf 127554490237064)) (node (lf 128107668906183) (lf 9372026953419035902006) (lf 128107668906183) (lf 128107668906183)) (node (lf 132507057823949) (lf 140746615554056) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1188989885655097348) (lf 83568521404440) (lf 9002902921859335503928) (lf 1188989885655097348)) (node (lf 16308953267) (lf 819754091852234782) (lf 16308953267) (lf 16308953267)) (node (lf 1728595) (lf 137997836746760) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 8707745985290935238668) (lf 2007157) (lf 2007157))) (node (node (lf 14161191059) (lf 810743601377476654) (lf 9003056051943247773766) (lf 14161191059)) (node (lf 4362543157) (lf 7896026213243641315372) (lf 4362543157) (lf 4362543157)) (node (lf 1810525) (lf 1130534359360454692) (lf 1810525) (lf 1810525)) (node (lf 141304358904033) (lf 8560172037099036901396) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 972861642219094152) (lf 112155823800387) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1144019871287656622) (lf 8855401021365870575662) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 6778560549) (lf 138004547862608) (lf 6778560549) (lf 6778560549)) (node (lf 3391797) (lf 7231871364596804927524) (lf 3391797) (lf 3391797)))) (node (node (node (lf 872488965) (lf 3457393) (lf 1062957271447273520) (lf 872488965)) (node (lf 59926672416805) (lf 7527136356769936703512) (lf 59926672416805) (lf 59926672416805)) (node (lf 13758980235) (lf 8265105220901695832128) (lf 13758980235) (lf 13758980235)) (node (lf 13503584177088541573222) (lf 9076680864566774104072) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 9597722763) (lf 98960543219742) (lf 9076861034940148318264) (lf 9597722763)) (node (lf 101716973740197) (lf 1144014369366392862) (lf 101716973740197) (lf 101716973740197)) (node (lf 12618104422856248672326) (lf 1130531059214909452) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8523800663) (lf 9076473702282449567758) (lf 8523800663) (lf 8523800663))) (node (node (lf 12147957909) (lf 98961684193332) (lf 1071986461069115472) (lf 12147957909)) (node (lf 499739) (lf 9371846803936382615596) (lf 499739) (lf 499739)) (node (lf 8523603999) (lf 138001057775664) (lf 8523603999) (lf 8523603999)) (node (lf 3482023) (lf 747680004737122326) (lf 3482023) (lf 3482023))) (node (node (lf 6509813785) (lf 131948912214083) (lf 6509813785) (lf 6509813785)) (node (lf 614467) (lf 8855301945472603127860) (lf 614467) (lf 614467)) (node (lf 7047274535) (lf 140754334580840) (lf 7047274535) (lf 7047274535)) (node (lf 3408193) (lf 9002839860469435924516) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221601413) (lf 3473789) (lf 135247849717808) (lf 13221601413)) (node (lf 61026184060967) (lf 9371864807339775852568) (lf 61026184060967) (lf 61026184060967)) (node (lf 130305886871749) (lf 9371909869724328706120) (lf 130305886871749) (lf 130305886871749)) (node (lf 17114718383) (lf 140746615816200) (lf 17114718383) (lf 17114718383))) (node (node (lf 1155205) (lf 117660831105054) (lf 1062957271447371844) (lf 1155205)) (node (lf 1499191) (lf 1008918473160097822) (lf 1499191) (lf 1499191)) (node (lf 9076770979996205891734) (lf 1130493676355878932) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9372058511608756486326) (lf 891790796914212878) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 100615582834823) (lf 900825483422728227) (lf 8781713156148537688168) (lf 100615582834823)) (node (lf 2056363) (lf 7084360467899201519662) (lf 2056363) (lf 2056363)) (node (lf 140752589652184) (lf 138003206307896) (lf 140752589652184) (lf 140752589652184)) (node (lf 3277077) (lf 8781478923887937257494) (lf 3277077) (lf 3277077))) (node (node (lf 88255274414894044026257412) (lf 819738698689265688) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 918844288368394372) (lf 8265105214304626065460) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15503777959) (lf 666607517010395144) (lf 15503777959) (lf 15503777959)) (node (lf 3424585) (lf 1062968270321975332) (lf 3424585) (lf 3424585)))) (node (node (node (lf 10134560903) (lf 783715955561054232) (lf 140753461166128) (lf 10134560903)) (node (lf 1071961176664260750) (lf 918828887084204062) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16040845455) (lf 1144046255204073556) (lf 16040845455) (lf 16040845455)) (node (lf 132507192107241) (lf 972859992279531532) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1171591) (lf 864785690951942188) (lf 1153051260133146692) (lf 1171591)) (node (lf 135802102669463) (lf 7895990184446622285868) (lf 135802102669463) (lf 135802102669463)) (node (lf 778323) (lf 137998776270870) (lf 778323) (lf 778323)) (node (lf 208914457788476) (lf 9002749779680795328532) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 3825410071) (lf 1080971125838446656) (lf 3825410071) (lf 3825410071)) (node (lf 4362592311) (lf 7527136368864564609070) (lf 4362592311) (lf 4362592311)) (node (lf 1990891) (lf 1130534361507938372) (lf 1990891) (lf 1990891)) (node (lf 3162407) (lf 1098960780235767830) (lf 3162407) (lf 3162407))) (node (node (lf 12282290311) (lf 7895981166252251250712) (lf 12282290311) (lf 12282290311)) (node (lf 1646665) (lf 8855337975369133785142) (lf 1646665) (lf 1646665)) (node (lf 15906726059) (lf 738665111048454152) (lf 15906726059) (lf 15906726059)) (node (lf 3359063) (lf 972878685722312742) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1335429) (lf 3211625) (lf 882806686598234160) (lf 1335429)) (node (lf 3154485291) (lf 8264952076524132401176) (lf 3154485291) (lf 3154485291)) (node (lf 119310502109321) (lf 8265042170506912530496) (lf 119310502109321) (lf 119310502109321)) (node (lf 1080994218402152652) (lf 972878683709046792) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 10268778631) (lf 1008889885857701912) (lf 1071957873766563896) (lf 10268778631)) (node (lf 31339638579237) (lf 98961684070430) (lf 31339638579237) (lf 31339638579237)) (node (lf 16309182611) (lf 1130533257969762312) (lf 16309182611) (lf 16309182611)) (node (lf 7852433461) (lf 1044912086343876620) (lf 7852433461) (lf 7852433461))) (node (node (lf 1220629) (lf 900815587817930787) (lf 1153051260267364422) (lf 1220629)) (node (lf 106115288719541) (lf 7379562415175108132908) (lf 106115288719541) (lf 106115288719541)) (node (lf 6241820749) (lf 137999849750566) (lf 6241820749) (lf 6241820749)) (node (lf 141304291786976) (lf 1044916484390387732) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 221203) (lf 1008918473160097859) (lf 221203) (lf 221203)) (node (lf 4362543153) (lf 7084369478396991160372) (lf 4362543153) (lf 4362543153)) (node (lf 15638241445) (lf 17181925456) (lf 15638241445) (lf 15638241445)) (node (lf 3424567) (lf 891802890870849572) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1409392645) (lf 3408249) (lf 108857020432432) (lf 1409392645)) (node (lf 90673421238059478307651596) (lf 8855301930079440338968) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535388921925) (lf 9371954901322555981888) (lf 44535388921925) (lf 44535388921925)) (node (lf 13503584177088541540398) (lf 8560181037701221892104) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 13624270987) (lf 105564055535646) (lf 1153055657374416952) (lf 13624270987)) (node (lf 103916265447589) (lf 963875879145439262) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804250415315) (lf 1130537656284774412) (lf 135804250415315) (lf 135804250415315)) (node (lf 69826975031351) (lf 6789149494732342476814) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1237015) (lf 1008913530995081268) (lf 1099009158747635792) (lf 1237015)) (node (lf 417835) (lf 8855355984270085161004) (lf 417835) (lf 417835)) (node (lf 1827031) (lf 14495907867) (lf 1827031) (lf 1827031)) (node (lf 3211529) (lf 882787994900496406) (lf 3211529) (lf 3211529))) (node (node (lf 158336117375000) (lf 1144031961552699459) (lf 158336117375000) (lf 158336117375000)) (node (lf 1663171) (lf 8265042163909842763828) (lf 1663171) (lf 1663171)) (node (lf 7986798663) (lf 1130538762238869612) (lf 7986798663) (lf 7986798663)) (node (lf 3178821) (lf 8707745998485074772004) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1105927) (lf 3383707) (lf 134154915053616) (lf 1105927)) (node (lf 61026049810471) (lf 1143997876692221976) (lf 61026049810471) (lf 61026049810471)) (node (lf 130305886822541) (lf 963882476215369804) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856946257) (lf 140751984984072) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1679501) (lf 131948912074782) (lf 140750642348100) (lf 1679501)) (node (lf 65424767508503) (lf 123151745450014) (lf 65424767508503) (lf 65424767508503)) (node (lf 123709622509721) (lf 1130512368053829652) (lf 123709622509721) (lf 123709622509721)) (node (lf 7852597305) (lf 1062927584633421838) (lf 7852597305) (lf 7852597305))) (node (node (lf 118209782145159) (lf 918839888039215168) (lf 1153056760107286632) (lf 118209782145159)) (node (lf 4362575917) (lf 7896017207143898185774) (lf 4362575917) (lf 4362575917)) (node (lf 827427) (lf 1098979471933243419) (lf 827427) (lf 827427)) (node (lf 3408159) (lf 882787995705966614) (lf 3408159) (lf 3408159))) (node (node (lf 12148056197) (lf 83568521101336) (lf 12148056197) (lf 12148056197)) (node (lf 1630279) (lf 9371954894725486215220) (lf 1630279) (lf 1630279)) (node (lf 132506789404873) (lf 6124994647185017716744) (lf 132506789404873) (lf 132506789404873)) (node (lf 3440973) (lf 9076861023945032040484) (lf 3440973) (lf 3440973)))) (node (node (node (lf 11208351879) (lf 819744752580083736) (lf 7305793459875714990136) (lf 11208351879)) (node (lf 62126769446959) (lf 1080958476085461022) (lf 62126769446959) (lf 62126769446959)) (node (lf 130856783528078) (lf 9372026976508780085344) (lf 130856783528078) (lf 130856783528078)) (node (lf 1153054011731837160) (lf 7305649320498383061004) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9597722761) (lf 918828892922937388) (lf 1044943972181082182) (lf 9597722761)) (node (lf 9076653869361651925142) (lf 7084360466799689891884) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765570287955020955674) (lf 1130537656955863062) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 1720444884563509310) (lf 891794094777827348) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 31337759285257) (lf 918844280247222339) (lf 31337759285257) (lf 31337759285257)) (node (lf 4228309039) (lf 9371810776238875213870) (lf 4228309039) (lf 4228309039)) (node (lf 1990819) (lf 140754334285892) (lf 1990819) (lf 1990819)) (node (lf 3309863) (lf 1098997066401480726) (lf 3309863) (lf 3309863))) (node (node (lf 12416508069) (lf 6641611576436974796824) (lf 12416508069) (lf 12416508069)) (node (lf 57729796874311) (lf 8265060179407863906358) (lf 57729796874311) (lf 57729796874311)) (node (lf 1941613) (lf 747672310303211528) (lf 1941613) (lf 1941613)) (node (lf 3359067) (lf 972885282792177702) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1597575) (lf 3244397) (lf 1071957873766367280) (lf 1597575)) (node (lf 11745452171) (lf 7379517368183718068248) (lf 11745452171) (lf 11745452171)) (node (lf 1044945627757707400) (lf 7896125303430559924288) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1067481769849749676) (lf 1153022668803866632) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10268778629) (lf 1143997876692082712) (lf 1071975470918910008) (lf 10268778629)) (node (lf 31339638464533) (lf 1144013269854748702) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308438262509879364) (lf 1130538755527983112) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 134706416615604) (lf 1062968268711362572) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 10182836929063844724740) (lf 1144009973803499566) (lf 130856380121168) (lf 10182836929063844724740)) (node (lf 106115288719513) (lf 8265006130714777223212) (lf 106115288719513) (lf 106115288719513)) (node (lf 1843421) (lf 137999850012710) (lf 1843421) (lf 1843421)) (node (lf 1157564758318907584) (lf 1098997066267262996) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 12617678988) (lf 1080976073842098252) (lf 12617678988) (lf 12617678988)) (node (lf 106115624304824) (lf 7896026217641687826484) (lf 106115624304824) (lf 106115624304824)) (node (lf 16443547845) (lf 134154915053595) (lf 16443547845) (lf 16443547845)) (node (lf 3277113) (lf 1062939679261065252) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4630683653) (lf 3506553) (lf 1071965570347876400) (lf 4630683653)) (node (lf 846771849111306380) (lf 7896107267041817853976) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 59928820162629) (lf 8855355999663247949896) (lf 59928820162629) (lf 59928820162629)) (node (lf 17114734831) (lf 9076689871766028861448) (lf 17114734831) (lf 17114734831))) (node (node (lf 42334217674757) (lf 109964249595934) (lf 8560181070686570725444) (lf 42334217674757)) (node (lf 103915996881045) (lf 918844280247222302) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804250415303) (lf 138003205963790) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204310323415) (lf 78070694674446) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 47830836387863) (lf 900819991971561526) (lf 1062977069904658536) (lf 47830836387863)) (node (lf 1548467) (lf 1144008871808499756) (lf 1548467) (lf 1548467)) (node (lf 6510338129) (lf 138004682096688) (lf 6510338129) (lf 6510338129)) (node (lf 3326217) (lf 1062931982679670806) (lf 3326217) (lf 3326217))) (node (node (lf 1368227) (lf 1080987068958376032) (lf 1368227) (lf 1368227)) (node (lf 42336097181701) (lf 7896125296833490157620) (lf 42336097181701) (lf 42336097181701)) (node (lf 16577798375) (lf 140754334629998) (lf 16577798375) (lf 16577798375)) (node (lf 3342661) (lf 8707755005684329529380) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4764803079) (lf 3506559) (lf 1071984262045827120) (lf 4764803079)) (node (lf 91277957943850287122169870) (lf 8855446045267516456984) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1062970472097464460) (lf 8855401037858544992332) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129856716849) (lf 8781713103371979554824) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 13758734477) (lf 139651063988254) (lf 1098997069488488516) (lf 13758734477)) (node (lf 93696104730989123407855654) (lf 1080981565829988382) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1008925627905540248) (lf 1130537656821645332) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 206716105719864) (lf 9003074035555431710734) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 7896026202252887867526) (lf 105558753960000) (lf 9076897092324469669996) (lf 7896026202252887867526)) (node (lf 499757) (lf 7084369475098456277038) (lf 499757) (lf 499757)) (node (lf 1925349) (lf 891820483057057819) (lf 1925349) (lf 1925349)) (node (lf 3244321) (lf 9002893895968383074326) (lf 3244321) (lf 3244321))) (node (node (lf 125906229502117) (lf 1143997876691779608) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821732469624815622) (lf 864791189650931766) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175145189) (lf 675614716265152520) (lf 16175145189) (lf 16175145189)) (node (lf 3211601) (lf 882796790993518630) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13356032135) (lf 864774695835664408) (lf 8707746009480191049784) (lf 13356032135)) (node (lf 1369155863667154990) (lf 864786790262095902) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 62127843418185) (lf 1130494775062216712) (lf 62127843418185) (lf 62127843418185)) (node (lf 140753663525096) (lf 882782497342357516) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1163404) (lf 963864884029186092) (lf 1107994367903793222) (lf 1163404)) (node (lf 1515577) (lf 7896017206044386557996) (lf 1515577) (lf 1515577)) (node (lf 2056413) (lf 137999715532836) (lf 2056413) (lf 2056413)) (node (lf 141304358953151) (lf 1062930883168043028) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 119307280507029) (lf 963880284506996808) (lf 119307280507029) (lf 119307280507029)) (node (lf 8523341871) (lf 8265042160611307880494) (lf 8523341871) (lf 8523341871)) (node (lf 7852597349) (lf 1130531063107223622) (lf 7852597349) (lf 7852597349)) (node (lf 3457325) (lf 8781713111068560949270) (lf 3457325) (lf 3457325))) (node (node (lf 15637880999) (lf 7527055291976643887128) (lf 15637880999) (lf 15637880999)) (node (lf 44535120437257) (lf 1008906378532257846) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584194661) (lf 882780298319101960) (lf 7584194661) (lf 7584194661)) (node (lf 3490139) (lf 972886382303821862) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 90119) (lf 3514795) (lf 1071947978161913894) (lf 90119)) (node (lf 15637880969) (lf 9371729699350954491928) (lf 15637880969) (lf 15637880969)) (node (lf 119310502125765) (lf 9371909859828724056118) (lf 119310502125765) (lf 119310502125765)) (node (lf 110016382146554406048989228) (lf 1062924286098276360) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1188989884648439812) (lf 918817891968114712) (lf 972886383511781432) (lf 1188989884648439812)) (node (lf 12148170899) (lf 1008901980485435422) (lf 12148170899) (lf 12148170899)) (node (lf 1513271053890756684) (lf 1130511267736879112) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 16443662515) (lf 828739302619283468) (lf 16443662515) (lf 16443662515))) (node (node (lf 3422740499) (lf 1080958476085649452) (lf 1098997069622706246) (lf 3422740499)) (node (lf 4362543159) (lf 7379517379178834346028) (lf 4362543159) (lf 4362543159)) (node (lf 2056403) (lf 138003206144036) (lf 2056403) (lf 2056403)) (node (lf 9445881521099733975230) (lf 9002839851673342902292) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 119309428007061) (lf 1144024267454660680) (lf 119309428007061) (lf 119309428007061)) (node (lf 12819292335) (lf 1008901980485746734) (lf 12819292335) (lf 12819292335)) (node (lf 7315693605) (lf 140754334302278) (lf 7315693605) (lf 7315693605)) (node (lf 3244337) (lf 1153055655092715542) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597587) (lf 3342703) (lf 107757508788272) (lf 1597587)) (node (lf 24741897609229) (lf 8855256894083166552088) (lf 24741897609229) (lf 24741897609229)) (node (lf 5167996939) (lf 1008911876090396736) (lf 5167996939) (lf 5167996939)) (node (lf 69826572574767) (lf 8707745983091911983112) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1006739467) (lf 95668450738206) (lf 1153049060304551992) (lf 1006739467)) (node (lf 93091568025198314593337364) (lf 963870381587218462) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544308438262509764628) (lf 891789696731144204) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 7986896983) (lf 1153055654421626892) (lf 7986896983) (lf 7986896983))) (node (node (lf 99516071190675) (lf 900827139937992756) (lf 1071984262045827152) (lf 99516071190675)) (node (lf 12953526425) (lf 7896107278036934131756) (lf 12953526425) (lf 12953526425)) (node (lf 6510338079) (lf 1130537658029604902) (lf 6510338079) (lf 6510338079)) (node (lf 3293443) (lf 1153055654958497812) (lf 3293443) (lf 3293443))) (node (node (lf 2080563215) (lf 117653516222531) (lf 2080563215) (lf 2080563215)) (node (lf 140750441906360) (lf 864790090139303988) (lf 140750441906360) (lf 140750441906360)) (node (lf 7449944167) (lf 1130534363923857512) (lf 7449944167) (lf 7449944167)) (node (lf 3522875) (lf 7231952429390097743908) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221568645) (lf 3391869) (lf 129749620490288) (lf 13221568645)) (node (lf 1433647) (lf 7896125281440327368728) (lf 1433647) (lf 1433647)) (node (lf 100344237589254090412032012) (lf 1144024264971288648) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943791) (lf 1071931485487497224) (lf 16040943791) (lf 16040943791))) (node (node (lf 13758472331) (lf 5637693470) (lf 1153030369411907652) (lf 13758472331)) (node (lf 9002839869819446395028) (lf 1144024264971190302) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061571270) (lf 1130538755930636302) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1144050111280234678) (lf 8707745986390446866446) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 84023517546404981246148614) (lf 1008913531129298998) (lf 1108019663248212084) (lf 84023517546404981246148614)) (node (lf 2056383) (lf 9371954890327439704108) (lf 2056383) (lf 2056383)) (node (lf 1153045214564942040) (lf 1130512370469748792) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3162383) (lf 828744800177422358) (lf 3162383) (lf 3162383))) (node (node (lf 10773348927599370608674) (lf 774702701744472088) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 97926681115943859833552900) (lf 1008905279020630068) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911015) (lf 666607514862911496) (lf 16040911015) (lf 16040911015)) (node (lf 3293511) (lf 1098968476817162276) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4764917767) (lf 774708756306296856) (lf 140753326932016) (lf 4764917767)) (node (lf 855780147877691534) (lf 819749693805658142) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16040681615) (lf 1144031961552699476) (lf 16040681615) (lf 16040681615)) (node (lf 13577312605488510992432) (lf 1153056753664835592) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11745222795) (lf 819749701120606252) (lf 1153049061109858372) (lf 11745222795)) (node (lf 105015777091735) (lf 7084333445201925619756) (lf 105015777091735) (lf 105015777091735)) (node (lf 778333) (lf 1130504671606538262) (lf 778333) (lf 778333)) (node (lf 208914994790492) (lf 9002686729286012026900) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 13745439023113) (lf 1008911876090257472) (lf 1153056760509939822) (lf 13745439023113)) (node (lf 1548469) (lf 8855256906177794457646) (lf 1548469) (lf 1548469)) (node (lf 1990887) (lf 138003206406212) (lf 1990887) (lf 1990887)) (node (lf 3260709) (lf 1044917583902015510) (lf 3260709) (lf 3260709))) (node (node (lf 10847144912192639614982) (lf 7379472332187444281368) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15503909063) (lf 7527172402059630149686) (lf 15503909063) (lf 15503909063)) (node (lf 7449976939) (lf 738665108900970504) (lf 7449976939) (lf 7449976939)) (node (lf 3424597) (lf 1107976775717486630) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309923) (lf 1153051258119880742) (lf 77978150488493595035746308)) (node (lf 127555698213000) (lf 7527082313574408159256) (lf 127555698213000) (lf 127555698213000)) (node (lf 119310502125705) (lf 7527172407557188288576) (lf 119310502125705) (lf 119310502125705)) (node (lf 132507057823917) (lf 7231952413996934955016) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10268778631) (lf 107212584943640) (lf 118759604486200) (lf 10268778631)) (node (lf 16308920467) (lf 864790088797028382) (lf 16308920467) (lf 16308920467)) (node (lf 5839167571) (lf 118756382826504) (lf 5839167571) (lf 5839167571)) (node (lf 958549) (lf 9002893890470824935436) (lf 958549) (lf 958549))) (node (node (lf 12013723795) (lf 819750800632234030) (lf 1153049061244076102) (lf 12013723795)) (node (lf 3825639449) (lf 8264961094718503436332) (lf 3825639449) (lf 3825639449)) (node (lf 6510321749) (lf 1130537657895387172) (lf 6510321749) (lf 6510321749)) (node (lf 141304358904001) (lf 8707745989688981749780) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 972878684850667656) (lf 112163272949836) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1581121) (lf 9371909855430677545006) (lf 1581121) (lf 1581121)) (node (lf 15906709733) (lf 138004682096720) (lf 15906709733) (lf 15906709733)) (node (lf 3424565) (lf 747687703466000420) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1409359877) (lf 3482023) (lf 1071964470836232240) (lf 1409359877)) (node (lf 59926672416781) (lf 864774696976515096) (lf 59926672416781) (lf 59926672416781)) (node (lf 1925323) (lf 8855401031261475225664) (lf 1925323) (lf 1925323)) (node (lf 110621361578709332567834670) (lf 1153029265873731592) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 11476770955) (lf 107214463729694) (lf 1153051259327840312) (lf 11476770955)) (node (lf 101716973740181) (lf 900825483422728222) (lf 101716973740181) (lf 101716973740181)) (node (lf 12617996332616565440534) (lf 1130533258238197772) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8523800631) (lf 738668407435853838) (lf 8523800631) (lf 8523800631))) (node (node (lf 99516071190661) (lf 107214463991860) (lf 1099008059235991632) (lf 99516071190661)) (node (lf 516147) (lf 918828887621337132) (lf 516147) (lf 516147)) (node (lf 15101321431) (lf 138001863180336) (lf 15101321431) (lf 15101321431)) (node (lf 3547567) (lf 7305658333195195957270) (lf 3547567) (lf 3547567))) (node (node (lf 6510092319) (lf 139648916504660) (lf 6510092319) (lf 6510092319)) (node (lf 680003) (lf 7527172400960118521908) (lf 680003) (lf 680003)) (node (lf 7986864231) (lf 1130534364192292972) (lf 7986864231) (lf 7986864231)) (node (lf 3473729) (lf 7305793448880598712356) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11074183301) (lf 3506557) (lf 17180524592) (lf 11074183301)) (node (lf 61027123601455) (lf 963853888913047576) (lf 61027123601455) (lf 61027123601455)) (node (lf 112713566560397) (lf 8855446071655795523656) (lf 112713566560397) (lf 112713566560397)) (node (lf 9372026984762366017710) (lf 1044953869933412360) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 11610988677) (lf 123156241842206) (lf 1071964470836330564) (lf 11610988677)) (node (lf 31339772796967) (lf 1080976068271767582) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798002144061472918) (lf 1130494775867523092) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986913385) (lf 8707754993589701623822) (lf 7986913385) (lf 7986913385))) (node (node (lf 118207768879239) (lf 900825489529700416) (lf 9076861061328427384936) (lf 118207768879239)) (node (lf 1126004373065187498) (lf 7379508373079091216430) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 843877) (lf 1130531062167699512) (lf 843877) (lf 843877)) (node (lf 3162391) (lf 9002839852772854530070) (lf 3162391) (lf 3162391))) (node (node (lf 12148121765) (lf 864774695634059288) (lf 12148121765) (lf 12148121765)) (node (lf 8412634141899923931268) (lf 8855401024664405458996) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1908841) (lf 972858892499451912) (lf 1908841) (lf 1908841)) (node (lf 3457353) (lf 8707908128071660404772) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11208302727) (lf 810731499300347928) (lf 1108019656671526960) (lf 11208302727)) (node (lf 1071961176664227982) (lf 94563637493790) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130856783528134) (lf 8855446079352376918102) (lf 130856783528134) (lf 130856783528134)) (node (lf 141303419363565) (lf 738667307924226060) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1433743) (lf 878307491996762156) (lf 1153055658179723332) (lf 1433743)) (node (lf 135801968320663) (lf 8264925065921484406828) (lf 135801968320663) (lf 135801968320663)) (node (lf 778315) (lf 1130531059885998102) (lf 778315) (lf 778315)) (node (lf 1711431637323710524) (lf 747678907372978196) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 31337759301641) (lf 1144019869408149568) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362592303) (lf 864786791604420654) (lf 4362592303) (lf 4362592303)) (node (lf 1925315) (lf 1098986069003108379) (lf 1925315) (lf 1925315)) (node (lf 3211559) (lf 140747555340310) (lf 3211559) (lf 3211559))) (node (node (lf 15503515783) (lf 8264916047727113371672) (lf 15503515783) (lf 15503515783)) (node (lf 44535120453701) (lf 9371846809433940754486) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040943787) (lf 747672308155727880) (lf 16040943787) (lf 16040943787)) (node (lf 3408215) (lf 9002839861568947552294) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1597573) (lf 3228009) (lf 101160438923312) (lf 1597573)) (node (lf 11745468587) (lf 8855247886883911794712) (lf 11745468587) (lf 11745468587)) (node (lf 128106595131529) (lf 8855337980866691924032) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080994218402152620) (lf 8707691939896383438856) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10268778629) (lf 1008913529116033048) (lf 1098979471933440056) (lf 10268778629)) (node (lf 29140480991253) (lf 963869282075574302) (lf 29140480991253) (lf 29140480991253)) (node (lf 1089988771729391762) (lf 1130534357481406472) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16443654372) (lf 1062926485121794060) (lf 16443654372) (lf 16443654372))) (node (node (lf 46732801122323) (lf 900815587818102830) (lf 1153055658313941062) (lf 46732801122323)) (node (lf 12416639157) (lf 7527136367765052981292) (lf 12416639157) (lf 12416639157)) (node (lf 761941) (lf 1130504672680280102) (lf 761941) (lf 761941)) (node (lf 141304291786944) (lf 1062930883168305172) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 221195) (lf 1008918479804039244) (lf 221195) (lf 221195)) (node (lf 11806208975238779568176) (lf 7379517383576880857140) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443613413) (lf 138004280311912) (lf 16443613413) (lf 16443613413)) (node (lf 3522871) (lf 90165322580004) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2483134469) (lf 3424633) (lf 118760543928368) (lf 2483134469)) (node (lf 90673421238057828838834188) (lf 9371810764144247308312) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 59928820162635) (lf 9372026958916594040896) (lf 59928820162635) (lf 59928820162635)) (node (lf 140203907735787) (lf 8707754990291166740488) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 909820592747806859) (lf 105557613084702) (lf 1153056756886061112) (lf 909820592747806859)) (node (lf 101716973625493) (lf 1008911876090232862) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441748119) (lf 1130538755796418572) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204310421719) (lf 7231871352502177021966) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 17044108140563) (lf 1080962877555081268) (lf 1108016358136594512) (lf 17044108140563)) (node (lf 352283) (lf 9371864818334892130348) (lf 352283) (lf 352283)) (node (lf 17114587351) (lf 16846094384) (lf 17114587351) (lf 17114587351)) (node (lf 3227913) (lf 891795194289455126) (lf 3227913) (lf 3227913))) (node (node (lf 303139) (lf 1080987063388209187) (lf 303139) (lf 303139)) (node (lf 1728707) (lf 8855337974269622157364) (lf 1728707) (lf 1728707)) (node (lf 7986798631) (lf 140754334613612) (lf 7986798631) (lf 7986798631)) (node (lf 3195205) (lf 1153029267752779812) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1006706695) (lf 3408255) (lf 135254426697776) (lf 1006706695)) (node (lf 61026049777679) (lf 8265105198911463276568) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062970472097464516) (lf 1008918473160163404) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 62129856946225) (lf 8707908112678497615880) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 13758734477) (lf 131954482479134) (lf 1044953873959944260) (lf 13758734477)) (node (lf 65424633258023) (lf 131948912214046) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311441666201) (lf 1130531059751780372) (lf 119311441666201) (lf 119311441666201)) (node (lf 206716105818216) (lf 1071934784022380558) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 819738705199775878) (lf 918839882200670272) (lf 9003083094431732973676) (lf 819738705199775878)) (node (lf 532541) (lf 8264952088618760306734) (lf 532541) (lf 532541)) (node (lf 876647) (lf 1130537659237564472) (lf 876647) (lf 876647)) (node (lf 3440927) (lf 972885281718435862) (lf 3440927) (lf 3440927))) (node (node (lf 15369412773) (lf 963853888912605208) (lf 15369412773) (lf 15369412773)) (node (lf 12027736550504451858498) (lf 9372026952319524274228) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16175145191) (lf 675614714117668872) (lf 16175145191) (lf 16175145191)) (node (lf 3457357) (lf 1153051257985663012) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13355835527) (lf 819738699561877528) (lf 882806687403638840) (lf 13355835527)) (node (lf 62126769446957) (lf 1144008871808172062) (lf 62126769446957) (lf 62126769446957)) (node (lf 130856783495310) (lf 1130480481410842632) (lf 130856783495310) (lf 130856783495310)) (node (lf 132507124990184) (lf 738667310071709708) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 9530605704) (lf 918841537910636588) (lf 1062958370958999622) (lf 9530605704)) (node (lf 9076626847213796245654) (lf 7379508371979579588652) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827037) (lf 1130538756467507222) (lf 1827037) (lf 1827037)) (node (lf 1720444884026638398) (lf 81369229557780) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 3825410057) (lf 918844288233209928) (lf 3825410057) (lf 3825410057)) (node (lf 4228309023) (lf 7527172397661583638574) (lf 4228309023) (lf 4228309023)) (node (lf 8929278100447367282850) (lf 138001997496390) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326247) (lf 1108004265656238102) (lf 3326247) (lf 3326247))) (node (node (lf 11208532105) (lf 6715398552731947221016) (lf 11208532105) (lf 11208532105)) (node (lf 44535120453641) (lf 8855355989767643299894) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129722712141) (lf 8707610875103090622472) (lf 62129722712141) (lf 62129722712141)) (node (lf 3391835) (lf 8707745999584586399782) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204363) (lf 3309933) (lf 1098979471933243440) (lf 1204363)) (node (lf 15772016811) (lf 7527091320773662916632) (lf 15772016811) (lf 15772016811)) (node (lf 1044953874296258696) (lf 8265060184905422045248) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1080994217999302828) (lf 7305793433487435923464) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1253513) (lf 1144021517937393688) (lf 1098997068683182136) (lf 1253513)) (node (lf 64325255864357) (lf 864791188308672542) (lf 64325255864357) (lf 64325255864357)) (node (lf 12544200348022960848916) (lf 140754333794312) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 134706416615604) (lf 1098997065730392076) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 10182981044251920580612) (lf 819754099167117364) (lf 134154915053648) (lf 10182981044251920580612)) (node (lf 12416639129) (lf 8855301941074556616748) (lf 12416639129) (lf 12416639129)) (node (lf 1810637) (lf 138003206160422) (lf 1810637) (lf 1810637)) (node (lf 141303352131776) (lf 8707908119275567382548) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 14765162636) (lf 1144026466477916236) (lf 14765162636) (lf 14765162636)) (node (lf 1153027620231151800) (lf 8264961099116549947444) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443547813) (lf 138005085618292) (lf 16443547813) (lf 16443547813)) (node (lf 3309881) (lf 1071946878650023972) (lf 3309881) (lf 3309881)))) (node (node (node (lf 4630814725) (lf 3539321) (lf 1098987168514752560) (lf 4630814725)) (node (lf 1062952877763674276) (lf 8265042148516679974936) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 44535388872717) (lf 9371864833728054919240) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203907735727) (lf 1153030365385375752) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1207006484530044938) (lf 112161125400606) (lf 8707755023276515573828) (lf 1207006484530044938)) (node (lf 134702322458773) (lf 109956800512030) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441649815) (lf 1130531059349127182) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204310323383) (lf 7231952417295469838350) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 47832447000599) (lf 900827140072210486) (lf 1099005866923688040) (lf 47832447000599)) (node (lf 1548459) (lf 8265105209906579554348) (lf 1548459) (lf 1548459)) (node (lf 1585320401457348688) (lf 138005084799024) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3457291) (lf 1098960780235505686) (lf 3457291) (lf 3457291))) (node (node (lf 1400995) (lf 1144037459110920259) (lf 1400995) (lf 1400995)) (node (lf 55531042086981) (lf 8265060178308352278580) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638257863) (lf 1130538762775740532) (lf 15638257863) (lf 15638257863)) (node (lf 3162439) (lf 118758262308900) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1543626759) (lf 3539327) (lf 140753058463792) (lf 1543626759)) (node (lf 96218744414351) (lf 9371954879332323426328) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854107422429315212) (lf 9371909871923351961676) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129722695761) (lf 9003074032256896827400) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1171471) (lf 783720904101576748) (lf 1108004268743245892) (lf 1171471)) (node (lf 93696104730989123407855638) (lf 1144031961552699422) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123159866687640) (lf 1130538756333289492) (lf 123159866687640) (lf 123159866687640)) (node (lf 206715971502136) (lf 9076861011850404134926) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 963870386017198214) (lf 107215269298240) (lf 1153055660864077932) (lf 963870386017198214)) (node (lf 12953559221) (lf 7379517380278345973806) (lf 12953559221) (lf 12953559221)) (node (lf 1990885) (lf 1130512371275055172) (lf 1990885) (lf 1990885)) (node (lf 3277089) (lf 9076680872263355498518) (lf 3277089) (lf 3277089))) (node (node (lf 8412526040113556504708) (lf 6420241640352802766872) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027736550504384708614) (lf 7896071254737473241142) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638241481) (lf 972859992011096072) (lf 15638241481) (lf 15638241481)) (node (lf 3244369) (lf 91264834207782) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1122313) (lf 878307490654584856) (lf 8781532985775163473976) (lf 1122313)) (node (lf 1369155863667154988) (lf 900815587817930782) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 62128917192781) (lf 74770012135432) (lf 62128917192781) (lf 62128917192781)) (node (lf 1990771) (lf 891789696731316236) (lf 1990771) (lf 1990771))) (node (node (lf 1163400) (lf 1008900885470511148) (lf 140750776565830) (lf 1163400)) (node (lf 35737953558581) (lf 8264952087519248678956) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827027) (lf 1130504672546062372) (lf 1827027) (lf 1827027)) (node (lf 141304358887647) (lf 1071938082557001748) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 119307280507017) (lf 1008916278633300040) (lf 119307280507017) (lf 119307280507017)) (node (lf 8523341855) (lf 9371846805035894243374) (lf 8523341855) (lf 8523341855)) (node (lf 7047258181) (lf 1130533262130511942) (lf 7047258181) (lf 7047258181)) (node (lf 3359023) (lf 9003074039953478221846) (lf 3359023) (lf 3359023))) (node (node (lf 15637733513) (lf 783709903683698712) (lf 15637733513) (lf 15637733513)) (node (lf 57729259970569) (lf 1080963973643927606) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584194637) (lf 891787497708060680) (lf 7584194637) (lf 7584194637)) (node (lf 3318163) (lf 8707755006783841157158) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155659) (lf 3162467) (lf 140748629082150) (lf 155659)) (node (lf 101166211170440) (lf 6715425574329711493144) (lf 101166211170440) (lf 101166211170440)) (node (lf 128106595147973) (lf 8855446061760190873654) (lf 128106595147973) (lf 128106595147973)) (node (lf 132507057873101) (lf 1071931485487235080) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9740205143286557491204) (lf 918841536568459288) (lf 8560181064089500958776) (lf 9740205143286557491204)) (node (lf 16308936883) (lf 1080959575597105182) (lf 16308936883) (lf 16308936883)) (node (lf 1513271053890756680) (lf 891787497707888648) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 16577880275) (lf 8707691942095406694412) (lf 16577880275) (lf 16577880275))) (node (node (lf 10134659219) (lf 1080971124496269356) (lf 140751985492038) (lf 10134659219)) (node (lf 3825655833) (lf 7527091331768779194412) (lf 3825655833) (lf 3825655833)) (node (lf 2056395) (lf 1130531060825522212) (lf 2056395) (lf 2056395)) (node (lf 9445881521099197104318) (lf 7305793440084505690132) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 119309428007049) (lf 1144024264971190339) (lf 119309428007049) (lf 119309428007049)) (node (lf 17114325175) (lf 1080959575597416494) (lf 17114325175) (lf 17114325175)) (node (lf 7852564549) (lf 16846094416) (lf 7852564549) (lf 7852564549)) (node (lf 3309873) (lf 1153056754604359702) (lf 3309873) (lf 3309873)))) (node (node (node (lf 7158066364012550996100) (lf 3375473) (lf 118760409694256) (lf 7158066364012550996100)) (node (lf 59926403964965) (lf 9371765728147973521432) (lf 59926403964965) (lf 59926403964965)) (node (lf 1679563) (lf 1080969471202066496) (lf 1679563) (lf 1679563)) (node (lf 69826438324271) (lf 8781532959386884407304) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 2885804043) (lf 107214061027358) (lf 8781713129760258621496) (lf 2885804043)) (node (lf 93091568025196665124454420) (lf 1008906378532012062) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1761367) (lf 1130512367516958732) (lf 1761367) (lf 1761367)) (node (lf 7986896951) (lf 6124994650483552600078) (lf 7986896951) (lf 7986896951))) (node (node (lf 12147925139) (lf 918841538447507508) (lf 1099005860212703312) (lf 12147925139)) (node (lf 864792845495992472) (lf 8265042159511796252716) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 8523604055) (lf 1130538757541249062) (lf 8523604055) (lf 8523604055)) (node (lf 3350935) (lf 738672805482364950) (lf 3350935) (lf 3350935))) (node (node (lf 86441664369572064459407374) (lf 123151745450051) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 565315) (lf 7896071253637961613364) (lf 565315) (lf 565315)) (node (lf 7986815079) (lf 1130537662458789992) (lf 7986815079) (lf 7986815079)) (node (lf 3350935) (lf 828752496758816804) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 3416479) (lf 130849266335792) (lf 10000375941)) (node (lf 61026184060971) (lf 8265060162915189489688) (lf 61026184060971) (lf 61026184060971)) (node (lf 100344827939109294114947084) (lf 8265105225299742343240) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17114718439) (lf 1098953083654373384) (lf 17114718439) (lf 17114718439))) (node (node (lf 11610988683) (lf 13086916638) (lf 118760409792580) (lf 11610988683)) (node (lf 9002857884217955877012) (lf 112155823800350) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8191327264458147414166) (lf 140754333843470) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1112522164304265398) (lf 8781532962685419290638) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 100615582834835) (lf 1144014371850010678) (lf 140753864687732) (lf 100615582834835)) (node (lf 1466539) (lf 9372026947921477763116) (lf 1466539) (lf 1466539)) (node (lf 140752589668572) (lf 101160438923291) (lf 140752589668572) (lf 140752589668572)) (node (lf 3244303) (lf 972878684648570902) (lf 3244303) (lf 3244303))) (node (node (lf 10773348923200854310916) (lf 783709901133430808) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 112713432342661) (lf 1080962874132299828) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577781959) (lf 7231790284410349322248) (lf 16577781959) (lf 16577781959)) (node (lf 3342663) (lf 1107975676206120996) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4765048839) (lf 774702703288090648) (lf 1099009158747635760) (lf 4765048839)) (node (lf 1071961176664260774) (lf 864785690750451742) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14966907023) (lf 1080987063388209236) (lf 14966907023) (lf 14966907023)) (node (lf 13577312605488510795824) (lf 7231790286609372577804) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1171595) (lf 819749694678155308) (lf 9003074065242245660740) (lf 1171595)) (node (lf 101717107859607) (lf 7379481350381815316524) (lf 101717107859607) (lf 101717107859607)) (node (lf 761939) (lf 1130511268676403222) (lf 761939) (lf 761939)) (node (lf 208914994790460) (lf 738671705970737172) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 31337759301653) (lf 1008913531800387648) (lf 1153056760912593012) (lf 31337759301653)) (node (lf 1548461) (lf 9371765740242601426990) (lf 1548461) (lf 1548461)) (node (lf 1892547) (lf 1130531062973005892) (lf 1892547) (lf 1892547)) (node (lf 3309861) (lf 1062931982679932950) (lf 3309861) (lf 3309861))) (node (node (lf 12282355879) (lf 7527046284777389129752) (lf 12282355879) (lf 12282355879)) (node (lf 14430036103) (lf 7896107283534492270646) (lf 14430036103) (lf 14430036103)) (node (lf 7449960491) (lf 7231862342004387381256) (lf 7449960491) (lf 7449960491)) (node (lf 3473749) (lf 7231952430489609371686) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1106053) (lf 3342691) (lf 9076897053841562697766) (lf 1106053)) (node (lf 127555698196616) (lf 810731501447970840) (lf 127555698196616) (lf 127555698196616)) (node (lf 128106595147913) (lf 900825484228100160) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507057627309) (lf 7305739390291907379208) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1122439) (lf 963853888912908312) (lf 1044936275599687736) (lf 1122439)) (node (lf 8929043885775664726162) (lf 900818886352863262) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309215443) (lf 138003205914632) (lf 16309215443) (lf 16309215443)) (node (lf 958517) (lf 8707754992490189996044) (lf 958517) (lf 958517))) (node (node (lf 14161207443) (lf 819750794189783086) (lf 9003074066341757288518) (lf 14161207443)) (node (lf 4362543129) (lf 8855256905078282829868) (lf 4362543129) (lf 4362543129)) (node (lf 6510321741) (lf 1130538757407031332) (lf 6510321741) (lf 6510321741)) (node (lf 141304358772929) (lf 891794095449096212) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 972878684850651272) (lf 963882476215304259) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4362592305) (lf 8855446057362144362542) (lf 4362592305) (lf 4362592305)) (node (lf 16443580645) (lf 138005084799056) (lf 16443580645) (lf 16443580645)) (node (lf 3522869) (lf 828752495148138532) (lf 3522869) (lf 3522869)))) (node (node (node (lf 2483101701) (lf 3252619) (lf 1098986069003108400) (lf 2483101701)) (node (lf 59926403915789) (lf 7896071238244798824472) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663115) (lf 9371909865326282195008) (lf 1663115) (lf 1663115)) (node (lf 13503521126143666995246) (lf 891787498379329544) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 13624254603) (lf 100066497314846) (lf 9003083065844430651448) (lf 13624254603)) (node (lf 99517816152213) (lf 918839882200645662) (lf 99517816152213) (lf 99517816152213)) (node (lf 12618104422856248672278) (lf 1130534357749841932) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7986798679) (lf 7231862345302922264590) (lf 7986798679) (lf 7986798679))) (node (node (lf 12147925125) (lf 963869282075697204) (lf 1108015258624950352) (lf 12147925125)) (node (lf 516139) (lf 7896125292435443646508) (lf 516139) (lf 516139)) (node (lf 1843423) (lf 138001997414448) (lf 1843423) (lf 1843423)) (node (lf 3383707) (lf 747680006884605974) (lf 3383707) (lf 3383707))) (node (node (lf 6510092313) (lf 139646433132611) (lf 6510092313) (lf 6510092313)) (node (lf 1614019) (lf 900818887158333492) (lf 1614019) (lf 1614019)) (node (lf 7449927751) (lf 1130537662727225452) (lf 7449927751) (lf 7449927751)) (node (lf 3522881) (lf 882795692287361060) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221666949) (lf 3539325) (lf 127557845188656) (lf 13221666949)) (node (lf 61026184060943) (lf 1008889885857841176) (lf 61026184060943) (lf 61026184060943)) (node (lf 130306960629957) (lf 9371954905720602493000) (lf 130306960629957) (lf 130306960629957)) (node (lf 1974385) (lf 1062968268442927112) (lf 1974385) (lf 1974385))) (node (node (lf 13758472325) (lf 123151745310750) (lf 1098986069003206724) (lf 13758472325)) (node (lf 31339772698647) (lf 1144026463994478622) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798001593970114710) (lf 1130504671472320532) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986913337) (lf 118756785913870) (lf 7986913337) (lf 7986913337))) (node (node (lf 118209782161559) (lf 900825483422752832) (lf 1153051262549065832) (lf 118209782161559)) (node (lf 1548349) (lf 7527082325669036064814) (lf 1548349) (lf 1548349)) (node (lf 876645) (lf 1130533261190987832) (lf 876645) (lf 876645)) (node (lf 3277079) (lf 9076626829067826954262) (lf 3277079) (lf 3277079))) (node (node (lf 11611185285) (lf 900803493189894168) (lf 11611185285) (lf 11611185285)) (node (lf 1026930679425286276) (lf 9371909858729212428340) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7584161865) (lf 8707529810309797806088) (lf 7584161865) (lf 7584161865)) (node (lf 3375437) (lf 8781695104366632828964) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13355786375) (lf 810737553325326360) (lf 140753863868464) (lf 13355786375)) (node (lf 35737416622125) (lf 963864884028997662) (lf 35737416622125) (lf 35737416622125)) (node (lf 122059348295822) (lf 9371954913417183887446) (lf 122059348295822) (lf 122059348295822)) (node (lf 141303419363561) (lf 6789140486433576091660) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 11745222795) (lf 900814494413422636) (lf 1153056757691367492) (lf 11745222795)) (node (lf 7010591510958326464662) (lf 8855220876281263800364) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778267) (lf 1130533258909286422) (lf 778267) (lf 778267)) (node (lf 2089087) (lf 828743699055116308) (lf 2089087) (lf 2089087))) (node (node (lf 1677893641) (lf 1144021520621748288) (lf 1677893641) (lf 1677893641)) (node (lf 4362592287) (lf 7896071250339426730030) (lf 4362592287) (lf 4362592287)) (node (lf 1925283) (lf 1130537660042870852) (lf 1925283) (lf 1925283)) (node (lf 3227943) (lf 1062968269382451222) (lf 3227943) (lf 3227943))) (node (node (lf 100617059360903) (lf 8855211858086892765208) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259987013) (lf 918834385179476022) (lf 57729259987013) (lf 57729259987013)) (node (lf 15772246187) (lf 7231871349203642138632) (lf 15772246187) (lf 15772246187)) (node (lf 3424599) (lf 7305793449980110340134) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204359) (lf 3309929) (lf 118759604289584) (lf 1204359)) (node (lf 11611234443) (lf 9371756720948718764056) (lf 11611234443) (lf 11611234443)) (node (lf 128107668906121) (lf 9371846814931498893376) (lf 128107668906121) (lf 128107668906121)) (node (lf 8855504637150434525356) (lf 8781478916191355863048) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1122437) (lf 1080971123154092056) (lf 140749837041720) (lf 1122437)) (node (lf 64324987412517) (lf 1008905279020367902) (lf 64324987412517) (lf 64324987412517)) (node (lf 46734814781461) (lf 1098953083653939208) (lf 46734814781461) (lf 46734814781461)) (node (lf 134706416615604) (lf 1098955282677628940) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 46732801155093) (lf 1008901984982138926) (lf 127557845188688) (lf 46732801155093)) (node (lf 101717107974297) (lf 864785692092792876) (lf 101717107974297) (lf 101717107974297)) (node (lf 761933) (lf 1130511269750145062) (lf 761933) (lf 761933)) (node (lf 141304291655872) (lf 1071938082557263892) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 12684796045) (lf 1080976071694614604) (lf 12684796045) (lf 12684796045)) (node (lf 141300197744825) (lf 7527091336166825705524) (lf 141300197744825) (lf 141300197744825)) (node (lf 15906676933) (lf 138004548747372) (lf 15906676933) (lf 15906676933)) (node (lf 3178809) (lf 118758262046756) (lf 3178809) (lf 3178809)))) (node (node (node (lf 4630618117) (lf 3449251) (lf 1044943972181000240) (lf 4630618117)) (node (lf 90673421238059478307602444) (lf 7527172385566955733016) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535388921869) (lf 7896125307828606435400) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175194347) (lf 8781541966586139164680) (lf 16175194347) (lf 16175194347))) (node (node (lf 1155085) (lf 107215269134366) (lf 891820483728162884) (lf 1155085)) (node (lf 134702591025317) (lf 1080969471201902622) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610110881991) (lf 1130511268139532302) (lf 122610110881991) (lf 122610110881991)) (node (lf 140204310421687) (lf 747675608838094862) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 17044108140551) (lf 1144013272338382900) (lf 140753863868496) (lf 17044108140551)) (node (lf 11584834534455200006170) (lf 1008900880974118956) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 2089183) (lf 138004279394352) (lf 2089183) (lf 2089183)) (node (lf 3260681) (lf 82468741185558) (lf 3260681) (lf 3260681))) (node (node (lf 319523) (lf 1080987066810892384) (lf 319523) (lf 319523)) (node (lf 1613893) (lf 9371846808334429126708) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 1130537662861443182) (lf 6912794663) (lf 6912794663)) (node (lf 3227973) (lf 891802891542118436) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1543577607) (lf 3441023) (lf 17181638704) (lf 1543577607)) (node (lf 91276186993368266130636814) (lf 8855401009271242670104) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 990904631520952460) (lf 1080976068271833164) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129856913489) (lf 9003056017858387312648) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11610988677) (lf 139648916504606) (lf 1062968272469459012) (lf 11610988677)) (node (lf 65424633159703) (lf 139646433132574) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709622395033) (lf 1130533258775068692) (lf 123709622395033) (lf 123709622395033)) (node (lf 1693418338862825528) (lf 1098956382189256718) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 963853893275631750) (lf 918841539252813888) (lf 9076870070726705397868) (lf 963853893275631750)) (node (lf 4094074925) (lf 8855247898978539700270) (lf 4094074925) (lf 4094074925)) (node (lf 106994141370981130044981282) (lf 1130538758749208632) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490079) (lf 8560172038198548529174) (lf 3490079) (lf 3490079))) (node (node (lf 15369281669) (lf 1008889885857398808) (lf 15369281669) (lf 15369281669)) (node (lf 12027664485213765386246) (lf 7379562420672666271798) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15638257865) (lf 7231799291609604079624) (lf 15638257865) (lf 15638257865)) (node (lf 3490125) (lf 1153055656032239652) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11208417415) (lf 878301993096364056) (lf 972885284000137272) (lf 11208417415)) (node (lf 1369129474381430828) (lf 810743593928343582) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1071978770662473870) (lf 1130485978969063432) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 140753663541484) (lf 9002749775282748817420) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9530605704) (lf 94563637682220) (lf 1071965570347958342) (lf 9530605704)) (node (lf 9076653869361651826838) (lf 7527082324569524437036) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810643) (lf 140754333909014) (lf 1810643) (lf 1810643)) (node (lf 14093884494345342271550) (lf 118757188304916) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 84122774184073) (lf 109956800512067) (lf 84122774184073) (lf 84122774184073)) (node (lf 8523341879) (lf 900815588623450158) (lf 8523341879) (lf 8523341879)) (node (lf 1876069) (lf 118760543928347) (lf 1876069) (lf 1876069)) (node (lf 3375405) (lf 8707908120375079010326) (lf 3375405) (lf 3375405))) (node (node (lf 15637733541) (lf 7084333434206809341976) (lf 15637733541) (lf 15637733541)) (node (lf 57729259986953) (lf 9371864823832450269238) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129722712109) (lf 9002758780282980319240) (lf 62129722712109) (lf 62129722712109)) (node (lf 3440987) (lf 9002893904764476096550) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1335435) (lf 3342701) (lf 1107986671322202160) (lf 1335435)) (node (lf 8633859947400709554314) (lf 819738700702728216) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1044953874296242312) (lf 8855355995265201438784) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1957999) (lf 882780299124572168) (lf 1957999) (lf 1957999))) (node (node (lf 13490135177) (lf 94568939094046) (lf 140751985377336) (lf 13490135177)) (node (lf 64325255864341) (lf 900819985864507422) (lf 64325255864341) (lf 64325255864341)) (node (lf 12544308438262509879316) (lf 1130493675819008012) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16443539636) (lf 9003074034455920082956) (lf 16443539636) (lf 16443539636))) (node (node (lf 83418980840614172431630340) (lf 864790095440904244) (lf 135254426697808) (lf 83418980840614172431630340)) (node (lf 12953526453) (lf 9371810775139363586092) (lf 12953526453) (lf 12953526453)) (node (lf 1826911) (lf 1130531060959739942) (lf 1826911) (lf 1826911)) (node (lf 3187075) (lf 9003074038853966594068) (lf 3187075) (lf 3187075))) (node (node (lf 14765490324) (lf 1144026463994478659) (lf 14765490324) (lf 14765490324)) (node (lf 1153027620231151800) (lf 8855256909476329340980) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15369543845) (lf 138005219836022) (lf 15369543845) (lf 15369543845)) (node (lf 3359035) (lf 1098968476816900132) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9463472261) (lf 3187075) (lf 140750776483888) (lf 9463472261)) (node (lf 1062944631225090188) (lf 8855337958876459368472) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 59928820162573) (lf 963880277192114248) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175194287) (lf 118756383260680) (lf 16175194287) (lf 16175194287))) (node (node (lf 1207006484530044932) (lf 112155286855710) (lf 8781541999571487998020) (lf 1207006484530044932)) (node (lf 6936804533563976614036) (lf 963880277192015902) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804250415255) (lf 1130533258372415502) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204310192311) (lf 828740402130911246) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 47830836371463) (lf 918834384642531382) (lf 1099008065946943596) (lf 47830836371463)) (node (lf 2056381) (lf 8855401020266358947884) (lf 2056381) (lf 2056381)) (node (lf 141302345490649) (lf 138005219033136) (lf 141302345490649) (lf 141302345490649)) (node (lf 3522827) (lf 1107967979624464406) (lf 3522827) (lf 3522827))) (node (node (lf 1466531) (lf 1144037463741677664) (lf 1466531) (lf 1466531)) (node (lf 46734412128261) (lf 8855355988668131672116) (lf 46734412128261) (lf 46734412128261)) (node (lf 15638257831) (lf 140753863868443) (lf 15638257831) (lf 15638257831)) (node (lf 3211591) (lf 1044925280483409956) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2617368583) (lf 89620398456856) (lf 1071986461069115440) (lf 2617368583)) (node (lf 131403384971407) (lf 9372026936926361485336) (lf 131403384971407) (lf 131403384971407)) (node (lf 1062970472097415308) (lf 8855446073854818779212) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 62129722695729) (lf 9076861008551869251592) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1215997189164187654) (lf 783720897659125804) (lf 140751985475652) (lf 1215997189164187654)) (node (lf 93696104703966975552176150) (lf 1080987063388209182) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 119311374549144) (lf 1130493676490096662) (lf 119311374549144) (lf 119311374549144)) (node (lf 2089211) (lf 7305586274501646270484) (lf 2089211) (lf 2089211))) (node (node (lf 963870385950048390) (lf 963875879145463872) (lf 1153056760375722092) (lf 963870385950048390)) (node (lf 12953559213) (lf 7527091332868290822190) (lf 12953559213) (lf 12953559213)) (node (lf 1876163) (lf 107757508788251) (lf 1876163) (lf 1876163)) (node (lf 3178789) (lf 891795194960723990) (lf 3178789) (lf 3178789))) (node (node (lf 1368103) (lf 6641602569237720039448) (lf 1368103) (lf 1368103)) (node (lf 14430052551) (lf 8265006136212335362102) (lf 14430052551) (lf 14430052551)) (node (lf 16175145161) (lf 8707538817509052563464) (lf 16175145161) (lf 16175145161)) (node (lf 3342673) (lf 118758396264486) (lf 3342673) (lf 3342673)))) (node (node (node (lf 40133852209159) (lf 900809545872900120) (lf 9002893914660080746552) (lf 40133852209159)) (node (lf 1466419) (lf 918829986595848222) (lf 1466419) (lf 1466419)) (node (lf 62128917192777) (lf 137997836484616) (lf 62128917192777) (lf 62128917192777)) (node (lf 7986913395) (lf 76971183046668) (lf 7986913395) (lf 7986913395))) (node (node (lf 1147016) (lf 1008900880973979692) (lf 1044953874094161990) (lf 1147016)) (node (lf 31339772813337) (lf 8855247897879028072492) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827019) (lf 1130511269615927332) (lf 1827019) (lf 1827019)) (node (lf 141304358887615) (lf 828743700665794580) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 119309428007063) (lf 1008916280780783688) (lf 119309428007063) (lf 119309428007063)) (node (lf 12953575607) (lf 918829987132964910) (lf 12953575607) (lf 12953575607)) (node (lf 7047258149) (lf 1130534361642156102) (lf 7047258149) (lf 7047258149)) (node (lf 3457327) (lf 9076861016248450646038) (lf 3457327) (lf 3457327))) (node (node (lf 12416491657) (lf 7895990173451506008088) (lf 12416491657) (lf 12416491657)) (node (lf 57729796874249) (lf 1144014369366638646) (lf 57729796874249) (lf 57729796874249)) (node (lf 7584194605) (lf 74772159791112) (lf 7584194605) (lf 7584194605)) (node (lf 3375457) (lf 118758396526630) (lf 3375457) (lf 3375457)))))))
set_option maxRecDepth 524288 in
private def p38438 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x195431652fb8b7e06ec17684bf03e21b1412286ef1f2a3f2437c8fc30bca19542d7862ca5f3021497bc02900623ebc1d7859125eb10441e752f383f63e32978c66f1f914bbe12481e2a5db0ea43639279094e3f0c2d783daa5d71be42db81b7075249e4362856b094e19341ed82450f8a4b740f152e98e764b9e3d387c724b54b9691692c6a307003c00d9182a5c7478c7e2522da45a1dd2970c00f002e4b7e15c8130a5bb1ff43b952db836e0fbc1d385d10c9e19447e18fc9258e1db43ba88410f4e20243da87c707820f6c96185f5094e3f1c2ab85c10df219f436052c7836e079496381e305963f1c12285c10df249e425cc56b0c9912d625c84b50a114b6690b8810a5af092c0f152d58ad61a52969c4111f7948b63d387c724b113361d884092459132e26584fd09994b46340859b0ae94b3e27183df09b94b362cd922ea5970ebc8c152c982d2021a963c2d725614b16017802b1ce94b0e2d984a907b54b0640b8087257f1ff439c42f78b8e01bc1f442f585ea0d0417b414380ba06940a152bd80de170c25b83e8a56306dc95852bb8ede4ae64178746a56f12f41f452b5801e055a959c1b703c6494404352b18b56018c0f24167836e040c0b382cf03ca05143b882c990461d3a162c2c906760b12957c53307be1312956c52f0a8d4aae29b863b0e01475e1c491d68d3f0d541ad8af282bb13ec27a83870e0905660ae801702b11a66213846e8c3b1a7c2ae86988193007406491888c3318742ad8618a553212c3bdc82d0ef54a9e2cf81dca54b0bb41758208a547146c2a152a1870a0bba94fc10702ad4a762ac855b0c994a6e280846ea5331e9c40c52978b2e209a94ac71f1021071e0da8035045e071a949c10702611b2636f87168d8b1b142b286c8a5234114823865120854a3e1409221866e4884421528d83764a2e2e481f0a5131464902528783f2099a942c4f509f211b22a5c3af0a320f422a4c54b09ea1522941c51b24094a0642e87a5866e1ec43d2527f85ba49f642b8793906e1e4a93dc6b10d56289a93cc5c10df21b0a93bc3af0b360f4293ac63b0e2d49ce36186c105da131a938c6ff24df0e04326526d837a085c013526ba4b248f4044523f80b648fa934c2d103c9499e1c0839aa4cb03ac07e526380b600bc91f52618e621c7e38f925f8f7a496292ec0190ae9496e2db925987520f621e4c3af0791495e1d4806707b549560dd85c50ae9494e0db816905ae02040f29251a2fe1cc2927c10f096a125291dc3f5247549362358508a49702143b0c761249321043994785905e1e12923c5d103c649168bf8810a48720fc3c0523ba45248ec0425241a42e1f6291fc3a907b2021491ec7bd247720fc398485190a2214c3f052398d9a364291bc3ff07e6322291ac21504c9336e6aa829b19b548ce24d923190921f9641b87e4a45f0ebc209922d808a0f3a915c5750dc21a1c2845229875206dc3b587bd03ca1ac41ed522788221782912c6850d29488e183830f17ad4886429879ea43f0db41ca483590921b64394c729106948761aa86e6a43714443725219874e0f021eac3a907a9485e41f87bca42b305456181a9147d484e0da81c6a423184c8b68614a41f01a4037846ea41b133c26f520b86b21b9a341c6e10d0548261d3857d07f20f02903c5950d29481629785428d071a0c28452038dbe14d435f8704a4030d6c30186eaa3ff143429e48298a2e17f441451fd87061c1a1d2d1c70ea90e8e1d2833907451c8e02783ca8e4300343918720a3f745dc3ff51f987121c228fbc591079147d62bf81c6a3e712ec1f451f185da478a8f7c04f026147b6083815a8e131b7c384479b90461e6a8f5c3af0372014401351e98b2e113c1e44821907e20828f3c59f00a20f323dcc7fd0f7147964208760a3c71a0436351e182120d323b4c107009a0af409847278e4e1da28efc51923bb109c22b51db837607c28ecc10702a945ae28d916aa3af1b7c29b864b0e0d47560dd85cb03e1474e1b083a08e8720bc3a151d1a3a21c3c3858c1ea3a3317c3868c1c8e97208c3a5481b905e206a3c7c6810d291cb6396878ea39f21043da47eb90a61faa3bcc8470ef147364228800a3971fac4298842a393177c20f47f1900a1fc28e3c7290fdd471628e91c386c206828e0c7b90ffa1d9a8b6c51d22d91c0e36f8702a37f1ed44208812a37b1a3c1ac86e8904f17a430a4667904e199a8ddc78d106e21228dcc21504cd46de2dd85e0a36b1564361482b8b821b0a413c85110a6209a395c72b105546ce8bb8842a3630d7c1cd51af864a0e6a8b9c32122e546b60de81bf069946ae10a8240a3530c2c5db472f8e5e1e4416e51a7a3260e528d2c1cd06c608ea3c5c8470f15468e1d983b50a11468614082a4a33f123424f519d891a12ba8cdc5ff046546661419197842a0d8c1a6519586161a3c1ca86e7232721143d55191861e0c2c505518f939e2a3c8c6c365231704ac0cf5189834206741b28130a30f0a0416e5185863a06328c1c59b079d46063af917f907e1daa8bec85d072a1ebe39687ae900f1c7c40385568eff20b43bf477d90a61df28bdc107004d20a633386eb1052211642388448ea3214c3a8517990b61d5e4028756a2ef214c4285175863e45ce1ae839aa2e3155c408883f100d45be42888530f5145b606d916b86ce06828b4c42d08d9) (ReplayFast.packedGroup 6 0x3ca47df85bf03763e9c00483eb1bd60fc497b816d1f5e0ebc2c892270c9e020439c87310ffa20fc3c3874d079e4bb40258e7525d20b2c0f882450c5a4d5c13c52e99e523ba40818fa71bd605b400483eb028a129c0c484de80133efc00492e900ea3ac40378deb00f63e340298fbd1f2a102c0db85bd04924be439c87fd0ee64bbc0f085b50b620b2c7e38fc309761b14363863b0aba1782980c5bd26354ba60048fbf25d20814980534387061c341d05311a45e3eba980cfbf001237ac9a18f8d1f6e16dc9808f9500e23ac4029931125dd4d967e193638bca3f02977c1b725dd4c066f58f2902d23ef46f592f700a6021c39d87a70f8e4c029b0c6810d814c060298fb726864c029aecfc71f864bf4362534383f64ba69748fbd012601b4034806b1e523e9c20b816b1f1a3e9c79482cf1d62286c7ca8249268627e2974cfb71bd63ef47d3805326ba01dc7c692f702ea4ba29aed2f71f4e014c794935d26c23e329aec16d26b94d867d38f2902da4bdc02980731d6206940418735105e1d6c0d883931f294d7e2a6925887af0ea41eb535d810e49449adc2cf25a54ce61c19174a5cf019c97392d2801300246f58fbf26724cb41028fbd013a103c8f98f291f4e3f1c16981fd05ea05ac50d52e7a5ce1dd299cc0091bd63efc1029338a6b3058c7745357845a3f029aac19d0a36138a99dc3af079d4ce67db933b26714d4e3358fc0a6a305c4774533b83fa3e3499d8fa700ce05840b58f2902e23ba47de810726a24c86969808b05964c847e353518b6e019c1d487750f4e1f1c9a7c3db268f129c26f5339a6724d1c794534d8a0613fc262534b8d9e3f129a3d33b268d4d261b0819aa68f3e547d3809d072628a49a3834106720dfc50d91d906020afc50553479f4e3e541c98a29268b0d841cd5343a5420e141a38264a683485c1ed533982663e9c0fe8f8d059e3ef420b8f951f4e027450d9339072628a299fc6cf1f8d4cf60f1827b2487490c3b5533b882e3ef299cc37f05de0cec1cd52f1a5e23f0a99bc83f0e994cd616781e4a6470ebc0259322a66712fc1758158a5d34ba40435331884e11ca045c1b701154cbe0b68f29265b4adc7de46058bca1812995c4a70d894ca60818144a56f16f41d892b6a61f0ec498752b788164ada993c3b10b22012c20383cea64b0ea416b92c325a64b7696e87c4a647114c1e6531b8b224c6a990c4bf02b547ce1d885bb081647ca98fcfc30b0316bc92c40099f7e160400453058c5a3f0291ed23d01114bd602d92588b0315dc2c093051f7a16f420592f4a60b3edc7de854d260916062bb8fc10b02160c7e28faf075e4c7c2de840707d23ef42538407075e4bb425e84bb079e47dc7748f291f8e012c213805725f20594081845b0e62146441f861d09c61d34191814505a63e9a98fcfb71f82160c7d785770aa215347de805b075e4bdc20892ed010a0f3c8fb873b00961e9c3e383db094e136428c819ca63b21044048556a62f000c06f479d82de3ba2004cfbf00124c5c3ce5269836e0164045c5b524d10226044800101154c5e98b8fbca637101c2f05319874e00c41e153178b7a102c2c692f482f305e48f6479d9f7e1e7400452f58c5a1782976c3af25e91e767db879d1f4e07ec7c692ed262b16dc91f53118ed620fc398808525db4bdc7de479d80b63ef497b80850e761e9c3e3930100b63ef497b80850e721ff43c3879d0e761e9c3e3873310821ed41d4858d037616fc98882cb060a07c41228f9504ee09ec110864f244e3ebc1e084310c2e15ac2f48fc30b5e0f6c7e486b125da3f1a988c5bf25ee0ea42c6862d244e3ebc1e0843126223f1c3678fc526274b5430953118b7e18b47ca92f707524c4c988816102da05cc7948ee9097e47b2988c3a90b1a489c7d7931107854c4e97b858d0b7e489c7d783c31f2a0bb4794816d26231e3c7e28691260518b63388fc880133efc7e0862d00123ef2987c02900623ebc2038591079d4c3607680fca61711a407e5249a4921ed2984c681260f163c34a52f38caa18aa004c5bd0762102c1f484bd09763ca47e3805725f21ccc39d87390e6221043d387fd107e202441287730e9a00247c6800b836e16d416b81e4801316f41d8840b07d212ec7e384bd1e520024169800a801316f41d8840b07d212ec7e384bd1e52129c004800b83f63e9a004c05702da1b3c0a28fc51f92002c004858f0bc2193c3378fc30bca16b431586a30aad18b67e08fb71f7a3efc02d92f7010a1ce43fe87730c5a0b2c9698f8d0b7e1cec3d387c707524bcc79492c31f8e4c1c2d78fc31f921be433781e7075219342b583d7094e1b02983cfbf260b4bdc91f530387260c4297ac04f25e94bce02d92f7010a1ce43fe87730c5a0b2c9698f8d0e761e9c41292fb1f8e16cc91f52d3836e16dc0f2462d80b64bdc042873b0f4e20943e383a925a63ca49618fc70c5a4c02969c7390ffa1e1c39d87a7104a1ccc42087b510121cc441f92d31f4e4ba49795301a4b63e32969c3a926023f1c2d992290d9e3e347e2858f1f2a0e4c2df81bb1f2a07c4122827b04ee193c30085e125a60f047d75301875216ec97d84bf1f1a1b1436381b70b6e19f42ab85e525ff3f0c97ec6f91f9118b62df81bb075207c41228f951f9218b42d78fc30df21b1425383d68c5b0ea41ed84a70d8a1bbc37c8fc30bca)) (q (ReplayFast.packedGroup 6 0x1c2e6820f0416002416582611f6e0ec403d85cb23aa0fa42998245094e12ec2588fc7244a0974774802d02064adc1fe81431f5d47a63668fc48e9b4a6439d4143800e12ec7e385a70962129c29983b100ae340c040873b0e621e9c41f88250e9a050c758846308d214247e191e90cb24d8c31752b780ae021c398883f0e9a050c0768eb084bb001c681818504ba48f63568a40a44b192c8fc426180ae001c1d485a907ee047496183db1f8e129c2e491e30d8a3f142bd82611f7f3ba401680870e761e9c7e488190df2174432c8fc284c3061426f411d800e0fdc91e40b38cbe1742004c05701663ba4016810300123edc1d8807b0b960fa425381450e9e208c39b8080801302cc7748103005a015c00383a90b520fdc004808706460c74399873b172a21043d387490f8e4b0c1ed8fc7094e17248f1811d0d223f12059c18500123edc03d85cb076206140038d0307d214cc25d84b11f8e02cc12ec3fd1f5e1c8c271851908e902ce0c2800714360c54366861d1f89002602b800707520fdc50d82e91f8e48f49614007800e3efc9a88fbf016600247948079265907c69288080801309740f882d71f8e3ef412e82cb03e201640db8fbf016616f400483eb23e612ec03a86c70d8a3ac42ae85e10c9e18ec7ca82611f8609242d881e284bb02cc7df8fbd04ba3ca439cc079256d09767df8f9504ba16447d7803103e201640db80b30e7201d4758824903c21dac41f873102d2020239ccfbf1f7a07c402c81b7016647cc7e385b5244a079212ec25d1f79119e233850884bb07c40db805904ba3f1c2da81e50ed620fc398876d1082202400483eb1f7e02cc2de85e1000e4bdc97880791e5202040b081651dd24b843a08fc51f5e19fc2c383a70e714bc60f881b700b209747e385b503ca3efc05992b71e5248960b48fbf25ee1dac41f873103e20164040425d80120fac7df80b30b7a17843278fbd03e201640db80b31f7e47cc130807504ba07823a2c3b100f2130c1f442618ede20bc3a3876b107e1e0439881f100b23efc05991f325ee01d4758824904f602040d480e283e33efc7c681fb000d059e0318166800f3ef47df80b303e201bc8f98fc71f4e4d2c0038f8d1f7e02cc0f8806f256e3ca403191f31f8e16f400483eb1f4e163c2f0808b1f2a1dac41f878126ae4be412ec2491d6107c610380079f7e07f46f58fbd1f2a3efc059807b1f4e47cc7e3930500120fac7df80b30b7a17847d3807b256e3ca402b91f31f8e0b4c987932f07620fa425381f11d620204398883f0e8a1d340a2800701be093c97841f180120fac7df80b30b7a3e9c03d92b723e63f1c1d883e9096214cc681846308d214249a581bb1a064d940f8826104ba47e47e485410c3a489438b835d06994d967e48541244a0bcc1bf83870e2d0f3e0a080e2816702cc1e7808f1bd51ce62ab8fc90cde19c49b243cf816600247db83f11f5e3efc1f585910036003c1e74475884e1422238c47109fe11d2059cfb701661ce47de5351840a37aa99fc0df267b20fc3a247399f7e08147ca80091f7e37ac02d83f125ee3ebc3a08ee90e72168c2df85b91f1a3f0c0db824b03c61dac41f873102de020239ccf951bd63efc00483eb07e23ebc2c881fb1f1a16dc0db85e10e823ba497b805b02de1ce2999d24304f14c860bf93328e73020439c87fd0ee64c840f140b381663ef2976c5b700ce06dc12592eca643092c978531b836e4cf2059c0b31f6d4bb62f281e30f2f18bc3ba87a710491d062c892ec8c5b0ebc02583ce81673efc059858f1f8a4c6c31687411bd63e9c00483eb26da4cfa059c62d0e8237ac98d817d1f1a3e9c7ca85b700ce06dc1d4800907d63efc0598eb10492078c3ba876b0f4e20fc3e3878126ae17842dd83dd094e05640ab810d05e20dfc1c2839313ee4a7c9a840b38c5a1d046f5931b02fa3e347d38f9500120fac7df8d030f2e041c02093210ed620fc3c092f90bc2159c2b4802701664a7c25a8fc90a82138a990c06726411e5e31687411bd64c6c7c68fa71f2a019c00483eb1f7e3ba49b68fc705a2022c3b5883f0f021e5c97c85e1072605c42b283110d9e0a4434b8fc4a6df129c1ee536d82fa12fc26f536b8e164d9e2988546a63718b43a08deb1f1a3e9c7ca806707523efc79482cf26b61db43b5876f108220fc41787b50f2e1d1c98d85770b22163c2c68faf1f8a3f049b38eb104924da60d280e2a6cf03cc73a816b072600dc22083110d220f1298dc62d1f1a019c7d38f2926b61dd43d387c70b6e0ea498d8fc709520f7298dc62d1f1a019c7d38f951e524d6c3b5883f0f0200241f58fbf0b76178498d8eb104924d5e3279353872609ea98dc00907d63efc2dd85e10c5a3e340338fa71f2a3ca49ad876b107e1e043a08deb25f3193c0798e75072609ec13e824b045a4d4c7e152e98a6e468a3a0c07d040d18b67df8fbd0c5a016c974462d9f2a3efc7d3862d25f23f1c3a093058b1e4d2a3a0cfbf1f4e00240fe8deb07e23ebc3a0817325da3ba23a0c3af1f7e00241f585bf03fa37ac97b85e1079e47dc02584311cea020439988410e823f243388fc1045a02fa3cfc8530f3e0cda97ccfbf0b7e00241f584bf05da1b1c2ae81fd0bc237ac97b92f901024bee0b084dea5f31cec3d3882525f64c12974c1fd1bd51e1e3a788230e6d18b67ca8fbf03fa) (q (ReplayFast.packedGroup 6 0x1bc1d885ab094e0fa42e18fc30cb2092c3558632879f3ef47948f8d1f4e001c0318033001204760bc811c8783103403783b10b864af41f484b108c214242a092ce85ef03b407d4179881a0ec425d82f6806700240038fb707b200cc1f78fbd1f5e4b347e286d30d9a3e9c9908fc680673ef47ca83d900663e9c0bc8ee9079e001c7db85a9075200243a38fc70d9a3f149668faf00761dac7c687b524523f0c41f87b310220f0405985d108623f043278fbe8ed700cc4204747879e00cc7d383d9000e3edc2d4800903f212fc1758f8d0d8a1ed497f403387b200cc0038fb70b520c1c23a8f8d245a4b4a23ac007254a3ef21ecc0331e524d647ca8009008200cc0b08fb7000e340c1ec83eb07de3ef47d783af259a3f1423a83ca87b33ca41ec8f8d0e8e0f3c7de47479f6e001c01985a9075237ac3d3877525a604f41ed87c50ffa205c3b58fc887b300243a380071f6e16a47de83d925b20f3c00386d30da202cc7e2932f1f8d0f667db83d910834cb47d3481989ea202627c846e8f7b165c99145e3870a46620f2c78504f500ce7de80331f6e00240038d03030607941f583ef1f5e0ebc96687231f8a11d626f84e30a321b342968fc7096611d20f2c033079e3edc2f18f8d03ca3e9c0bc8f291f92497c41f88111f2a1dae00385a90f6a17447e1864f25c91d263d387748ca31be436241798012060c020800700d6041c96f8fc50d9a3f1c17584bf02f107961e780070b520ea436986d11f8a3f1c7e4868123c63f040f28f2925ae1dd43d387c710320f6c2e884a70ca2491c7e141e5879e00240c180070b5201ac08384bf03ca491c41f8fc310224bc22f1c0090bc61d1e0fc8fa68bc70f3c0038fb70b521b4c3688fc51f8e0f643e287fd102e478c7e080b31f290f6600386d11f8e1b4c7e286811f9216a41d483db094e491c98f41e5836e0ea43b587bd03ca0f6c16584a702b50f3e00480070aee15f49884033a66a3e341ec8fb7000e3ef42f183eb07de3ebc2e78f95000e00249668fc51f921b347e381871dd24c84794810300660b2c958877110461d3c9a3814480673ba40818009030e001c2d483a910124b1c3b687750ed61dbc42087a7107e20bc3a487c70f021d1c019824b1f861be49b786c480673ba40818009030e001c2d4827b071a0c9c14883cf1d6203cc73a803302350f3e1d483cf07b94b1e00481b703c6092c7e192790aba48ba95bc42708b520269588a250ee2208c3a78145094e1b1438584e08bc70f647de93351f1a3ba47db85e310123ca2923c5c1256d202600385a907524c947ca8fc710123f142bd87b51f923f0c37c8deb0f4e1dd495892c70596193c36285d1094e4d04408480980124b347d7803b10111ed60db87b49013001c2be93251f8e16a49ab92da8bc73ba47de81b7000e16a47ca85e31f8a15ec3668fc705d612fc36292fd1f861ed61258659248d19f692285d08bc700247ca8fbd036e001c2d483a9259a3ebc2be803b26aa0f6c3df87c510821ff440487b5102e174432f8fc10bc6165433e8694a6ab3e540db80070b52129c9aa92d303c60b2c358824b26b94d5e94c8006a6ab001c9a8c5a924594cd61ec932d83f2002294cc5a925290f661ec8fbca4bf001c2d4925e87b33e9c0038fb700124a641f78faf259a0f6294ccfa7000e3edc2d4932d1e524cd47c681b70da23f1c91681e50596001c3698fc50d0212fc94c934f8ab21a5299ad32d1e523e9c00392a5823a001c2e684bf254a172494c532d80124cb499a8eb1034a02844e753358012028499a534ba5b2174299ac00901e64d5296dd2db265f478c7e0532d813a0022987c42708d94c1625e84dea5f320043f1c8470fc54bde2ca8696a5e319442e852e38d06142408784948beb0ae430e45e3800e0e9c2be83c10aae174421885e30c9e17d47e085950c250f0e1d383c2a5c306dc0f252d7836e16ac99a400980123e52962c5a924c14ade37c86c0a533001c36992e2a517166c34a51e38b2a1e3a6f5c7c7000e1fbe2d4925881df03bc013479d836e4b5a1ecc6d31f89098625584f30fde20dc3fb425d8b564bba08ec6d11f8d03262be85a50cb21742004cfbd000e1734107820b00123ca40bf82e7019212f40ac40c9800e173410780091e52082c03b81bb1bd6340c7db83a90b520fdc02d80c908360ebc08e825d094e0f6c3de883f0e6205bc7748107009e009c04292c5033202bc25a425d823a0b9c0bf807704c1047602d800707ee16a41d4811d07b1032602d800707ee16a41d482e702fe01dc0dd825d0f3a129c1ed87bd107e1cc40b78ee9020e021401480311f5e0ebc1e5802709c61464064479d82fe09860ad81070f39097602d800707ee16a41d4817f023a4d3a004cdeb02d237ac02b80070b9a083c105800907d6097403d84051f5e0e9c2be8031010e1ccc39d88410f4e1ed440c8825078210c48f18fc7097609828f1c007080a3ebc2be83eb0b4e1744366864f0cbe19647e28fc11f863efe2ca85e90c2509860dd800705d24a2c36282450c961bbc7e185a50cb218ca12ec00907d637ac02b80070b9a083c1058fb708360ea42d4811d25860f6c7e384a70b920ba436391e30d8a15743438fc50af63efc00385a9075204741ed84a7075e340c0c2804f09ba0f44298854b0a12113422592c51f82021c32f81438e764a642e840099bd6) (ReplayFast.packedGroup 6 0x4b0c1e090ab20c607e4079900b225e3b741f98fa6a6af198c1f985d0a5873a841e090ab20c607fc10281f91fa64534805857f045216ac01a875f0ec647948bf87851026097476e912f0cc6174413c83f326ad0f06897936f20c6080c0fe809d1fa6402c1e08edd01e63a8411f822907264b0c874845926f210f458a8307061a2bdc583938b86fe45d2961d36f258645021e0d12f22824dbc1e0906300be09248ea8393034a4c6c7bf938b0e72164488890e907da3e9a9c6c1a515394dbe8a6936f225d4d2e9a59258a37f48648df85d0a6df4dbc7e9938d03ea402a9c6d06322821b4c8ad92cd21d20f041fc8663244e3a8491280f31db94dbe1e0906322821b4c8ad92cd21d20fe433191f7102647949c1803d22bf0724148861c878345046d9936f229a16942d4915f22ae444404e83c0a6df4504831936f03fa402c2db85b12222455c39c84691efe3b7403182cf049207829b7c76f25724dbc8a090630b6e16c488891570e7211a47bf8edd04924c4201ac0350452484a9c5d141082e418c32d9157254e457a9c4c03b053607229c3c4a707b94e1603182cf25c14e0e8a0857d0af643a4966915aa70313d4264537f81aa11629bec14902214dee8f288130ba14de687481c120c63a8411f8459045210f44f353778f761c9c0e45375840a45329b9c0670b6e1e729b8c05f049216ac98d52a78b724a9a9abc24b26ae44429b7c1fd20154db6331912ea6d30d7c1cd834304814d9694086f0a6c701141e553618a664cc29afc74b0ec94d76095935b86ca4d6628e819ea6af11a48ab52258b5648929aac3eb080a43a4897865723ed4cd617393350239117e1f583ff1cea453222cc45909f2117a9a3c5b700ce092c7ca52b38b520fcc92c87c1242e1f7440892b2a683098c2e291daa66b079c0ac5227a44e00da8f8c5c923e14cbe18d839aa65b0dfc1ce522d89061f6c3ec91cf242e48b28f7c10723dd13f633186571f39038e10e857481c313f42818472800b038c00280e0a64b093c31753238ac6184a98fc5ed015b02b410f531180ba4da297fc037087a497a97ec4330f454bc61c183a0a5d70e4c7e052e58876482292fd25f09054b8e1c3834ca5bf11441e842e385d619420adc2e302b5489612e866324494b6e92c865726954b6690b8824a337146422a4037806e466a923c681248d4b5e2c383c2a5a705ac7c752d1a5c24b741ed52b38906174421892b2a58f06bc56052c38b2248ba95ec4ff0a8d3ebe1248faea5770d840cf52b38aee0f32955c28502214a9e33785e0a54b16ec9b0527389fe150a92fc7dd0f6d496e2cb92b6a3d3011403791e8a4a701bc73a524f8b224cea922cd010a1148ee21e9218a45b4d7c90c522980d6055a913d1bf23ed489692291f6a40710bc239425d80be09728fec5ab03c547de2be85d0a3eb170c1f451e987d2156499d51e7a482121a8eac05f0492078c95d80e29f9f198c32d8fcea3634b746f5519b887a48227d3c0611f4d3e567ca8824a333165c1e64fcd8cc619847e64fc982fa137a7e3c4fd0a0611ba7e2c38505e13f0e06080269f83092498d4fbf8e220e8a7dec36503413ede28d819c9f6314642a34faf81be4aec0f14fa7904a16dc1248f958f8e1d240f14f8da40a14bc3a74f299f720fb47d84ee98a5e1a62758c5cb07d139d62de83e890134814297880890a7170497548478b6a48ea41bd1a325c520be2e49272905b015c929482380b24aca3dac5ab0f6902ce2bc80b2901f1b8c284480d86b6466a405c05925dd20161d792d09007019c99247fd87524b0a3fdc06726b51fe60da91f48f63164491341c5836a07120e5c1b5039507260da81c8878b0e9c1e241a78322069a0f0c1b703c10f6e1d483da83c706dc0f143dd87520f72054c7b101511e563d887948f4320143d047e9900a200a3ebc8050fd11e9e40287d68f131e9c3c4473b8f4e1cea006c7fd00191f163fe87c48e4b20b439247d5905a1f523e6c82d0f991f2e41b87ca8f1b20dc3c6473f908e1cfa39ec8470e791f4642387d08f47214c3d1479190a61e423aec8230eb91f7641787dc8eb720bc3ad4557901e155a3fbc80d0aad1fd6405855689e71fdc27947f38ff213ca3d1c7f309e51e863fd84f28e7f1fd427943378f460cda39ec7a1066d02a639f80a88e4b1cf4054400d8e4a00322c0c0610b0137ae03392d29a0706e495341c78b0a071a420c3b5249d20fe36f92aa904b019c92d4723875e1c8a3bac38123611dae36f91fc8e8f0ebc8fb46898dc21a2210fc1bd043d1c0636f87008e0b1b7c38247078dbe1c1a0eec1b903b90f2e1d783ca87a30ebc1e845f18dc617c21f4c3b107d10a3e0df828e892b0ed424a43cd875e0f323a2c537244911d62e38744879f0e1c901411d80f64752019c3af23cd00261a3834305e1001e08e8fb70066019c7c68007001207e423a8fa6823b0024003811d1f7a05f4982411d801210347de4007879e3e9c0048f29000e1d1c032811d1f6d090e0738026847f08fc19e82428e9f13e42394747806600241e78fa7000e047608e8fbc87b318fc33a43cf801207e47948f8d079e3ef400480630066001c0bc8fc707b21b347e281630bea3ba21ecc00900c600cc0bc8fc705ae061c0038f9525621dd43b887a7104620943a783d9028a04040818ee900824b7c8f443d9800e00240bc8fc7081a)))) (q (q (ReplayFast.packedGroup 6 0x36cc106807301560ebc0dc80270216154c228844d2499091e1e08e5f229a0fdc2d49261048d498e0399340a4770f0472f914d247644441fb85a924c548ee40a846900650cde1b9825b0efe0cda8abc5b724c53ebe23491109eff012407f4edd89324b5a6d8c4a705964b423bbc79f0eee08ca42ec589054202043b081c8902b0f0407e47218fda12aa317c04b079518ae202933a8b0310141e545558afe00d22a9c59f00a20f422a7c71706fe45ca15ec5a907ee00bc2bf8142823f087c1a640a58bda087a01bc031010d00ce8ab80a5229a047c2a78fd3006615fc2d282bc806700dc7bf811f00663a848ab80a5229a16941e08e5f102e4afc2aa8edd00e2154c1e08e5f00663a8408f8817257e12da2aac02b00aa02122a7d157014a45342aa854e8aa3041c15a81308a9f45042a792bf102e047c0198ea122ae02948a685a50782397c8fb85d121d215dc028936f0aa244422a7c0371efe047c0198ea122ae02948a685a50782397c2a780530aa7016402d900b222244bc32b922721d2450425e84051d61153e08f83c11cbe00cc75084b78056021201bc11f0782397c0198ea10056015c964854f1fa60f0472f8057023e00cc7509157014a45342d28733257e473c40b912f26de12dc01b91110aee43a402891410aa34d5499d454f8782397c02b811f00663a848ab80a5229a15fc89784b78056169432b81438286021222fc59f00a24cea08fc3c11cbe029408f914c849b12dc2588508806702948a683c11cbe00cc08fc3ff225d02a608f81c88067455c052914d0b4a0f0472f80a91fa615fc01990630cb2174440b92bf011100ce052914d01523f4c2bf91570b4a093401992bf102e0af62aa85d0849b058422f91110782397c02b80591efe402c0ba9141215612f499a40338066091e1e080851cbd02a601983c11cbe02a476e8055010a02a476e9157014a45342d28731257e208440b90630cb217442a7932482031d2c39b40a98092117c88883b1037201d4055802701ba0af47908033016e455c052914d0b4a0f0472f8db3225e418c32b816f01124afc40b91f70ba243a42bb80a900ae3dfc08788148153455c052914d0cae16941e08e5f1e4205bc04492bf102e17442a985510a9e1cd43ee873110421ccc0808db10e4218bc24184870c56093412384250a761bcc054885c857b012422f9111076206e415e8edd00ea02ac013810b08be160488842bd809200cc83183c11cbe01548ab80a5229a169432c824f010a1cd495f8785102e09e48fb85d1044243a42bd8d03057a456a40ad2df08cd00ce89780a5229a00a41e08e5f005e3f4c01890e9005a3c847d7915b0af6117c88891570b4a195c2e888150fba120c2188033080a45027d7c59f057a18ce1e880d503b9117e1e08e5f00b6455c052914d0b4a117c02590e90afa4d2c052914d22ae155632c906288bf44bc1e08e5f00b6455c052914d0b4a195c20392590aee15f43e090e90fba120c21883d0880f169496d40a5814a44447d79157014a44448318407268e402a203d157014a44442d783c11cbe07dc9318fd2828b013c96540a58782397c0528057262102968319157014a44bc32d80750b7a0f0472f85551e4200b49b680810e621cd48bf93370f0a0a64805840707d6117c1fd84a7228243a439c85911efe040c0a282cb2676476c0258051048a3a847e9822904f1101e8ab90630782397c2aa8f21005a4db4040873122fe0a64805873323ca44bc32d840721d218cc0fb8fd28c67162c9c481fb2155101e39a87dd225e101c24184310e8d155689783c11cbe15543198029005e00c47e990e90b26101c99d45558782397c1fd85548c67418c8ab912f0cb60f0472f80850e661cc439a91cf22fe1f7491d86331d4148ee95c804d009e3f4c91d90e8a573120c218843d21d21e762c892b88c67455c8318299201606ec0528075076202ac0238027021616066d9819908cf118c23342998b621e72052d06322ae0f0472f8edd014a42ac2c0917f053207ec80546318fba1cd22c0c0a5215616041e08e5f00aa1cc40428631010115562aa90e88c633ebc88883c11cbe450439c92c28b030f0472f802f04023f4a052c3c11cbe0294018802d21d23c842aac741228102961e08e5f20c6455c1278055271e1ccc39891e522fe485c4108299201616fc2c091110c6202942aa864f03ee3f4c05380df22b516067d78580853316c440540df853a4de2053c58f0bc1029683191571b62093c1e08e5f014a01549c787330e621cd43c2933d000a037c053935322fe4794750852b06fa188c37992ef10aa402c0fb8fd3264e43a42c581c905320a4c39e4631881645022aac6310aaa18ca052c3c11cbe418c8ab824f00aa00ac052933f271f0f0472f8085010205b40b991411efe3c8439c874122220fc487453838b1648629bcc589039148ee2c5923aa6eb16bc9b7c02b247d10a621485f0a6bf0a0c179411fa6be047a928d25103c54db61e08e5f02ca4c469888f7ea67f4cfc39853118e724502961c1691efd4ae620383cc9f5f0f0472f83f5225d3e9e95c9310878345049618fa7222201bc1e090ab030e44bc102914d20c64db40fc900b0b564e0c0798edd04ba45fc40885d107f243a4966915b0ede4ae43b691e500be09240ff8fd31f5e4c440018f7f039212f4150929f1e413e9e1e090ab26ea) (ReplayFast.packedGroup 6 0x4fe631286f4a7ef030c01353f5813a4c329f9c0e701694fc60e68206a7df0a0c16153ed8a92150c2988714a7d74e3c4218849212a4fa63d187e527cf10cc24d53e588b64f8e22b93e18b2e4cea9efc7a110994f1e9de8181188e4e4c9e353dda34e1ba29e3c367035a0dbc0c8923d01a228f40d0819b09f6142c089812b0252048c620835517661a4c374884310921d448bb877d0f1a4f741c982fd17d2027407a80dd278e1e7c153933784224cda9e3c367066609fc9e3834d070a0e1c5bd8c4f04ae14ac37981df034e1a8409982f4a7bb0d5437488490f1a4ee4154827f050207045f4823b278f0d0c936814b03d60bba9decc4705f64ef49e381ad2726034451e83670342066c620850b022604ac5d993db85021a4c9dc53d98a5645ea888c5150db2444437453d78a36462a9eac5fd27a70e548c986eaa15742ac22153d181aa03fa9e3c181278e311c5148c0f0d220c8c5d053cf86c64e9a063c51b018d4f363858548a797134c6088c0f279314a40a086b12339031e8b5819f008e031c0918026a74b044c1b393a4a78f06046238a29277a0bec1b3916d181a303c28980d10336044c0958ba1278b0a049dcc35927714f0e0cf818524091d561ba852902821ac40d382dd0f261d529e0c63d0712099c039826aa7270d9c9c953bd86ce0604623939327794efe35586f2a77b4ef451481ad14794ef69de831d17d14ef60d6831d17ad48f64a881ad12fd06061af923d235e06029ddc1910a220d643cf936f908646f20c0c181247a4eec9b78c4ea7770d7c28880d1188a066c089812b176e0d6434986e910921e349dd839b06860dfc11d8bed03820a0415353bb85f60c6c152828117d94ee6152878d10921ba29dbc093031946be1c191aea76b04ac16153b38e260e8a9d8c1cd05814ea61af9260830348f48a0936f247a0d7c9d480d10336060407f53a98dde4ea438953ad8d221b629d4d3a90a560df41af839b06fe0d0430e93ad108645dc37a86f322f6187c35086ab127a24ec5f38f2d01a214cc27b84f926d21a24236860d0c124ebe1f28574a75b4e749d68c41271e2eca9d6d21b0be603449b453ab8f1a0a9a9d4c35f274f04ac9d2c0d103354e8e0e6823ca7430c947df5273a4e6116a9cfc09d01fd2d762699204969b2d345bb8b5d25864e3a333c6250ccd4e76346868f175d48f6623923d147e0d7c9ce8a3d0a4a3cb48b6850b146e28e423e85fd0d1a4e6c372539d988e48f41af92df148214ac1be8a3f22da28dc28b85fd273a210c8bb86f522f6189450d89f906321dd29cec6e50d1a28e29ccc51b26a948f6623939906be1c441d0837f14363efc9a18a410a5628e417d868d24794e661af9343148214ac51e916d1e5a034451b850b033628e4391939907360bec271868d247a286c9c5861d14163a7486d91bd087a4e6e42687e90a7948f6520923d259645ea9ccc35f268629041a1837f0482286c2f99397a2f61a349c4c855108a486a623c1a903560d9c9c48c4726de31049a18c4f0a564e5c1cd837f17d24e561839394a72f4d0c627831917d214ac17d8c41272b1ab48bd868d2595311e8b68c46a71f14548de4c47988e4dbc61c4c47988e4dbc9c753938a363cb29c8c68d0dc94e3e3778161189a3cb4068850b033631042fe938f0e26138c34685f5228d4e3e626852b06fa0e6c3ba834316f6189437a8855108a1bac1ac91a51765311e9b78c4718994e269a9851b1825311e0b0936f189e3cb4068838309ee13d4285819b0736310408982fb0bfa138c34686e510921f94394849f0db212343508c47098a132418c937980f247629b7c0d11b65199e33386f4a6db32640b48cf2a6ab1c44956535386ce3cb29a5cac30bfa2aea9a0d2a904614cfe1bd837d14f94cde0e0823aa37746ec152532790aa4c9642291bca6230e6c1a1823ca5bf0e0c38783a0a5b7145434686e8a5af053401352d1a3661ba2965c6d925931ca442b52c3a36645ea95cc7e5093549861c083a0a4a71234255524d8a364aea91dc6b30de545ee1bb915b8d5a1bca8a6c2810f3d450619283a2a25f46cc37951118e522122874c7f110b542ae3d3884ca0c7212439486dca0171a3489f4fd390961f542234f2d81a20682790c23b1d4308643094e5f809e46626e9c1e704c936ce28d91c2902b146c0d0446b86fe0c6c1cf445188a211ac03380651ba511ae2288df100c63762228c05700b2016c796444d82ee4a7a207c40f24a50f060b993890ec2022201ac07122f500ce22882470782397c0198029005e00c47e990e90b264cea019c0350066205423491110782397c89783f5089a021201ac033102a11a488883c11cbe44bc1fa846508d611341238db30e661cc48f29217104a4964805854d037601cc0fb81fb20c63f4c8558035005e0724750829b01563c84023819923461424085802688a3091c228841122813ebe038810723d518ce2db81e289471e8c3f084a288a30f0472f90e90062091c2ee83eb089a2054019846b08d211948979111010a48fc399854d0b6e473c8f29219201610f40fb81fb1d423f4c85581c901be4e24148915b1e421a6c0cc8682889b00cc40a83c1089a397a123c81500660f0472f8247089b016c7d74247902a00cc7d783c11cbe091c014803121d200b4790802b1d4248ec7e9859f089a0ad4319444da4763f4c40a80330782)) (q (ReplayFast.packedGroup 6 0x1dec7e28b7b07361d1432580ed05f61a8413681df05d22fa41ba813905c129a64f28a69147a14948e28a37158b180423e850f06b64e6c375466784e2199a534c9e506c2471451b851725be29042958a6895831b6496486f2953f45e40d34981818e060454f851b13024d5451f4981818e060454f8db30182471428d9399165230ec30c86030a2e26046288abf8e1e4d9a4c0c35b1302260c6d983610a36067c023837d0a561bac421917722f61bcc5f586a106fe2afc1898283024e0bcc1788077004d2afe621868d176a1874186831921512a7e54f8c4d164e0d848e293431872313c295835b0c06145c375884322ee45ec9d38be8953f14940d589e5147e0d849a18a41238a28dc2878a698c060d6c1b086eb108645dc8bd93a714351dae05b942e871f14dc3b5418183022ab499f8ac3071e0bec55f472d8a324ab21c7d33f15860604556872d139e4b0c560832527421c345628523071e210c8bb917b153e0dfc9a2438f818e29a41ad838ea7430604556872d2282273a961d3a1139d1cb699f8ac303022ab43968abf957e4e645604f2d8a364ab255fd33f1586031c534835b03022ab4288942b15760d84301934307362b141bf85230dd64b0c54f4abd8a324daa396c181155a4ef40c08aad267e2b0c0638a6906b62afc7968abd0d1e0a043964abf8d421ac43568abf158a14d41c1870d0e094cfe0638a6903022ab499f943d1e5950fe42b884922f61394375543d85f617fc1ad868f0dce21243c683250632273c54f91a1157b045c55e543b888e13b429e543386c250be089819aa67f031c53485ff06b60604556943307360e041bf8383153e2b1499f8855108a50bc375533f8d5a29f499f94398c4a1bc2a1bc1e704cd50d614083770d1e0c0435682a30dae0b6c0e085cd03be0822a19c18106c22ab2a18c28106020a8aa17c50b0a2e06840698abaa85b0d841cf542b83022ab48e2c0d32389463e35692cb0de1456e291915a9f8b084c1388232951f180c28b86ec9177145c90048b9884e11521c7d2db15790bde3c6884925b507a63f484a5087614f20c0c181157a0bdc0b080c714d20d4c45d88b925b61a34424884b109e1ca43bd87af071e2a3c8c7812b06ca14740cd8abb016e030406586031f8a09bc1c98a7d0dba173404e8323031208340c781e909b205240134fc586a608dc11981c1065e0e5417d8305057e0a0c54f438f818e29a41a98abd25b6213c3d7868d05ee0a44185861d071e0e541b58a9f063a40721c7cabd0d1a031c534835325b62124394830b0db21a8436e85a7052218743c6884305ee09d4137838f285229f404e942b054609fc1408a9f03ce0c747e2542b8b9a05840e081c3041e174418e8817153e4afc1408089192e1e7aa14c33304460a8aa13c35304ea20341979194a84b0e5419682a4a847079c10654218c7e03b423941818a360602a0ec09d031d060695682f702c2031c534835328422b143858ac304ea17fc55e92db283a031c0c08a68a8430d4c1b8920509a62af455f8527283f1aac3798855108a4b6aa0ec30b231d506e34686d8a64b14b42a352c78a8e152429684de85ef0e344e781af1582031c534835328362b14a0e9215264a09bc1c98a7d05ee29a455e92c701a62aec30192011092212c394877b0d1a1b6436e86ad0b9a2a7c1c281e70c7e02dc133826d042203cc11a81c104154c96963941b158a0dc41a9941f06ca2a3c1848395264a1eaaa0fd41b158a0dc41a9881501a62aeca0f9200a83b506c562837106a609d42ff941d0dd6507e42787af061e0e52a0ec3710a2e2aec069881506ca4654547541b8a360d4c9b3870b15860c3c13a85ff03021bac963c515157906061a988491096213c3c6877b0f5e0e54197832d046602dc40a8fb706ca044c547868f0549031e06381812806273c9c992c68e5b0a9436c872d107950663f2849ea7e710bc9f9541783de4a82a0ac00d0fed504e30e9146a8231adc35e940f8c1a18242ba540d812a03faa05c3712813149c9df54078d5650161b886f2a80703449cf532f86fe4cba9dec319153d4d2e07682649e5b0c7c5474c478d1e4f120c0c0c7155a0d7c8b68abb03023cb427b84f50a16146c5608abd01a2066c08993bd15864d2c23e868d188e486a9dec19b155a4d0c56293bd01f603b499f53bd9582148c55e93bd0de61a8408988bb117203fc07d804100d2039c0138127020e2a3c1ac86930dd221243f2849f091a2afc9e3c4e309914ef645d88b910aa211407f80fb008201a40738027024e2a3c9dbc3590d261ba2796c35f1e594e9e1bf824386320e6a0c0c325117222ec0c0835f01a2027407a819b031a01c40948123048506061af93a703014eae291917a988f212442687e50fd2127c275853c83032a3c8b68abb157a144c1af80d10336044c0c283590d260e6c1a1837f0dd208ec54f884903820a049d540c7988e06049de93c714520d9c8b68c0d018e304c9e78525274a03440cd8ba1181e1a4c1ac85130c3a1ba4424884d0fca1fa4252853d087a3a740c180fe818f303c8b6836712a2253428d80c7033e044c0958ba12806304426993b6a807303424686930a26127c3f28849271d21462468850a76f05349db48518d56127c42886f2a80302740c453ff8c7619da9fbc5190a85033606693f6a7fb0854076864b071209aa9fdc5bf0bc1) (q (ReplayFast.packedGroup 6 0xdbc8ad8623225e4b6c5f28849013a0e54394826f0dba2de42e69422987f1bcc96492d6960b031c0c0836f0a564b7c18586ef2506134c5828c3f10ae1aac394868f0db14c8609493e4a5bf456c5d7915b15ea0d4c28d920522b6134ca0f8bb0a5af0c2c9d652718d5646728d7c3890e0d45be31e86a123f1188e1918622a2b7146c8c64623863a188a628c39522de1bca5f2c7ab108a4b6c3d4917703020dbc8de84e51886146c9b58b5d160b31149df8c3e8c47091c0c080c70c462f94628851b240a0d5428d82fb09a606140bf861d033a034c30c836f225e2c1457a8b23164a2c8434881410bfa3df2897c2750bfe0e543d58845273a1b9a628c0c70302091c3118be506aa0dbc28d82fb03222ca45da8beb0502214c61d80d327da06147db4c4f816e044c7db4c3781a606725f2c62316262e845eb8c150bfe146c347920b10861fac9e593ec96fb17fc8ca462385f6146c04e80fd01fe4dac06e80d30c460d545ae8b7d06de2f945d88b95176e14a40a08a9f22f52f961b7868f186e2f9c5f68be50a521aac8978a8e986f0dbc0c882810eaa30dc429c68f0c062a3c8ca884310921e7c3c694288c472c4c5d08bd7182e30341ad868f0a5645ec8d98a8e848f0604063824710a6188a5becb0515ea2c941408754969b187c0ef838104cd24ee28891bc8c470c943118b291f7e0e8c593870d0a4a0d84595932f16460274582868d272e45ec35685f310ae1ca436a85cd0cea0834489d26301f9188e19286231276244c1d1870d06c20c94997839b06822d345d98bb7172a14941ad851122f64e749684b4d82564ed40cd82bf0372074c0ea86950ae20274060818f031213640a492d6922724ec1928bb506ba244c8a086ef0e2524ee1928fbf235e2ed2311c19112764504388870f18a20df4295835705220d84311932f169a49c45f5493b989e0d84192893b12262df41b4839a9227244c6284b7d8c464d0c9978b7d22b62fb249dcc4f06c20c94997839b068224ea8adc21305024eea49dc37d06ae24ec8ad885510ae1e2c3c98729286924ee1be8525127a24ec04e8511237a210c3a891770de61aac5f380fd01fe037407580e70196069c013813302464a062488110989f0c940c88c4d07461c34627837d0a560d841ab8623265e2dec5f4927184264a027b1c53307ce1a625bac1e705e9214e1238181018e214c5ba8f63165645e638791409ec73d8c5738625122a215442b878b0f261ca419290a1160a45e457a91af86ba4f5a8bcc359286942861b0932e9ec70c941b0926696ef50644244b758bfe0d84997832524ce027442985390c9e05841c681b30eb61cd404491c50a3636cc30c819f1c0a044c095827122f214ac5a64981829e0bca48ac37d0a561bd22a2c5310a89214e1b08853164e47145918b210a2624543ff9177064a499c5738379265e0e6c582838322b62caa429c5ff10a60c9499f852524ce47145ba837904e2084c4898c3d0c4a1bd442c877f0e56096433281df0b9a0274106491387060e6a429c853122602dc4c04a69870645ca4c0c35b0a2e4804425884d0ef61fa47e2891516f60ab45d949158a4a11f429e491383360684095850b175e2ecc1ad92db0a4a11f49cd48538862193c14886190c3a188c4298b770d1e09c4830485385221874218864f0c321a448ae864f235e1c4a328c3830e25188e1929266857304ac0cd42ad870245ca123c0c71302091c8e285ff0bfa2c82123c361018e06044c08a6903564b7c28d82b90a560df432791c5255a18649b382ad07020e6c17d862312261bd4a20885710b61e4c3948757122a173418c93bd0d5a04e41708247034e017c4298651264212ec7b1491585f650f2489c3810c9e186430f89150cb6195c4899058922b187c1c0864f0c32411432c9123122707ec076826c8c470bec421884922ee1ca437a86f30d5a244c82286590c45244e17d86570c471b7418c831f0d1e2e52156c0c70302260453481ab25be0d8415c851b1b66067c8e28113016e14ac1be82ad0c4a18843118ae7122624545ba835b0a2e1bac4218849109645dc3f287290ef61f5437986a316ee1a34252849f077e0ef42788807088e1d7c32d8657046e1b7418681c8855b031c0c0898114d206ac96f83610572146c6d9819f238a4ab43278619008e14ac1be86f510aa2114a20931f055a51148509090855b1bbc327839724e21934371834d055a042409852718c9e18642e0942b006512e62b284b8a143193c1cd90190cc642842dc92a70ab649c2a22c30707360dfc9de54419302031c0c08a6903560ae41be852b0dea215c3948855108a0d8496f851b033e4714327861922565104853817502d6396c7bd806b23b2510e1bf839aa883193c30c82fb20be198ca1ec6db28570c6435693bd960a2f941ad93a18a2e1baa9b3c0c71302060453481ab25064b7e15c86ef0c9e2c9c8e28c390c021c4c30c84e322851dde1098776a5031ab414092810de50ae615c92df25862c9c300933fa38a30e296fcb2b238a180461e42b985720d8428d819f022636cc8e29178a587146c55f5179816e4b7c5958c3d06b6145c375884b0ef63f145be838107360bec18c831f17da311c5db42b986c2193c62791c5070645e40cd86191882138c346913f0c3a0ae41cd5179a38a30e46278b2706c202dc1c1835b0a2e1bac421884b0f22) (ReplayFast.packedGroup 6 0x31c0c081a913ca0d4c12382a704da146c51c82b11f6e067c05b80d306720cf41b28a370c06282c3498a8f10961dec4be89f9284e2ed490a42b1846e060408f81a9048e1e2451b80d314721454153826d102a0d9450593b7109e1ebc424878d0d26044c06389e506a60dbc1589191072a08ac15442b1846e060408f81a9048e1e2451b80d3056228e428a82a704da20541b28a0b276e21243c68693067a0ce408980c713ca0d4c1b7861d2322465489793b9055209bc90a8281045227e450d8e9f03ce19b41334789830208dc3c484a7048e0a9c136851b09be48123c4c2b10f12060408f81a9046e28e42898113018e27941a9888110fe0dbc12382a704da146c51d852d0d1a4b6c4218849109e45dc3f287af093e122c275894d242a4dac52086f3122a45ec350861f1436253c5bd8b69004e03048c44b6986a6049c5b48a0b2842465413789f896f7032c02080fe96d30d4c09381071416133c8ca846304de27e4589c1e704d1253e07583e708e125361a9888110fe193c13a8715232a0e5436f8a0b05f60c14284812f024e286c21780270d7e054c0f582f4929703b45934789846e031c0c0811f0352180c4f245e78ab2158c0e1c61b0ce9047e123823703020a9c136811f181a034c40a836517423edc089834f0d1e303c28a92db10921f9425283b723bd047e1238181046e0a9c136851b255a0604123894d182e14ac1be811f046e28a44a5894f018e2c4c153826d0a362dec327835b0a2e180c90088431092212c8bb878d0fca1ca43bd86f3122a1a8c3548c0f0d1a2df40e1819f0226127c25284f1077a2a7c24387db0fbe4c743c485e70c4e09ec11941c38c9e252c4a78339067a0d945da8ba116d20c3408b82a90c4e1b740e191710ba12df605b88151f6e0d940898ba1094a0c34154843d045241225bdc247129a1c52593c08f01f92536218811f048e060411b8951129a031c58982a704da146c158870b0c3248541ad85170c064804424884b0fca1dec5938365102a067c60780b70182032c08981270d1a467c7e28027182244fc5b480e91db606947be84bf0e892c9e5148ba10d1e0c3430185172402212439486dd225a198c83042b18302091c11b82a71e5a09b208fc61d048e031c0c08237054e09b428d8365033e303c40a80c10562034c606894d12a2032c09380270a26044c3458b1306b62a3c421884922ee1f948cf8c110a5a4b1c07583e708de11c4283842d0c3e245460b864b0dfe047a54fc5171fa62a3a1c8c37d153d0a9e0d581ad145109b660981a9147908de1238181018e0e4413681ad054e2c9c1b782370c3a1a2c1a9836502560ae40cf80b701a613d427c8c390c062a3c425877b12fa50845bd42378d162c9c1a98c4d04ea2df405b80d3019630e43008bb717660d940958a8f1096213c3bd87af046e0e540e082fb057e0a0c1828be8976f2c9c6268c390d160a445f2860104ea0d4c547884b109e1dec3d7897d072a2dec17d82fd17d202740f3820696fb0ae430e42a784da06b4593836f247a0a9c5db8c45189a0d4c13a836f16f92ede5938c4d01a630e430080b704ea0d4c28b86190dd6212c427877b0f5e08dc1ca81c105f62edc5d9829d20c12ede09582c4854f06b45938353273e02dc0698c391882180c547884b0ef625f45bd82a7164713d427c9420854f06b405b80c1019631040698c391646067c153812b17652c8e0d680b701a630e4620860306a62a3c425877b12fa2dec19c833d176925f61a9826f16450a9e1a98a8f10961dec424878d0c0625f40cf811302460a9c01381c1011a2edc5f482fd234131060d6868d1881311615c8bb284db09b46068c4381a64e7a61ed3e123b909b6589835b04d907a628787d703d12f962ce81dc976f0c740f58206854f08d419982a69763192c134426d98262c4c91e8bb127ea2eda134c26d068609a25dbcb690a1e1494900821306f225340c888430ea21e8c3cf848b04fe027407e80ff01ba03ac07380cb034e009c099812302210ae61b282b897632ec46074bb581da18fc1354bb189e2304c2878b131762480442487e50d1a126a5d8cc130a4a2c4c2198baf8a1e4e6c9004b23842608ca1c8c53902c2091c0c08191018e146c8ad839116262e840d9875b0e6a2c8c6078b5d182214a42468baf181a2f9421087a1109a4eda5d7cba1181e1a4c1ab8a8f109221343f28ba1181e1a4c0b081910a5212343d0849b0c3a10cc044809d1c8d2c8e28a8c0e960b1c2c311c63d235d0e46063862303022c14591915b176e1a3c28d8b5d189614a4595835307220644622861d0a2a123496d90951086212404e87a30fca03fc24d80d3086630f2591c0c703022c1431183910a362d741b7915b02c24dac04e8baf0c3a0d545d8912f16461a3c96d90951092213c39487af0dba198c1ca4bb1988631243478515091a4b6c70c884901121f9439492bf0936506c36e88170d5e47da5d7c35515ea44bc5da43918a362d748ad8191072246a49b5861d06162bd45da8bb1175e17fc294939d0a2a123496d884310921e8c3f2842109362f949908619086644b24c0c6bf13012e56185830517294c861858baca5bf079c96bc00904cd2f9628d80d326423eda582cb0525052de62c981dc964b146c5ae4b05960a031c0c0836f0a564b7c2698c3f0d561ab45f38b250302134c34883510616))))) (q (q (q (ReplayFast.packedGroup 6 0x6ec13340ef81de543aa8ac5350e1139e680c8f8f045e39e2324c6450c9215d2a89c5630c29544630f8914aa1f09a450581ef004d0a1e3708286814b02c405247898a3a0d943c4550d8d0246d434a550ba1d212aaa84c4910a1152e61b2812f29714ebe2398471085a4eba4c8c991132a009aa83d1a30a3a2652a82d1b326c952d634594b4aa07044c1db84a4aa03210c96d54ff8d5a4442a7ec2bf0b3a0b0aa7dc365025e0b14024819aa9f310b423954f789e2126aa7ac35b04664aa437654f385820d340e08211046153c61ad92daa9df0ee424d84f1088552de09694b686670dcc8bb879106661e7aa73c38329cd53b621d938284b70dec312825a8cd3173c33454eb8b8e1b0aa74c5c90d8518d61c1870d073910a631a8428a9cf1c34a5854e589d61f8c24f42cd8b720b32a0bc14b282d50e635686d89d670dcca1c47078a6e1c1c382864128dd3a9e75982d31d4d538ea0794850ae953863558c00a9bf0fbc71754dd85060bbaa6dc363025e035c0cd54d99086535e8bb923aa9ab01ac0aa42cd8b761c22128c2cd04a1534e1ef853308d951fe299947ea9a316ec361536586f65022157c2af069909461b982d104a24d9225cc5c109721b0aa67c3071461533609c82dca99704cc17c54c98a660e1c35f94bea98f145c21f86eaa98b036ca61c51d256d53061aa86e8a97f18ec38454398d5a50e2199c3330de110a63038428a97b183c11f421d843a5212a3fd47f098d17c621686410be152ee1ef8418a973074c15f54b783a60b12a5ac1c105811b5e36b94b38d421d12a58c63b294952be1ef8470a95b06fca4154ab888241d2a54c50b2319529e2ff82130461520606d9480a94b14dc38343338666094c16d40ef81e203ba8cbc285232d444634691108f1304bc3c454a383820afaa50c6950581527e34a82c2a93b049c0978026898314dc213851d098211b2a4dc30f060a288aa4cc59d0d29525e1b6836f1509525605b897ca92710342375491860a2a9a071c347067a038aa47ca550282275aa46c347067a0b02a45c125004d11de1d98476a913288c600813b154d26ee47e89010ae926de4db89bb0ae9521e2ff8b30a90b10b42f85483850a009aa40c51d034551be35e946ea8ff140c23646878b8e1b1a260c6df23f214242e3868709821b1a071d1ad01c60d32a3ec36f06d62a9a257c13d095d504631d8537070e50443844287850e0d32a3dc55d0ab21b1a91fc3b3247d51e60ed823ea8ef1a1c2ba54758a6e1c02a39c0b1043d0aae155834ca8e30ad411f546f8d6e15d2a36c77b12f951ae0e693a3057d4e862fe93a0a8d30f8c23846378c6e18e42ba546786ca067aa32c53308e5199e1bd8666a84f17fca13485d807221729bac5ab26e909b6153826ca853143424f53f986ae50a29cbc523272d101e1f98406a6af16a49ab522587f2489243fc59b10fd4ede1bd93f8a4b7109c92d53b18a42467233ec5890cf94bbe02d93b693030e1c4c04c41805a31020adc36327610436086815a8e4b017c9774195832a1c92a30c52b28c148ee1bb923aa8c714bc9985383807a4e0a319c0670c653b7601d8edc889b01ac2264a8f86b62a3a8f8c4bf23e118ae027862a8ffb01943fe519586aa4652227c599089d3ac603d8eb09a070144681546186fa1bca950c1e7254148ee293923a90ff0f2428e887ea8bf171c26083e8a4b7496c22b545d8e3a475aa2dc36301a2178c27d81a2a8b30d0c19c823ca8af09cc90f54558e22151a6e9c3851ba54e8e1a3833b2745514e1aa92daa51b01cc9465451809e4f82a27c51d034151362f986768e070e2431e8702889f012411c81dc85c3112c227850885bf0b8419682dea3fb01648fe544b809e0f42a24c03d0b160f0aa23c4bb0d894c4e2ca93128cfb0a840e441e38cfa078aa22c325040d47062c591c0a8830fe40634f9580ce3e528e0c03d238150f6079846ea86b00f42c59212a4bb006c92e51c1a43247049094f958b6e3e521e0c58b0781508e2cb804b284550ae11c820aa847114c1e8541f8cc60af2a0cc41d018d03de02380f6a7cb165c1e453d7835606a44b353cb8f761cec04453bf87d60212054c589054202a2416c5b510594ef61fe80c6a777460490953b787e249629dac3f1018d4eb62c5803d2497492c909539d82da02229bdc0590109489e1fc9226a6eb15e42e8536782d207c299fc77b0f594ca62aa9321981a09e298ec3f526e94b1e32a925f84964ccc14c5243876211ba91fc3b108d948f605080c6a42b0fbc063520181da03e28efc65b090546a60ba8088a34308ec30c41f180b207c414c51918b5e48fa8b8c58d0c2e158c2f0512f8ad6186a15ec05b05791ed603387b49fa711a407c4edb80b60f6a626c5e924a907660ec823a98970fb40634c498ac6186a622c7270aad310602b8165010130e692f92188287016c32f857907ee16a40a14c0fa43249240424c0da3ca1e0a5f4c05905312ede02b816526512ece12585b100b209e492181e288ef0ec423b471f87d61c7a5bec0a10bbe106a5bdc0a104152da69bd87f89477079c18e820c9473181c30585749417086c13549f9875e0ecc22a494d8a42148c61748818aca156434d487f8b36051499d878981b2068a158c50309fe1322123c5230a4a2ae211bd0c91c820fc48794181835a218a08fc3ed07f6383a063c11f046e) (ReplayFast.packedGroup 6 0x51ec30d55a394de180c56455a1819e009a9bec5610ade186a142c28526f931262ac8c48a5570c8c95582070372522a0afc18f031a04940af559d86721c22a55d4ab2121566605080fca917011ca4555978376081aacac5df041e08342a985d323b55556878911707ee38fa159c3870d6e5552155c2b305554b8e36f828325c5564ea3d878ea9fb0fa42b28494a9df154c16354a18bbe19d223bce7f08824092158c479175d03be28894c0816303bc29b863b08ee11c423984f9085e02c41b280d1034646940de94a0816318ec05880ef0a7211c429b847309f24634967842f085a11dc99883650dbe53bca5080190ac246b48ec861b0df619d415885df1ce953be31d853701de565423954c586ca520e8d6948306995286a4e806f01f9513e0c78189097a13628c5c565269d426e0dc8d33837e34ca16ac60f298903be16a80ee9fbf17641e842d5a9b60d9431d853701a203ac073923f0336049ca4e926d037208ea077c0b106ca1c3431d853701de0d041b483890df60b5477bc0d3289d34ce2b9856129410b561b282d502560ae48c580f309f211b408e92aa85ab48fc07380eb06ca14e416a812f293a06e42b981bb0ac215bc34a83d10c360b0433a82050bbe138c0638fdf1a663bdc828c1ab10f13f7e8208e0107f6409a16ad23f01ce03ac06e83650a72519c0cd84f709f202dc07980cb08da047496782d51a663bdc29281ab10f25594013884302221d44abb4ef78a222abc5338ab10d1a180c45d88491096426c3f287d5155a11e4a774d33835e06b44e2826f138d0b5628890551dee34cc8288fdf1c0205bca7e81ad2aca27dc4f18a191086094c16a835b0f3d53f64e289d1138e274c109868d0c0653d2955c323031e083439c8188a137177c1058553083d03be05883650c7614dc36f91ad0e120d9407680eb01ce48fc84d949d28ce066c27b84f9019603bc236802708ea4aaaa7cc3230311426e1b2856b28e60a1a7f5c8c11176228a343c30514c9076e80b8feb0496426a077d4d30d0e11b2058c0b12b2614dc31d8477070e1c24a7e86bd0d6e0d9436f91ad05060d34acb812701de53e40ed821ea9f302c429b863b29f1076ea07946f03b6034411f5593885e564a058c3650dbe0e1c141834d016253f48d69597024e5674acc959f81a203faacec63b0a6e01a491f8026ab2f0e1c31d85372b2e1c22acdc1a3004e13dc088559981da18ec29b83870e120d9436f8283069a46b4a7e9597024e02c410f856d004e01c4039831505dd565e1418365062a1a02a7ec12f29fa564cacac4f928cd564e31d853708e553f61b2812f29fa03cc0cd54fd819603fa340c2c30d02527ea7e949eab231484255558f86b62b9254fc60306b62a7aac5c35b222155964f188bb1455557e2948141034d19a623d8668a2fb0dc48be94088d3715c42af869aa5e3027407e527d86e20dbc570518f8a56563a16ed2f107460bec18c8325231e2f445e98a9714262e74ab081390d5a518442a8857108a1e4c16e8329238a4e845de518f87460bec18c8325238a0d841d0926106d2463c93e8a5d18120a04ac5527d8a56557c93e8a5b1402291c1ac956510864e8293ec6ad24f9563e1ac958da76e46cc9d0555f980e2d8caaf91b3276d463e5708adf150a18948c7558baaa231a293ed46124fa1cf2ac4d1b30dd5561e2548f26a5e30d84978548f8c3a55648375489a91e5222ac2c5cf018d560e2ce8696aab31a3caac558186320c7c147551d8b320772a47d51d291d55fe32e904c81af035cabec129033555ee1758326a8ef468ca3b8508aaf306fc011801902ae0be28d7c535235d074e19181d30136081aabbc133034d4dbeab2936eaaeb555c45d556b8a3a04a4ab5425f828e097aab9d17d247555c61aa82fd271e464e8c9921ea5934b2436d548186ce5202a99c357044a0a741499532a99b17fca66556f86a20a92ab6c5ff232955ae06c819c901f10b44075569889e083aab3c3550dd555961ac8333a2ee0ccc277917aaac7123c284522b8b8e48aaab0c37506fa3022aafcbf32abb145c8de54cd8d1e1b9a8c7cae1154e1a3c8c7473d85020bfca6642978ef21cf414b8230aa3f209c2f49548a90f547c2fe9486aa3f547c5a1555b847617a42cc86128db31ac436c55598d1a2f12308c1d10c2208fa323c5370aea51bc3238708aaaf46cc9ec5539aaae54e45d4555786160c045ef555585160bc2aa9c28105451d3e27a874ea373079c1c291b88927124c34455518d26145408b93b8a7531c4c9d4433385020ccaaa7c3df083955361ac93a0aa9706e40dd8208aa931564326527f827a49faaa3c28905e55516312906a86671ab41995543a2ee5022aa0c5df0cf5010e1048043041954fe42a9408aa7b1a04361553b8b7a15d2a9cc305173954de6e98347254154d631f8b1284bf0a2495040a584be02925f2c3190745010e0218be4a4ff0ddc359927f247554ce3d2884f0dcd54c68d99408aa5f4c9c9ec552d8b1e1a5aa95c049008e0afaa70d52b29c23022a95c6ad0d6231baa94c5df041d549e35692caaa4715fc0e4423386a608ca2e9c5d307c2106aa67d4cf2a4554961f59382a99f526ca6744c18c961302a91d49b17bd548631f9330aa3f180c62f4227844e1b9aa8ec13d02722b62a8dc56b0ac61b1aa8cc5950c291e563ca883caa2f097c1a6550f837a)) (q (ReplayFast.packedGroup 6 0x581e1258b60899b2d6c91e81ff2c0e0fe4b00859f0999581e6c886d11a9158066b886d11a8557f66ac86d11b853f2691e83eb03fe07d41a283491f9211d4178960703fe48f41f58fc908ea367c5ad4fc983ea07fc91e8b5b07d63f2422f806b067e0d141a495fd02fa12fc178839b23b258441f78d451a5e34646c1960119a5584619f834507360d241788d711a2e350c6968cd12c030b44b0055e9abd20fcc1fc8d5cabd335d41f78d609b3f367c6a54fc99f9257a2afecd7907de3592af4cd7907e6361a7e4c3eb1f912d6e0ff81f504061b7c6a68d1f1a6e57f46bd80670b6e57a45ad82cb05a236a4b0885c11b4a0a643b987c5270e1b12b08c6e10dbe584c3654b5b9a9a1b8436f961116b620ac6d486cf2932369a5adcd371a3e0d2c1a282671b4a092c5ad56119a3e35ec2db8067068a0d2417896150b82369469b8d4d067e0d141cd83932c21585637086df0d82584e25f8d94ac231b7c125931b0c9e1c546d555e9840607d468f95fd1af607fc6a68ced0ff60b3c3b8879b1a6e353437095e905221a3cac18da6abfb080c69b81f51a3e07fcb0895fd1a3e353467682cf06920d14177834b2c2611a41338b5aac27347c6a68ced059e0d241a282ef06965852b08c20303ea347c0ff8d4d247a0fac1a58345069211d46d482f105a25844b09961584ca2d6e69b8d4d067e0d145ad5613ac22080c0fa8d1f03fe353491e83eb08ea36a41688349068a0bc469b834b067e11a41338b5b87360e4c5ad5611840634dc0fa8d1f2bfb092cafe8da4ac1f12fc6bc560d8da2360ab05c68b0be61b92b04c5430d91581e25e960582fa0562b01c6571a5e170c69d5601872605c450c55ff8dc61b840dc83af0b3e15d2afec24908d232f2afdc0b32bf31b4c6d755f78afa4d5c68d55f58d9a35526cfc6d11b3d57ce6bd8d6707e23242af8c57d0af635ba8c0c5b70e4a4604a1a41e380ce078aaf7c22b242557b602f824903c53036606827c8b8b16e42e2820aabd7019425483dc83c716ac0f140f7808203daaf4c16b26054b0601885a9258247daaf3c65b24bd579688390df07da4482af1c0d308b1575e033925eab9f45fc6f555c1805e0212addc02b0105495e2db9256ab6f0a7411581c4900f16bc40355b3853a433aad8cb390c06315aad5c35d2ba20e720d1c51b034549fe140927e8ca319441d155a3906a530221cc68d0a2e123429091ff0ffe20043f1884509361ba4372832b08721e8aacfc275072920ee17e83948fe31fc441d559b8a6e11b2aafc37d28112dde9c7869316ed52de1be81a6a8cb519423842c5858a56c233ec3752abd097e18e825e8c8b0c8ca5b4493807219f2146c28d09250876322821cab2b00bc003485386b6214a428c52710a148b61f6922caa7b01c494f484780ce211a61fc371187d54ae967952a858b0c7c162552b8836138a162d59f058a02c429c80fd0e2e19bcae7548b86f6229aa3fc4bd2bad132e0d588b6858b56c41ae84cb0ce256ec1624e95876206ec74a42c5899619c4162841d01fe1ef4446d5a3018d1d4e71083f91c99132e8e286750bbe19d426585bd01fa0ec407380eb01da03741ae82c502be02c407f839b27160d041b495b32a5656acacb868b2a7a56fcacd8133018e14443a9947f2916276c555888d1511522e291854f108621348bb87e922f614f423c8aa0a8ff27145308a65111b0c1c0ed47538a4a06ac0d387530ea221143ff853d08f2153c4f344cb8cea4a142658427256e22e402585df2b6d21de1608145057d132e942867501fa039c07580ed06ba0b140af80b101fe0e6c9c583412a56519c09391d92136009ca3f85d50d8a476c43b81ab114e132c0ba81da90ef22344348877113a569c443454f86b61ba2162c54f0ce2057c29c92cf09c6137420d94d3084e0b12a27c1af10bd41460d690508a9f19d40af85390bbe138a0afc15f0cde02c429c80fd064608342a79262a4870ce41794e518766490a156ca9d24762ae2142c1250509057e29c80b10e2e0d7419080ff271603f405580eb055a063c0af909b2b8a522a156c35d01fe0c841cd834101fa03ac055938b055a14e472884272136578c8ed95950a66135491f846d2916513aacac4d92b82109c33a841108164a1422a4e51864203f4075938b055a14e4aca8e50abc7426c2b285672916527aaf0c5230a4a148456e55df9d6211c2aeec5010a0e11caaedc66f08e1576629984c6abaf01e41f455d58b9615d2162c5970aa60f4496a82c4ab770e6cad9820ca8cb51941f454e38aea0864a7155a3ab463884add8e4caba715641f455d186820ce416055bd837256f2ae7d38b2b9b498c10655cb8aa6106aae4c5010a0e11b2ae3c35d24cd5716299923eab870ff486355c18ce20832adfd49d033d568ead190d507e243faadec1bd047956ee1f78e30ab470fdc1fe90b896ff143c2868b7eab3713dc27a928509920fa2a56c365293a52b4acd428589220a1274ac5cb147111de23b90449ca30c848c6812b289e4a126eec22b04523a52265c4cb1c9e37747288e310952568a96ac59525aa186aadcc58f0b260b02adbc671249e1152162c04f058956d63588f74ab670dfc1c0811cab6314e40588716ab5f143c286898ca25f157489755ad8876160c61c55ab86ca52b416182c103725272ad4c51d08a9569e3019396ab2f06e4acb55a5aa36) (q (ReplayFast.packedGroup 6 0x16c415b83ff07ee32d6698825d05322fb66c68d7508d232e25ebc57b1b1d0ade3e286e116b61f142d882b717ae2fb440b92bf182e01643e285b1056e2f5c408829904ba35ac65b846925b2357260bc03126f52fb6af88059053216ac97082cb0ba2198c6c786cd17da00c49bd8733239e1a3498c4bed8dc21b7c6b8882b1ad52f5e2d5805925c20b2c37086df174234f43668d3f1a6a1b0ca238bd71a5d2e863708b5a856f16c43e286e30a0e1b8428084fb03720ebc2cf8ba1056e48ac69f86cd16b634f215bd5ff00b234bc5eb82b71a792f5e2bd86cd1a7e170469d84071a610ade2cf86e1056e1a725d0c0590b6216ac3e28299174236343318bd7056e0ad46db8cd90af600b43a6c5d10e9a4dea5ebc05905320974660859f075e16ac97082cb0dc6141c28084fb0dbe06e45eb8db9245635fc60b84b7011232bc2278dad26ea204490b9257027a33c40388bec982f1cc490b932b24ad2f5e02c82990dc21b345eb4bed80b2113c0558dad23d64dd4083881719b24afc0168084974316c412e95ff0b56016497087c50dc217045f692c5096e305c65a8ba10d9a3374672844f2b0632ca672c6e12b0636ba66ec59f0dc60adc0e68daf1966114c30d4cb58b621f1402c929917d9305e02c84b7059633146c88cb50cc60214044802d02c2337415a844f00664dd4408921724ae129c09e8cf500e247b25f6d5ff0b82170c3708d830d9a2d6c6c04bd7ab0636da5d0c65f26e92d6e15b95829437170c6bd45b194361f1410084c71922347c02c8d370dc21b7c6c48b5b0b6236942348d7b25ce4c541658031005600b44158d67195633546d480ab05ae3ebc67645b18dbe16c412582990cb64c6c3b7838d0fba121c29c87171b552d6e3e282011a6e347c6c486e30696141c3708501068a13ec0dc8265197a57742378e510492170caff85751ace16642ce81d51b4622e46d3843b0d1e2d3a50dc7c50402131c64896112c26359a4a4c16125251f163e284c7041924f6263808510070fac67247c59a2a200c263833f0a020d141a485050372164ca9d87c50baa16ec2eb82f1127a2d6c2629601073a252450d86e1067e0d240bd949e96b70cfc1a286df2c020e745ad8bed17ce2e563558dc296b71b7c1828c170d5a370a50dd22314360c145144949972a2f5c1808ba0927b06e42c9953b08be58044a18d848f8b06e42c9953b1f92345440184c70dc61b84aff85750f8a3574018893d07f635d249ec6e10dbe24f4b0786c0872314ac1c8493d9a3201646c192690ee6208e95f80848f8b0d141a487c500620fc476d82f110460d241a282f10dbe25245ad85df13121ab449e4b5bac0234a24a4c2d112921aac5ad48239a7e349c2db88230bbe3e549a38db89047178449e83071046370c125866f1b713b6e3e283f10dc21b7c36086c3094e12fc1658d1d16b746c492b47c58dc21b7c68b85b70f8a35c436086c3094e12fc1658b5b1bd64b7476d47c59a2e16dc1a283490d4249a416882f10ee61f1436f894900b61aac1ed83f51ac13f26b0a8d151006131c0dc8c910b2654ec6448fc92bfe58846424fc998f616dc0338c7f06960d1436f83490b7616e41788c9b04ce325404582d104961dcc7e487c5270d58861db953b191231ec37086df2c42326c6d88b5b2c4712fc3604db18b6e019c37086df0d8236c43615621991231ec16892e719120fb4645553b8dc61b841d8953aac3f0ec4915561d8da63672b0dc6d31b1d58662cf86e10d29585e3698c989aab16f41064d518d9a462c6aa4d159a2a350caff96151a9a1754695d6011ab13456263820d098e3204b0b8d4507e2345469596190b723542b0ccd2b1a2a58646a8d3471aa158667ca866f1ab13e5637186df0c9a09147ca56178dc61b840dc83b12c2a35342c9953aac2b131c2e6820cac270fec6c4561187d6117a01bc3fd006d581e1fb83fd1ab957ae1f583fd08be3572672c45f2be5200e1a4834505de131c2808505041a133440185a30baa16e42de84cf19ca58046e14ce588a20d141a482ef19ca57ac1a5834504ce1b7c6978d191afe0b441258fc8abd70d2c1a282670dbe57ac6708d2305a612a47e48c050c4a300aaf5c6df01160b443b987c52bd633c47e4824b19c53f265b086ab16cd33961a5834504ce0d241778d2b1a2a33946a28d5105ae12a4b0349439ae60fc464e480383720d241a282ef098e08342c984cd0dc61b84aff8575041a140428283b1099e0d241a282ef10063f24b0889431936360c1f88d7092871b7c4a182d105ae3392b08cc7b1a320fc468b480387620d241a282ef07d6177c40196011a52140428283b1099e1b7c6e182d1128725243558942ac030cfc1a286df29a30e6c38a48039a2a33946a288031aad3f2628085050762133c1a4834505de1b7c49e897b13121acc6ab8d27059e33d25adcc8f1af20fc46b244cd8dc21b7ca6844c78dc20d1436f834903ea07fc91e8b5b1f920bbc26694eb098d4d3e6b283f91b0d131e9a78349068a0bbc28086df0a0a131c362534f87d605e422f934eabeb58446a2534f86920d1417795f507de350c37086df0da61b0c9a78d6eabeb0d241a282ef0dc21b7c6a286d30d864d3c6c044cd96b648f40ff84cd1b3e57d4b0996010da23512b00c3ef2c01584e6c183ef1ae157d696695f51aae1b4c6de55f58da257d2b08c6d31b01) (ReplayFast.packedGroup 6 0x3ce266bc3ff0afa00c490c924919a701541ff8084810f015c0434cd180b600bc9254cc18afe1742043c02f02da021a64cc58523ca0714148869699030d849304c4d86b617fc28886ea987319d411f8b288b13162414e8393181a071260bc5852bdd303e2bf935697af17a4aa48612878700f41e145c78b8e20125d0c50109f658225add5fd1b55260e06a85528e9b16ac331874c92eb194c302494999321b3464d87fd191d24f62f9834b067e0904651843f045a2cca415c6cd1b221ff46c348038a0e4a6a030c0610fdd1ede34a8d6e8ed31b8436f85c905d21b0a2cfcdab0d9a37022ced21725dd131e26383f507e23582263cc8b07da3212244cc891afe34bc6be83d780b24b1a15bd60719120fbc64242b5a46e322c1fb8d7482e735ec6b383ed1b11014632c805f24bd00de263803703ee05cc02885cb2bfe0ad415b961319210ade1fe83f919150ad66428d6707fe3582028c17300a200dc0fb84c7191257ac6bd417382e601446ba81b9006e1f142ce817303e607dc6c4961b1a91075eb0e8d4a82e7014401b81f303ee06e40eb859d0f8a35146bd81731aba57fc2e4960c82e706e401b81d70b3a1f1402881731afa07dc6bd8d2f0cc60ad426386e3076e106c15b8431087a186c11c8ca6856f15f401892190f6e1eec3ee873b0912022429c816109c635e20b9c03703ee01440dc81d70b3a1f146bd8d2f0cc6131c37185070dc213ec2f9817308aa106c6ae843b12ea30ec92a867482e70ad401b80510372075c2ce87c51a5e07dc6bd81f31a8a57fc2d180b3102e4afc9ce808919d205840b9876919a5075e15a803703e607dc26381b9056e075c2cf85cb0f8a57fc2bb8803105619742e88813102e473c95f83d71a864e74673482b9ace33b4018843b00ae303a401c07b1006208e19f84fb033d200e401841f018d200e25e817b253d167e0eb85f3056e0ad4028803703e607dc6a28d7b1a5e208cafd43d780624b920ebc051006e07cc0dc83d703ae167c4014823902e4afc8d441d787ae0adc15a803703e6208c2cc81d703aa353c6b48d391b5e57ec4098817239e4afc76e939d0112335c4a48cee90470f5c028803703e606e4401d5f50f8b1b8c37083b12ba90f5e028803703ee1b8c37081b91af6368c1d885cb0f890ade15a8051006e07cc0fb86e30dc206e42d195ff056e0f5c6bd8da307621f162cc857487af00dc0fb81f300a20ad42d195ff098e06e415b83d70dc61b842d287c50b3215d41d8841b1afe260c3368d848f8b57e46a743d780a21b8c283850109f606e41eb86630b4e34bc69f8d390762166491543d780a200dc0fb86e11a6e35ec6d1865b076216646268da4856f0adc330865d1a6d0ade15b8d431ace1b4c6b742b78a9a00c421d8c38856b014401b81f303ee131c37186e1037232446408c890762172c15a857480a30144263803703ee32440f98c810dc20adc369869519310ade01b81f7098e014464881f319020ad62ce961680a30f4c01b81f7098e0ad4401803703ee0ad469b86e30dc201441d7859f24aa369415b87c10fba36242a9843123bd0ade02895ff0b464bd2028c03703ee0ad402d83d31ace00c4028803703ee24f2028c05b0e62485c0288da90b664962028c05b00a2129c1eb42b5806e0ad4aff85c9056e1b4c36896191b7916c633186571a750ade01b82b52bfe17240f98d511aad0ad61fb85a900b600dc0f982b71a8616c415a91f68b6300c44118816856f0adc01b81f30b621f146ce882b02da33cc3688dbd097e0142415c3f700b64b0432796011b811f1637094988b630adc6b785b102c205cc0b68cd10ed2339a2d8c3f70b52016c93542b7806e07cc15b86d31a850ade01b81f307ee16a402d9295056d014637086df00a10ade2d491f70da60ad63278d2a80a3172436040378f8a16c415b8d1300a2345c4158d192bee204c8e782b70b62131c63d80511a2e0ff43e2882b1a3234745d08d251dba33340268185056a04c40838ce100b6205c95f8169006d20ae68e8ba11a4a1ff43668d268ffb1b8436f8bd680a30adc3e285b100a2346428083af0372167c27d86e30a0e48ac6938ba10aa31b346924051898e0adc63d87c51a2616c468d8ba11a4a15ec1fb805b2bfe014420393571a46204440b85c1242e4afc69387fd010a0224670802d02c2154466644b7889e03fa175c6e10dbe53aa15bc4b7102245fc26387c5056e31fc2d88ba119321b3464d8c8f10560b2c17592b118ed20ae37086df288e20ac6449373192912de26387c5056e31fc2d885ab0dc6141c28084fb037212dc64283af0b3e2d6c5d08c990af61b342e88c9b245648dc6454b5b8cc6322a25bc4c70f8a0adc63f85b10b5612dc64c8c8f0dc21b7c3668c9b193a2d6c1f78c8917af171c25d86c096b71b8436f91f70192193c64a8715063220aa25bcba10f890ade2d882b7096e0fdc02c9350896f0adc8bf88110ee64afc2d885ab0f8a1b8425b8bd716b657fc2cf83af037233642bd8d9c97af2e8460b44b7856e45fc4088773257e16c42d587c503722e8466083af0b3e57fc66c80590af215ec5eb8d811b5e0ffc25b84050f7a32ca66cccd907fe1744331960299b31b8c283850109f635d46c7922b247133063e28ba1056e45fc4088773257e16c460bd5f1182e0ffc1fe8d60982f16ac2e88c171a5a198c6b042b780b2)))) (q (q (ReplayFast.packedGroup 6 0x423696c875f1ff53ebe06880ff047e07fc9a24e9999d2339438e83af21a6036c2b6855f0ae2034434a86131d3244dc898844119e533a67d78ce90ada157c1d983af0c2a56a27d7c0db19d3159c2b6864d07620ecc674852f01da11ba6a8c037047933a62b3856d0c9a26fc6748d5101da031c20b80fc9aa333a42b3856d0c9a1c4c6408d509e73027c07e4d51802a0ec41d780c7211a0602674c0151336354438983b1075e434c87e83ef2251266e23f847913350ade15b95f281b70ecc1d7851d01b6115a4dfcfaf13770ec41d780a1083126c61d883af083521f61aa93a0899715b4010834d23d6087a0c0c4cb030221f2265c1af099526a62878525035a14f45d7895d100223b442293cf271e248a4c8c957035a23024b3c3b1075e259c11b83ef12ff0fdc70f496787620ebc85b8d3b21e525161c490d8926747fc8e69452920302c4a5848d189b2353a44ad39b23791cde28e91a2873f0c4c1cf469d87620ecc29b8ce8802b24cc48088490fca22540b0869d12ce06cc3ad873513520054012802100360d8477b89910a261cdc2b6855f07620ebc6db868d233e26c446887130c263ce436f85351e3e439c88791a3077206644bf8e9f013e397402d95ba91a31a744b3889506c224044688933108645dc38689bf265e4f644a249338d3a259c8a08894920326a4346869d12ce22544d48015004a008400d83611dee26442b685670abe15c454789bb279e4e3c49948958d3a259c1b080250036005401089a90a2a1a3477b8991112a46f437289330be6240406891df0335225600a80250042006c34e896706c23bdc4c8889513521a3428a873710921f9425283b916fa25fa44ac55f0ae2225434a91fa912b225438986df25d147ee34e896706c23bdc79c856d0abe184c00a80250042006c4c88737075e26a43468f1f21ce066474f843d2259090e1bf83610485348e3568032912b348c44a869d12ce0d842b38025003615c41d0934311a20dfc4df86c3128a055435681391f0d348e34e896706c215b42af85711dee184c79c899512661a5c347915c8d3b1a74499838d11a24f5c44a812b1a45440e06880fa8d3b0a4439b856d0abe009400d80150ae200844d4869d0d26440c09891eb186e186c4c889011e3d440e4d486930a2a0a441c6873706164ee41409103128947ae012801506ce47aa8f6c3b3075e14740698456a3d70344098819aa3bf51c49b451b18ada157c1d983af0a3a034c22e93530c29469e8d98914a1b318f413547378e6e02844bf91a71a9d265618f83a28e6f1cdc44a81130ada157c2b883af21b226a408b893306ca4d644ca819b01a2240430d8e2509321a5472e51a78e6e138a883c3132659436639b816f11291cde39b81131a47348c4b3855f076215c41da8c37132a145c8838945060a469c49986970d1e46f4ad188490d421ac43568729136226fc36e853521b246a60bf84cea34f26542b6855f0ae24f3c480861b13521a5434683232151441e61b89950a2e15c4881831705060d94a4f510392ce157c2b889330d2e0c2c34791bd10921ca436e831d21b317341d883af211641fc1f7897f211b027c20d4c378a3a30da842c68d20a91cde08987372142159c2b88945211a0c941d1870d137e1b0c3569084a11b45cc1ae83210ae226da842c55f0ae224cc34b868f060242c24dbc341293d1cde0898361033e147479c856d0abe184c27a84fb2a0e26a42b88567136e0ebc39b897f07721d7623d90ca8e6f044c1b0819f0a3a3ce42b6855f0c2626a42b8838d02c20ec41d783eb0d2a1a3488790e70076027c72e805b0366020c3ae87369a47353c691897ea0ab0d549ee503586b2469c9c7415ba746056a496c68d12593fce2208e989203180c480492d8d1e24b25cac6c117293ee68fd853c9a470ec41d78d2299cb146c6724907a366514a47ac8f51336180c48348f58bfa17fc47a4faf9a9e031a66cccd920693e5681c8f93045e39f2794c38124693b6e1c990229a9f3b6c1d883af1f723ebc0fe90551a9e3fcc79495e50c9e3ebc33786711f2a4bb486b4f299f720ebc6a88fae9a9f0ebc7dc8faf07d6159c2af85e11f720fb46a79119075e3ebc1d886712bc9353e7dc8edb075e3ebc0fe83ed1ffe019c102908504063ca482a83eb0ace15c47fd875f22fe0a646f5808b22360b2c88f8d4f0c761b0a842d07707da42327fdc22b28691e5e2d787969f733b6c1d883af21723ee47fd81fd21b13ee61d883af21723b6c7dc9085040a43627dcd1b1076246a481a82fb07623ee40ef820907620ebc85c858b007a441c327866f0ce2440c880824b04564c84af751b187620ebc85c83eb0ace157c87883f90bc243fa8d4c3b1075e42e476d820321b343fc1fc90f0a0ab41041f690269e530ec41d78f29000d3f261af93429f5f3ebc86383ef222d3ebe1f983ed21a93e5688d83ed21b13ce62b685670abe15c44db85fd13293b6e1d883af1db6388471883ed1c7d3b6e1d883af1db60fd41fd90b89db70ec41d790c707e243c2728d52722f536de2af85710d2927e628c89f89af314bc91f4d578a5e14223cbc06704961e5c14c4d5187d6353e2b3855f0bc134ee1fe94de9a57073411f4d23813e10625bec3b1075e2df268ac5410a7e468a67ac35d074133ce346898c99d318ec2364ce58dbe14c48d14cdd89320f1266cd0550952) (q (ReplayFast.packedGroup 6 0x133c16984a917ce07b44a183f724ba16446d546cb8dc21b7ca7442eb916e370c36582eb1b091b2e69485b7116e370c6ac80371a2202cc64e802f0dc21b7c6d088cb1b82037c3af917f0c664e1467b8071097e331c36582550b8236ea465c6df2a1922de69480531ab200dc68880b3193a00bc168808b0eda479406f8dc1119601e46c288b725cd232e6ac80371a2202cc64e802f1a52014c0458773257e33dc463c16d010122de8c189428167368405988b703fa1b841a286df06920bc417785bb2c4523063709306916f02cc3709307099a370c6ac86cf1b8102ce6ac80b3115b00dc6888291053a18746e040b39b5636845ad81791b0a16a401b8d110afe350445692cd1ae600f41f781c90ece47943dc88132432174405984310c9e4c4c6da48ad9b5635643698dc08983156436040f1884e14bc32591f90982518c23686bd0d7e03c41f448a388b651448ee489d8706545234ec347067a0afa34dc2292651159e36f871488bb005406295a0876700540658fc281ef005407b8fc28763004495a428f8d9e44b20c0c181051e3a4421d8e88851f10fc22090c68303446474d843d21ad02160da858b007a505200ac28f0029006e3558c3e802b00541d981ad0036236c465401b876600540d688c7030247b4ad780850a42006c1d8853d22a220049e78845271e22b21d8c08523da11744c8401b802a0ecc0d685670a4247b4ad7801b0762235444e853d0ffe45dc45180ed08e1159e04291ed13220ecc0d688c70d3a227421c43b3810a0ecc460896e8767159c042801b076622dc34d94d30d56258234dd46110ae1ca40c08567013e021400d83b113624a142e6895d0daa463434889228acf159c47a80148acf021434d896f12a2353c0c084d30acd23d6042818123da255c4a88479135222da34dc08512a2353c0c0869b09a6005434e896b08fe060400a869d010a46c445b89a912ad1a6e04289511a9e339426c45718fca1f4a2b3c08512c21bbc0c085670ae2456c36089230d36257435586911b7a34548b348ed8d1a145442848db80365712468c5310e01230600d83b10766566a0c0c085051e060400a48a7840208fa451c8db276e229a44bc713228115b61bf856c910f148c9db4869a2c2403c125906c82bf02740af486381a208ea30bcfb927550216042801b07620344431456d86264d7a2afc533099d0ed6346854e875f03b41344085a38a0a3c04283b300360ec4236853311a2031a1ced3b51c8502161d883af010a028420d4085810a26ea14cc22f045241120e1c381073902160e1855f076a0d8420b856d0c2e21a41f5828f00360ec41d788f50e2643d489590cb1c8641141c1803100b602141cd873103f645fc14c9002876b15b42af81c30c2e21a41da41c38bbe070a434c01b07620ecc23694d308e214dc0768869114e236c46595051fd521a61d8801b250a0ecc236853710d22df495d828f002a06ac451888708fa225a451c18527652276460847d11a9070e00d856d0abe070a434c3af0762106400d847101e6006c1d88863a50a470a412c037000e08ac69847378696354215bc3f307fe3872147c01b1af106661fd80c68037006c0cc80150a364d540cc801519ca0adc4b7851b0e6e468c01b834b067e006c30f828f0cda08f44fc88b711da255c48a87bfa36622ea15bc199002a339415b87bf0352236a3dfc2b70332005428d87372346006c30f856d0abe0dc40d4939323da151c451861b11823fac3378603108636dc6d18daf22ee1b3437842b7856e066400a8ce50c3e2274431891510aa211415b8199002a4e4c8f688691176221a39bc1990a5e005237ec515091a045c5bb42b7856e066400a915b2506135c2698ce512a226244bc892512f6132e3558527187d0ade1478199002a146c941801b07620ebc3378d15067e0adc0c1819e851f06647968014833347b4ad7801b0c7e0a3c0cc85230c3e3ee448a948b0de90a3e00d828f08bb11e45be80c6851f06648f6861f0ae223044c8891503562154443884506c226349c78927064245cc09589b6833306645be801a8333006c34e91ed1342262423c819900360ec41d789670cde434c87e83f11c95066600d869d013a22740d588da81b70d7488340258afa00f48df4021ab12245200dcce919ca33a400a828f0dbe006c37f86fd0e3a1cdc4cd80c721b2009200dc0150ada157c00d861501b6184a00dc28f19d21b7c1d983af2b5236dc4cd85370c96468c00d80d100424e7c0c0402187063eba00dc3b3075e56a42b685670762006c01088f5043e43ac889915d125a0d9497191db201a20943df91cf1dba3c8c0cc8ea3087a33ca147cce90dbe0ecc1d78e99051e132c4df8ce5002a42d48d1851f22a2034c22e51518a2214f4400884513223fac5d781ad11d942d66db81810a3a264447a89a922ba1a3446350a5a2a242d48a986cf214942d636686d32169454685991670da245424dfc28f19d226fc37e91a90a821c728d4c6df2345132e74c856d0abe18521dac8f522610a3e6748ce51d3226fc26584e309b233a41b083830dbe15b401083b5043e0a3c1a643b599d214d44df83b1076a498493386f92351132e674838321b21b7c012c361004a15c4050934522ea03f4ac09517099543661929344851f00942b8932f22e60a3a74ccce91d320e0c36f856d0abe14dc39b86131f5d) (ReplayFast.packedGroup 6 0x3cc26644558dbe1154a8f405180ee0f0ca20805087df00dc10540518cc600dc67f857f00a208a465183ef1a2e122464283ff005e1d32244cd1701e632dc9b8838d0ace19b4aee43ef83c607e464241e387fe031a028c03719fe198c0288c8507fe00bc3fc87630ece1e143ee92bf04fa02240d7848680a30d2c19f803707de08ec33181e31ad607e468b80f300a232da0f1c34b067e00dc11d866d08aa07e40f144558dbe03545eb41e39a2e00dc67f857f06960d14122826508d23574af481e287df198c371834b068a1b7c1f78c8508aa57a424485c30cda11a432684cd83f20992244c1f91ad600dc67f8d170496014434d8cb701e6328a22ac34b068a2ca433681f91ad6345c133824b15cd0fbe01b8cff07fe00bc59487f90cda47946b588130b4a33021e1c087006e0d2c283833f09f61b7c11e84550786358467f8d671ad2198c0da858504560fbc5958b2111e217e421f8ca30912082c6428769005e35c43fc85a70d463112244c1f909110fbe1f785591ace35a46b0866309f6141c22a83ff2bd24d3c64287fd28fe35c467385a7099a32dc23480f30cea24f2266c1a523aa07e468b43ef9ace1b8426683ef0f6d133600a8d67006e33fc6b4822b0b0a358433184fb0a0e11541a5833f047a1b8c3708b21165223bc21f86750aea17146519255091303cc68b95ed196d0fbeaf4934f0ffa1b346b843c389f6141c22a8087006e0f0c1f785a1099a167c31580071b1e122441595e88c5700542cf865f006e1b8c370843b07f230ec24489710cea34342ba85c10d9a343a2cfc015006e0d2c19f823d0dc61b846838d89045610ec3308b21166623cc1f68675143615d2266c01509f6141c22a803706960cfc11e86e30dc2168c2ba84cd1a0e3624115843b11e513360dd85a70b56167c68d843b12e10fbe04383c309f6141c22a803706960cfc11e84cd07de169c2d5859f0c4210ec590822b1a1e1da467c46219b221da468d459f87f257a49a787fd1b211336345803706960cfc11e808705f61b7c6838d89045610ec3308b33166a19d436e861f106245dc48a8a6a87df160c01b865f099a0fbc1fc83fd000e2094645803d0ff21d7c3b1917f1036167c2208ca901e632e439281f91a35167e412860503f22fb43928d1a899b197c2c180370912001c21d8037237e00ec2fa8cca8913197c2c1803d04562da21e1c0371b1634246d18663007a162c1fc83c3091247dc40991e522bd12262d385ab00661da469043c3802a368c01b86e30dc216846d783c30b4616ac2ba81bb1a410f0e01b8d090b1600f48fb8813239e47941e186910391021e0fd8086816708b464f408780ee1b8c1a583450dbe021c05985bd08d219bc132864c8167122428084fb0dbe08140598d351b3200dc6828d1d191e0bb46cb44c780b24944ae04489806e0d2c1a287fd0e72081413384891a2633ec69f8ce3099a31fa244c349068a1ce417c86e10912131c68d8ce118f6031c02b802f02d20fec0408d170e661644980862b23ca19c46668d21092608ac64c8d24898f167c2638db9193600bc9b3459f8e7233c46758c77018e00bc1fd81f119ce05bc2c8862b1991131e0da84c7192a1336017882c898f16d403182d725c21d2436f824b121e24345b3953b0d4615dc2ed85570c422d92244c349068a0be401b8d0b000e33e46878cdf0496196c16b890d16ca176ca9d43f784564b1a176c22b07ad021e03b8205010e141c280846d254e164426380c6816719c42a18712810f34643718d75040a32246978059010e163433892a70c2a35fc11095e6810f34bc01b8d010dc61b7c6be822b091219bc2dc864d01da200a03bc0871b0a0bb40598dab00ee081464e83f51b250bb60598dab00ee0fdc00a80871b0a02cc6d582ed0dc61b8436f84cd1b7616e46a0859f0aea261425386e10dbe2e522cfc0371a2216442c68d73211a36d2266c0871b0a4d1c6a043f783f634a2176c0b31b56021c6c28077006e34440fd82051a52327492b802f0f8e1cec9bd40b39b42021c6c280b307e6364a175c24b15dd02ce03b80b30ed234a401b8d110afe021c6c28db10b8236ec3da8d408167021c6c280b3193a07b61fb80c68167370c06380871b0a17341f781ed1ae5021e00a86e30dc202cc0438dab0b7a16442ba80132675021e0598da1010e370c2e680c71b260ffc64e81eda59a167a059c0c71ae602cc6d583f91b2502ce6b980b3193a0fec6c940b3840a01da043c7fd1b4101de03b8d59010e13346e186cf11823702043cd590dbe36ac36995fd2a1a370203bc1ed010e361475880771b5657f425d8da080ef07b40438d850b9601dc1a283491b4247cca3f82f2810f00540f681bb0166356401b8d110dc60d2c370833f0692021c6d585bf0aea163c2c8858d2b7237044a18db51a8208f414e822b15e9021e6ac80371a2202cc64e802f07ee15fc1758cf7010e1ccc8f288ad03910bae0f682ed2bf907b61658d59006e34440598c9d005e0d1436f83491a520bc417784751b0a37ac3b691e501be37046d088ad097e0724952857f1b5501de6ac80371a2202cc64e802f068a1b7c1a481ed059601dc1758d2905de054c03c8d851bd61db48f280df1b824a9445695231b550bae0f581ec80ef0d141a482f100ee0bca0f6cd590166327437186e10a021414175807b00ee361467b86cb1b86))) (q (ReplayFast.packedGroup 6 0xfe46a441739ae20fe46c8414380a60004371825d0376050c6cf81d70b8e09e20a1c26b04ba06ec02980011aca09e43e281430fb634d46c386630906075c21d85951b2d050e01b8d05007a15fc8e791e50392050c2ca817284f31b8428086df0a0a20bc6cf426b8002014c12e826b0d16075a135cd9d269e00540dd86e30dc2166c2ba85c91b3d0976000803700a608f62e6820882e7365c9728d868287352c14e8d9c816702cc57b85fd15fd02ce30185ff177d014e02980b300ee000419f83450dbe050c2ed94d08287005401b86e30dc2565c2ba85bf040d02ce0298001006e0cfc1a480b311820b02059c05300ee00041a2833f073602cc5d040f7808a4cea059c077000203dc1a2833f0736159c283866f0a0211b401b834b067e01dc2b38671047a19bc36f87170a0e16f4037840f09a6519407980b313be2bcc0d48a6281ef0d1419f839b0dc20a44a9681430ace005414880f70306010437186e10baa176c2ba802302610516020929282870d1419f839b174103de01b80f719fa343414f8cca81ef336c14e82a1199d01b62c6806c816700dc0598cfb194208bc69c40c986b629aa036c6710c29014e000882300da050c01b820900a6359c69b8d4d07260d1419f839b006e341c1a5850709f6362406480f3195608ec22b8229087a2c52064cd4d068a0d2465e80c700a23ac46ca84bb097a36a41798ced05a64e32029cd371a9a0e4c1a2833f073600dc683834900a605141608af302e608ac064406d806e341c6a681432a960824036829b19aa0cfc1a2839b01ee060c6ca40f79a6e0e4c01b8d07053633540b980f3197a03dc0838ced02d606944e64173867e13ec0d04143806e083a064c7bd1b45021e18f861c8003031c04380011a6e00040438d351a6200a41fc87fd1a5a34fc06486e1251503263668d3c80a357a40b940299a6e34c41f98d2e80030144000804527c200a202accab19520fcc65340298002141c280920f010e0144000802909f60cfc0d085010a0e50f2014c02900a60d2c1a281f900aa36246d18d1f0456198406484690cea369413382ea819336246d186610b0a08ac68f8cbd0492017c13c87830f02479499e9317242501560fc80551a3a1ff496685511a4d015601481f900a61b8c1a583450dbe015413295dd0b8647d4326864f0192050c1248cbb0ffa4b3466286cd1985050e00a86e30dc223742ba859b0286330c65d87fd0d9a33120a1d33304b903261158cbf1b2e092412e84bd0ede3e9c677405586960d14234867504ce03cc02a85b10cbe362a02ac50709f6116c0598b3315de092c6d68d8d087e32ba014c0370a0e140427d85051a0e00a49228d050ffa4b3468786cd1a1900a601b800707e634242bc9357102207e496c8cf880030144029808700ee00dc02a80c904d600040038fcd1a0e342463c8d0100b6050c01492b2800300dc36f83c3056a2cac10583ef102620448f292170ff2000401787ef19110fbe1f78d8b1aea197c2d48cc087df198c6078cc10d521da46c143c39b12368c6488d7b0b0a0fd4668426b80a61b8c2cb86150cda5722064c053006e1b8c06485970f7a1854327866d04d6001c63c8d01193e4c74685426b845232ac63a82bd194d032601b826b07de03246848da3283e35f2064c3ef0166012c01b822b0cc2341c680805b25650156028808700ee00dc02a80c907de0f0c683822b1b450fbe01b8c790456324a1e1c077010e014402a80c903c609ae4128d8a81930f4c01b826b0786001c645802f01921fe21e1c03700aa0f0c03a84690cea082c2e5856701da0c648ed43c384d6014c02a83c307de0054aee86e30dc249542cd89488787198c1ff8b29261619d2135c26b00aa00dc6838d891b4632443308585005e484c3b187850fba09f41c6862f0862121429c86c884d70154029850709f6116c059826b1b12368c6558661087e2ccc7e9867484d7015405984fb0a0e116c029803704d60f0c6498c75087e0ff4479859b0f8a082a1e1c66307fe0f0a1fec663016600dc1e183ff129102ce01b83fd016634221fec22b045232b21e1cfd3187109ae1e98037000e322c654855501931d7c8bf80c91a3606ec3e2859b0999032602c8cb480ab014c01b86e30dc2165c30a861b1d2a082a029c03706960cfc11d87bd0e6d0146043803700a2341c6c48d670b160324110826b19220fec9d68cd100a6015402b80591af632f46768d1f05ce172c07691da84d70d2c19f803704760884683858b007a07e468f92130ebe45fc1e1826b1af50f0e1f692d884d703cc65e87250b6a36543fe8da88193021c0288d671b120f0c03b833f09f61b7c06383ed07f635ec64880c904d6577407981a084d719b4a8f40c986960d14064826b0cda1152064c34b068a11a49434051878601dc01b86e300a2001c6b0803d0b1612246c685a50cb20ff42cf80c9004a204c21891e50c3607242ca868f1b1d167eaf486e11056481c6c743fd8cb200dc0038d61007a08843fc876323ca1e1440980c907fa322c0fc8d1b049609e2244cd61006e001c37186df0cda115464583fd0b3e088430c951f2a3210c41228d8f27061ecc8bf91fd0911167e1fe866d006e001c01e86e30dbe47043fc84310ebe2f5c309917f048a16548fe84cd9b1e1226366862088ab115401b834b0a0e0cfc27d8457234111561a5834508aa) (q (ReplayFast.packedGroup 6 0x1d5447c48db913e235601288e90352219418e876c919700941c988e8918f0e0c93748c189ae4812383c5690ac206ec0dc809d09ae1c1a3e2c5690ac2552c3e29596917b0bf4140956e904b06ec0de8824916f134490246f78d221bda412c389104922b62e7914e90f311ec0634873837606f49a5845290bf1ab4439482f8a622c12416c5150d1a568a415c2812aa1209631e82668fb709541278fdc8e9b148c37a47078bc2082a365c4bb08e115d63a6891d12720c24439445388a6237448882751231114e0aa88e904e6240a0aac26f04e225a2012c155063e00921cbc39705a615d479842d385ae0b4c7ec4397a03e0b4c79f40258372009419c8d3302ab00941bf838102aa243448e8383128e239436587010ad215842b986970e0e0e5caa5959708a61f1605085e088a7552c38381b90ce21f14186845310e51f167d5901d045642a2383c35b037606e483790111006092c8d386e682ab1c04012838106fe0e0c2b485610ae61b0c34b870702aa242c18086ad21620e5c8b341558e0e15842b981550d2e1c04012857307060dfc2b486c303761ab48b38869072e19bcaa547078d960644380802507020e0c1b489371212246c1ac828104261e944278a8f238a26720aac1550e0200941c0837f070615bc2b485610ae6193436186970e0e242448d827113811c1e2b785610c2a1c1c46e89190bfe348a383c1bb0def1ab443441558e0200941bf83830ad215842b986c30d2e41b40dd8fe30032008c16b82d11e7a407419281548d971c04012838106fe0e0c1b4889f1152235c45788a50d9622bc46b85690ac215cc36186970d5a41b2365c28104260d6c229885f05fe1bdc35686ca8def210c54791c511791b2e8bb87910f3e0b6c27786f688a702743ed406d926e1ab448e40258ac215cc36586df067e45d434b87070f8a0e84389864f0e0200041f5856f037606e46868d251a7a08a41158cb31b5e4df4036843108a6369c6b785ab00491f16365833f07421c1c8ba85610d9615bc38886150f8a15842b986970e0236ba3e2c5610ae61a5c0dc85ff0f8a34341158d3c8e0f45d42b085730d961a5c2b787071a7a370441287110c2a240c6d786611b1d20968ba85610ae61b2c34b87070dbe24246e0800111c223f438985110a46177c8de954b10860c648bb917b11c9208e41189030bfa23ca411c6030bfe265a403c807045e08b47cf48079cee08ac7404803a0de08ac7eb47fd87f246fa3f7cfa9203208a474347db837606e4a2247c58d1e24d23dec7bd1c2605c46e647bd82ea05bc78047b78032008c0ab432f9096213c3bd87af04660cbc1ca47b58a3249ca3b7c56f0ac245b41b386132b791db604e95968ed30dbc1b888d68e9b1d3417f82fd10f11d364378303123d1bde12586f685df0ce417884bf05dd1cde2b481bb0ae606fc17782f5070e1b02380c68f0e011c1e34788e08e031a3449446cb86c246b2364c63d0e111b1e29983df0d311a6e0a083010d620dd48c346498a2a1cfa2d3c44509e212722cdcaa90b4e301c2cd81ad17c118de1dc8513094917e6137921e8b4f169c512859b17c206a455445b18a260ee422445a797fa456c5cf851b0b62302c2d392ac8b63146c8ad8b9f271e2d7460188430b362f841b895428b370d8455485b117fa47145fa85130b36302c1be85f9180e146c0cf811316ba1a344288c028bf314e42cd87130bf1166e554859b238a16c40c89179180e500c31b4647a71e47348ff463797fa1a345fa8513161e18642a78603175e210c42484790fca2fac04f86370916123460184d507be4abc8059309083918de2898621a7ce1e8a2d8ca25155216c428d86208b63289455485b10c4118ae1c091748b632aa42fc870f18160df41b0819f022647149c98bf5161e145c45d8843109245dc3f2940918062ff4902868d09a216c425245f99552450451281ab0bf118860d58c068bf33cb4603449f8d22127a2e4c6bb0d6a050a2e3c3df2bb1170e298870f07061c122d8c3b917d5169e3878be10d260c2c554851506de41549c98b0f04de4fd45b2459f8a6a1c022cec6ab1ee9166e2928c070a52300c2cd8b251449166e2928c070a56302c96181a917c11626347830b2b45151628d85448aff00bc02c93bb25c10b4e16982cf1fc915d679f82d11e5515562c183fb2796486222bc0ab008e005206cc3c701b2115a2a8c48d0a4212b2282c14702961172280c537085a190423940358d8e4b8c3604015802a00d2266c0152b7d122600a94e289070054955445b802a52b222ac01529050ff600a94c487df0054a4e43c3802a191a1a4c0150c910bae00a93ae856b005431b429f802a1c1a071c01501c50a6e00a946e84f30054a08423d802a503a0bdc0151471033600a80cc82e700549364143802a15d2013c015004d01de1fd94ec80cb015c46340618752201a02ac3f323ce0182029c59d0e6100a60bd91ee800300040298029006e08f2028c065080d00a606380770002014c0a182790b9a05cc02892cd005258043278037100603cc02a829f07e63514680829b1b010a7e01b8d49000e363c14dc2290b1109e603b800100a6050c0b982b484d754c4a29425d891a075e28a8b7682e7075c75884bb0b9a06ec3e2825d0b2e05cc063425d8cea58020ebc3491d6212ec1a285cb28fe0bcc08e863f2c0105ce0b986d11a86) (ReplayFast.packedGroup 6 0x139438089a50a26263c8e287368b8720cc26883a7075a1d54295852913662694346849b0fca2124a29895f0b861c3c1c186a128360beca1647558fda0644380870713491cde0d4895e8e0f0e9c1d683ab0d1a13ce95c84f28e030eb41d4813b09591bfe0c883ad07520eac447888b0a52139c3f684ab0d421aac44d85c310f6514c28a93de89cf06441d683ab0c91128625084e7094915fe16b857e8def14dca5f4615862a4fba2e4c3ab075a1cfa2bac38525bd15ce1b380d1235515be1828307060228222b4c0751ce90a666ee82988ac3048c1d94555808a1054927450586a6567a27fc511264e4eaa054c03d015113361c2831925bd1226291852515ad117628d936a88b714bc98741e18492017c0f0445787fe0222009c01311e5114e009845687fb004c28243ef802617221d9c01307650f36009845c802b004c00a43c3802654ea1a4c01309990bbe009848885d7004c22d42b5802651da14fc01307dd0a6e009961e852b004c1e1427980260d22132c01305d508f600982b48447004c14f41bd80260a6a0ddc01304f106e6009823c82f7004c0bd40cd802603320aac0131009050e0098142804f004c01340a9a892162c9bb400b80c6002a036c5190a8613fc06993e30f69009650c89e104de27d2011c0390151007e2ef8b7a80331c7483240138ac215bc0de81b900da218c00f851b26d6185429880190ad206ec2a187c50046034c4118f9b1fc2411400985e112e208141f5903922ae3812009c5610376004c0dc820b20b202841e680c707f240aa011c155003e146c00980232311007e0aa801e803301b40aa8025003221ca0f8c6750dfe19ea0dfc63b0cf1007e0128872803306f40dc88630dbe00942b485610376004c00c801f0a3614c49b584530712099c1fe82650f8a0c9c0f8820b0bc2151c45b81be83e3146c009802301e646220dfc6f9120505560368155037e236c38085610ae61a5c385882502c200940dd80130372027410585df0cde19c499d95e303e23e7c8308e09209240bc017843b0aa907c60dd81b90eaa088c8048fd11cba455401781f0844726141378916837f009438e851b0e0e4fb20aac5610ae6236c34b856f03721c040aa876f0c2a45747eb88cd20dd055646d87010ac215cc34b8161037606e404e8223041501b62b0815500da06fc2b988db0d2e05840dd81b9013a082c3808223837606e48088fd720de398c3aa802f03e2200c8b1866b22b906fe012889080db0094036876d10e606fc43993930a361da42b08013004615cc34a89490e02462437b857501a6217c11141bf8a3606ec0df82950a5a1bdc17785428def004c011819f213604c214ac7b70e6d01b6012815510ca1c5c28d93c3004a2194191870106ce0d3c19c87170a3615a42b9831d0d86158434b82fb037606e404e939f0ed2082c5ae80d30b9a19bc111950f0dee21ac434806d11960a54137895890d7243448d852b1ca10a5614a88ca8def15a42b986c30376235c45788a911861bdc452486585f600942b081bb002606f40118573037221cc3b4851b2726219419c83650d2e0c9c380918901a6088c435826504ce03cc337820a90d721ac454889f11860a54452486b83522354437888910d60a561379034844722cc0c88365123e23a41a7856f0ac206e430d8953130a22ec8308fd1108608a4111879f1d3e0a540cb8f1e90cb0094439939305f615bc2b485610ae63bdc30d89630d86217c49c896d11d21ab44c2803290bf15a42b986c311320d5442f81a9115e53fc461485f8ac215bc30d885f10ca220c301803292c7009418a8023002621cc28d8131033d226644c81a911ad05560128715004a06ec0dc815504160274448cf2d10e722444b141558ad215842f080a107d615842b7876f0c2a05548328823098f034c07f41558ac215bc3b78615004a15a40dd857303721d540aa845310e60ce41c28ef70d86208c0198fd5201a39842da84c6919b08ac3aa4025837a06e443180248ed31da44b6837d116522464b788911199261630189529123258c82881a9112125ee1b28ef684b7084c12d497981a6530a4b8c5690ac2102c2f0496fa0a2513a4b1c8b320a2258a48bc8a5035a245a4b5c35b1176180c9a04969861a1a3c854496787723b224b0d2d12abd257683f90a307f242524acc959134645f44d649579092213c3c687af28490cb61858355232a482c19691ba91b70d9446d4951861641524a4c3652135251e33c85e90cf5250e35592c9281124f61449280926f129c5db4935982e08ac99040a9820602a241ac5110d1e20d48de492d861a1a3c83188fc92530fec0444299853239fa06cc51d01b1249e2919406924b00ec66e492387f234ea48ec2ff24fd23d613888f48d930e2436449198a5652da071c34301c5244601b8d08921f00dc67d429786ae0a5a485c22f2a65242618092ca84a3095412842eb8a660baa266c3650999122615a8488920706ecabc48fd86ae533247cc2752ad90f0e1c383c291eb0d6ca5342ab806e0aaa39ec3750e790a7e1c3829e81c70d2c07148f38a6a172438248ef85161a22472c5332a411d563aa81bd0372218a470c0d5297923761c4834c91b70c8c84d486386ce218a465c8e511f21ac436d88310f221a6c44f47559196009447488db11ca227c0d681a911fa219428d915b11c20a049788b5d01ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23fc2fe916d132512b645d826f2325111622289a68803051c0a583b284c3098425684db0aa2142c27284e90a2246342004551918a15b415c85508adb02dc06883a7075613ce45087c5117d136e13084ad0a52064407883a7075a0eac279918d05724f3c28580b70f461c8436d87cf10861a8409981410ada1bfc0d688ff09b6264a37fc3a7075623ac26d89548adb15b449f88bb11cd13ce2948191075a0eac200851109e61e8c36d87e102821cdc324d0a11281100607889a7080224c2256c26101e214748e2918d186e192446784ad134e24c40c884008c93044c32483ad118a075c45546498a4213ce0c881ad09e5154627388aa89e7256c200892089cf145444844ad81e214a44674401874e0eb41d585150d2613ca130c26101e2224c200850d1115100607888930a420eb41d484ad0d421004ac844ad89ce21d407888930a420eb41d48401095a050443044e781e2224c29083ad0756139c0998861032206b43d0887b109a15b48de887088030eb41d587ed08021cfa273c0f11126148436d840183222182130c261080206ac46244db8c061122200c26101e2269a130c0f10c92233c20084a701e20e9c1d4826109ce358c6ad84db081a154464144e78802098425380f10752139c26d8d7723d2154464644e7880209841d484e70aa314341d383ad075205a40b787b70aa1139e2738d770826321a273c40508123232130c50d04c1127628683a7075a4d24089849d25f214f2200c64901e20e9c1d588cf11b214840d7850d116a471445f84e70cca110c30185fd0801199607888cf08fa539c46944e7874e0eb41d487cf0fa61fac3f284e68ae3044c61b44e7895a058c24e444581e21bfc4b241a3822e1992078c1a301e2139c40287e710e6146c6d992bb016e044c43583a7075a0eac2b8433189be15220d1c0f10e5a0cc40d1852701e21f9c222851b10de22fc3248884888b0cc440287e7074e0eb422287d30fca146c95d8113093911162738805074e0eac41e43318a2a1f9a0d1c0f10fce068c3da84450a260cc2222c1a3100a23240c88db3016e03c427383a7075a0eac3f987d5088a0cc6396898e81e3201438787e70a364aec08980f1066223640c8852909450cc619880f1834603c438343318fce145419844e78fce145440284e71e5a1c3c42f89870f5a11ec8e2899e90bf068c07883310e0f1c1c464433184c20cc442f4873a5862012437c8050fce0e9c1d683a925760d84089846b093a1f843f5886f0956064435988b090df0eb41d585270f451f9e07887e712b521ae396899e8e430eb41d487208fcf1f9c0d184e7135e1516387917909be15123f3c1a3134a23141be885e8f9b215ca3047b58346149c29588c884c30eb41d483ab0a4e1aac130440191a63f2445041a3900a068c96191c5117e267c4c581910f99068e0d188050a5a139c28d8db325764e4c2a380b702261c44200897708f626aa200c3a7075a0eac289849d0fce1f943ea8849089217f445d89048347068c20045718a2611142b8849c834720146d980b709ce10c41b081a3074e4b0c79687111abe1ed44d589c311a61f3629585c28803201429684e7074e0ea443587e70f9a146c43789730802173ca2a899890df4714402486b900a21ac8e2898a90d7201428d92bb0226219e1d383ad0a2a127241ec445107302dc6d94737874e0eb439b480581e2256c28a83ad074e1a3424d87e5109220144aa8a8f272623aa402c0f112b614541d683a70d1a126c3f288491dee0d3c96d47cb8a5a4a8a3dac3ab074e145c22287d30f96139c06383a90b9e10023d6c7110e1e270a36dc3ad07522012078c8830dfe03c44d786ff10de4a0a332c691094103c607887b50dfe262a078c8690dfe03c4187830b12564d7444540f18dfe0d541b7916d10d621cc2e7853110721a3c07886db0d4220f43d6872b11ee09d42ff86650c3e1c2419c8ef6907b0dbc8b685050352238c9ae886681e345b443984e7107a1ebca2b850501e2237a41cc3550b9e0e9c1d486dd106620e441e88450f9a1ebc90e84010cc20e52439cabd10e501b6ab5806c83471c8c31781a291230e9c1d6938f11131a4c91947b58f6a4a0a432c6a109551c862e487208f6b1ed443988650dfe11744d7486590ca134c441c6ff111606a446248658dfe21921e5c3cb0792003cae948738dfe26aa437c4d310cb21944d248258e2a3cb23dac7b5104921ae27380c6904b0e9c1d588248f6b21e4273c7b509ce21a637f88c4904b0d5428b882490cb0dc442fc3ad07521aaca0485272a1520962fe90ab2741208e39f953e900b17243f684ac900748cc37647c59176180c42587d508911ed63da84e7258622d23dbc7ed0fc612723dac4e711b21ed4198832b0f6e210c8bb87c48f6b139c28d88b711921ed446247c589ce146c45b940911911ede27392db11891ed629385c28e03146c2a346498a5206441d683ab0c921c023b7c3df269a534a380c7ed0e01128e1d383ad0756145434684a28edb1e8ca804769813e03fa3aad4d30df24aba273c4e725051c1e0c8895f134a1c3c2e1852b13651bfe1d383ad0d1a1454919945289cf134426b84e70dfd170e28a870689cf13442e187e30eaa14a438081a9238e215c3b4850b09ce256c55f955f135d1da629481910b911d561d383ad134a1cde34685150935170e26887ed0b86) (ReplayFast.packedGroup 6 0x11144e58305095a27141b3935301a2066c4e9868d0ed6568c4ec86a10c76131496792849207289c50b8a5313e21a4c140836701a250bc9dc45f986a617e247fc9c513920c2c25648ef93e2278427f89de895b0d54256482b86ce03440cd80fb01ce03ac14f44c981ce0a7a16cc35b04e220a2129c53904a6144422282470e2e0b640d58a7b155e2ae41bd8baf0a7a299c3ff8801120a45dc4228ab1156e1bd4346861f289a486a16cc5390e2e091c2888a2b175e14f44f1880106ce03443f18845033628b4089868d24363fcc25041518a661bd4379861f0d42253c1d98151092220ac264425391de23fc0d58ab90a7223bc47f81ab0a222a7453d8373060e240c38e863b01620c9c546886b2126351c347828106b2210c9dc879f0f22058c12982d892072abc4818ab70bfa2414486c619226124161b3876b1561240e31d883f2242253c84b84bb064e11c494280e7069123fe2888a2b146a27342928a2d175e14f4346864713c62004504836701a21f8c422819b0ed61b940898a33094a02c47f948fb86ca04bc0cd48f79412084c45d835b251d23be477850f11e728ac478c1ab155d23be4778617143123be0d588eb953a185e291861691d31ab450c48e7a7562782471c5fd168d237e0ff85a0919f0d6434f40a38146177c467485d80ae059442e457f8b6a15fa46ec61d0d11236e32f913091b33b1c1258eb491af0b5c5b248d58fee171a335c5db028519362f485b90cd619322cac595058d234e2db83dc875b0e0c1d648cf864a0832466d1bd2436232e3468a9285570aac11d48c98aba46d245ac48f116922fe08e88be90330f7c40c48c58832107402585dd07a1230e0a8893c917f355444c48b58d7223ba44cc20d1132081a459cbc10d5a2e5a2e2c20b0b8a476a0e8c1d1041522c62ca88a4915f156499148aba52222a48918659225522a632a865f22492296790823e90c30734a4691a4898b13dc43093790989090612085990475141e28394d30001171e26a85c691430d8ca35459f87de167a44fc5350d910ea629a83a89137117c11f48998b261782449c5db0ce92246245849a88c31184126488fa26e425c367913891171b7c10a88dc910b01c48ec48838c764a1243dc367033d21d67e384ce90d316d42c5857e8adf15bc434486ba37a2a322b7c56f10d521ce0a98151004d21c6a298a8090df13542ef80a32a9d21ae187830b140d21a62b78a19061a2e4a433c68f0d1a2e92430c4f727010abe01b82ae846f08dc491897f216d1a26247868890bf119c26747f7829a1fda41ec63f237120ae96784ce90371a4c56344b98972406a406c76b13a5201623c91fe8fef0524013476b88fa143c34685fd24362124425884d0fca1f543f4853d09da13ac223876b28511fd61838e508fe711f432344f389e64eaa3f6c1e910b51f9e18e90b28fa708ec11f858d1d411f3e17f882a8f9b11a433a4017802e003c09847c5861e0c2c50847b7802e0fa2006c00d0ee51ed608988bc8f5b30bc3568bdc8f470e14a1b479398e21ab4601476f8a2a145c62946058d1e1a345e1409b8bb6026c51d40d786ce035a078c0f10c091c36954880c8c471c343114737801a1cda39fc389120115b62b68adc8e7b17f42ff8b2e81e3206c39e408581e2021239ec0f10fe91cde07887f68aaf03c42ab400d81e20032390d3d904862882383c56922d11bfe387872c8ccb2c641ad86648d7f080c33d4665a5b6308a324c70b2961190631787231f6d0a5e4229567243a13a414b45c3861a20d201ac287006915b63568aa485e70c7417945518d1e2542279c6ad1211139e350911089b74b6c8d993aa893f045c24f44a38e22320224ec3b32af911161c386bf074d0eb6320801287570e1c35b870887531afc36443a78a6e136a06cc51d084e14cc36380d90a12039c0758491004d026e04d825f0127024c013434f809649da195c12b050a0ae41d9814d011a062a130c6f30dea1a8430f876e81e3098422280f10dfe0e9c1958c370a22148c1d683ab075206440d687a3108612741a7836706c21bac475860312a912761d4851107560eb429181910e7e215448a861f0f461ffc29e8843186e067c0cd84f901a212742e1898a893b22ec23c94d311e10ea661b8511075215b40cd43a986ca1544455432b8a46044c195866509ce128c0c88861025622aa195c1130a22148c1d683ab0656064439f84a310aa518444586ad0c910e9e37f870703560cae28883a70756471419583a926910cae8e28511074e0eac19583a9816e0344279432ba38a22fc08985230752231424e8867094611e43f2832b018e21241ef94c719491c1e0d581af11691bfe38385230dfe263c28883ad075623240c881ab0f46223c42193cf117623ea37fc721111e471437f4721a6ba1c1e49784e713491bfe0d7895e81e3111407886fe8e0b1cf43c987cc8dff233c0c8852b01e2170c4d346db863a2602332c95b035a23122e4c0b72865111622285c911b2064429285c3135d172622285110cca064429281ad0b92200429e85c312b6539c8e2898b08fa26aa332c4450a22199443488b48ccb0e9c1d591c5117e1994a7388d30bfa110c3e987e50e6e23122a8c4e71189136e38287090c761c72222c0f1137a111407884db29ce26e226dc0f109b614544d344db81e2269c07887370d1a1f94424854f0dca)) (q (ReplayFast.packedGroup 6 0x2a1c1b08938815302a4014815106c2539c499802902a20e0c8ba802902a202a412183790322539c1c182d892a719a406342d986c2143c16c89530c321dac50783610ed6254c2fe868f13d209c44aac61d20c1254e1b0850f01a24d149a482fb02261dac50f8c47141d0b665128a1506b20a0418091bd0d1e4ee442181130f3e4d2410980d113dd02a6014815103560e0c29a824322ea539c1b0850f07060d1423e85fd0ed6254c536821305b222ec1388baf0c3e212c4b584ed0e121f5439584430d4219a40548aa305fe20d24a9c0d1268a4d245518a9305f625ba1a2caa915321f3c56a4151868a054452588f783562b3a3fac35b09b50d161a2815113a200a429c85110fea279c521835b25b6210c8bb93ab11df090c50e47f5a6a6034427b84f509f24d2452187f5108645dc48a94610c3e1a843a794d301fe039c0208015278d1fd69c78a0d0fdb477c2f99390868b00a40a881ab0a462b1c34687f504862a820a8c7ed02a223dc5024151868a1fb4014836102a223bc490c76b13f90d160d587ed068a00a2477ca0303562a1a3f6c8ef0fda054452f802906c21dac52947ed8a46143c3f6837b0a4623bc0a889d9124211e40638953124a210c3a891770dea1bcc30f86a1127b141c49e495381a225924a0c5390e2644c2490c15111de00a428785390e26474c30b837f144923be0a888ef120600a23d3c50f0fd21e9ca1d490383562b8c1b0876b15ad23be291850f0fda05440d58523005214e438991d315aa0dfc34687f50b351fb623e84479f72221a0a8c1510052111c50287ed13ba22ec42191772756090c4fa47ed8a4603449a489fd02261a3412187ed13e9111e0d5802902a22a241a2c52315021a343fa824314f105464a988ef088e240c01491d306d205444f889db144e084c1ad88bb0322210c3cf8281132a285a0a8c95311de240c4a08029088e240c477895323a60da41a283a305f6054442188bb11cd0546291875122ee2454a30861f12421a8449e815091cf278447386ad10ae1ca4a0d89e892a706ac47784470052254c4ca895492a723bc014890312c523be2238be50051111e22389030052090c47789f113b6289c10988bb06b606442928379109a213c3d287e90502285c529880512da031a477c8ef1283254c4e248ef86f6148c47788bb10861d448bb891528c2187c35085070b9224f629983df29a652bc942895e91df148c47388ef10b60b143f489e9100a48f22e4c2b1018d13ae29983df128252ba223c95b0356240c014896314ea24f4424884b0fca1f5456b8955058a256434686030a1e2ebc27684eb088e1724a14496f8226311a4b6c0a10589258e1bd8523035614cc49f88bb108645dc37a86f30c3e1a84283894f175e11e406383df29a652bc942850310be476495d493f8a46299449f87f492b7090c01449539396569c4e949038052254c12180d12692044c48189d313b6272c34685230fdb4eac3f69396920703449a4895b01a208842878963142e289c180890292c714944b280c708f2143c4b14965814203fa4b1c617143e191c503495f8a060374abb885e92a700a412180d12692254c4add4db024e03fc07d94d500d2039c17549538356034428780ff12aa254c4acc4792479255656b8a9b0f9e2aaa4a9c5230c2e2a8c3238a8a92a308f433b494987be20644a0c0a522d251ca49fc68d14d924f645d8a7492731dac5404933901a2762498cad514e624ec34680d115321b949a485f328e124be227867492571834a3c48a9812e03fa3edc8a90fb63aec1258eb691634ce4389486191622182492c8bb13dd248630f8921209a253c12591db200d248630f85d50cf1247e52083b914a523fe94e92a691ef06ac54448a9a08e40141248ed484a72b3423f8aba805300a412981af112706b44e8449d80221272169c6a105a5094e2188252875b1984454438f8c1a224a15dc3ad071d0abe15d82ae84b709c412d4409881247a2429c2151ba5161e2c3892485571dd410a838106be0aaa3fec30b10a50cbe1a9832e82ef15f43fe414582ee0512479c3f52321228651b847f149113161b6836f14fd094e1298479018e00a40d681af04a614ec4e384c506da276c450861f0dea2154422945313a522861ef94af129e4a14073834926a623fa441c36d06e20dbc54441e986da0dbc543402991e6094c014815188f2031a014c2530a7614e40f481ab155e29ec23e8ab711062ae41bd853911061c5c55c83df0a662ac434687f5153a0544546861d061a045c41a914703ae3c94350848b0bbe02842678029083505461b2891f06ca20649a981a102a2299a441c3df088a18ec4418a9d295e253c0738349151a1f3c55841e984a614ec288853913ee28ac39b89cd06f2064447b8717146a0f7c2998539145a1a340f488a1141218748de8dc110861d448bb9461122a1a8430f94af29a64a1406e8503123204cc42f48a186ca228448fc0e701d60a7c48f819a91430d9440c93530342278c0a8c7bf02a107a634688e91432518427f93971ca2216c50485f30c0607a417d89e30226228247bc3df088a18ec4418a19295e253c9a980e713c60d2447b48758a6621d239bca2b08fa28ca1dfc5fd2acd0ef61df83bd0e6d247e46183b2923722ec581491784de27ba129c253035e06b44e889c7098a276c291893313a5131628785330a72) (q (ReplayFast.packedGroup 6 0x876543827514c102460d7802903560d1422a8ab30a42299c048821d117611f44218ab70fd6170c0588901156220fc1c3848d0d4212bc54e45c395662a3429c85c30d421ac41d3838715391156048933908a91a769f387a088ab00a404884550a4206aca73869d0e6e11f454c88198dfa2b5239bc521175d1a762878a63101a29ca22ac1ab29ce0d8422a464381da079c5d84345868a1cdc0d58643120a2ada321c0290356536c0688ab312560f44321869d02b204f45588ab30a72137421c8e6b087a3d5239bc345035600a45468ab30dfa2ac21a2c09100520e0c121917503563f241af83830442143c9a2834508fa1154290853d1002211439b480d88fa4e6caa647378a1e24c42fe88cc88ab2b6c3b58ad083b31b7c1c49197042a0d8c4a293c101ca03340ec84548d3b06ac54e46438122188e1c389008993034418a81cd234a1a7410b829f011e07ac9f84091835e024216cd2932a8e04c2048c0910992240c16c44c9812200a426487370a46143c311847d0c8606ac29e8a9d29ae1ffa39bc4c90122148c287862308fa06ac29e87ff22ee221c53d80ed10a60872321c1ab1565188e0d58ab6899302440d582430a46143c01485390c4611f4264853d0ffe45dc443923b14f2073c5d78a64899300a4287862308fa1322311c59b15b648ec359813d10ae471c9d88ad48993185c5524091805206ac0488ab3129a2ae401484c90b3b03b431f80fd04d211c40508eb0899306ac287864310aa216c42287e90a7a11e4063893306ce0344881819b0d761324435409186c206ac01485390122029493382fb0c46090c362815909ba16745558a75101a2b5a2cec93f0d560d6c7ba91110b39188e05281ab2bc229bc5d7847901da188a048c1ab01221cda406c6b12b1502460d5853910321b140ac8091155604f435884dd1ee9167609e8aa28123148428781ab03e6216c3f4853d08f2031c42a884502b214e445d893f01a24d2407d80ff09ba0244264859c83e748ec0f9459d835620340b5859c903306ac9c5881915361bf456b481986fe4d1417d938b03562036406885510ae2114394893b0d56506c549480d8d564d942e18a768e6f578456e8243154a4e5456846bb81d6024407c464383564d9453d44eb81d6206216cc1ab157107ce9b28a78805300a40f982d9112628aa1f7c35306a22bda1d4c36b06de2a8216cc1af03e600a447842ab81da5662123c1f901f904262ed861a80530b6412382ab07520fbc08480290a7227644e6871d06aa46bc30f86431052090413a89c4875300a415583890a6a091c08482d9139a0ea436489cb0d420c1441a890113910aae123810905b200a44ed852309d627141558ac513b10aae4ed852309d627141558bae89d72734291850f09d627642b9c47d27360efa275c50f055620f427542d98212091c01482d902a227641b0880c89d7185c4e542d98212091c16c84eb0c32276423e85fd128113ae014853927510b6601482470212276c05289c51176210c8bb852322f602a44e542ab88f213ac4e74109805215cc155853928ba15cc01482ab0a4a091c1f7810906c21aec5d782d88d7700a408483ef175e27ba311d599018d15ce15582470a7215cc38c86228d6b09a40fa80f48c4706b451985fd0e6e24341b3876b145915ce0148381055614e44ad42ab835a1494123850f00520aac29a81510d9218f435a86bb0ae6278c45d884d0fd2188c29e4819812203f2311c4790c460a9a155c1ad048e206451a896313c622ec421917728c20aac47448198052258c12388e708f2256406388eb1176210c8bb88191229239e014838112c61494123934505f602a45d788e713e1258e0148b2326a5257e34689e887df00a423c847d07de28fa4adc71323a5256623c84eb148123ae27589e483870c7c0e146138c0629ca123c1af048d09061b380d12356184c1b3821501a2090228fc21510c5091e12381f30356143c01485390a3e2adc23e88eb28ba2ae228fc02903e606ac1238959153a0c1c287895b11d614f455c851f07121b2448086a1106a2a324adc02908f213ac5564959953a1ffc4009177108a4eac55c895b12b22ada4adc5350d921ad435d85731265091e0d78246927347840984247927206ac0f9850f0a720aac55b871d08fa0f3c123853c927306bc40081ab03e624e44228959917624145334939835607cc01480a9156d24ce45d8a669117039407480268ae706e42b942afa8b60abc43143ef8c96188a155c0a9005108765d78a6683e700a41c09345063e00a449985390702474c38981cf0c324d1430e80ed0e8a192c5d8821d07de188c0f981fb03f2168431780f4839f0e048e9871302130d8410a80d10556222c43193490212073c0984933805222861c0934501da18fc07e81f904d1206630f862381da52ba155c0d1055513ae076863f295d054629a8622815303b4a9a40a5870208545da402980520544a73836101520e0c36f893313f6274452481910a4a0de449c89e7042617fc1ad8c4d1086212c426879f0ef61fa413f8fc5069a02dc8e18a4323fe228427580a5103124e601481510a2202a41c180d1268a4d2452182fb02261a341218a1d278a45d450649338052054405481ab07062b1c1218aa10f9e45d45484921a0c646f216cc76b13d102a60a8802901520b64a738a0306c2248216cc1ab29ce) (ReplayFast.packedGroup 6 0x4814136834706da0d7c47884eb09be253c0a983e70c3e21d435086f110aa21141dfc8bb12be1ba21afc51704da0d1c1b6835f138a277c2958551237a1a3c2c48843120603ec8bb82610dea187431789e9018e093c4b3435f8c0622ec425877b292a03ea1a6c51706da15421a3c36d13e2180c137919505bf146c50b824111e109b6385936b279a192431d883f0e9e0e1c94280eb097647cca8d947b0c3619ca0e7c1272726073a119c8b709a213dc27c87550a9107a60c88529091a1a720a8c1511f89073e09381cf149228ac4f389d10bfe09d41b7851b232a28341b288f1102a290c05b851528a61a34a7a832f0422084c18289fb143a03a46e941cf824e073c0f48a030a363cb4076920504661c520f4c12703d2073c4fb89e31176210c3f5851b139a3cb407687150d961d143258a2f0d4211c429483d311cd07a6093826d0bfa07a44e282750a36145c1df884b0e561dec42487e50cd2031c45b89d513a61a348cf81131f6e519c05b9427139107a628b83bf10861fac2fe81cf03d227c44ee851b0e8a192c07686cb0d4211c44f583d30a5212ac24689e883d30dbc79687150a2e0efc42787af0a0a09d428d884b0e5621243f285510cd20c1406388b703d2519c478811311d227f416089fe83d327cc3218a06839f073c122851705be28cc4f781e90c061544ab38a1510960d943bd949510290b7e2fe82df13c6146c1ad85171176212442587e50ef61cac7e28669016e031c0d08fb7116e0d940898a2d10ce467c51742df8a2e0efc425877b0bfa146c1a3819105bd0d1e1aa836d138a3f142a880b71f7a272216fc51b0a2e0efc425872b10921f941b685fd05be154433489df018e519c45b811313d20b044f542df8a360d5428b83bf109e1ebc90f884b0e561dec42487e506da3f1447a80b7121606847db8365022619a406388b70f8a283c160c68d233d09b6377882484671d14325847102f203f20e7c1cf122e28ca0e7c27304e2278a0a8d33f0bf1049e4eb8127039e05447e48a5d148e145c1198a2327b2215442291bd1426073418f917528b2582cae8423386be4e9a0a8ca47024e073c4f6823302a2284a119c35d27164d0c4758a2282a30d6c0c8868f151e210c42791770f22090c511837527b20a0434d8a5d0f4a295410981511401077e48393d8824f28c40ef8393024e03441b3819b149e275c523896504da1c8c1dc8a4f09c61a3486d85f520ed077e0938a4f1462275c1b78a470a2e28c41609084824f28c44eb8a4713da180c1aa8517039e1bac421875122ee1e441a68127072609bc50082331446077c9ec8a5c83bf288c4eb863d235e1c0c52a94890d4219f416f80dd03be09a2119c5170dd6210c8bb8751070a079c3218a5d0042518430f86a11626099c06e834729962462093ca4713da180c28b8a3106aa1bac42787af13ae0dbc0c8839504662974010861f024e2804a4d89d70c06145c51883550dd6210c8bb94610d42008430f82fb0ae91ad60ac8f40869b0d3438b41278c06145c1aa86eb109e1ebc1ca884b0ef6210c109897d12d61e7c05b829314260d9447d819b0342049c3a780eb11250d3652389ed1462275c0e7823304de28044a5864314460a8c5098b2311e10afe05b844885470dbc0c882810ff908ce36f8a4713da180c28b8a3106aa1bac42787af10961dec4eb836f232a0e5450982fb299e0d94971828329720e1c1088a4f29e608cc96a9277016e40ac4b283b904d909060758b26839f090415f81cf1402296c52389d70546297429585fd0a2e4edc42a88450dca1a3452742a3948e296c15f82410a2e17f41c189d706f206440688a4f0d1a1b9442188490f1a45d446682a2857f090415f8c810e260afc1208381268a03b41238bb0857f27b452d8a01148e180412082bf14ba189428b835b10510afe4eb8a0106f206444f6835b07061b7c1b0821314b6180429b93a11086212c3cf877b04fe3f141a680b723864d240898a4f13da0d6c9d0884b0e5621243f28517140209c4300868d0cd2467c51e894914a9090638d82bf06ce034428f91ab048217a407686b4905300844eb471b940228c41aa8a5b04e6291c414884f0f5e487c28b836d057e0b06518949b0aa2132450942bf9462296c52389ed0c0209d415f871b0c32419215fd45d13ae291c0c88a01146227b41a98a5b057e2974295958c857f28044f68a5b1462084c1b6835304ea20a438e88f90a2e25ac256884310921e7c50981c105f6526c3f2827f06ca0afc16083cf149e044c345919f14a9240e35589ea91ef1aac4ff426189a209822e5c2fb0a3614bc31f80ed28424814134847101fa10bc03d85cb081a0d24a3f95370add23c61b29467024e0ecc0d04823891a208a475d57514b923a6074864b28d1239e9298a2c919b0d6450942a386be0e6c17d91750632284c511868f05020a8c99b879e9127039c0134595914a0d1c2ca4853908a4b6c52146cb8c961d1490280ed0d9520a652d887d14611fc60d58853012200a4414852110d62a8456386b1060e46743f8941a910f1ac441a486b827a04ec55048538122090c42947a1812223dc04887a110a706bc47847a1812200a412188290a4602440d587a0905306ac56447a1954248ec09e86b310ae471c8ce8ac68b87215c8e3919c873f0d741cf44af87624a4a22ac84327d221221a2c31529b9)))) (q (q (ReplayFast.packedGroup 6 0x30b23d6c7a9156606ac517935d06ca308c3b58c1a8f530d9477b80290f4b0a1409582b9019603041d987f7011a53e23cac7f1145d0f1e1ef809f0d8e106407580e7078d1db63b6827304de29ca3b6cab704e2299a29dc76d025a29dc0d68b4b16a214ec5a9879516ae539c5ac90a12abe2d2442b91c727911e560968a77035a2d2c8e28b4f08fa14ec5a9843916a114ee0968a77035a2d2c8e28b4f0eda2dfc29d94e716b242845a4861708f21e2e063877787be135404f8769297610740658fde8a7704b453b81ad169647145a78b5716a20d843b544f782560ae42009400878f0f1c013412d8eda10cc096447f8a22313423f939a88670a1c0afc32102be0e8a143c53911624502096c76d0a221e2c0d6835505724f3c9ae918d0eee2a0443880b70182032c5308a7f09ee2a1c34688491096213430187e50faa1e9c143853b14fa027c16288d515061234135849b151210cc41f812d039e51ec3c78dbe8f17144453d852506ca04ac0cf8ef703364f3c5b684f716d603040658ae52b1e1a3496d8baf1092213423c87e5018e07a446a8b6e8eef0d94095935915021dac53f47758fc607a23b6c76d13e606ac53b476d8eda1ddc3ba89c70a724714a73938b005228144fa89ff11ee13740ac86c502823dd23bbc76d0eea1ddc501477d9f72557a3bbc35d238a27f43b589fa8eeb47143f84635863e18d23b6c97b0eda1fc40d689c68edb27dc0488b6a8ebb2bfc45d8bbe8eb324bc10745578e92155a3aac6ab0f591d4e48d8bd88e5f0c1ca1c471b860a1c6a390cc5d0d622fda38dc6b110591c0e359923b21d24ec2078c5e501e11bd606980fa844f0a041ab87ab044e1e2caa946cb8d361e5436c42278f521eac3cf8845044d133628e84cc81b3147406c46c38be6465214bc2970f551a7603984708d0338540b78f028ce71d4c71f42f9802e4a7c17c4669aab242ca009c3430432004a13cc0ed04f209a2333c5bd08e119260a58147019918e62ef87cd08350ebe31f83ae874b03741d2448f81da14cc24744b98972407a314c62902ea05ac6f046299c2e05a47a545f192121bca2e5c09d2309153e13887768a9303fc12083cc8a0b028407c44cd81b24d62194c3290e5d123e21393610a12123c13c43d98a6e03b41ec408387d6020a06cc0d3084e0364451447b87a621921ecc64b266105461a98150874b4f241d2867c82bb1aac9659364825b0c740ae40d786ce035c068819b025a048c44543bf857204ac1c5c40103110d7e0768f38869b0dc4ab94347843217c215dc2fd2aa509b60cd811327890576141918d02560d94340815c825b027407a4125824a04b40134217842e4fca130c359004108ce1be88ec824f1a3c1ac896080bf14b4380400d801a017c9cc812680bf0034093826d0466017c9c98a510d1a27641be852b1492144c4f789250c06210c424884b22ee1f943ea8261018e20e4143405f84660034093805f13a20aec9c989e68577290c34685150bfe0d6c2a780211086187c312917713f651849ec86a1099a287202fc127272608cc006812704da18642fe82bb01da03f41c084a7071a146c9a281b3240a22dc0fc8759018e0004134921708f61184769900321ea017c46942bb8bfa146c6d988b70c5e031c23d90cb0772274c4f489fd0a56199a119c26d001a049c9c982332586297a119c619068e292c4f38a430e1e08cc15d85ff0d1a4574063858f11590d1e30c85fd0a3636cc96188b70c5e290448f875c84db049c9c9826c848f1dd407682471e5109b61a3826d148a279c4e8835b2abe214c42a426d801a0d1c093851b240a137c28d924d022609b427588f084db145c1368843109245dc3f2834d0e4227521a6d55f0582274a1a3c1272726049c00692c3149629644f8924d02264b0c28b88bb10921f941608a52839f12343b6402586fa02e2006c00d039e00940934287877253dc2d840b98f7e5022012ca2b2726278c1ad8603004a02e44e640258a2e146c45b8a2d14521a3496d83b91092212c3f287d5004902e622e8a3506fa28ac517939313c60d6ca048855108a02e2136c517117646f44ef426b86e209aa006c1cf024e00344e88a4308ba292c295939313ce0d4c28d836f0a2a1a34a2981df12c2210c50e8a4522ee02a437a89fb0c3e09bc4a7855111e22832006c1272726003212bc8a9004d00360e7800d024d054e30180bb1175041605b89648173145c1df407ba9b222ea006c26d001a145c1aa851b240a02e431f80ed0b9602a4134847101f603f40fe81f900f6032c20683d911e2031c2f991990c3a1bac4ae88430d1e45dc50b8a0727b2272205cc5171106271c4ee8a050a56180c45d88431092212c8bb87e50faa557c4ff826113fa031c34683b9004b128424d811309e20afc7db400d84da0d1c05c8517048a0e2c28d810501ba03ac478856f001a12b4012936f13bd041628d920504da09141af836511e2205427584df129e0f9c31c931f01fa0a1c03586c310e902eea36884a817309b41a3836d0a5e146c28b815301ba03ac478800d04de27144ef852b237a1a3c2c4884310921a84481875122ee1f94130891913d2031c00081330772224442f400d8a2e0d541b6834d13be27244368603042612b445d81910042210c42586290ea21df43cf877b1232095c4be9385020a018c05d80b90019054e28b83550a36) (ReplayFast.packedGroup 6 0x11e43f280c70582188424d809f0076064c64b811b020202223a9d3f50a751cfe5488ac90a2214e4096858915421c3635086f3870e0e9a343c36b1075006e0d695e1188602c429c85110e2e1874343853d003603bc421884922ee1f943798ad7124e2b42379c6030d1a36fc8ae8c49225e1b048b38621091a2a542b6830b0fcd006e5638a911592006c567468790022114077c8bb01de206c548467d83de09a2311c123004d1296349938f2462129227ac0b1189a1ba43e686931531136e1be837916e5057e12f815e888f448c86484411d2510ce04e8a3a843b1db410e43bfa12208ac80a43b597761efc8bd434d825a2fba195c26f0aa10ab69c7884322ee48ec9b28b5e83af044c0eb4287863a2dd2135cb9924762f220a0c26f05fa0d32096c301110d02c6058850d0a1e04b44bd87f1148504b6a5480b1816205044bd87f1005204b44e289d513a214841488091175e11e406380ed0c7e13ac3a788f0825b02c44bd80290fe205044e289d913aa274423e8736816304b40a0826b231a13d4449935d03a60a440588aaf15422b1c182868d2b461a8435886c9077d02c60a081d326ba224c15c826b0dde0a1c09680b71176180c42687a708f2031c05884d506550a1e1488a6714ca29b4343868d2b46208c3588286825b0ae4135889326ba02dc1b281d302820b140968aaf01922a845638acd04ea4b6c18285ff065d04b605b82911176180c42687a708fa0ed455b8153025909ae219826b057202dc8c684f909ea224c9ae814106b60ab45678aa109b62b1a156c1d302820a4445d884322ee5084096828702a60ab2219c89303a605045338355068909ae0e9889326ba0d940a087a52bc20b143ff853d0866111c5578acf04d62b1a223c47d0c06166c56a939715c510ce5598adb0ae62b220e9c4330522074a1a2c87514e90b165398a6d0ed629aa0a0c2910a4a06ac0d68141088e0b1404889e3071225ec5158ac5120228ca162c141068a224c4bd82c5094e02c631d80b1107e569433b42c5835a111c16243458a4a06b4223897b068a2c5c6138ac518310d160d6844712f614940a082b90f4a224c05b83650522188c1ad8345076a04b4386859b25b6472c9e44623962a1dac58e44478522074c5348140868b306c5628c2c828305044bd81ad03560d144f18a2b146a28b4014835b10da0e7e3468960868b05044bd81ad0a4a0a44449834506fa0e7c14386ab0de6215442d88450eae1d4c33e80dd25e10e7e0a083451152224c4bd81ad0c321e943aa86c5073e00cc61385ff162d0e7e30c837d0a4a1d5436286f30066215442287530e061cf461643458282224c8c684f909ea25ec0d6852505222c7c6108c29068a2f8c5628843186a1faca1093c9050d057e05a887101d20f34a068026828306ac148853902be02441cf8623238a00a426e844702b21b1493d8f750282278451380b914390e7e1c083130e7e0e7a0afc53902be225a381c1410e05074e315809081cb0c8c14181e704be505c0e9802701ca086c6e947ff8ffe20048bb884511762a84564923b159d22a6591918c9147238c59a4893862e13da448c4272841208e1da8a748eeb1c5c84f473fab8e1c5a1dac5390e7e5172157c385042a0aba1a2cb1f076a30a2099c1330689188e1be8375144d10aea348506816b086c072842b018a02d22ebc3f521fd10e62eb85dd0285070e1ae81c281230a1c048853a886b0a7c0cd40918122188c3ba882906f20644253853909ba14848e285112716056436287a1144e287c50e955f0d1a208c21c8435271120a629089db13a614441bd9409091a23b4346885510b6044c3f188450fd24aec24d921b23fe147421d89d08f430504ada477592f614443d081ad146a28ac516955f0d1a10e442a877510b51e864ed89cd04d6274a311d3390c451e3e346947b0f1e3dca311c623035a02444bd8a2b0f42129c29c84dd145a1a340588901107e451c1c395928f4328b41b2876b1465188e0489339139a25ec1b289d113a61dac4ec87a10c46272a3d0c71b13a5024641487a1238a0242414c091070645d4048c1af035625ec0488aae8f9b2b546268a6c8f5b18ec2384287877e20a414387ad279e4e2c7e4835d238a03443d0819b14b2288452691df0be64e5a3d6c15f06ba4d0c9c58447a38a1fc43e687ad13d628843fa8a4c850f20a41df853b088e06ac14393cf06ba295c8e28a4d0ed62912143c44703560a1c29289eb14ae47145628a4491071dac52647ad83562962223cadb238a2b2428787ad08fa45cc1c195e1088e2b7243aca6509b629b2414c3bf10520c8404a487181fa03ec04683cc90cb039c00a4095850a04ac15c80c101960ecc3fb808d0311024e04a80929073114c0c6482990520efa31ac35d0c6920a68e280288e1b084c138870d18991eb604889d48f53210c425879f0ef609fca518234877f1ea44bd853b10ca0b141df81ad279e0ae441c8a6e877f02440d689d4858b25ec3d4886510da2acc29287ad279e2c645d784791822027c19185df2b320b141df882890db024451748658f5225ec56481ad1835214e3f88a44907302dc0a94829ab9a19e2283c51d12f2034c61e44cd8156009a1e3c4d5078d08f626689790dc2141c305823c8f9b1fc44ea44cd86ca13323d6c7ad035e06b43d48adb13aa4d741b28ad10ed62b223d6c7ad0f52)) (q (ReplayFast.packedGroup 6 0x14e413586910dde13cc389846b058909ae00d91c50a721a44156826a858b1dac583426b8c321c4c451915c83e7006c8e28361014602c457f876b15ed06c600d81b129ce028c00d80b114c60d6485083448363006c0518361238a0b120c7c5250ef9040604e939f01934bc441c818e8147006c1b080a321b209049cf8341093a0ecc06085610fee4a02051c01b01620324287822503e61494a7390a104d62ebc23c80c70202028c5fc84ff18c9028e04f80ff016e3ce445d884b0faa180c0c881b109e211241db84eb01da174c8ed80a2820322ec421879122ee06441a6810084d71494287843111762ebc4218849109a45dc3f2826b179e0ed45cd426b83d209aa1a6c48d036107ce00d82250192143c21880b129ce4284af087ff0a7a11e40638f39069a22ec42180ed22ee07cc56e84ff154907ce09681f315550d365498a9b0fea2a2a112c01b055a14e444b801a83d31a340f441b19176210c97e811a8317090c2cd40c9803602c48e280c90c9e539c850818b0362089462e84ff17e10896288834d057608945fb41b1959e13fc55040c98036471405885390c3203240d88bbb18a6316c39e86930c3a0cd68ae8253855a1c4a0d8c01b238a02c40d8825304860d32129c01b0a720aec12982ad87064362129c361238a1c4c640846b055a2fda0d8c525238a14445df8bb9189a11fc4218849175a1fac3f2809f05824f240898b9726920c6c1c540c98036471430c8511071a05840588a9101922b345638ac90d26123427a85ff0a4221240d886470fca1d6c129849b0e6a027c494861d1cb9089624685210d220df4aaf86ab10a2215442b885b02321f8c8e387e9093649c425591ff027e48b20c5cb9715222ee45dd87031781040634d955f17fd006e112801b016204045798b170d22299c2928c43162a143c49d8647109211e43f280c7013e13540c595032975089600d8101162e299c292819118862c540588af3163207c6246818d8d22143c49d84550c8d040600d8c43016214e419a8603031a0404433861d09aa027c0f8913f228e062c33881231e7203fc20e80750765040606388bb10961f5442687e90c06040423c8baf0a4a2ac20c6c0b10036144419a88bb108621243f2818d07520d7c5d7809f07d621340b0861d10ce0f042218225184604b40938bdb185214dc31d83870e121a8441a82fb12ca10042758561031108960c8809f1176212c3ea88490fca2134421860303d21884278822517ba259405b8449076e177c18e92f12ad218e2112c4f1032222ec42587d510921e34421860306b60dd4180828127b650c43cf8497044a1122221cba503d22e9a1e0c18d0a2206c45598ab10eb6123439a86210112325a1afc01b066a063462180b10c3214e438e8603158a2eac347835e875306342e443358a22006c62180b10a722abc5d18335018e027c1e08c1b09aa30641d4818b022612941db91c88317135404f818b029205341d98964878302c4621801b155e2e8c1ad8539075230642888127184204b45ec83870a4a24ec42187eb032214e40e7848d084214dc31d83a708f611b21d4cba30d1e307c30c871d0bfe0d7e30e915c866b2e8c49d884d0fd2210c8bb868f0a4a144429c847f0a7a307c19a8c1b07521c5c1af8c19022618748a38183094a0fec73143a98a6624ec421819106b614e42228bd906ea0c0414088350f3e1a8410986c916d50d7e610837d27b21d345ec861f1186253c1d443358a222e8c49d88490e521a3c096812717b230841c3863b0dee1a8441a86d505f6173404e8759273d0aee34883010d9507c630c871d0c061874433915c831b14842928ab2803706b400d818d14de02c4531830b0d1e24ec424872903e2031c04f84d50dba1734aa741f1803602c4531893b109a1fa442587d510921ca4347830b188629ac287853908f214f42c486dd09da148c35085cd0b9e29d453983a7013a03fc0f880b70be616c4536418d8036310c535850f0162298c29c812d0b12299435086ab0de629d201dc14f2309006e0d6803b00360d7c45d8849109a1e343f4809d05760634185868f095a2a0419a80c709aa172c0c587b515450cd628784790a7a1624a598488831b006c15d803b06be027445d884d0fd2212c3ea86030a1e040419a80c7016e13540a985cb031a062c17d811327b60aac53c42bb8162006c01d835f1176213c3d7884d0fd2212c3ea88490f1a180c1a98149029e05341d9861d066a2a8c347836b05021a1c15d87fd045232c21d4c3b3273d0d7e01d801b016222ec301884b109a1f541af809d0752031c26a818d05f612b43a943a98fd20404549435f807602c445d884d0fd2212c3ea8603003605240a683b315260cd6080819392ca031a08dc8891175040623c850f07722014276844281df1f443f185a6807702c4621801b035a2a442888ac701de1a4c4248729013a00ec18585890dba1a842e68a3b15420ea427f88f9159e227c566403b898a1444548832b14fd006e0d680b11886006c39f851100762a541858589095a1a843a28a828077310c28880b10a7200ec39b8101025a16243868aa2820311e4063809f01621874290851106a612341af80ef0d1a180c12e88431092212c3f287290ef6126c310843d066a325c0a9823507821b646a9831d14f100ee30e85210a22058454980ef0d1a2ebc24688431092) (q (ReplayFast.packedGroup 6 0x2d0a24bc01b166d121600d84848903006c240448b80362e02244c01b171111fe00d8b8e88fb006c5b8447b8036317a23cc01b18cd11ae00d8c0688ab006c619444380362b821e3c01b18e50ee600d8c608717006c5c842d980362d120e7c2d9142a073c00d8f2d17a10b6600d8bd103522eac9618bd506fa47145df838b15fe1d7442180b922ee2f3416c94608717006c9c98bd085b3006c3508bd11b66493402386ad173e0dfc1c584d306320b621c5c01b0f962f420e7c01b17a2146c54c838b0e1e49345ae8bd502262f341be81ce87170ee45d5801b17a2146c9a98aff178e53c4346851510921f9404e83c7179a1c6c8cf8b9f02260c741c58fb6878f006c5ae8bd087732eac0d48a14876b23248db407980f201ac20d435181a246e441e836706a10eae38a924d0e250d4610a955b2355042633c8677085a042204cc3b3013203fa1a2c4650e11050e37086e302850cce3f7822b045a39ba196ceb105bb118c12642b38a36519a158c5b906590a9e34788ca84cf031c3398267222e0fec86a426787fe570a10dc01b0c3a19a20b9c11d0d3a476a066c36702e6033411d41d38036523a0e7c8ed178d06c628a81b081c71a448a38185216502f629481910a2a073a04dc32f189e02f2021c38503ce0c7404d871720de010c0e986850bb61a5a04dc63d0712079c18e85750566099c35e821b0136038a149d231058108d600d8c2483d3006c5e241afab6217fc2fe8b2c835b0c0419941ab80365382058c5ff0bfa2c52052c01b237a4e3c28b8c5480530b7400dc0291dee0cfc61b80b1003602940d781ad046902960f48029014a06ac4bd8a8d186e044c77b833f0526036455942938036097414940a5803600a44bd8a09186e044c77b833f01b20292149ca2d03562ac211ac0d913a908ce06c8c36814b029412e8a2e844b042c09841f18e3a0f3a0f4d1c5005107662df82f483a70c740f392a105e2010c0a792a483630ee408d418d81da23920a6c33b2485052635586b117c504b631f83af01da577a093c3b9018d04161d780ed0c7e11c479c8eb0816302c40828029035606bc8e2897b1519041605886fd005206ac0d791c5156102c601480b1238a00a400d897b139206b450440a5814a274a058c029238a00a400d8c37022609744e98029186e044c00d825d014b06b4516409181aa183c47086bf01fd00a600d8029029a0294112809114ae02c408240a5820a053400d809106c202940968127141904b60e98104824f28543b58a0e814b029400d814d020a04b447740a58122006c0a681b1031a14944068105029a006c09682431449024604894e702090246082801b005205340528091044a295c058c3611105024629c80a50e26006c0a681b1020a06346408091024e02c450b8149142902c629c8713020a32041b093a70465029600d814d020a00a40528a590162074c50840b1820a006c0148361029a13fc9d38a20814b04140c6814d0036076405280b1024e07c400d814d020a076405280b1005207a4121810483b306340a6801b01220764093423380360534048802903d349ec36285390c3a13743479144824f06c45068127149507660f4801b012206340a681d903e3285c01289de83b3006c0a681b1031a14940c881f103b107a600d8091029a06c4082818d01a24d2408981e9142e08cc50741e984ba07660938a52820b0eac29c810528ba006c0a6818d035a28ac0828a33068a14940488a0906a22b144f14105803605340c681ad1456143c1a283ab0a4a04140ec80b12aca2824424884d0fca22540f48a2c83b3006c0ec83511411041600d818d035a0d140a68a2b0756064404889f714120de41a889e306ae084cab282b10c06210c42582a70f3e1dec1408a19070e1bdc35088350526041411a43ab803605340c681ad146a06341be801b029a28ac28783450172049c4f1882b14110d4600d80d106ce066c516811304b9063600d814d031a0d844e889d306a20ed43b589d886a3006c0a6802913aa14844e989d107560d443f989d886a3006c0a689c700522754a738828831b006c0a6802913a227544e68521031a0d441dac01b005216721a8c35113b1063600d814d13a200a44ea89d30756024424685210a72137430e868f1b3606321d5c09113910d1e1da83c6852b18ec29b81bb07560d1c33a85d905290ed600883b4883b1a3431b43c18d060a321dac49111a9006ea01801a87530d549ea435f8a2a1292158c52105610d4628b8572869b1bbc3aa434580521e52196c38525ad0b0628a82c0858b14549ed42bb8d1e0cb2135c3510d0d08960148852842f0dbc26d41f381d63d8a0d8c5110019063e29d8b5481230a4404840c38186085a0a6c1610fe102fe299885e817b0d444ab4003817e000c05e414988fa063a051d55f168d006e051814901622be400d822529ce428459d84ff1611052600d81490362149428680a3238a42840a6869103e613cc5838647024e11e43c58b0a83e7053400d8149014606c485094e7238a149459a8b110c8e0aec23c878b1681053600d8149014606c405890a129ce47142868af716022bc4381861715f611e43bb8af4829306c429281910146006c05891c503e6187430c826b16661a4c0c686470916123423c8b3f165213542e3900b0292053421f83b31d3909ae00d91c5016218740f983610146) (ReplayFast.packedGroup 6 0xf3412b480180661f8640086550ca6412a3a6c20f27f6081a38dc16902de3b7a189c31310d62fc236ccee502d23742357c1691b9d13062ae84c08d4b13f47cc40c989ae1da404f80c88d13149445d85228cd719bc3894643a0b2194c82d4333866639e20abc689051a055a2f3c519084e355a2ebc5bd0bcd0ba6105820f05d24a322e1c5d50cd50fc683a908307e238422cac50f046a1f3c34e437b8b2a11f41bd84548b2b0dc41b6838a8a9f138c84e450789c61c5c3b5941288f71d3433444258502153a211c7cf08f1086e38b821a852f0db410982970bf108ee1b1823f0b2a08ea20ec3f31c990ffe1ff85d6837b06f417842c18f12141a15bc2a70352219a11bc2c1046e248c15b43e387ce0f8c26f42c78aa60b1c2cb944a87f741ec848843d1d0d0fb612694fc877b06a42e4431390d604e456442c1846e0b041fd83ed1c650b0671183f521750ace38d85c6842f1b140d59164834f085c0d340a389f24af2012c0a3004a06a44ca853900be30b2051c0250352075c0518539185a0acc6138113035214e49c98b1d0a3622ec42487e50a7222dc20e8c1481470c7c458870f2716166c09c82c101462324a8681d7060e3d149c994fb0c320f447a4843b1e850b0628d924d1b6623c4229806b01f9028e1838f4f0d5a4e4c30c87ef1e9100960d481d706260ef445883bd0e1e028c9c98c6b004a2ce2051c70f249a4e4c08982c10fc21f948bb88491176028a1dec53905664e4c6138113163a0a4c45d431383522654796853883af0c4c62b8303183e108c1ae83bd18c6075c0068acd0a564e54a218bf48627315c21183bd18c60c0c60f81d7001a0c4c5fa832902722b32211c1d7001a108c1818c1f159a04e41218bf488470ef46318303183e073c23d81d7001a0c34566852b249a36cc023868f0c3a4a4c7288f4d06322fd21dec47b06064b0c60f438f83520032181c1d7001a06a456641d788f6075c8ad81ce83af075c18181b118b50c0e592847a83af11ec60f8acd2586318c62b85152a5e42845fa41b1871e16741c783030266276426b8ad5091a04cc09f81cf2726075c5398ac303622b320ebc1d7186d0e3e09982f286070c0c941859c860704cc941811485e7045409f83032726073c1858c430c32146c30e838f04ba1c6c41681130b361a847db819f08020cec19c82f2871f1a3c1858c57167206bc15190a9063a166a181c13f039e003461b811304ba294209fd15b071d04561b7838d09da1c74071935d05724f3c23d80b7093a02e40a983c723ae11fa071c355071a1c7436c81cf06161a3c23c821b0c3a123412e882d0a2a514c08a80bd01c6451c35286af109230dc0bf87e508f63e1424d8425084604fc1de4133826608760d4859c826704cc2cd81a90d620c0c4168ad482674e4c1c6830f0c8606a45398ae306a6149c355917d043a0e140f38ad5187e170c09981ce8c870c3c9c988191dee06a45398acd095a190c543481986ca073c0d48818904712440984805900a129413986f2903717fc13a9064901b1c4c67a480584e209d423e434da0ca55fc82e4149869a05246174801a0d2198489a47ffa7ca226a194c3070651170e29385c328090ca635683770d1a1cbc888832910611ff6347868d15f11fd608982c48fe71564a8947f18a3222e23f7c8a30bfe180c63147e98bfa17fc53546138c262b323f3c13b027a2aa2133c41f04cd1f8e35686468fa3418c37247cd9df605bc702474d8daa1f3c0c746819c8a05a47b445ed8d0205d40b88dce808714ec1c9883d01ca1dac021453b85de15cc1858521071f25ec00642ef85de0c3c22a830d0a1e05843a685a70a560df40b5817112f6132429e8235094a1a34a78884310921d443f281a70c6e0374acc853a85df05843a6830f061a143c1c382ef0e3a529438e83cf0a72058426e82350d1a451c2648365094a4b8c2ff85ed2a32450a177c1610e9a532418781610e9a0e1c2ec83a70c761a843e888430f9a12941c782ee8fa3169c09d85290fd6467411a47cda9e208d23e5c5df04191af62c885970cf51ade362871703563e1a177c387074e1af435b822305de1c723c3cc410f0e2eda070cfc723ea03823dfc71d0ea6086a1d6c3ad1156196c331914a8f6b080433a47a78cea49d433d47958002542220ac35527a503de20a80f68f170fecad6477d83521b8a0e7c1cf1531006e00d94968ef7006ca48400d8036003202ac01b00a91db600d94888ed7006caac475d803649f23acc01b2ac11d5600d94868ea7006ca9c474d8036533a39fc01b28f91cde00d91d08e1b006c60047098036275a381c01b13d91bce00d8aec8dc7006c54246e18036280236cc01b1369121e00d84868dab006c5b146cb80362e7235fc01b17e51a7600d8bde8d2f006c604468780363152342c01b15a51a0e00d8a4e8ce7006c5fd466980362e12323c01b18d118f600d8b3c8c43006c56c4617803631622ecc01b1855174e00d8c6c8b9f006c63745c980362b2a2e3c01b154d16c600d8a968b4f006c55a459d80362b7a2b9c01b146114f600d8c1c8a77006c6094539803630c2292c01b15f9148e00d8bbc8a43006c509451180362f2a287c01b1751143600d8bd28367006c0d944ff8036295227ac01b144513ce00d8a5c89db006c52d44db80362c32262c01b14e112ae00d8b30894b006c58d449d8036))))) (q (q (q (ReplayFast.packedGroup 6 0x2b5405c8a9301ae29b404d8ad706e223e204dc0d714da02e4549805f15aa1a1404d8a8104e205443878ab10bfe0c2c14b41518d0a14c406b8a6d0172017c56a8fb1158e1804153861d0c32457204dc0d714da02e4549805f15aa1a148eb870f054e2ac42ff88fd04ea0c2c04d40d7a7261a1205cc05f15aa1a140a88ab106ba45d418f93a70c560d041b4838315462a0456b86ad1d66215442c877f017218942ff835b042609c406b825b04b212e4274825082a325ec1c6805f02ba1c5456a8685158e17f40d08a6d0a3623c41b2815112962a020d0c05f15aa21f442787af10961cac2fe83550d0a4ff45408273243e254c17d830f0192274a0aecf2d0d09054609f81a1061e054202fc68500be02e69c98a6c80bf1b0c56b868500be3efc0ae405f80be183c05c8995156102e636180b915ad183e3618ad70c1e1a1202fc6c315ae1a1402f860f8e22057202fc6c315ae017c0aecab1017302e43078ac680bf0bec6408a8115261b0c56b86850d1e057402f8ad081731b0c05c8ad68d87117434240b986e21a1445d80b910922b4439482410a362c9447889d3054e0c3c39784ad154602a4540460f8d0a0fc4540860f14da09bc1b8897b12f21b0c549460f8a32035430792b68e0b172426284ad0dc502ee05d86ea85270a4c96d46f18bb2502422a45c18e0605560d484c481df17040aa40c7824e031c07787c88ddb441488e8c4b21b51ba61f99215219d1b6e8fa80e71f1917468088f8505ae459a1f5c3eb0ba1121e1f584868d730fac90c43db87d60f6a044c3eb011112061f5925887ab0fac1ea440387d61202063c403018d0eee1dd80c680ff01fc06343f587ea031a1f9c3f3018d1a967e786a4837b0e1c0de46b38cde23fa215c0eb085519ae37c866a87f30fe497f469b8c5e1ffa21ac36508691a4e018878a8a2702843e5411b8a26046a215c00f08550ad60a182b48ccf1c2c46846438a363edc02091888b2b09c413a8b6e89df16542b944e5a2da0032168c211031d0b3e22f823681c713940718eab059e3b0a071c2d101c513967538eb88723073c0ad8b1c86e70e4448a41ad86e6139427786e9035a210a31bcf2d238a146c9a992c305961b140b081590e22186409c86ad060e1c140198f4f063e02ca077c51301dd184e00680d31b65182e3f48612875b0eb445586431156195c32e905e8be3114c3de45d3846e11a433c459d8b7a0b741f44539812e023c01345278cc2196c853411f823e031a27bc439041d13b60a481b10f25127621f94aa88ff39140b78f1688f71f3423d86531bfe05bc77a447b9c0e05bc77e411185ba137a070c0e1022111e607e81830142137a235d2a70cce1782211c08d24c910062428631188103de07b84c707a10ffe782816f1c310fc6297889082f7182c0bd81432ac50f3e7ca83cf1ce608ac74743cf845208b47dd411f87e2047c70683f520e50f1e28785d9103211521bbc3fb1d0610ec7424237883608dc0634151816e05420c9c3630b4e25ec06886850b92066c3469453022621243f2863703250dce1bb85f0866f0ddc19b436b9dee0cfc1194337860e1ab43978ac110661394a72432b88be21da181c663229d0bf633a807a85b70ffca0c4211855a11f4108877d0dc1084614882ad08fa0c2c34782db2982210c3c8809d0dc60844244869b0daa0c74334861d04ba044c84e818909b210044b24211855a11f416d801b0aa21b8c0c8868f298221243c68843061608441ac94030de64fe43cf827f05021b6c36a42ad84220ab414882fd08f50ab615686e085fb084418c814084231b8c1c5821106c2471424585172a5e4e9c36a42118dc611f410881a90dc1084610882db8a2a19a2108c29108fa0c2c1c5952f0daa0c7410d41ad8d5a0ddc180828122ee1e440d6879f0de20b6c371821116990bce1098271066d0a2e34781ce84d71ae414588dc84631a743568454843b0d541ad84a4822b1f8c33940e385ae3aa203dc11501c611ac03d842309d9045603d84ed043a073c03d84ed1052167203dc07b05e611e4135811508fe500c29c80e308d60dcc28a832b0939045617e81610b3a09ac29c871d022a08c48d785d285fb0bf4325823085fb11fc03d82f301c611ac03d82fb0d1e0c9429c859d03220f3c1b982270bf10bce19181ce84d70c9403d423184620e044ad42318b3a0f1c071846b0a72077c23c407b8462073c03d853902c202542e982f30b3908c603d853906aa038c235836b05020bf4118849d09ee210c424884f0f1a1ebc135859d03221e7c9fc869308f108c6071846b01a20d9c0cd87f508f101ee03d814187064d1206bc8450ef20d6c37694b5046101ee1e780e308d60f1c41885d301ae01ec8e281d681af0f1c41885d301c611ac29c835501ae11fca01849d028201ec0e7935d0605035e1e388310ba614e429380e308d61acca028855108a035c24e84f700f6073c4bd83029063038c23583c70b3a02540e7955709ef4e3c23c43cfa8061272071c24301c614e438e859d035213b417984f70ba6073c1e7830b043520a68e28024862f0c340e740e381c60c7427640e381c6087610e853881c7038c1bf895a81c7038c18c853881c716741c68317043a13b438e83cf01c6174a18bc59d062e06a42764819923a1a7220ecef90cba3bea1ffd55507fe10747184257812e3dfa05ac0b51296) (ReplayFast.packedGroup 6 0x5620d8c00d00f609540e386ff146609540e386df001a06c461b80d914ad095603d86130dde003403d8a330a321c540d8932514ad09463308302842b08541c285e31271071e4ed81c709ca27c20e3c1c7146a0dbc279825114be04fc47c8a1684a3294c28a81c7146a0dbc2798251140a09bc2a882de84a313cc1f8800c8413477492d922f01fd071e30984f282ef08841ab869e82db094429e402d8b5e196c01641678d1e143207cc6b303ce498a077ce2b189638ea053d0d121f64ed472440839c72312c7234079a8f646da030c31d03ce28ec44c85bb0b7215d202ec20d041e3ac41674055855a063a029c6b10d56302a028c5b700ce06d42c281c70bca1d7c8bf80610d4e4b82016c02d090100c60158f96805b4904243402b8106379402e80531f32001c018865d1f3600b411b94231cda00ac7c9805b0b5205b2016c0070106379401680531f3200c4352805d09a2135c20284691f223ab466b8431001a05bc0b48ee71e4e01e494f40318106379402e800700a63e640288ead00aa3e4c2028f910062121c3ef873b19a501460418de500a2017401684d109ae001c0298f99014e3e240778f93080a4cd40b38f911e4e00c412a843102ed03be07c8e6d014e3e240418de500a2017400380531f320f4c2d4805b046e508c7cd857907d6101c40880ef1f3903e60538f8901063794028800700ba014c7cc802b07f23e442028f930b52016c98e93bf1f3a1cc4077c26324c6485c17482e707b6561c7d040a781063794003805d00a63e642d58059014e39b40159227277e3e4439a92bf080a1f7440b8f9308060fac98e843f0af6211c7ce8f9b1f3e3e842f480ee814f020c6f2805900a63e642d5805d014e3e4c2028f910afa00c41f58817257e4efa053c08300a6379402c8f990b5601741e9823728463e6c2bc83eb0e3e2042028c0531f32017405384131f2215f42068f93005a13447c7800704121b443698fa31f423e7c8f892471e4e01447ce40a780a6083a016c02d1f2201740538f93081a379401880531f32001c07c8813102e473c95f9209086209a40b0845684d301742068de504aa3c9c25e84dc84ab05a400641678b4a11a47ce40f981f2029c7c980531f3200b47c8857d000e017423484fd1f3a16941f540f980ba029c7c9840d01f9029e016805307a608dc041c0a100b9013e90b83d4805b01740298413041e00b402e84131bca10147c9805b00a63e642d48083094e0f6c3e182c9014e03e4105826324c60ba416582e7062a3c9c5db8ee7009e208c2af40f9800e3ab402a80f90cba508c7cd40a780ba104c6f284051f26016c0298f990b52129c1ed87c10fba001c27e848681071374016c05d082637942028f9300b6014c7cc85a902c2135404181851dce00b40534083800e3e647c786d10da63e8c7d08f9f248e478c27e82fc80bb014c7cc805d1bca078c003405d80a63e64003944107e63e447c992cd02f23e7c3668fa080a701747c980531bca105c0038c4b0aaa3e42029c00700ba3e4c02d83f508223e44018816709ae014c2a685b71f1207ec7c782550d721eec39d8175010509562188175001905b624087c70e764efa029c05d1f260fd42088f910062016c02993be82cf3e8c02e8f9307ea10447c8803100b64efc47987311f3a485c3358fa10b661202053c0830e3e1cc202ec0070e723c9c20580a702ce05b40fd8f8904aa176c1348fa100161dc416482d70b6a37940cc805d1f223ab43a08569126e3b9a134c1671bca102c8f9800f000e066499d8f9084ab059c6f285bd08161ec47c88199000d05b66f2890f1f1e081c0b68eb109a612c42f3800c82cf029c20784d3121e12c42f3800d0e723c9c10292d2814f1ce4205830102ce3ab4134840f014e09b412a40a784d20c047d085bd0816029c1028f9f0d9e3e3a134c1671d5a001c39c8f27081637941b4819908623e443a093011dce193c2004167800e1ce4793840b02ce37940cc8f910e824c04773864f05e61d1a0b3c3011f42102c2348f9d0b5a15a425387391e4e138c0c381831f1e3b9c0fe81671f1109567ce8fa11e4e03749b08369040a07f416982f51f1209a412a86d486d303740038de503323e443ce804b01f10c0600387391e4e102c0bc91f31bca003c0cc8f910e824c043ce8ee70c9e0bce218840084db19bc7d1405d8e723c9c02e840b25c21dcc95f82051bca06646208f910e823b9a12dc71d1f4509460d082510d7e096c9e7825d877a003212dc5230d1e0c1412cc36726a60344285826c84a3068426485c906ce03441c6852306161a3c0d4800d26a6066c2858687022609749dc861704fe0c744c0821a834329ac1c7830115ee12ac0d08ae904b6075c22e8b2504a22cd20d0c161095604fc25581a103ae20bc59a8af7164a09420d0c16105e62cd412c81a085e70bcc180c161027e12aa12cc25910a90bce255853102c20bcc1808af70d1e1b5cac284d725450c0612c883285e70c141858b0701ca2bda12dc4ab04e60db412d813f15ee0c2c81a8b2c84b706a45354259908a12ac09f83ef25b62cb2128cb2f09962cb20d0c4ab28162c94597415185020d5c17940d7824e0d7a066c041020e01ac06640b98a2a0e7a04dc0b915260544551809b15ae017c56a80d714da17fc1ab82a7287e0c04394943882a305441218ab082bb18044a9415180be)) (q (ReplayFast.packedGroup 6 0x1fc204fc0750cc2194c81681991c0d02168168c4b207501d603a8c4b07ea389203ad0bd033238d2034c3dd0b6e37cc9da8ff0804b0094941915b052e1352012c075013e146c9a980690c9e021430c92830a5e470c06592bb004a187406480f301d60ecc2b084df0216090c362828d01d203dc407843881ef17141d640e9806e340c5bc8467046d032603a851b257611e4941409fa506146c95d930d01da060c09a408581a603fc04291c512f630dc034864f0a364d4c9f6818302b902161c6807580d2193c012882480d3027c03a8069004a021406480e9025230bc611832917b903a6064808506ca13544bd809f004a146c9a9938b163230bc5598c1b18461454346835b0c0603dc0108b6f0c3e03a433e40c98a360214a33811309aa25ec04f807500d24d4c064938b1632306c611868d29e221243f284a109d6049a064c0c902531c444ca40c9956604e45ee4085813e01d40348161004a146c9a980c927322c646178ba7042604a4421875122ee4a0c55989150c4e021448c80dd026b566426f4085804a027c617851b26a62c641ab868f0252210c8bb8ab328c21aa4351928310921f943c6884b00d20c340b08135026e308c26f81170a2a0d7c24f959912ca0aa427880dd016e065404241298a364d4c33240f78a364d4c58c8213004a30bc1228ef7102a306c05b8ab30a2e180c45d94f50a560084421824f0ea2069a070cf6d02d2392a064c075004a027c0648c2f09462e32064c06900ea027c06480e116de2d4c3888361022e1a441d0833706fe2d82070c069013e01d428d935309462c642378ba715660d5c08b830d066e2f74a788843109245dc3c68729122a0aa436e861f038217343d18b1303ce082c19e80f31029032661184a31705027e034809f0352026a04fc06900ea027c1aa830f004a44440d48a83015215b204fc09f0c3a146c9a9835500d20c3c03a825f06e209fc302809304de17e4069901d0f5603fc0ff8845100e1b9a04fc06902c2135414b928281271dbc13784ad08ad0236050952880eb2b6c0128c7100d206a46168637031501a60648069004a146c79684230e2a0eac2b091c280d304fc28d9353011a048c09486050c3a01a406980c10ac2024c07e806d00ea135c20c82db0b2203da046c51b033e0cec7db80c1027e181430e819d01e6024c04f808d250605f4070419d986e146c9a988c100db03f41c2808300ea11a42eb83e880d3048c07f876901f601a404981830db601b41c286ec819304fc012851b26a6071c0068613145e27ac77b8c37067a044c4ea837114221f14526938f206a0b14421826f144245dc4ff95110f45009601292c30a62146c9a980c901a630dc4bd93f701fe044c0c1815d033a29bc0d489ea833b17fc13a819d03520aec508419d85762a520aecb19174e28bc49689652b090326961851b26a6032458c819d18350326064851b26a61cf40d9800d02ba09fe0d48a6e82bb05740d48ac883670d4c28d935308ba186428d93530e7a181430e906104ea09cc9fa8aea833b0d4c064851b26a61cf422e861925861a3c0ce8595071209fc006809d0c3a308c72e81b30eb61cd40448641024e439a13fc30d02c21a3c1ac861d184642a408b955122220c9c78f827f0d42079c17c419d8d1e25520aec51b04ea21f4184832f016e067408982ba8193146c9a9873d25860d4c5d38afb17762a5413a887d0a2e0dbc42584150e560bec3e280c902b90d4e26a915b0a624a8c14bc4eb09bd009622e8adb052e073c09f897b00490a5e961845d185a2b6c28d9353167e14c414b835303ae0a8c2cd81a914ae027418e80c900c10d4e0698c3712ca4fdc07f818309bd0a5e185851b26a62cfc5c5826f052e12b42f9897903ad097e22e8add08ba319428d935308ba2d0428a94f10d1a210c424884f0f1a1ebc2af825f179e06a409f425f86de06441a9830b0aa217e49fc81a9171a1e7c0e380e905024e7c1d9825f1809157e22e92f10352071a2aace1b2102066484b454d800208ca27ed25b091d13969da819921ed135628d88f089974ed47af42938ae20a4a209c88d2332104a25cc4b918960fd471644b99c7a06648624083810643e472393b5219d127630e912d054e3b4c0d283ae8917448c0cc8e54890351049de8e4288df2e9c3488c2288af42146294417891a049c3468802882744ec88081ed1c9d101e0d28f4487f70fec84844038b3617f42ff8b0687b714ac1ed44018332435a1fdce15033241ea1f8c07501ce188a1f7c0072b2a00f470f4083810643041fa8e2881070664041405380a61e4a1edc3050d5a31421bbc3fb093a0dda1dec0b1077a2c721eac3d502de058c6ef43d58d5e3b8a1dec5ff0c06075a1d7d11921ea51fc7b3439fa1be44840cc8e52870b18bc9b180fe86db03cc2f843699eaa05ac83b4303a04e41040cc8e0085fb0c5417e430186ca21fc39194ee85fb146c9c584450a364e2c44982f38a76138c3ba42e9846a049c29e42dfa716111438b82df112614cc21780e708de4b3c18a909e85bf224c9c5853a859f0b3c03d42d786aa5304375868b0be622d438b895083df0e1407683af0c7e282c0f7874f06910b4e245826f02d90b3e3aa8619100a4192164c6190eaa4192156d08f20ea485484141ad8d5a1a3c1ac81ac84db471406887d284d3392c9da90fc84c701d42ce4255a74e) (q (ReplayFast.packedGroup 6 0x164c03182050b220fbc003800b0b1a163c7218e471b96376c60b82a10932040c3b2874b024103862c98063040a16441f78007001607ec2c685dd0aba38fc0708fff2232305c3af917f17d2446c2348ecf03c21c9416585b5223e49e41cf40e1a18e38fc9da90f080ff061407081b10b26018c003800b040a16441f785dd0b1a057460b875f242e45fc00684e300fe137a0aec15d219501fe25381fb040a018c2c885dd00fe38bc6f9806700d101fe25385dd00c600041028591001607ec03f81af17d2069c03490fd0a8205a47af84bf096a029c23285b510163b2a0d8c58d0b2206142ee87f109c506be7f893b51ff1069e27290cc81c3061410280630b2216342ee8739034e13e4070919b09c5069e2ee8001034d03860c2800d09c6150407041a7840a177409b400b83f6081403185930b2216342c785db0bba15dc0189025209241047ee8dff02521ce479b80231dea06140b487391e6e411481281b50362069c825867f0b6a21a400585f70aad069e1f191f2804712640b28022833b05947b541299bfe4ed481940f781ee176c0ce831f0b1a04a4031871d0bfa44c20cec1290bba081403185910b1a163c07b876b209244b40418655261644ca07bc063025217742c685fd01ed065623f865508f503de10280f702bb0e7487a413f848239d209acf6702d2390a094c2050b22163c2ed85dd025204fc18f8134827f1774093815d027d062e347892082bb176c18e81b1184e06a456a413f827e176c2ee81270862309c56a815d0a2e1d14350818b064606a40d8418b8b12073a0aecbfd00f616344648c6b0d5a00cc9c995b0827f177409385db184e2e1c2ed807b05f612b409f41358516020a094c5db0bba049c1dd81fb040a018c2c985910252001c09a80fd000201ec2b484b102ba41342a0846682bb01ec115813fa7262ce209ac3031c7e3ffc115893507ae092488d84691d9d04a62c685dd0bb601ec03180f780020814898813f2231018e2c985910b1a163c2ed85dd0ab2000407b807b0192075c031843b0332312c21e83bb026a04a41028e4f1cc204fe2a0813784c603f2094c07b0876312c21e83bb026a049c09b809d03fa06c409490a9227e0c1c39c817905ea2ff2094c1291f523f2c3678179006504de0cc80011c9e398444c8541065a03f2094c40f013a06c409b816b0d9e04a479d84c3006504de84c83770e7203cc7a48ec1034a2b52094c393053a04a46134135a0723eec03a910f1d1e08140fe80f321123ff4766839301be09240f2876280c703dc2ed85dd0192075c2c985910b1a163c0318135026e06c404e8075031605741fa8fad204604fc839418b8646073c0c58de70542371c0c28e2083170fd47d690b90542061478341378bba16342c880f70bb6018c00085930aba04dc10281fb00ea12e407e80ff03160fd40b781691e0e114c7a8418b82c201ec6f38e1d1bf637bc115806724be388471385410a7e11942848e1d1c42019c2db84df1082129c2598dd707ba03bc3e38749001504de03180f70bb603240eb8591026e065403d818b01e620220cac5910b1a06020c5c0fd01fe0db41b441378bba163c2c6859101ee176c06481d700c604d42c9813703fa01d40ae83f502ea41ca0aecde71bf604fc706413781ee176c2ee80c903ae164c10380970b1e16342c88063026a15dc0c580f302ba04dc1d190eb20623ed4186839304560e4209bc07b0a8204da0c5c5910b1a03ec1bb817102d616442c6818b087e39a44328e6683173c344328f58826f081c079815d026e42f4762902b1fea16dc03392ea82bb41cc8098fe71d7a16dc033824923aa06a498d4137826e3f6c7c5813f872608ac14e8391025304a40e74137840e03cc047817102d604dc7998ef1020e0eca09bc393026e09ec3c1878123ca45fc31995b71f5904de03d824504923abc46c822b053a1acc55f8390826b439c8178083218210fc10281fd1d1a41fc7fb80f3072616dc0338fc11d91018e07b85db0bba01ec00085930b2216342c78135013a08140fe81b1026e103c031907706d21b3c26190dc80c71ce425d813f20f6404c8408fe71f4a3d0c2a0822b00c6118492f907c827f05ac3678f5c826f41fc0b590db0e723d6a09ac0fd0bb603dc03d92830bb603dc03d85dd0ad2000428d82dc819316442ed80f7019201ea07bc5910b1a578c07b40858cc2194c04240f78bba21e42c685db01ee04d429e816d0e3a206a09ac0f70bba21e42c8858d026a4e4c07c8137001a027407e807508d215a426984010606196c72d413790f21734496813704ea0c3c81590190332081470241379746090426a413581ee177443c85ff272603e60d08b1481ef177443c80010b2616442c6858f0bb603dc07c9393026a198432981af0d1a41bc829902f20ce15046258461207904d6296851b2586090c59292a3076a00340198135040a03f416e8074826b04a44b488b2825357448ba40f98b9a0d8413687550d0e1454346915d0fa21c4c17d814081ef177443c85930b2216342ed80f701f20d84121826d001a138418981590eaa3dba07bc5dd10f216442c6858f0bb6156c2ac855d0a8a1b0407b8331025200cc40085ff0cc2231c359906d22ea091c3fe412984860094355872081ef151407b40f9a806027421187551cea01d207bd141013a0c9444c80fd1d6203e404f40c98b1a) (ReplayFast.packedGroup 6 0x5742d382350bb2143c09d81171ee612bc78d415d8352026c31086fd0b61056e27f86830526003209ec76b016a013c30e809d01fe034c03694e7063a177c07f863b020a1e9c624844f025305cc1054119809e1db40ac84dd019a3d1c193897b001a06a434e82350bb21e3c3d040dfa846174a05acfc9009e500c26e80b502b21db429d80cd1e8e0c9c0e688e1001a536c06881a9125625941e882e91ea9033604d85a70566188205ad403009e137405a83870c9e0a5416a81bb2962034434d81810e6d02d61c680d10442013ca0184dd052a0b540dd869b030205b2027c04f105602d402780cd046a1a341b28ef70a7a145c2528603151e212442587e50faa03841db80df05d202848e440df809e02d406683651dee14f411a85170d1a12943018a8f10921f9442587d501c20edc02780b5019a037c27185df014254aa070c4a10936044c27882bf0335037e11a868d06ca3bdc29e851705724f3c3bb80b7043a129409380d70c06212442587e50faa126c2788448819b013c06f80cd06ca3bdc9fe93cf071e1b8a066c04f06ca3bdc05a80cd06aa14d4070800d0352026c382916f222103863d2804e81bf013c05a80cd01be0d9477b93cf071e064a06fc24506ca3bdc38281a90f4a003206bd2db0469033617d80950a7502d631a804e81631a3404d404fa9ce5324027876b0a6a1d4c058886f016a143c0f4873f28a614548428849105a03343f286a10a461b24093808b274a128205ac04f01621d4c3b580df0e7e035c04d86730322096424b82a3044e17e43438669186e048c05a40d7809e02c49cf80df28a6013c05880cb01821fdc069886f0c5e034428a80df06b202743a9861d0ed621243c680d70232038426d81a10316554c09387f91c523d6c3b392bf1881035e45e80d70d7d038602780b1019603043fb80d310de18bc28a80df0e7e0d6404e87530c3a1dac29a84a701c2049c2a8882d22de0b4a070c8490f1a210c6b68e29205e3d6c9fc914d0f0d037e1ac804f016221bc3a9861d0ed6169c11a869d03220dd414080df054a044c61b853d05d24e7c068862f094a40bc54793f92441037e1ac82f6819b55ac61b86f522da048c445808a81631d4c00686830a4213d428a8571188d013e3b5861d05de0584a6483270a9e4254253864f0c760f7c24390af21161f642d7804e8117063c137852481030014953407f8bda385422981691e9101d603a815c80d301a40ba81711b8901a66fc816f1ddd019625f82e280c719d41d6807a804700bc9df400b8016008c8848c4b2245008ea20921521e9002e87090bd07e6432a002c0230b26018c002800b0b1a163c2ed9131226e425c032853b280601a2032d5ab0051008e2978701000b002c03185930b2216342c785db0bba15642bb800100ca037c38781b10a82001c3f8807f03fa02740068023025200143af901522fe05ac04587391e6d008e84890cb200603840b8816b0ebe3c547b383af242e11342538022800b1fc404e800d03fa0904003812904561d7c3b1917f242e4cf43c280b101021ce4131813f23e611840d787db000a09dc1878406816300340588fe91bd6008c165813d094e05647a240b187260c341c885fd0162056c5d14081800e08ac04e800d210643e41c9817102d60a741c88f0f1ebe0334058407f8482001c00080fd113203b413191db02ba040c040808300fe0b2c3af8765053a20843cd81b31c5e05d498141b38dde06cc0d386f90d9e029a0d9c5e50b5e4bca094c0e1025208ac81241b1a506037e00585db0e3a0504032c1c50b1a018c0d985590bba002c84885912196164c003858f225a00f406f8767257e1d7c90b917f0bb606c40f28e43276a01941d741e583fa400c88c81e50ff6008c6f58f67094e0b2cb0241e5a232150400090f504c612720d9c5db03661c520e0d0cf03823a5a0d9c3610365078632a8102836716342c9800b0bb61c4c38a93110b221fc43f781b30ab615641cd93a7118e232420186ad0fc107162ed8712838311040dac22f01f106ce00585930b1e176c0d981b50362073a0dac5db0016018c2c78291051642520d9c5db0b1e16342c8859300c6002c00381b1039e0a74867904901c208ac1c98c0c836357448ba8714834f069c72241af9d7e3b5c3678ed8833b06bc6f9408ba02a3f7481980670ff637ac820808b1e6e0b2c82584bf28f504a607081c52b6641d2081c129204903de13490d281c300f4a1a83bf01be4124115912c8103001c1f7808301be01fe83a9083276a3842034c5db00f617fc346849680b3398c87693b52229008e03388d28017002c0fd820500c6164c2c8858d0b1e177400383ef01c201fc011808302ba305c3af876722fe485c3dc8059010201a46e540818bba1644031820503f6002c2c9800701c201fc011858f01060fbc2c6815d182e1d7c8bf921700b21d9c3dc93b51e1e01a607b858680b3387c7f890b700b237ac1658069094e51ec35880a68047038403f859300c6001c10285910b1e1ce40118e1f219e3c2442e8f528047038439c83d300fe164c03180070b1a163c2ee85590206020489683af00463c52040c06303f6038439c8103024201fc2c982050b220fbc003800b0b1e17742bb8c1704561d9c95f87b90102058407b83c509be12ec0d88499033906c67768ee10afe3c62090c05900ae3cba081c0e100fe)))) (q (q (ReplayFast.packedGroup 6 0x2e63479063241502461b2897b053e4b5430a403b80b2010c00d84550b4e087401d85d9017208d202cc01b1056090ca01853b0e2e010c287836701a21a3c3279353033608d430e850b02260d7c752913707f2062a021c0912806042406f805901220e3400d80370e2e0b641dc80430c06039418e90ad02ce44bc97b90b28213006c06f8091071a057c01b40df80b202441c6801b006e1c5c16c838b04de024e44981d28123016400d809280b30e343778371006e1c5c1aa80590cf219ec30f85f301be14ec0488843109e45dc3d78915072a02a4371826f098a132406889650a0d037e1c686ef0e2e016404e806d8cf603f406f80fe80b30e34377805902120274a0180371126058438b864f01fe034c3b5861d1cc644dc0a6806c82130e3429d80590b9a0dc408481a912861882084c35502b502461aa86eb243a145405881a90d0501661c686ef012201641c6871703a502461c686ef006e0424048803b90de00ea084c38d0dde016601b85df062a01641794091871a14ec37780370e2e02a4168826f02120034048870282131bbc2e6810910921ca40d485b10d1e1b72084c38d006e02a4168826f0bb61754084850b0a2e05b40b9897882130e3416b80368127110c0d484f2806f1c5c0498109027a03544bc82d5290201ec0bd80d9069600dc431417b8eda05640c78f6d0cb6198c7c08f790c9a147c101920082e7109c299817a827b04240c0809302e604f411e84ee830305cc22a810900f625e40c0951f08fa2014aa2418181da024c2b9851d01a6141492d80010582123c1e341738212024c0c6817300f6060413a85c0830335040c7851d030106360848093031a01ec4028d410466063e3b686b4831b0424049813d031a024c0c787030dc21a0c1379571047a14820c7c1a901361f3c11e85b0831b024c2e381a909e9060606984fc82e7024c0c6813c82bb18643aa90ac82ab145c1d4807a82a70b6445d83b8829f136c45d86be8213024c00681090d3a11542d38139065208d2084c53b06aa06a422185c729fe026a064c27502a9024ea0187170192024c03d81090c321d540ae906504ea05ca084c09d00f6500c0f9814f02120bec3a98285079a480440288bf209a382c1fa903e8213500c08493f510090426810832303a5024e06485330e2e500c10e8c430212054c350815d012605cc45d8843109e45dc3d7818128c21a5c1c583050bf106063bd870482e7131426d82d903be125a049c0930b920ee416983db0d7d057634e84550b4e14f4aba84a482a7500c38b80c90a66310c084815302ba08c2084c63f021250820aec86f013a500c0ae87a70cf2251c30d86bd0b3208dc1f385c482bb0274a018747073e033439c811d02ba0c8c168876b0c3a074c13785d109b5057604e8555012a1d4a0a9c86f013a44e4732819903c643bc05e915281931c5c0b081ab0d8a03243279139013a39940a684d9229105362438631011103260d587170d8a500c06486190eaa00ca064c07b03561b148389139029a198c0649152829f1b1c0738346829b06ac362907100f6196c3308217104e00ca09ec76d02b21ada05ed24f008b011405e412d98963762094c3090b61046e29287cf092d046628c84270a5e07cc45b87950799016601d84d3029e172a01dc09d00760c6c0a7932f0312065c07f403ba8060c7401d84450e2e00040a78189022601640a6811905060bf419580fd05ba033208cc4450e2e053c135861d0436074c1c982870a1e08d440290a506be01ec2e1800505d2181c4a840598076111438b814f0312044c25d88930436074c02c8393076e143c1af8234820b0c74002810181ee07642f040f7800a46da066c4b901ed02f602580fe816b4d8c46f40938eb21d742d340598c3a1dac02c408b8c8e049c1dc404fa04e413ca209040806b034c4b2401b8036013ca7385370c7600d441f86c9074e0d0419c8343070e022c2b5855b0ac614042149169290a1a540b980eb058e19c41f480a10a26107c19184dc8117013ca73863b012619d42ef84d901160bec080853a8117024ca73801b006a0e9c1c3808b06460462045c537006a1b2405a801b011625e4a73804f0c7619d42ef84d9074e0d0418080bd05a60e1c2ea817306ee03341fd860303b61bca066c40f01e61eb205ec303040a405a049c035107e19c402794e7016a006c1d383870682022c29b86c90c76024c05080bd2662310c069935b0f1210ac073888505d502f630d8c4903aa04a2049c0cd043a1364160830104ce02740d4815a806b02d400d863b0a6e013c0498365006a02f403140358c7614dc16685df006a04b408287070a0102f605e92e303de17ac082c21f28e6480a05ed51b28f6186c213930f0a3a0a6a049c0b50a6e013c1c386fb2a3651ec0df93ff0c3616ec213851d0569022ea73804f0bb208d42d380b5043a18ec00d808b0a76024c34e838709ce1bda049c2cb0231022e449918d0d3a0e943a7401b816a013ca73821d02ba04f40828c43003608d42ec850f094a14f428a848d013a4e7c97886030236105c06583b7011a547431c401b8c3a1dac10e801b0126022c26284970a4a06840c885290a2a123418593ea811718743b581810b6207a40c7808b0a4602f40a9843720910606185821104de4072049c63d0a221224185809282bb02d4a73821d009e1dac30e84dd02b6) (q (ReplayFast.packedGroup 6 0xa7c04781d1023a1aec00c81610012138c2094055802600841b1801b10c208fa009c02101aa46941a191750042004c26480368027008406a91a50c220154010801902c2002400d807b0e3a004c3b68159031e3de43318f6c80ab1324010404381860082014c02127fa00a41578036805300849fe80608043006c01085f312f21d52010c0430036015438980630042070c0144063808603b437a40618702006c406402180361864030800900f6169c29e871908aa087428b90650042453a02ac0430012006c32583d90c32018a021c0430112002400d91c50eaa186402a906520b21c4c1c1934500c61be401986cd010e418202ac01b00f609c402a80df0115010e00d807b100a010a044c08900c2129400c811b0486136a044c061094a131400c938b092e136c09c832926720b62030c01b071a022403080438e3a010c167406180c20e34049408980c20e3400d807b28ba2012030c019003601ec064801b071a1c64164838d00361c64021c0d30a3a002400d905d00f625e48ee904d252e195c8354019803200348b6801b00f6006438185ff008615cc13a870906de14ec20a85150d05006662180430012006c03d801928061d5430c871d20ca456432c914e8033500c00d86190eaa010c00c801b0086002403d88050866192c01b4043a38a003400d804322e604ac1c183ab2281010e00d91c5001a500c30c87550c3a1dac19a40218cb20082004c061008600240fd809080c3002402181fb0281010e0218089001207ec00d87be8087010c052800903f6018400d897b0eaa186429d871d2159029600481fb0115022600481e70486010c00d800903fa029406b4043801207dc0214061801216fc00d8061012a079c0444095800a1782044c0612142006c03d808928062012044c00900361c740fb809d02c216fc12d8e0b005e022439991cf23ca025481887b120ad025600d858b0d7250d42188221059d018600d806104a64504030c03700c2024e05291d680e717ec2ff921280c30024a0181fd0b7e006c03d91db100a01cc00d80f501a61d5430c801880b30254014404380360d9c068916d0fa5002602c820301420814049801b01ee010c080800910c5010e002801b00b202842f085b90ac603dc04e820501ca138402180db00c206f2021c76d02b23d1c021853a8127016400d807b013a024c00282050142178407b85630b7216f43f980e1020203943b6815909c23dbc32a8f708203006c38983a3006d038600d807b01c20394389906520d6194c82640e58036167c44e871c81c3056427080e48127016404980db8036001410280a10201024e02c809d0036024c389871d070e001410280a1254e03dc44e80e08127016404980590036001410280a10bc203dc158409381b6006c03d8805012614ec102902081b7006c06d802881cb0e5c66c870c81c30bc4030c289245101662e6801b00b24c3403080df06c20804136801b238a1d5418f831900f6038428584e90a2e470c25585c90a461afc05b835b06f21092070c31f05f6006c8e287550ed61f4206fc31f05a10186986801b014a018406bc4c7059d018602c80d70b1a080403040d781a2229a058c27302a9029600d871c812b006c3894059840e016404a823901fd025600d80590fe6186401a88988123006c9d940618036484410c886280b3081c02c93d100b225ec030408b803622c41d1406180b2164c0ee80110a9101662c9801b00b201841d1871307060e6c1ae825703b9018602c801b0e3a0574167853b0556475c030803680b3164c021801b0e3a4fc402c82230f7d0166110816d00361c7403d803706a2145c2fe82d1201a4194139824b0b4e143c13084548087006c3289344807712dc105401b803600ec01b91c50086022c02c80b10b92024428b88bb0dca13142f980d123be4d2202cc03b006e47140528687014a016401d80370086022c04a813911764f6442d8757123203748818496814b016401d80370086022c04a852b272902568e286bf029e145caae80d10d964d243f6867281170164021803b006e47144218849109645dc3f287290faa022c2e386bf0ce62454a30868d0c3e06ac04a80630b9a1b740b884a10bbe049a04ad1770b8e518435089150c3e471435f85170a560df4339875106c217cc070893d024d022e4248729108645dc02c8043060e4f64356941b01350166021803b006e4714006808b00b202462d881ad0b8d016601d80370116500c8e280911086212c42691770faa1f5c02c4091814a1a22045d403238a0d841909173057204ac04a83410586507496a834f013a4bc431c84d880b300ec01b9403008647141b0946127b206ac08a84db0d7e1ddc28a868d0c06049c0704043807600dc8e284430d2e010c0e3940302a6191c421884910961fac3f287d5279201642e74043807600dc04591c51092010a045c7e500761a5c18384430eb2064401b91c507720d8402188a10716090404580fd01fe191c07380b701a21f3c16c850d06b6180c109831f053e1ea2045c161238a028427183850116191c0d19077063e143202cd1c50772145c1b094030eee0b64323808b0c061a3407040438772145c8de81531056143201dc24300b2010c10e803b1086035a01dc01b0e2e010c22a85a722ee245430f86770cf217342f9837d0de200ec29d8059129e02e428782df0121) (ReplayFast.packedGroup 6 0x12e03d807508321644027800d0ed2012c084814080f701ec0498075082222e201bc03702de024c03a8141010d00de077807501b61da420c8591009600da083c075020e04dc20c8591006f042401b41379c6a01d408ac0db02de021a083ce3500ea03fc02580cf0832036c077c16f001901d608380ef02aa01d2083c0ef020e38d472183f31ca9041e08381e307ea4422083d12303da43d2077c10701de1204245410781de045408381371c9e02c4730413781de04540838199223202c48984115992606646c54107826e00da077c107022a03bca6195e30096048c927913a8247578c2138093049a045a08acda31ad216441e140ef8246041c08a90cb21c2100439c80ef020e04fc87040ef81ca03bc00641158796048c08383e502be51fc39181150e8e3c740b28f7682bf1d1c89d41558b220f242c8862d2985041e08381239c4a393c09184bd02aa1c8c1ea811482ab048c2588c9302a5048e649811b822e0f2a083c1e3020e0554091811b0795048e09181e3097a04d20aac1e32231048e0f1911903c604546c581230962054a091c1150237362c08bd4c302a6012c99d855d0ab21edc24a4115801a03941e5410783c6432a077cf5902d23892075c0eb07e6510478340eb9e22312c78540a7814e038e077819907ea430a05fc18b208502e630e828b015102de6fe8e35045637a205ad10d03c638f2057c65b1765027e87a8e2f21ee0bb47fc406b8b7a025201fc5b90129005600a80fd01f611c401f858100d60014235406b80260eb400a847101fa01bc07a847301f602bc01f802702f20574035861d039e060c083828d001a137c14582650b4202d40fa82f50b360e5c17f80e320fe3fb484a9225214500560098119002a027c05c800d016e0e14005812b02bd02de00a80b6817302741c28237016f03dc035409f81620004233801501d6517c035c0f501620eacace819e802b03ac07a80b100020054281810b07da11b200ac7230232039c07a80b10026000404f804101e6060c00a8467001a01ac005811b02bd027e39180e701d603fc2298047004e048c23384df046e03dc05f406b81ee483202fc09f034e01d404f81e08027000400c80b101ea017c05b8013233222bc0b3947f046e01ac05c842f004e041c08a40b982fa142425a810f2451004e02f8019002605f405b805f003222bc0b3947f00a9004e05c80b700be006408b8e5f008e4c1411b801322e1045e05b80190162045643d8618818305c46e540bb9e2605c484740b9807e010408a40b780be006405880010ce219b405c80b7096a4f9411b8471085e025c9f2823701e6005408a40b7803202dc26f40b98032017c98280b78ce2017c00c815502fa05fc9f2809b846e3ac4106405f80be00340c781550ce2026c758842307d2312404e942b01fd026e02f800d031e4f94338818c80bf063c06b8019016203d4338866d27ca064c02f809b02324b540548867129e0572054c18101525104625910a815343041f990e280bf026c02f401d803a03040ad405f835211b402f8503099e1a84187882c813700041268421085e0f9c16e80fb016e17cc08c834925aa045c0548127013606a458b8867174a2a7c1869441017102a607c8177015206a44338ba3061a02e4a208f6b034a3b5a054c05f15222abc28a87cf01762a840548a7e822f06840d181a90136045c54841a398322e8c08bc11706bd068628b84490faa212c46786ea82db05b4789419b87e63d5a0c9d2fb003106460b781631bc5063e08c8618831b027411b418ba06648548124181a24e1ba487c417ba19243cc821900123023b420b9cedb20e505b678792151e11059e33888af0129057e30581a90779009601290c721720fcc86a4025804a43c490a9116804b312ca2090fe80130094004415d89aa00220adc64300110566333800882ab2c9400441538bce00220a7d2a30011028e0518008829b4b0c00441419182002209ec45d001104e622d8008825f1cb4004412ba49a0022094d15b001104767df8008823736cc0044119a726002208acfb7001104262a58008820314b400440f58a7e0022072c4d300110386268800881bf14bc00440db89ae002206cc70b0011035e388800881a31c3c00440c98a8e0022061c543001102c62a08008814b146c00440938a320022048c34d04a2236c894408b85360f02044c00901a603fc77b833f186e14648ee928901b2018a043c009001a146406980ff010e47740319288810f0dac006407ba5120022031c0090a32102477480f30411018600680598012146408c91dc80ab011411b404f82de393a026c31f0e29010e1128508806f48140044029a55a0022010cf2d0011006e7a98f5f242a3d9200cd2830011004e8b5800980120064009801b00b100660048013004200640b0801b00f645b4014837b006e06a412e82d1025202c201bc0290042006c03d916d0012004c2d384550a1e14f48c7847c8053008400c816106ce03440cd935309f6002401b851f009a0852004c00904860024009801902c2006c38e81f10c3a1dac26e91468013004c00c81610036002419387be80130e0c9a28013003205840108009003601ec06891c5269217d43b580ff0142138c1c2913d223a198c0274013802600840e680d100a9004e0098043005200841b18009003603440e683151a5608ec45285f3025e))) (q (ReplayFast.packedGroup 6 0x42fc70e802f1f5a095c0fb8b791fde0884057402f805e08ac60b8bb30ec63fbc3c2827d03f605ca014c0bd0016020403a8583033210ec71b802901ae187404188670726383c3da80b71bd225d401e881d103e1ee439383c50d22072a014c0bd01fe01d407b809503ae038c2d185bf11024dfc0678df101062de40db867f016e03c2005c00b189606646fe400b9bf60fd481140038012000c00583ad01fa11a411b845f0052082c10784df063a244a014c36b0709002e00480030c9e00fc04a85bd017a017a001c64f0012000c01480310016081407b8095212200cc440828e8017002c1d6806f23ea00dc89840318052000c004803100160eb403791f5012200de058800108c100c601480030c9e002410280f7007e025401985bd110200c401ad039189640aa018c65b0a4e1b3c8aa4003800600a60048023a6c60dac031401786d6137a001c0090c3a008c1d680030cc2197469b90290122312c058802d206d000e004861d0046000404e80090052197c04880b1075a021c00b800903fe001c115802d219207e40bd8ffb01e61d8c74984470e86000a00bc0bb0082005a016c06f08c247d2014c3ad017e01bc8fa809101621182011c64f040a03dc01f8095100216f404280230caa405436790488047424c3679132802f423c05d816b25263d92004c0a101fa03fc014801701c2036c011802d008e54f4052803105160022018c0310cc2194c63f8e0b009e381a018cdff19161954725804f1c8900b606d80e1002e00a4011802d01fa021c01a80311bfe001c0ca8dcb00a6015401c846903f6305c7178df30ebe16dc033871e806303f406e86610ca619740188dc518fa11ec70180690b0a00e40fd8469082237b46fe8dfb087654943d987bb22fe1c9c6f58633242605440e4403581b6021c070804c805b021c12b802d006e00d202bc4310876154c6e340558cbe198472040378402187401b828b00a61984034405381823842011c02304ae014c08c8b7880a7036c070802304ae00b40148087002e00d607e8c37009a572c23483ac805b03f4098810b014a0464074402381b600a4043801701c2008c018802d009a161401780fd08f611a401a805b277e1ccc8e791e52426180435c816f1dea3bc4208841c805b008c01680fd01b6021c0b480db01c254f430e8f3c809f03d42328042804700b407e80ff0052005c07080db009e54f400486610cbe001c011805700b63d942058f5e8013036c069811901c200240cb8087002e04cc30e83bd274e05343f380530d8a3e0a027c0db0052021c00b80e102de013c026c0090256046461b8133077900b607e80ff01b600a4043801701c200b4026816f010e0a2c027c0fd0cc2001c0ca802308d2016c787404d81b600a4043801700620a2c01780fd08f611a401a805b277e1ccc8e791e509263bd420e807708223bc201ac16f1de500b6023953d0262042c052811901a602cc145802d006200bc0398767257e4efc02b805b1e6a338c233402d8cc2197c003829d0046015c0908f4503f63d92014c01701b600b401a80fd009a013c2028411008a19ec33a80f50162035c30e8029011a007c19382e708ca0154032c043056e4db202ac61d0e36016c01182b700a9008e0178c170ec2008a02ac16f1dd5013e31c80fc809705bc0ba8efe806b01ec07e80ff006a034c2ef808d0cea11a4ae5403787fe05c46e8403581fa0134327801701b60c9c2ef9541059619d407a80b101b211a430e823700aa00d415b8e391cae00dc2d4857905ce0fac6fb95cf102100de0c88dd0806b03f4070846901fe036ca9e800901a611941e880430982322463b84a9193500b607080db005a002407e804d2a7a187401a8dd51c1204ec15340358bbe00b406d80fd01fe008407a8047006a0294327867508d21194ae58043006234bc15e8d36805b193c00b802d1b8a3bd43498ef1080a10447798ef9057a00c4014c0292b9500b6aa080d7009a187408a82b71c1100a69e88d02802f036c0508017010e00dc07f4017814a00a4027806501b6005c05080ff0766042c0cb80fd0232029407a802d0e2a1b7c284804b064e0e1c8f085ef01da02b2025c0db009e028407f80fd01ea005c1d9810b014a019401687150dbe1424232804d01c254f409a804b0c52196c18b4065814203fc02380fd0042528407a864f01b60294234866f08ca010c6498d7d1b460af4488404f809a028407f804f0256019405080db01fa17b41ea80ab064e55ec038802705ca043c03f80b10e2a03d42b383450a1101fe730816f1e450196032807b81ae5502032c0a101b603f42f683d5064e0b9c2ef801f0cea11a411b95cb01aa340a027c0a101c2036c1d883d4806f38140b487cd006e3cea026c0db010d012e06d80ff01fa01fc043402d8c3a036c04380e101fe00b4025828b054e01342f683d507320952026c0fd01fe02c407a80472526002409a813b19de3cec021865b08ca3dea025c16f02d23c7c7be8037808e4a4a016c0fd0c3a397401b828b01a202c407a807501b603f407f8e051c86324c331865b1caa396c205804d005a373c2328047008500de03a80db010e385403a80e101b617b40b5953d1bbd00b601b810700f6012c0898e6100ea036c00680e11c0a390c64980f5016203f41ea85ed00e204340fd8df500ce00b472d846500ca142441b81571081) (q (ReplayFast.packedGroup 6 0x28400080fd08d2106a003c0890002037c275804507a2165c00380c3001305740044007800a0114044800107a21af405885910b2e19d405089652b3211a446240058112000427580df014a04640a788f10c320022001d12f0ce9000600280210002001c29c800f003201cc0a9801301620124284842d000600b40bc808f11e2187400a828d0b8619d2003c0050042000400c80b100060124073842f005a11ca002c0030032003c0528001022203f2001c0050032001c001803f00924a1400a80c8800b001c01180038006006400b8237004202c40478097004a003c00e834910e6051409580048007006400b8237004202c4047800f000e021c027801b02d600bc00e83490bea02e405480030026471402a4007800e005c11b8021011e002c07980d70092003c34c800d00aa02a40ae861c8017001c00b8021004a002c02c80128017005c00382370032008407d800101620094024800f0cea1194a84815a800f003c037802101ae19c406c85cd002e003c005807d03fa023c1028203000e00a401580fb08b208fc01b829901ba003407c816b02e211dc02a839300d22c5c58f8a672612049c063837321a2432c7f88051216d00ae005805d004100a6005802100ba002c0038203040a023c01080d70ce2005c22c823f006e00c41c98029045608a401a4029801e005c22c800d01f60c3457980e70869001e101802101ae19c400b80190056001c01c95db01e600a422c823f01f2011c21d8e70805300e411683cf189639c2005c02101ae19c400b800b01fe03f403a8029008200f408f82010a9a046407c822b000e00ec1fa8c4b1bcd010600b800f00c100a607e80ff002e003c218800d005207ec08f803d82ea05ac0b8804d08a6372402980628053003c218800d004219c403a8017001619bc014804d08a205ac0b4811f040200f4340819d07ee001a01ec43b007a379c1fb8e268053003c218800d004219c403a801901fa03fc00b807108a6012c08f820100820574014404b801e10c400682fb02ea05c40258057040d010600b800b004219c433780070082027a02ec0f32bb501560ae82b6802f005c1c24049801e040403740178032003c00b403b9bd206647d6403788b200da012c03b0049001601280050ade0c9c017404187a6193c337867108fe012c03a820103f6001c0ce822b2bad00ee00284de8067064436c4023807e04e2007c019000b001400780e501b6010404e817f00ba00fc03580550029003e051800f013a036c02080df08da00fc024400f800a05fc04e80db01ca010439c947f08ea04bc8c588af00ce223a002c09d01b601040078105012a00fc07b800500d615942df81390e8e008c457800b04f2017c053804d033a069c12588d6801f02740078237098e036c1c2400f801e037c06d80e50082108c8fa8032801f024c06d800101ca037c00791dd02463ac404e80c50846120c01d40738922137a037c4df003100de11f8333006d01b6227800904ce260c681406988b2001c0e0912c8083006404e80ff01a6010202ac12f010204e2020c0db01ca0e14020813f00aa020c094861c80ab04a406d838501ca010409f800b01fe008c066867100ea04640658b79000e08ac3fe404f8036058c027400f8126045c17093e100aa004400783ec80cf0004034811b00cd01a60cc94411cb1019e71681e321c9014e6258dc68037006c03380531ea101360268f530996376a026c04d07ea06647a84067a882312c7b040639e12372c9da8f0e80a7066c00d404b8096014a02dc0df08d9015622593e4809f03ac0b6404d825a375a024c04d016a01241fa8e58809b44a487e81ed1c9501261f980b4805f00bc156400b8016040a023c43f045a03e201ccfb318963eea01bc37701f100d67458c4b1d1d00c60188035087e06d2018ce7b189639f2017c049189651048434023813a00e4026811d01b60394011813f017a00bc0058031072600dc071813d0d8900de01b8046809b036c0728023027e02f4017803900f2025404e803101c61b3c8c58082807b37bc1fa8fee805f00e406d803d005e0274107845f01b603f407f8041046e033c1fe83f10311012683c83f320e500be04e80db01ca04fc05e8039007a047407f80fd001600c405583930092062401781eb05ea04fc05e800b00620e4c08e9309010604a4433402f824a00ba024c0db017a039409f800b007200c41c9803d01fe052c07e80ab028e009c32483fd0062002c08e864f059600bc0b082910c8a0c4496a879900ea1e143ee827d0c06121201ec03901b6008c0828005013a052c0a3874d01fe03f402484cc8047036c01e8385098e036c011403d8072027407280db013500e606d818702fe03f401c8385007a0134082804e809b00f406d8039070a061c07e8323009a013e11b846901be00ce00a8032809b00f419280db00720e140c380e5027e00fc03c809501c622bc014800328ea13b201ec0db00720e140c380e5008204fc191803c808f1a840ac8148808303f411b806d08d2004c33a403d807a00a425c403d802612e201cc185186d00de04084b88067029406440318062312c0cc8e0e806338341fa907280530024058800101fa098c00480bd010201d4001800b0052312c1fa8e270bca020471387971bde16fc0fd80951c1a035c1c9802f8c3a219c0414029817a002c04080750052) (ReplayFast.packedGroup 3 0x52800101be001427580c90186000c33880088007037c0618007000213ac00180110131001e06f800101ce10bca4980fc8007000400180a1000e000407e84630835000e00084eb004e001406f800b00b619d41f0801311e2005c2ad80df0186000402d840d01fe01b4002867501124b5400183e12842032406b800f001a13ac00f84f723b60b9c032800501be032406b8001001e022400684eb0029005e06f80c30002016c20680050cea02241f0801325aa032406b800f001a13ac0a185090086043c00ac0550065004e0dc860d0c12022a005c001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38438 : (runProg 6 (evenMask 217) (s38438,get4 s38438 0) p38438).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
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
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 57] [12] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [12] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [12] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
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
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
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
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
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
  have Z6465 := (m.poolC false [23, 43] [12] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [27, 57] [12] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 57] [12] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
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
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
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
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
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
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h44 h60 h62 h64 h72 h78 h79 h80 h84 h88 h103 h104 h106 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s38438 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3759,(R Z7606 u104 104),(R u1 Z3 1)⟩,⟨(R u84 Z1030 84),Z4974,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1839 u44 44),Z5693,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2750,(R (R Z6822 u44 44) u88 88),Z2750,Z2750⟩⟩,⟨⟨(R (R Z162 u8 8) u20 20),Z4084,(R Z7696 u64 64),(R (R Z162 u8 8) u20 20)⟩,⟨(R u29 Z1255 29),(R (R Z5228 u79 79) u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2051 u39 39),Z5988,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u113 Z2921 113),(R Z6979 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z406,Z4352,(R Z7777 u44 44),Z406⟩,⟨(R u60 Z1417 60),Z5442,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2320 109),Z6368,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3258,(R Z7241 u44 44),Z3258,Z3258⟩⟩,⟨⟨Z605,Z4574,Z605,Z605⟩,⟨(R u93 Z1581 93),Z5554,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2527 49),Z6592,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3545,(R Z7394 u64 64),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3818,(R (R Z7642 u64 64) u88 88),(R u65 Z30 65)⟩,⟨Z1095,Z4996,Z1095,Z1095⟩,⟨Z1871,Z5724,Z1871,Z1871⟩,⟨Z2789,(R Z6841 u44 44),Z2789,Z2789⟩⟩,⟨⟨(R u84 (R u72 Z186 72) 84),(R Z4195 u79 79),Z7718,(R u84 (R u72 Z186 72) 84)⟩,⟨Z1327,(R Z5249 u79 79),Z1327,Z1327⟩,⟨(R Z2160 u44 44),(R Z6056 u88 88),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2999,Z7029,Z2999,Z2999⟩⟩,⟨⟨(R Z484 u14 14),Z4427,(R (R (R Z7802 u44 44) u64 64) u104 104),(R Z484 u14 14)⟩,⟨Z1451,Z5464,Z1451,Z1451⟩,⟨(R u45 Z2383 45),Z6432,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3319,Z7285,Z3319,Z3319⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),Z4620,(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5598,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2574,(R (R Z6652 u44 44) u64 64),Z2574,Z2574⟩,⟨Z3591,(R Z7510 u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3868,(R (R (R Z7660 u44 44) u88 88) u104 104),(R u65 Z63 65)⟩,⟨(R Z1145 u88 88),Z5020,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1943,(R Z5769 u106 106),Z1943,Z1943⟩,⟨(R u103 Z2827 103),(R Z6857 u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u78 (R u72 Z275 72) 78),(R Z4220 u79 79),Z7738,(R u78 (R u72 Z275 72) 78)⟩,⟨Z1355,(R Z5272 u79 79),Z1355,Z1355⟩,⟨Z2229,Z6156,Z2229,Z2229⟩,⟨(R Z3046 u124 124),Z7123,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z531,(R Z4487 u106 106),(R Z7825 u44 44),Z531⟩,⟨(R u93 Z1489 93),Z5498,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2473,(R (R Z6492 u64 64) u88 88),Z2473,Z2473⟩,⟨Z3373,(R (R Z7342 u64 64) u88 88),Z3373,Z3373⟩⟩,⟨⟨Z883,Z4718,Z883,Z883⟩,⟨Z1735,Z5624,Z1735,Z1735⟩,⟨(R u113 Z2612 113),(R Z6708 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3645,(R Z7541 u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4055 u79 79),(R Z7679 u88 88),(R u1 Z101 1)⟩,⟨Z1191,(R Z5208 u79 79),Z1191,Z1191⟩,⟨(R u103 Z2015 103),Z5810,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2856,(R Z6877 u64 64),Z2856,Z2856⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z4318,Z7754,(R (R Z324 u8 8) u39 39)⟩,⟨Z1385,(R Z5306 u79 79),Z1385,Z1385⟩,⟨(R Z2293 u124 124),Z6244,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7180 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z565,Z4532,Z7849,Z565⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5526,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u113 Z2510 113),(R Z6540 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3489,Z7364,Z3489,Z3489⟩⟩,⟨⟨(R Z957 u20 20),Z4954,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u103 Z1797 103),Z5659,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R Z2675 u124 124),Z6775,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3707,(R Z7573 u88 88),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3767,Z7624,(R u1 Z15 1)⟩,⟨(R (R u84 Z1037 84) u88 88),Z4980,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1848,Z5701,Z1848,Z1848⟩,⟨Z2764,(R Z6826 u88 88),Z2764,Z2764⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),(R Z4094 u106 106),Z7700,(R (R Z166 u8 8) u20 20)⟩,⟨(R u93 Z1292 93),(R Z5234 u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2056 u8 8),Z5996,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2942,(R Z6994 u44 44),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z440 65),Z4366,Z7782,(R u65 Z440 65)⟩,⟨Z1425,(R Z5447 u106 106),Z1425,Z1425⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6384,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3263,(R Z7249 u104 104),Z3263,Z3263⟩⟩,⟨⟨(R Z612 u80 80),Z4588,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1594 93),Z5572,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2531 49),(R Z6608 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3551,(R Z7489 u88 88),Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z35,Z3827,(R Z7646 u88 88),Z35⟩,⟨Z1107,Z5002,Z1107,Z1107⟩,⟨(R u109 Z1905 109),(R Z5737 u106 106),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2805,Z6845,Z2805,Z2805⟩⟩,⟨⟨Z218,(R Z4202 u79 79),Z7724,Z218⟩,⟨Z1333,(R Z5254 u79 79),Z1333,Z1333⟩,⟨Z2209,(R Z6072 u104 104),Z2209,Z2209⟩,⟨(R u60 Z3004 60),Z7057,(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨(R u78 Z496 78),(R Z4442 u106 106),(R (R Z7807 u64 64) u104 104),(R u78 Z496 78)⟩,⟨(R u29 Z1469 29),Z5469,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2395 45),(R Z6448 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3333,(R Z7312 u104 104),Z3333,Z3333⟩⟩,⟨⟨(R u16 Z783 16),(R Z4656 u106 106),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5603,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2578 49),Z6668,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3614,Z7517,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3876,(R (R Z7664 u88 88) u104 104),(R u65 Z67 65)⟩,⟨Z1154,Z5025,Z1154,Z1154⟩,⟨Z1949,Z5775,Z1949,Z1949⟩,⟨(R u103 Z2832 103),(R Z6861 u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u78 Z282 78),(R Z4231 u79 79),(R Z7742 u104 104),(R u78 Z282 78)⟩,⟨Z1359,(R Z5279 u79 79),Z1359,Z1359⟩,⟨Z2238,Z6172,Z2238,Z2238⟩,⟨(R Z3050 u124 124),Z7134,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z542,Z4512,(R (R Z7832 u44 44) u64 64),Z542⟩,⟨(R u93 Z1495 93),Z5509,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z6504 u104 104),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3413,Z7348,Z3413,Z3413⟩⟩,⟨⟨(R Z907 u20 20),(R Z4924 u79 79),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1759 u106 106),(R Z5637 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2616 113),Z6755,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3653,(R (R Z7545 u64 64) u104 104),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4064,(R Z7683 u88 88),(R u65 Z115 65)⟩,⟨(R Z1197 u88 88),(R Z5212 u79 79),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u103 Z2022 103),(R Z5846 u106 106),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2866 u64 64),Z6922,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u72 Z332 72),Z4326,Z7761,(R u72 Z332 72)⟩,⟨Z1395,Z5422,Z1395,Z1395⟩,⟨(R u45 Z2301 45),Z6260,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z7207 u104 104),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u16 Z570 16),Z4538,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1553,Z5532,Z1553,Z1553⟩,⟨(R u113 Z2514 113),Z6552,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3496,(R Z7373 u104 104),Z3496,Z3496⟩⟩,⟨⟨(R u84 Z968 84),(R Z4959 u106 106),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1815,Z5667,Z1815,Z1815⟩,⟨(R u113 Z2708 113),Z6797,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3713,(R Z7580 u104 104),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3793,(R Z7631 u64 64),(R u65 Z21 65)⟩,⟨Z1042,Z4985,Z1042,Z1042⟩,⟨Z1858,Z5711,Z1858,Z1858⟩,⟨Z2779,(R Z6831 u104 104),Z2779,Z2779⟩⟩,⟨⟨(R u72 Z174 72),Z4102,(R Z7707 u104 104),(R u72 Z174 72)⟩,⟨Z1307,(R Z5238 u79 79),Z1307,Z1307⟩,⟨(R u109 Z2122 109),Z6008,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z2962 60),(R (R Z7009 u44 44) u104 104),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z455 u77 77),Z4378,Z7789,(R Z455 u77 77)⟩,⟨(R Z1434 u20 20),Z5453,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6400 u64 64),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3310,Z7259,Z3310,Z3310⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4602,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u16 Z1618 16),Z5580,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u113 Z2551 113),(R Z6624 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3572,(R Z7502 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3858,(R (R Z7651 u64 64) u88 88),(R u1 Z39 1)⟩,⟨Z1117,Z5007,Z1117,Z1117⟩,⟨Z1924,Z5743,Z1924,Z1924⟩,⟨(R Z2811 u39 39),(R Z6849 u44 44),(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4207 u79 79),Z7730,(R u65 Z232 65)⟩,⟨Z1343,(R (R Z5261 u79 79) u106 106),Z1343,Z1343⟩,⟨Z2217,Z6089,Z2217,Z2217⟩,⟨(R u60 Z3009 60),(R Z7087 u104 104),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z509 u106 106),Z4451,(R (R Z7811 u64 64) u104 104),(R Z509 u106 106)⟩,⟨(R u29 Z1475 29),Z5476,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2411 109),(R (R Z6464 u88 88) u104 104),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3351,(R Z7332 u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),Z4676,(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5611,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2588 49),Z6681,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3620,(R Z7524 u44 44),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3880,(R (R Z7669 u44 44) u88 88),(R u65 Z71 65)⟩,⟨Z1160,(R Z5038 u106 106),Z1160,Z1160⟩,⟨Z1968,Z5785,Z1968,Z1968⟩,⟨Z2841,(R Z6867 u44 44),Z2841,Z2841⟩⟩,⟨⟨(R u78 (R u72 Z287 72) 78),(R Z4236 u79 79),(R Z7746 u104 104),(R u78 (R u72 Z287 72) 78)⟩,⟨Z1369,(R (R Z5292 u79 79) u106 106),Z1369,Z1369⟩,⟨Z2273,Z6196,Z2273,Z2273⟩,⟨(R u60 Z3061 60),(R Z7146 u104 104),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z554,Z4516,(R Z7841 u64 64),Z554⟩,⟨(R u29 Z1501 29),(R Z5514 u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2493 49),Z6520,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3460,Z7353,Z3460,Z3460⟩⟩,⟨⟨(R u84 Z922 84),(R Z4928 u79 79),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R Z1763 u106 106),Z5643,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2651 u20 20),Z6761,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3672,Z7558,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4071,(R (R Z7687 u64 64) u88 88),(R u65 Z125 65)⟩,⟨Z1205,(R Z5217 u79 79),Z1205,Z1205⟩,⟨(R (R u103 Z2026 103) u104 104),Z5859,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2877,Z6949,Z2877,Z2877⟩⟩,⟨⟨(R u103 Z345 103),Z4331,(R (R Z7769 u44 44) u104 104),(R u103 Z345 103)⟩,⟨Z1408,Z5431,Z1408,Z1408⟩,⟨(R u45 Z2306 45),Z6280,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7228 u88 88),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u16 Z577 16),Z4554,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1557 29),Z5537,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2518 113),Z6564,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3503,(R Z7379 u44 44),Z3503,Z3503⟩⟩,⟨⟨Z988,Z4965,Z988,Z988⟩,⟨Z1822,Z5674,Z1822,Z1822⟩,⟨Z2731,Z6809,Z2731,Z2731⟩,⟨Z3722,(R Z7589 u104 104),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3800,(R Z7638 u88 88),(R u65 Z26 65)⟩,⟨(R u93 Z1077 93),Z4991,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1866 u104 104),(R Z5718 u106 106),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R Z2784 u126 126),Z6836,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u72 Z180 72),Z4118,(R Z7713 u44 44),(R u72 Z180 72)⟩,⟨Z1318,(R Z5243 u79 79),Z1318,Z1318⟩,⟨Z2156,Z6020,Z2156,Z2156⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R Z7015 u64 64) u104 104),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z479,Z4406,(R (R Z7798 u44 44) u104 104),Z479⟩,⟨(R u84 Z1444 84),Z5458,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2357 109),Z6416,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3314 u126 126),(R Z7270 u104 104),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨(R u78 Z715 78),Z4607,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1645,(R Z5591 u106 106),Z1645,Z1645⟩,⟨(R u113 Z2555 113),(R Z6640 u44 44),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3583,(R Z7506 u88 88),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3862,(R Z7655 u88 88),(R u1 Z43 1)⟩,⟨Z1140,(R Z5014 u106 106),Z1140,Z1140⟩,⟨Z1930,Z5756,Z1930,Z1930⟩,⟨(R u103 Z2819 103),Z6853,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z257,(R Z4214 u79 79),(R Z7734 u44 44),Z257⟩,⟨Z1349,(R Z5267 u79 79),Z1349,Z1349⟩,⟨Z2222,(R Z6140 u104 104),Z2222,Z2222⟩,⟨Z3041,Z7105,Z3041,Z3041⟩⟩,⟨⟨Z518,Z4470,(R (R Z7817 u64 64) u104 104),Z518⟩,⟨(R u93 Z1484 93),(R Z5490 u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2435,(R Z6476 u88 88),Z2435,Z2435⟩,⟨Z3357,(R (R Z7336 u44 44) u88 88),Z3357,Z3357⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4695,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1723,(R Z5618 u106 106),Z1723,Z1723⟩,⟨(R u113 Z2602 113),Z6696,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3639,(R Z7532 u44 44),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3884,(R Z7673 u88 88),(R u1 Z91 1)⟩,⟨Z1170,Z5046,Z1170,Z1170⟩,⟨(R Z1973 u104 104),Z5802,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2847,(R Z6873 u64 64),Z2847,Z2847⟩⟩,⟨⟨(R u78 Z291 78),(R Z4251 u79 79),(R Z7750 u44 44),(R u78 Z291 78)⟩,⟨Z1381,(R Z5298 u79 79),Z1381,Z1381⟩,⟨(R (R Z2289 u106 106) u124 124),Z6220,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z7150 u104 104),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨(R Z561 u79 79),(R Z4526 u106 106),(R Z7845 u64 64),(R Z561 u79 79)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5520,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2506 113),(R Z6532 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3469,Z7357,Z3469,Z3469⟩⟩,⟨⟨Z926,(R Z4933 u79 79),Z926,Z926⟩,⟨(R Z1788 u39 39),Z5654,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2666,Z6770,Z2666,Z2666⟩,⟨Z3689,(R Z7567 u88 88),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4078,Z7691,(R u65 Z129 65)⟩,⟨(R (R Z1224 u8 8) u20 20),(R Z5223 u79 79),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2041,Z5976,Z2041,Z2041⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z6971 u88 88),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4346,(R Z7773 u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1412,(R Z5436 u106 106),Z1412,Z1412⟩,⟨(R u109 Z2315 109),Z6352,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3242,(R Z7232 u88 88),Z3242,Z3242⟩⟩,⟨⟨Z594,(R Z4564 u106 106),Z594,Z594⟩,⟨(R u29 Z1567 29),Z5545,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2523 49),(R Z6576 u44 44),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3528,(R Z7387 u64 64),Z3528,Z3528⟩⟩,⟨⟨(R u84 Z1023 84),Z4969,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1830,(R Z5687 u106 106),Z1830,Z1830⟩,⟨(R u62 Z2742 62),(R Z6818 u88 88),(R u62 Z2742 62),(R u62 Z2742 62)⟩,⟨Z3738,(R Z7597 u104 104),Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3762,(R Z7607 u104 104),(R u1 Z4 1)⟩,⟨(R u84 Z1031 84),Z4975,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z1844 u44 44),Z5694,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u62 Z2754 62),(R Z6823 u88 88),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R Z163 u8 8),Z4086,(R Z7697 u104 104),(R Z163 u8 8)⟩,⟨(R u93 Z1281 93),(R Z5229 u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2053 u8 8) u39 39),Z5989,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R u113 Z2927 113),Z6982,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4354,(R Z7778 u44 44),(R u1 Z408 1)⟩,⟨Z1419,Z5443,Z1419,Z1419⟩,⟨(R u109 Z2322 109),(R Z6372 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3259,Z7243,Z3259,Z3259⟩⟩,⟨⟨Z606,Z4576,Z606,Z606⟩,⟨(R u93 Z1583 93),(R Z5566 u106 106),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2528 49),Z6596,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3546,Z7395,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3823,(R Z7643 u88 88),(R u65 Z31 65)⟩,⟨Z1096,Z4997,Z1096,Z1096⟩,⟨(R u45 Z1879 45),(R Z5732 u106 106),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2792,Z6842,Z2792,Z2792⟩⟩,⟨⟨(R u84 Z187 84),(R Z4196 u79 79),Z7720,(R u84 Z187 84)⟩,⟨Z1329,(R (R Z5251 u79 79) u106 106),Z1329,Z1329⟩,⟨Z2161,Z6064,Z2161,Z2161⟩,⟨(R u60 Z3000 60),(R Z7030 u64 64),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u78 Z486 78),Z4428,(R Z7803 u104 104),(R u78 Z486 78)⟩,⟨(R u84 Z1453 84),(R Z5466 u106 106),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2385 45),Z6436,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3320,(R Z7286 u64 64),Z3320,Z3320⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R Z4650 u106 106),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5599,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2575,Z6656,Z2575,Z2575⟩,⟨Z3594,(R (R Z7511 u64 64) u88 88),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3873,(R (R Z7661 u88 88) u104 104),(R u65 Z64 65)⟩,⟨(R Z1147 u88 88),(R Z5022 u106 106),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1945,(R Z5770 u106 106),Z1945,Z1945⟩,⟨Z2828,(R Z6858 u104 104),Z2828,Z2828⟩⟩,⟨⟨(R u72 Z276 72),(R (R Z4226 u79 79) u106 106),Z7739,(R u72 Z276 72)⟩,⟨Z1356,(R Z5273 u79 79),Z1356,Z1356⟩,⟨Z2235,Z6160,Z2235,Z2235⟩,⟨(R Z3047 u124 124),Z7126,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z534,Z4492,(R (R Z7826 u44 44) u64 64),Z534⟩,⟨(R u93 Z1490 93),Z5499,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6496,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3375,Z7343,Z3375,Z3375⟩⟩,⟨⟨Z901,Z4719,Z901,Z901⟩,⟨Z1736,(R Z5632 u106 106),Z1736,Z1736⟩,⟨(R u113 Z2613 113),(R Z6712 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3647,(R Z7542 u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4056 u79 79),(R Z7680 u88 88),(R u1 Z102 1)⟩,⟨Z1193,(R Z5209 u79 79),Z1193,Z1193⟩,⟨(R u103 Z2016 103),Z5813,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2859,(R Z6882 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z4319,Z7756,(R (R Z325 u8 8) u39 39)⟩,⟨Z1389,(R Z5309 u79 79),Z1389,Z1389⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z6248 u88 88),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7183,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u16 Z566 16),Z4534,(R Z7850 u64 64),(R u16 Z566 16)⟩,⟨(R u93 Z1531 93),Z5527,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2511 113),(R Z6541 u44 44),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3491,Z7365,Z3491,Z3491⟩⟩,⟨⟨(R Z959 u20 20),Z4955,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u103 Z1798 103),Z5662,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2681,Z6776,Z2681,Z2681⟩,⟨Z3708,(R Z7575 u88 88),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3769,Z7625,(R u1 Z16 1)⟩,⟨(R (R u84 Z1038 84) u88 88),Z4981,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1852,Z5704,Z1852,Z1852⟩,⟨Z2772,(R (R Z6828 u64 64) u88 88),Z2772,Z2772⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),(R Z4095 u106 106),Z7702,(R (R Z167 u8 8) u20 20)⟩,⟨(R u93 Z1293 93),(R Z5235 u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2083,(R Z6000 u104 104),Z2083,Z2083⟩,⟨Z2946,Z6996,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z441 65),Z4370,Z7784,(R u65 Z441 65)⟩,⟨(R u60 Z1426 60),Z5448,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2329,Z6388,Z2329,Z2329⟩,⟨Z3298,Z7251,Z3298,Z3298⟩⟩,⟨⟨(R Z613 u80 80),(R Z4595 u106 106),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1604 u79 79),Z5573,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u49 Z2532 49),(R Z6612 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3564,Z7491,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3829,(R Z7647 u88 88),(R u1 Z36 1)⟩,⟨Z1108,Z5003,Z1108,Z1108⟩,⟨(R u109 Z1906 109),Z5738,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2808 u39 39),Z6846,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4203 u79 79),Z7725,(R u65 Z221 65)⟩,⟨Z1335,(R Z5257 u79 79),Z1335,Z1335⟩,⟨(R Z2210 u44 44),Z6080,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u60 Z3005 60),Z7066,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u78 Z497 78),(R Z4443 u106 106),(R Z7808 u104 104),(R u78 Z497 78)⟩,⟨(R u29 Z1471 29),Z5472,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2398 45),(R Z6452 u88 88),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3335,(R Z7320 u88 88),Z3335,Z3335⟩⟩,⟨⟨(R u16 Z784 16),(R Z4659 u106 106),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5604,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2579 49),(R Z6672 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3615,Z7519,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3877,(R (R Z7665 u88 88) u104 104),(R u65 Z68 65)⟩,⟨Z1155,Z5028,Z1155,Z1155⟩,⟨Z1956,Z5778,Z1956,Z1956⟩,⟨(R u103 Z2833 103),(R (R Z6862 u64 64) u104 104),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u78 (R u72 Z284 72) 78),(R Z4232 u79 79),(R Z7743 u104 104),(R u78 (R u72 Z284 72) 78)⟩,⟨Z1360,(R Z5280 u79 79),Z1360,Z1360⟩,⟨Z2239,Z6180,Z2239,Z2239⟩,⟨Z3051,(R Z7137 u104 104),Z3051,Z3051⟩⟩,⟨⟨Z546,Z4513,Z7833,Z546⟩,⟨(R u93 Z1497 93),Z5510,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z6508 u44 44),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3417,Z7349,Z3417,Z3417⟩⟩,⟨⟨Z908,(R Z4925 u79 79),Z908,Z908⟩,⟨(R Z1760 u106 106),Z5638,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2617 113),(R Z6756 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3654,(R Z7547 u44 44),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4066,(R (R Z7684 u64 64) u88 88),(R u65 Z116 65)⟩,⟨(R Z1198 u88 88),(R Z5213 u79 79),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u103 Z2023 103),(R Z5849 u106 106),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2867,(R Z6925 u44 44),Z2867,Z2867⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z4327,(R Z7762 u64 64),(R u103 (R u72 Z333 72) 103)⟩,⟨Z1396,Z5425,Z1396,Z1396⟩,⟨(R u45 Z2302 45),(R Z6264 u104 104),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z7212,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u16 Z571 16),Z4540,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u29 Z1554 29),Z5533,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2515 113),Z6556,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3498,(R Z7374 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u84 Z970 84),Z4960,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1818,Z5668,Z1818,Z1818⟩,⟨(R u113 Z2714 113),(R Z6798 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3716,(R Z7581 u44 44),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3794,(R Z7633 u88 88),(R u65 Z22 65)⟩,⟨(R u29 Z1044 29),Z4986,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1859,Z5712,Z1859,Z1859⟩,⟨(R Z2781 u126 126),(R Z6832 u44 44),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u84 Z175 84),Z4103,(R Z7708 u104 104),(R u84 Z175 84)⟩,⟨Z1309,(R (R Z5240 u79 79) u106 106),Z1309,Z1309⟩,⟨(R u109 Z2128 109),Z6012,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u62 Z2965 62),(R Z7010 u104 104),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z459,Z4381,(R Z7790 u64 64),Z459⟩,⟨Z1440,Z5454,Z1440,Z1440⟩,⟨(R u45 Z2334 45),(R Z6404 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R Z3311 u124 124) u126 126),(R Z7266 u104 104),(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4603,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u16 Z1623 16),Z5587,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2552 113),(R (R Z6628 u64 64) u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3575,(R Z7503 u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3859,(R (R Z7652 u88 88) u104 104),(R u1 Z40 1)⟩,⟨Z1119,Z5008,Z1119,Z1119⟩,⟨Z1925,Z5746,Z1925,Z1925⟩,⟨(R Z2812 u39 39),Z6850,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4210 u79 79),(R Z7731 u64 64),(R u65 Z233 65)⟩,⟨Z1344,(R Z5262 u79 79),Z1344,Z1344⟩,⟨Z2218,Z6092,Z2218,Z2218⟩,⟨Z3018,Z7096,Z3018,Z3018⟩⟩,⟨⟨Z512,Z4452,(R Z7812 u104 104),Z512⟩,⟨(R u29 Z1477 29),Z5477,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6465 u44 44) u88 88),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3352,(R Z7333 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u16 (R (R Z803 u8 8) u14 14) 16),Z4691,(R u16 (R (R Z803 u8 8) u14 14) 16),(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5612,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2589 49),Z6684,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3632,Z7526,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z88,Z3881,(R (R Z7670 u44 44) u88 88),Z88⟩,⟨Z1161,(R Z5041 u106 106),Z1161,Z1161⟩,⟨Z1969,(R Z5796 u106 106),Z1969,Z1969⟩,⟨Z2843,(R (R Z6868 u44 44) u64 64),Z2843,Z2843⟩⟩,⟨⟨(R u78 (R u72 Z288 72) 78),(R Z4239 u79 79),(R (R Z7747 u64 64) u104 104),(R u78 (R u72 Z288 72) 78)⟩,⟨Z1370,(R (R Z5293 u79 79) u106 106),Z1370,Z1370⟩,⟨Z2275,Z6200,Z2275,Z2275⟩,⟨(R u60 Z3067 60),(R Z7147 u104 104),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z558,Z4518,(R Z7842 u64 64),Z558⟩,⟨(R u29 Z1502 29),Z5515,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2494 49),Z6521,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3462,(R Z7354 u104 104),Z3462,Z3462⟩⟩,⟨⟨(R u84 Z923 84),(R (R Z4930 u79 79) u106 106),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1765,Z5646,Z1765,Z1765⟩,⟨Z2660,Z6766,Z2660,Z2660⟩,⟨Z3674,Z7559,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4074,Z7688,(R u65 Z126 65)⟩,⟨Z1210,(R Z5218 u79 79),Z1210,Z1210⟩,⟨(R (R u103 Z2027 103) u104 104),Z5865,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R Z2887 u104 104),Z6950,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u72 Z380 72),Z4334,(R Z7770 u104 104),(R u72 Z380 72)⟩,⟨Z1409,Z5432,Z1409,Z1409⟩,⟨(R (R u45 Z2312 45) u61 61),Z6284,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7229 u88 88),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z579,Z4555,Z579,Z579⟩,⟨(R u29 Z1564 29),Z5541,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2519 113),(R Z6568 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3505,(R Z7380 u44 44),Z3505,Z3505⟩⟩,⟨⟨(R u84 Z1017 84),Z4966,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1824,Z5675,Z1824,Z1824⟩,⟨Z2734,(R Z6810 u104 104),Z2734,Z2734⟩,⟨Z3733,(R Z7590 u44 44),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3813,(R Z7639 u88 88),(R u65 Z27 65)⟩,⟨(R u93 Z1082 93),Z4992,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1867 u104 104),Z5719,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2785 u126 126),(R Z6838 u64 64),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u84 Z181 84),Z4119,(R Z7714 u44 44),(R u84 Z181 84)⟩,⟨Z1321,(R Z5246 u79 79),Z1321,Z1321⟩,⟨(R Z2157 u44 44),Z6024,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z7017 u44 44),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R Z480 u14 14),Z4418,(R (R Z7799 u44 44) u104 104),(R Z480 u14 14)⟩,⟨Z1445,Z5459,Z1445,Z1445⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6420 u104 104),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R Z3315 u124 124),(R Z7275 u44 44),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z4608,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5592,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2556 113),(R Z6641 u44 44),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3585,(R Z7507 u88 88),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3863,(R Z7656 u88 88),(R u1 Z44 1)⟩,⟨(R Z1142 u88 88),Z5015,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1936,Z5757,Z1936,Z1936⟩,⟨(R u103 Z2821 103),Z6854,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z266,(R Z4216 u79 79),Z7735,Z266⟩,⟨Z1350,(R Z5268 u79 79),Z1350,Z1350⟩,⟨Z2223,(R Z6144 u44 44),Z2223,Z2223⟩,⟨Z3042,(R (R Z7110 u88 88) u104 104),Z3042,Z3042⟩⟩,⟨⟨Z519,Z4474,(R Z7818 u44 44),Z519⟩,⟨(R u93 Z1485 93),(R Z5493 u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u16 Z2444 16),(R Z6480 u88 88),(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3359,(R Z7338 u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4696,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1725,Z5619,Z1725,Z1725⟩,⟨(R u113 Z2603 113),(R Z6700 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3641,Z7534,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3885,(R Z7674 u88 88),(R u1 Z92 1)⟩,⟨Z1172,Z5047,Z1172,Z1172⟩,⟨(R Z1974 u104 104),Z5803,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2850,Z6874,Z2850,Z2850⟩⟩,⟨⟨(R u78 Z293 78),(R Z4252 u79 79),(R Z7751 u44 44),(R u78 Z293 78)⟩,⟨Z1382,(R Z5299 u79 79),Z1382,Z1382⟩,⟨(R Z2290 u106 106),Z6224,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),Z7164,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨Z562,(R Z4527 u106 106),Z7846,Z562⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5521,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2507 113),Z6533,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3471,Z7359,Z3471,Z3471⟩⟩,⟨⟨Z927,(R Z4936 u79 79),Z927,Z927⟩,⟨Z1789,(R Z5656 u106 106),Z1789,Z1789⟩,⟨(R u84 Z2667 84),(R Z6771 u104 104),(R u84 Z2667 84),(R u84 Z2667 84)⟩,⟨Z3690,(R Z7568 u88 88),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4079,Z7692,(R u65 Z130 65)⟩,⟨(R (R Z1226 u8 8) u20 20),(R Z5224 u79 79),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z2042,Z5980,Z2042,Z2042⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z6972 u88 88),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),Z4347,(R Z7774 u104 104),(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104)⟩,⟨Z1413,Z5437,Z1413,Z1413⟩,⟨(R u109 Z2316 109),(R Z6356 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3244,(R Z7233 u88 88),Z3244,Z3244⟩⟩,⟨⟨Z595,Z4568,Z595,Z595⟩,⟨(R u29 Z1568 29),Z5546,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2524 49),Z6580,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3531,Z7388,Z3531,Z3531⟩⟩,⟨⟨(R u84 Z1024 84),Z4970,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1831,(R Z5688 u106 106),Z1831,Z1831⟩,⟨(R u62 Z2745 62),(R Z6819 u88 88),(R u62 Z2745 62),(R u62 Z2745 62)⟩,⟨Z3739,(R Z7598 u44 44),Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3763,(R Z7608 u104 104),(R u1 Z8 1)⟩,⟨(R u84 Z1035 84),Z4978,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1846,Z5697,Z1846,Z1846⟩,⟨Z2757,(R Z6824 u88 88),Z2757,Z2757⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z4087,(R Z7698 u44 44),(R (R Z164 u8 8) u20 20)⟩,⟨(R u93 Z1286 93),(R Z5230 u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2054 u8 8) u39 39),Z5992,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨(R u113 Z2928 113),(R Z6984 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u1 Z420 1),Z4355,(R Z7779 u44 44),(R u1 Z420 1)⟩,⟨(R u60 Z1420 60),Z5444,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2323 109),(R Z6376 u44 44),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3260,Z7245,Z3260,Z3260⟩⟩,⟨⟨Z607,Z4586,Z607,Z607⟩,⟨(R u93 Z1590 93),(R Z5567 u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2529 49),(R Z6600 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3547,(R Z7396 u64 64),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3825,(R (R Z7644 u88 88) u104 104),(R u65 Z32 65)⟩,⟨Z1101,Z4998,Z1101,Z1101⟩,⟨(R u45 Z1880 45),(R Z5733 u106 106),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2796,Z6843,Z2796,Z2796⟩⟩,⟨⟨(R u1 Z195 1),(R Z4198 u79 79),(R Z7722 u64 64),(R u1 Z195 1)⟩,⟨Z1330,(R Z5252 u79 79),Z1330,Z1330⟩,⟨(R Z2162 u44 44),Z6065,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u60 Z3002 60),(R Z7035 u64 64),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z488,Z4432,(R Z7804 u104 104),Z488⟩,⟨(R u84 Z1456 84),Z5467,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2386 45),Z6440,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3325,(R Z7291 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R u16 Z729 16),(R Z4651 u106 106),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5601 u106 106),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2576 49),Z6660,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3596,Z7512,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3874,(R (R Z7662 u88 88) u104 104),(R u65 Z65 65)⟩,⟨Z1148,Z5023,Z1148,Z1148⟩,⟨Z1946,(R Z5773 u106 106),Z1946,Z1946⟩,⟨(R u103 Z2829 103),(R Z6859 u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u72 Z277 72),(R (R Z4227 u79 79) u106 106),(R Z7740 u64 64),(R u72 Z277 72)⟩,⟨Z1357,(R Z5276 u79 79),Z1357,Z1357⟩,⟨Z2236,Z6164,Z2236,Z2236⟩,⟨(R Z3048 u124 124),Z7132,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z536,Z4496,(R Z7830 u44 44),Z536⟩,⟨(R u93 Z1492 93),Z5502,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2484 u80 80),Z6500,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3382,(R Z7345 u104 104),Z3382,Z3382⟩⟩,⟨⟨(R Z905 u20 20),(R Z4922 u79 79),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1737,(R Z5633 u106 106),Z1737,Z1737⟩,⟨(R u113 Z2614 113),(R Z6752 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3649,(R Z7543 u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4062,(R (R Z7681 u64 64) u88 88),(R u1 Z103 1)⟩,⟨(R Z1195 u88 88),(R Z5210 u79 79),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 Z2019 103),(R Z5842 u106 106),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R Z2862 u64 64),(R Z6883 u64 64),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u72 Z329 72),Z4322,(R Z7758 u64 64),(R u72 Z329 72)⟩,⟨Z1392,Z5420,Z1392,Z1392⟩,⟨(R u45 Z2297 45),Z6252,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z7185,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z567,Z4535,(R Z7851 u64 64),Z567⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5528,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u113 Z2512 113),(R Z6544 u44 44),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3493,(R Z7371 u104 104),Z3493,Z3493⟩⟩,⟨⟨(R Z960 u20 20),Z4956,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u103 Z1808 103),Z5663,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2682 49),(R Z6794 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3710,(R Z7576 u88 88),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3773,(R Z7626 u64 64),(R u1 Z18 1)⟩,⟨(R (R u84 Z1040 84) u88 88),Z4982,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1853,Z5708,Z1853,Z1853⟩,⟨Z2773,Z6829,Z2773,Z2773⟩⟩,⟨⟨(R u72 Z172 72),(R Z4096 u106 106),(R (R Z7705 u44 44) u104 104),(R u72 Z172 72)⟩,⟨(R u93 Z1299 93),(R Z5236 u79 79),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2084 45),(R Z6001 u44 44),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u62 (R u60 Z2958 60) 62),Z6998,(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨(R u65 Z446 65),Z4374,(R Z7786 u64 64),(R u65 Z446 65)⟩,⟨(R u60 Z1429 60),Z5449,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2330 45),Z6392,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3299,Z7252,Z3299,Z3299⟩⟩,⟨⟨(R Z616 u80 80),(R Z4596 u106 106),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1606,Z5576,Z1606,Z1606⟩,⟨(R u113 Z2549 113),(R Z6616 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3566,(R Z7493 u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3830,(R Z7648 u88 88),(R u1 Z37 1)⟩,⟨Z1111,(R Z5005 u106 106),Z1111,Z1111⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5739,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2809,(R Z6847 u64 64),Z2809,Z2809⟩⟩,⟨⟨(R u65 Z226 65),(R Z4204 u79 79),(R Z7726 u64 64),(R u65 Z226 65)⟩,⟨Z1336,(R Z5258 u79 79),Z1336,Z1336⟩,⟨(R Z2211 u44 44),Z6084,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u60 Z3006 60),(R Z7083 u88 88),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z499,(R Z4444 u106 106),(R Z7809 u104 104),Z499⟩,⟨(R u29 Z1473 29),(R Z5474 u106 106),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2409 109),(R Z6456 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3339,Z7323,Z3339,Z3339⟩⟩,⟨⟨(R u16 Z787 16),(R Z4670 u106 106),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5608,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2586 49),Z6676,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3617,Z7522,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3878,(R (R (R Z7666 u64 64) u88 88) u104 104),(R u65 Z69 65)⟩,⟨Z1157,(R Z5036 u106 106),Z1157,Z1157⟩,⟨Z1957,Z5779,Z1957,Z1957⟩,⟨Z2835,(R Z6863 u44 44),Z2835,Z2835⟩⟩,⟨⟨(R u72 Z285 72),(R Z4234 u79 79),(R Z7744 u104 104),(R u72 Z285 72)⟩,⟨Z1362,(R Z5281 u79 79),Z1362,Z1362⟩,⟨Z2240,Z6184,Z2240,Z2240⟩,⟨(R u60 Z3054 60),Z7140,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z547,Z4514,Z7835,Z547⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5511,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u49 Z2490 49),Z6512,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3422,Z7350,Z3422,Z3422⟩⟩,⟨⟨(R u84 Z920 84),(R Z4926 u79 79),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1761,Z5639,Z1761,Z1761⟩,⟨Z2628,(R Z6757 u44 44),Z2628,Z2628⟩,⟨Z3656,Z7552,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4069,(R Z7685 u88 88),(R u65 Z117 65)⟩,⟨(R Z1199 u88 88),(R (R Z5215 u79 79) u106 106),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R u103 Z2024 103) u104 104),Z5853,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2868,(R Z6947 u88 88),Z2868,Z2868⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z4328,(R Z7767 u64 64),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1406,Z5426,Z1406,Z1406⟩,⟨(R u45 Z2303 45),Z6272,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z7219 u104 104),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z573,Z4550,Z573,Z573⟩,⟨(R u29 Z1555 29),(R Z5535 u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2516 113),Z6557,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3500,(R (R Z7376 u64 64) u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u84 Z972 84),Z4961,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1819,Z5671,Z1819,Z1819⟩,⟨(R u113 Z2720 113),(R Z6806 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3718,Z7585,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3795,(R (R Z7635 u88 88) u104 104),(R u65 Z23 65)⟩,⟨(R u93 Z1070 93),Z4987,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1860,Z5713,Z1860,Z1860⟩,⟨(R Z2782 u126 126),Z6834,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u72 Z178 72),Z4104,(R Z7709 u104 104),(R u72 Z178 72)⟩,⟨Z1315,(R Z5241 u79 79),Z1315,Z1315⟩,⟨(R Z2133 u106 106),Z6016,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R Z7011 u104 104),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z469,Z4383,(R Z7795 u64 64),Z469⟩,⟨(R u84 Z1441 84),Z5455,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6408,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨(R (R Z3312 u124 124) u126 126),(R Z7267 u104 104),(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4604,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R Z1628 u64 64),Z5588,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2553 113),(R Z6632 u44 44),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3579,(R (R Z7504 u88 88) u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3860,(R (R Z7653 u44 44) u88 88),(R u1 Z41 1)⟩,⟨Z1120,Z5011,Z1120,Z1120⟩,⟨Z1927,Z5749,Z1927,Z1927⟩,⟨Z2815,Z6851,Z2815,Z2815⟩⟩,⟨⟨(R Z244 u77 77),(R Z4211 u79 79),(R Z7732 u64 64),(R Z244 u77 77)⟩,⟨Z1347,(R Z5263 u79 79),Z1347,Z1347⟩,⟨Z2219,Z6096,Z2219,Z2219⟩,⟨Z3037,Z7097,Z3037,Z3037⟩⟩,⟨⟨Z513,Z4454,(R Z7813 u104 104),Z513⟩,⟨(R u29 Z1480 29),Z5480,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u109 Z2420 109),(R (R Z6468 u44 44) u88 88),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3353,(R Z7334 u88 88),Z3353,Z3353⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4693,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5613,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2590 49),(R Z6688 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3633,(R Z7530 u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3882,(R (R Z7671 u44 44) u88 88),(R u1 Z89 1)⟩,⟨Z1167,Z5042,Z1167,Z1167⟩,⟨(R Z1971 u104 104),(R Z5797 u106 106),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2844,Z6869,Z2844,Z2844⟩⟩,⟨⟨(R u72 Z289 72),(R Z4240 u79 79),(R Z7748 u44 44),(R u72 Z289 72)⟩,⟨Z1375,(R (R Z5294 u79 79) u106 106),Z1375,Z1375⟩,⟨Z2277,Z6212,Z2277,Z2277⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R Z7148 u104 104),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨(R Z559 u79 79),Z4519,Z7843,(R Z559 u79 79)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5516,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u49 Z2495 49),Z6524,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3463,(R Z7355 u44 44),Z3463,Z3463⟩⟩,⟨⟨(R u84 Z924 84),(R Z4931 u79 79),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1786 u39 39),Z5649,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u84 Z2661 84),(R Z6767 u88 88),(R u84 Z2661 84),(R u84 Z2661 84)⟩,⟨Z3675,(R Z7560 u64 64),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4075,(R Z7689 u104 104),(R u65 Z127 65)⟩,⟨Z1216,(R Z5221 u79 79),Z1216,Z1216⟩,⟨(R (R u103 Z2028 103) u104 104),Z5956,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z6951 u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4336,(R Z7771 u104 104),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1410,Z5433,Z1410,Z1410⟩,⟨(R u109 Z2313 109),Z6288,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7230 u88 88) u104 104),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u16 Z582 16),Z4556,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 Z1565 29),Z5542,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2521 113),(R Z6572 u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3506,(R Z7381 u44 44),Z3506,Z3506⟩⟩,⟨⟨(R u84 Z1018 84),Z4967,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1825,Z5676,Z1825,Z1825⟩,⟨Z2737,Z6813,Z2737,Z2737⟩,⟨Z3735,Z7592,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3816,(R Z7640 u88 88),(R u65 Z28 65)⟩,⟨(R u93 Z1083 93),Z4993,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1869 u104 104),Z5720,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R Z2786 u126 126),Z6839,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u84 (R u72 Z184 72) 84),Z4120,(R Z7715 u44 44),(R u84 (R u72 Z184 72) 84)⟩,⟨Z1322,(R Z5247 u79 79),Z1322,Z1322⟩,⟨(R Z2158 u44 44),(R Z6028 u64 64),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R (R Z2997 u106 106) u126 126),(R Z7019 u44 44),(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨(R Z481 u14 14),Z4422,(R (R Z7800 u44 44) u104 104),(R Z481 u14 14)⟩,⟨(R u84 Z1447 84),Z5460,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6424 u44 44),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R (R Z3316 u124 124) u126 126),Z7278,(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),Z4618,(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R Z1654 u88 88),Z5593,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2557 113),(R Z6644 u44 44),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3586,(R Z7508 u88 88),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3864,(R Z7657 u88 88),(R u1 Z45 1)⟩,⟨(R Z1143 u88 88),Z5016,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1937,Z5760,Z1937,Z1937⟩,⟨Z2822,(R Z6855 u64 64),Z2822,Z2822⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),(R Z4218 u79 79),Z7736,(R (R Z271 u8 8) u14 14)⟩,⟨Z1353,(R (R Z5270 u79 79) u106 106),Z1353,Z1353⟩,⟨Z2224,Z6148,Z2224,Z2224⟩,⟨Z3043,Z7118,Z3043,Z3043⟩⟩,⟨⟨Z522,Z4476,(R Z7820 u44 44),Z522⟩,⟨(R u93 Z1486 93),Z5494,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z6484 u88 88),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3366,(R Z7340 u88 88),Z3366,Z3366⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4707,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1729,Z5620,Z1729,Z1729⟩,⟨(R u113 Z2604 113),Z6704,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3642,(R (R Z7539 u44 44) u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3886,(R (R Z7677 u64 64) u88 88),(R u1 Z99 1)⟩,⟨Z1186,Z5050,Z1186,Z1186⟩,⟨Z1975,Z5806,Z1975,Z1975⟩,⟨Z2852,Z6875,Z2852,Z2852⟩⟩,⟨⟨Z300,Z4314,(R Z7752 u44 44),Z300⟩,⟨Z1383,(R Z5302 u79 79),Z1383,Z1383⟩,⟨(R (R Z2291 u106 106) u124 124),Z6228,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),Z7165,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨(R Z563 u79 79),(R Z4528 u106 106),(R Z7847 u64 64),(R Z563 u79 79)⟩,⟨(R u93 Z1527 93),Z5522,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2508 113),Z6536,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3472,Z7360,Z3472,Z3472⟩⟩,⟨⟨Z934,Z4952,Z934,Z934⟩,⟨(R Z1791 u39 39),Z5657,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u84 Z2670 84),(R Z6772 u44 44),(R u84 Z2670 84),(R u84 Z2670 84)⟩,⟨Z3691,(R (R Z7570 u88 88) u104 104),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z141,Z4080,Z7693,Z141⟩,⟨(R (R Z1227 u8 8) u20 20),(R Z5225 u79 79),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨Z2044,(R Z5981 u88 88),Z2044,Z2044⟩,⟨Z2893,(R Z6973 u88 88),Z2893,Z2893⟩⟩,⟨⟨(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),Z4350,(R (R Z7775 u64 64) u104 104),(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104)⟩,⟨Z1414,Z5438,Z1414,Z1414⟩,⟨(R u109 Z2318 109),Z6360,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3245,(R Z7234 u88 88),Z3245,Z3245⟩⟩,⟨⟨Z600,Z4570,Z600,Z600⟩,⟨(R u29 Z1569 29),Z5550,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2525 49),Z6584,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3536,Z7389,Z3536,Z3536⟩⟩,⟨⟨(R u84 Z1025 84),(R Z4972 u106 106),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1834,(R Z5689 u106 106),Z1834,Z1834⟩,⟨(R u62 Z2748 62),(R Z6820 u88 88),(R u62 Z2748 62),(R u62 Z2748 62)⟩,⟨Z3756,Z7600,Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3765,(R (R Z7611 u64 64) u104 104),(R u1 Z12 1)⟩,⟨(R (R u84 Z1036 84) u88 88),Z4979,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1847,Z5698,Z1847,Z1847⟩,⟨Z2763,(R Z6825 u88 88),Z2763,Z2763⟩⟩,⟨⟨(R Z165 u20 20),Z4088,Z7699,(R Z165 u20 20)⟩,⟨(R u93 Z1287 93),(R Z5231 u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2055 u8 8) u39 39),Z5993,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R u113 Z2933 113),Z6987,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4356,(R (R Z7781 u44 44) u64 64),(R u65 Z434 65)⟩,⟨(R u60 Z1423 60),Z5445,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2325 109),Z6380,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3261,Z7248,Z3261,Z3261⟩⟩,⟨⟨Z611,Z4587,Z611,Z611⟩,⟨(R u93 Z1592 93),(R Z5568 u106 106),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2530 49),(R (R Z6604 u44 44) u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3550,(R Z7397 u64 64),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3826,(R (R Z7645 u44 44) u88 88),(R u65 Z34 65)⟩,⟨Z1102,Z5001,Z1102,Z1102⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5734 u106 106),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2802,Z6844,Z2802,Z2802⟩⟩,⟨⟨(R u1 Z206 1),(R Z4200 u79 79),Z7723,(R u1 Z206 1)⟩,⟨Z1332,(R Z5253 u79 79),Z1332,Z1332⟩,⟨Z2189,Z6068,Z2189,Z2189⟩,⟨(R u60 Z3003 60),Z7055,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u78 Z491 78),Z4436,(R Z7805 u104 104),(R u78 Z491 78)⟩,⟨(R Z1462 u124 124),Z5468,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2394 45),Z6444,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3328,(R Z7308 u88 88),Z3328,Z3328⟩⟩,⟨⟨Z750,(R Z4655 u106 106),Z750,Z750⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5602,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2577 49),Z6664,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3613,(R Z7514 u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3875,(R (R Z7663 u88 88) u104 104),(R u65 Z66 65)⟩,⟨Z1152,Z5024,Z1152,Z1152⟩,⟨Z1948,Z5774,Z1948,Z1948⟩,⟨(R u103 Z2830 103),(R Z6860 u104 104),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u78 Z281 78),(R (R Z4228 u79 79) u106 106),(R (R Z7741 u44 44) u104 104),(R u78 Z281 78)⟩,⟨Z1358,(R (R Z5278 u79 79) u106 106),Z1358,Z1358⟩,⟨Z2237,(R Z6168 u64 64),Z2237,Z2237⟩,⟨(R Z3049 u124 124),Z7133,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z541,Z4510,(R (R Z7831 u44 44) u64 64),Z541⟩,⟨(R u93 Z1493 93),Z5505,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6501 u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3385,(R Z7346 u44 44),Z3385,Z3385⟩⟩,⟨⟨(R Z906 u20 20),(R Z4923 u79 79),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1751,(R Z5634 u106 106),Z1751,Z1751⟩,⟨(R u113 Z2615 113),Z6754,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3651,(R Z7544 u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4063,(R Z7682 u88 88),(R u1 Z104 1)⟩,⟨(R Z1196 u88 88),(R Z5211 u79 79),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u103 Z2021 103),(R Z5843 u106 106),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R Z2864 u64 64),Z6907,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z4323,Z7760,(R u103 (R u72 Z330 72) 103)⟩,⟨Z1394,Z5421,Z1394,Z1394⟩,⟨(R u45 Z2298 45),Z6256,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7203 u88 88),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z568,Z4536,(R Z7852 u64 64),Z568⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5531,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u113 Z2513 113),Z6548,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3495,(R Z7372 u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u84 Z967 84),Z4957,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u103 Z1809 103),Z5666,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2694 49),Z6796,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3712,Z7578,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3774,Z7630,(R u65 Z19 65)⟩,⟨(R (R u84 Z1041 84) u88 88),(R Z4984 u106 106),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1854,(R Z5710 u106 106),Z1854,Z1854⟩,⟨Z2776,Z6830,Z2776,Z2776⟩⟩,⟨⟨(R u84 (R u72 Z173 72) 84),Z4099,(R Z7706 u104 104),(R u84 (R u72 Z173 72) 84)⟩,⟨Z1304,(R Z5237 u79 79),Z1304,Z1304⟩,⟨(R u109 Z2121 109),(R Z6004 u44 44),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u62 (R u60 Z2959 60) 62),Z7004,(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨(R u65 Z447 65),Z4375,Z7788,(R u65 Z447 65)⟩,⟨(R u60 Z1432 60),Z5450,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2331 45),Z6396,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3300,(R Z7257 u104 104),Z3300,Z3300⟩⟩,⟨⟨(R Z617 u80 80),Z4599,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u16 Z1614 16),Z5577,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u113 Z2550 113),(R Z6620 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3570,(R Z7501 u88 88),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3854,(R Z7649 u88 88),(R u1 Z38 1)⟩,⟨Z1114,Z5006,Z1114,Z1114⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5742,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2810 u39 39),(R Z6848 u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4206 u79 79),Z7727,(R u65 Z227 65)⟩,⟨Z1341,(R Z5259 u79 79),Z1341,Z1341⟩,⟨(R Z2212 u44 44),Z6088,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u60 Z3007 60),Z7085,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R u78 Z502 78),Z4447,(R Z7810 u104 104),(R u78 Z502 78)⟩,⟨(R u29 Z1474 29),Z5475,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6460 u88 88),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3341,(R Z7324 u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u16 Z796 16),(R Z4671 u106 106),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5610 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2587 49),Z6680,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3619,(R Z7523 u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3879,(R (R Z7667 u44 44) u88 88),(R u65 Z70 65)⟩,⟨Z1158,(R Z5037 u106 106),Z1158,Z1158⟩,⟨Z1967,Z5782,Z1967,Z1967⟩,⟨Z2840,(R Z6864 u44 44),Z2840,Z2840⟩⟩,⟨⟨(R u72 Z286 72),(R Z4235 u79 79),(R Z7745 u104 104),(R u72 Z286 72)⟩,⟨Z1368,(R Z5284 u79 79),Z1368,Z1368⟩,⟨Z2241,Z6192,Z2241,Z2241⟩,⟨(R u60 Z3056 60),(R (R Z7145 u44 44) u104 104),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z548,Z4515,(R Z7836 u64 64),Z548⟩,⟨Z1500,Z5512,Z1500,Z1500⟩,⟨(R u49 Z2491 49),Z6516,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3427,Z7351,Z3427,Z3427⟩⟩,⟨⟨(R u84 Z921 84),(R Z4927 u79 79),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1762 u106 106),Z5642,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u60 Z2645 60),Z6759,(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3671,Z7553,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4070,(R (R Z7686 u64 64) u88 88),(R u65 Z118 65)⟩,⟨Z1203,(R Z5216 u79 79),Z1203,Z1203⟩,⟨(R (R u103 Z2025 103) u104 104),Z5856,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2871,Z6948,Z2871,Z2871⟩⟩,⟨⟨(R u103 Z342 103),Z4330,(R Z7768 u64 64),(R u103 Z342 103)⟩,⟨Z1407,Z5427,Z1407,Z1407⟩,⟨(R u45 Z2305 45),Z6276,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3211,(R Z7227 u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u16 Z576 16),Z4552,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u29 Z1556 29),Z5536,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2517 113),Z6560,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3501,(R Z7378 u44 44),Z3501,Z3501⟩⟩,⟨⟨Z979,Z4962,Z979,Z979⟩,⟨Z1821,(R Z5673 u106 106),Z1821,Z1821⟩,⟨(R u113 Z2726 113),Z6808,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3719,Z7588,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3799,(R (R Z7636 u44 44) u88 88),(R u65 Z25 65)⟩,⟨(R u93 Z1076 93),Z4990,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1864,Z5716,Z1864,Z1864⟩,⟨Z2783,Z6835,Z2783,Z2783⟩⟩,⟨⟨(R u84 (R u72 Z179 72) 84),Z4108,(R (R Z7711 u64 64) u104 104),(R u84 (R u72 Z179 72) 84)⟩,⟨Z1316,(R Z5242 u79 79),Z1316,Z1316⟩,⟨Z2145,Z6017,Z2145,Z2145⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z7013 u104 104),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z475,Z4402,(R (R Z7797 u44 44) u104 104),Z475⟩,⟨Z1442,(R Z5457 u106 106),Z1442,Z1442⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6412,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨(R (R Z3313 u124 124) u126 126),(R Z7268 u104 104),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨(R u78 Z714 78),Z4606,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1639,Z5589,Z1639,Z1639⟩,⟨(R u113 Z2554 113),(R Z6636 u44 44),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3581,(R (R Z7505 u44 44) u88 88),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3861,(R Z7654 u88 88),(R u1 Z42 1)⟩,⟨Z1121,Z5012,Z1121,Z1121⟩,⟨Z1928,Z5755,Z1928,Z1928⟩,⟨(R u103 Z2816 103),Z6852,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z247,(R Z4212 u79 79),(R Z7733 u104 104),Z247⟩,⟨Z1348,(R Z5264 u79 79),Z1348,Z1348⟩,⟨Z2220,Z6132,Z2220,Z2220⟩,⟨Z3038,(R Z7099 u104 104),Z3038,Z3038⟩⟩,⟨⟨Z517,Z4466,(R (R Z7816 u64 64) u104 104),Z517⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5489 u106 106),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6472 u88 88),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3355,(R (R Z7335 u88 88) u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4694,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1712,Z5616,Z1712,Z1712⟩,⟨(R u49 Z2591 49),Z6692,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3635,(R Z7531 u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3883,(R (R (R Z7672 u44 44) u64 64) u88 88),(R u1 Z90 1)⟩,⟨Z1169,Z5043,Z1169,Z1169⟩,⟨(R Z1972 u104 104),(R Z5798 u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2846,Z6871,Z2846,Z2846⟩⟩,⟨⟨(R u78 Z290 78),(R Z4250 u79 79),(R Z7749 u44 44),(R u78 Z290 78)⟩,⟨Z1380,(R (R Z5297 u79 79) u106 106),Z1380,Z1380⟩,⟨Z2286,Z6216,Z2286,Z2286⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7149 u104 104),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R Z560 u79 79),Z4520,Z7844,(R Z560 u79 79)⟩,⟨(R u29 Z1505 29),Z5517,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2505 49),Z6528,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3465,Z7356,Z3465,Z3465⟩⟩,⟨⟨(R u84 Z925 84),(R Z4932 u79 79),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R Z1787 u39 39),Z5653,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u84 Z2664 84),Z6769,(R u84 Z2664 84),(R u84 Z2664 84)⟩,⟨Z3677,(R Z7565 u64 64),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4076,(R Z7690 u44 44),(R u65 Z128 65)⟩,⟨(R (R Z1222 u8 8) u20 20),(R Z5222 u79 79),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u103 Z2029 103),Z5968,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R (R Z2890 u88 88) u104 104),Z6956,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),(R Z4343 u106 106),(R Z7772 u104 104),(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨Z1411,Z5434,Z1411,Z1411⟩,⟨(R u109 Z2314 109),(R Z6292 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3237 u61 61),(R (R Z7231 u44 44) u88 88),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z593,(R Z4563 u106 106),Z593,Z593⟩,⟨(R u29 Z1566 29),(R Z5544 u106 106),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2522,(R Z6573 u44 44),Z2522,Z2522⟩,⟨Z3527,Z7383,Z3527,Z3527⟩⟩,⟨⟨(R u84 Z1019 84),Z4968,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1828,Z5679,Z1828,Z1828⟩,⟨Z2738,Z6815,Z2738,Z2738⟩,⟨Z3737,Z7594,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3817,(R Z7641 u88 88),(R u65 Z29 65)⟩,⟨Z1091,(R Z4995 u106 106),Z1091,Z1091⟩,⟨(R Z1870 u104 104),Z5721,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2787,(R Z6840 u104 104),Z2787,Z2787⟩⟩,⟨⟨(R u72 Z185 72),(R Z4194 u79 79),(R (R Z7717 u44 44) u64 64),(R u72 Z185 72)⟩,⟨Z1323,(R Z5248 u79 79),Z1323,Z1323⟩,⟨(R Z2159 u44 44),Z6048,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z7028,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z483,Z4426,(R (R Z7801 u44 44) u104 104),Z483⟩,⟨(R u84 Z1450 84),Z5463,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2382,Z6428,Z2382,Z2382⟩,⟨Z3318,Z7284,Z3318,Z3318⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),Z4619,(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R Z1655 u80 80),Z5594,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2558 113),(R Z6648 u44 44),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3589,(R Z7509 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3866,(R (R Z7659 u64 64) u88 88),(R u65 Z62 65)⟩,⟨(R Z1144 u88 88),Z5017,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1940,(R Z5768 u106 106),Z1940,Z1940⟩,⟨(R u103 Z2823 103),(R (R Z6856 u44 44) u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R Z4219 u79 79),Z7737,(R (R Z273 u8 8) u14 14)⟩,⟨Z1354,(R Z5271 u79 79),Z1354,Z1354⟩,⟨Z2225,Z6152,Z2225,Z2225⟩,⟨Z3044,(R Z7120 u104 104),Z3044,Z3044⟩⟩,⟨⟨Z530,Z4479,(R Z7824 u44 44),Z530⟩,⟨(R u93 Z1488 93),Z5495,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2467,(R Z6488 u88 88),Z2467,Z2467⟩,⟨Z3370,(R Z7341 u88 88),Z3370,Z3370⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4708,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1730,Z5621,Z1730,Z1730⟩,⟨(R u113 Z2605 113),(R Z6705 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3644,(R Z7540 u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4054 u79 79),(R Z7678 u88 88),(R u1 Z100 1)⟩,⟨Z1190,Z5053,Z1190,Z1190⟩,⟨(R Z1976 u104 104),Z5807,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2853,Z6876,Z2853,Z2853⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4315,(R (R Z7753 u44 44) u64 64),(R (R Z323 u8 8) u39 39)⟩,⟨Z1384,(R Z5303 u79 79),Z1384,Z1384⟩,⟨(R (R Z2292 u106 106) u124 124),Z6240,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7179,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z564 u79 79),Z4531,(R Z7848 u64 64),(R Z564 u79 79)⟩,⟨(R u93 Z1528 93),Z5523,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2509 113),(R Z6537 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3488,(R Z7362 u104 104),Z3488,Z3488⟩⟩,⟨⟨Z936,Z4953,Z936,Z936⟩,⟨(R u103 Z1796 103),Z5658,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u84 Z2673 84),Z6774,(R u84 Z2673 84),(R u84 Z2673 84)⟩,⟨Z3696,(R (R Z7571 u44 44) u88 88),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z150,Z4082,Z7694,Z150⟩,⟨Z1254,(R Z5226 u79 79),Z1254,Z1254⟩,⟨Z2047,(R Z5984 u88 88),Z2047,Z2047⟩,⟨(R u49 Z2895 49),(R (R Z6974 u88 88) u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),Z4351,(R Z7776 u44 44),(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104)⟩,⟨Z1416,Z5439,Z1416,Z1416⟩,⟨(R u109 Z2319 109),Z6364,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3246,(R Z7240 u104 104),Z3246,Z3246⟩⟩,⟨⟨Z601,Z4572,Z601,Z601⟩,⟨(R u93 Z1580 93),(R Z5552 u106 106),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2526 49),Z6588,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3540,Z7390,Z3540,Z3540⟩⟩,⟨⟨(R u84 Z1029 84),Z4973,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1837,(R Z5692 u106 106),Z1837,Z1837⟩,⟨(R u62 Z2749 62),(R (R Z6821 u88 88) u104 104),(R u62 Z2749 62),(R u62 Z2749 62)⟩,⟨Z3758,(R (R Z7605 u44 44) u104 104),Z3758,Z3758⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38438 ok38438)
