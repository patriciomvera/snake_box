import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s28552 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195253) (lf 8560036937906308562980) (lf 57349)) (node (lf 3154485291) (lf 954848888546983964) (lf 3154485291) (lf 3154485291)) (node (lf 48933166964745) (lf 1130500272888872972) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315742797) (lf 130851011411976) (lf 7315742797) (lf 7315742797))) (node (node (lf 2751668233) (lf 918841536836894748) (lf 114362363347012) (lf 2751668233)) (node (lf 3288719405) (lf 864790088797028392) (lf 3288719405) (lf 3288719405)) (node (lf 123159329734856) (lf 85222218203158) (lf 123159329734856) (lf 123159329734856)) (node (lf 17114783987) (lf 9395961868) (lf 17114783987) (lf 17114783987))) (node (node (lf 46732801155093) (lf 864791194952532022) (lf 46732801155093) (lf 46732801155093)) (node (lf 135801968320663) (lf 7896017207143898185774) (lf 135801968320663) (lf 135801968320663)) (node (lf 761931) (lf 1130533259983028262) (lf 761931) (lf 761931)) (node (lf 3383707) (lf 1062977064938602600) (lf 3383707) (lf 3383707))) (node (node (lf 1279072875734867988) (lf 7822122132363240767512) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 17114341567) (lf 7822320312737077985344) (lf 17114341567) (lf 17114341567)) (node (lf 1925315) (lf 138004547862616) (lf 1925315) (lf 1925315)) (node (lf 3440961) (lf 17181212708) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597579) (lf 3506557) (lf 1153049058962374692) (lf 1597579)) (node (lf 59926672416781) (lf 7895990175650529263644) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107132035209) (lf 2056334) (lf 128107132035209) (lf 128107132035209)) (node (lf 909415) (lf 8707610875103090622472) (lf 909415) (lf 909415))) (node (node (lf 11476787339) (lf 107215269134376) (lf 140750776631366) (lf 11476787339)) (node (lf 106114751783085) (lf 1144019866924613672) (lf 106114751783085) (lf 106114751783085)) (node (lf 64327135043605) (lf 16845930564) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248985321) (lf 140746884317196) (lf 17248985321) (lf 17248985321))) (node (node (lf 117108525670533) (lf 954868679756505152) (lf 117108525670533) (lf 117108525670533)) (node (lf 417835) (lf 8265060175009817395246) (lf 417835) (lf 417835)) (node (lf 1663131) (lf 1130533260654116912) (lf 1663131) (lf 1663131)) (node (lf 3326231) (lf 1062930883168370708) (lf 3326231) (lf 3326231))) (node (node (lf 303139) (lf 7527046284777389129752) (lf 303139) (lf 303139)) (node (lf 1153027620231151792) (lf 7896161336625625464904) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16443580645) (lf 1108016360619688046) (lf 16443580645) (lf 16443580645)) (node (lf 3391821) (lf 129754184122416) (lf 3391821) (lf 3391821)))) (node (node (node (lf 10000343173) (lf 819744752580083736) (lf 9003056034351061729318) (lf 10000343173)) (node (lf 6936768500368374268044) (lf 7527136358968959959068) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928551661581) (lf 138005219229814) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315726385) (lf 9076680864566774104072) (lf 7315726385) (lf 7315726385))) (node (node (lf 112711552966797) (lf 918828892922937388) (lf 1062977062656868440) (lf 112711552966797)) (node (lf 64324987412501) (lf 7379508371979579588652) (lf 64324987412501) (lf 64324987412501)) (node (lf 48934106488855) (lf 2097307) (lf 48934106488855) (lf 48934106488855)) (node (lf 210015244697662) (lf 13288718406) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 5838921751) (lf 1008916280780783688) (lf 5838921751) (lf 5838921751)) (node (lf 2056347) (lf 7527172400960118521908) (lf 2056347) (lf 2056347)) (node (lf 14832804045) (lf 1130533261996294212) (lf 14832804045) (lf 14832804045)) (node (lf 3195173) (lf 17181098006) (lf 3195173) (lf 3195173))) (node (node (lf 810742502000967812) (lf 8264952076524132401176) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 117111747322053) (lf 10402988040) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449927751) (lf 891790800672309256) (lf 7449927751) (lf 7449927751)) (node (lf 3293529) (lf 127556637229126) (lf 3293529) (lf 3293529)))) (node (node (node (lf 9597689991) (lf 1143997876692082712) (lf 114361021169712) (lf 9597689991)) (node (lf 97318524477583) (lf 9371909845535072895004) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854109071898132676) (lf 1044920335634071572) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7852564533) (lf 9076842994153359736840) (lf 7852564533) (lf 7852564533))) (node (node (lf 149536802701320) (lf 1008901980485607470) (lf 149536802701320) (lf 149536802701320)) (node (lf 65424633258023) (lf 9371810775139363586092) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076798001593970114710) (lf 1130537657895387172) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304291655872) (lf 140749300678704) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 48929945346069) (lf 1144030862041055299) (lf 48929945346069) (lf 48929945346069)) (node (lf 12685058221) (lf 8265006136212335362102) (lf 12685058221) (lf 12685058221)) (node (lf 140752589668572) (lf 1130537660177088582) (lf 140752589668572) (lf 140752589668572)) (node (lf 3408175) (lf 114359276339222) (lf 3408175) (lf 3408175))) (node (node (lf 819750800901554310) (lf 7896107267041817853976) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6912794631) (lf 1130531058946473992) (lf 6912794631) (lf 6912794631)) (node (lf 7047028777) (lf 6493929528659879837704) (lf 7047028777) (lf 7047028777)) (node (lf 3162467) (lf 2097240) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211639) (lf 8707655926492527198244) (lf 77978150488493595035746308)) (node (lf 11745468587) (lf 6715389547731715719196) (lf 11745468587) (lf 11745468587)) (node (lf 57729259970569) (lf 137998105247756) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315497005) (lf 7305649318299359805448) (lf 7315497005) (lf 7315497005))) (node (node (lf 79791760605869319544422404) (lf 1008892084880957468) (lf 1062957271447437380) (lf 79791760605869319544422404)) (node (lf 4362477615) (lf 1008905279020367912) (lf 4362477615) (lf 4362477615)) (node (lf 16309199059) (lf 1130534358420930582) (lf 16309199059) (lf 16309199059)) (node (lf 17114783959) (lf 17181016076) (lf 17114783959) (lf 17114783959))) (node (node (lf 83418980732527781374738436) (lf 954863187500105782) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1499317) (lf 7379517380278345973806) (lf 1499317) (lf 1499317)) (node (lf 1810643) (lf 140748629696550) (lf 1810643) (lf 1810643)) (node (lf 3326217) (lf 1153003977911222292) (lf 3326217) (lf 3326217))) (node (node (lf 121506572181645) (lf 810731499300388888) (lf 121506572181645) (lf 121506572181645)) (node (lf 1144019871287656622) (lf 7822338327135587500096) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 8929278100447367282850) (lf 17181139032) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3547567) (lf 13960003622) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 3408255) (lf 8707655927592038826022) (lf 1089541)) (node (lf 97318390292645) (lf 7527082315773431414812) (lf 97318390292645) (lf 97318390292645)) (node (lf 1044949476249747592) (lf 107762542559300) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 8523735147) (lf 7231916385199915925512) (lf 8523735147) (lf 8523735147))) (node (node (lf 1155085) (lf 116559171977256) (lf 9076897071433748742214) (lf 1155085)) (node (lf 105564995961004) (lf 1144024264971190312) (lf 105564995961004) (lf 105564995961004)) (node (lf 117112149942421) (lf 2056400) (lf 117112149942421) (lf 117112149942421)) (node (lf 140753999134952) (lf 1071938084704993300) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 7822122132367603810436) (lf 1008911876090232867) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1548459) (lf 8265105211006091182126) (lf 1548459) (lf 1548459)) (node (lf 6510321741) (lf 1130538758212337712) (lf 6510321741) (lf 6510321741)) (node (lf 3391773) (lf 1153052356423565332) (lf 3391773) (lf 3391773))) (node (node (lf 1351843) (lf 9371720692151699734552) (lf 1351843) (lf 1351843)) (node (lf 614467) (lf 8265096220299510841420) (lf 614467) (lf 614467)) (node (lf 15906676933) (lf 140753998405750) (lf 15906676933) (lf 15906676933)) (node (lf 3359055) (lf 17181311024) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11074117765) (lf 878307490654584856) (lf 882802289893998640) (lf 11074117765)) (node (lf 8707709974640019669132) (lf 9371810766343270563868) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724082885) (lf 10403086356) (lf 114912724082885) (lf 114912724082885)) (node (lf 202317388120112) (lf 8560181037701221892104) (lf 202317388120112) (lf 202317388120112))) (node (node (lf 918828892453707914) (lf 1008900880973791267) (lf 1108019656671527000) (lf 918828892453707914)) (node (lf 12148170917) (lf 8264952087519248678956) (lf 12148170917) (lf 12148170917)) (node (lf 12618104419557713788998) (lf 792723704772952100) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 141304358953151) (lf 15838855276) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 118207768879239) (lf 954875284275494988) (lf 118207768879239) (lf 118207768879239)) (node (lf 4362575917) (lf 7822338320538517733428) (lf 4362575917) (lf 4362575917)) (node (lf 17114603743) (lf 1130538759554515012) (lf 17114603743) (lf 17114603743)) (node (lf 3162407) (lf 8560027923010472411158) (lf 3162407) (lf 3162407))) (node (node (lf 1368103) (lf 7527091320773662916632) (lf 1368103) (lf 1368103)) (node (lf 125907571875973) (lf 747682759421771784) (lf 125907571875973) (lf 125907571875973)) (node (lf 6912794663) (lf 1071934785767456776) (lf 6912794663) (lf 6912794663)) (node (lf 3440987) (lf 1704024) (lf 3440987) (lf 3440987)))) (node (node (node (lf 10134610055) (lf 774708756574732316) (lf 140751448440880) (lf 10134610055)) (node (lf 131403519221903) (lf 900814488306286632) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854107422429315212) (lf 1130537656821645332) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16443662517) (lf 1153052355618258952) (lf 16443662517) (lf 16443662517))) (node (node (lf 1543675923) (lf 878307492533633076) (lf 1543675923) (lf 1543675923)) (node (lf 11437512784544503578662) (lf 8265042159511796252716) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332287348809) (lf 1130500274633703462) (lf 53332287348809) (lf 53332287348809)) (node (lf 3219847) (lf 1044942875219787844) (lf 3219847) (lf 3219847))) (node (node (lf 1261056275853262868) (lf 1144031961552699459) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 4362592311) (lf 8265042165009354391606) (lf 4362592311) (lf 4362592311)) (node (lf 942183) (lf 16846028888) (lf 942183) (lf 942183)) (node (lf 3424565) (lf 8707908120375079010326) (lf 3424565) (lf 3424565))) (node (node (lf 8486322024707295297670) (lf 8265060162915189489688) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127007083520135) (lf 1098963530357309448) (lf 127007083520135) (lf 127007083520135)) (node (lf 128108541542600) (lf 8559964864919107715080) (lf 128108541542600) (lf 128108541542600)) (node (lf 3342691) (lf 130857722298476) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 9076689887159191650340) (lf 1335429)) (node (lf 15772016811) (lf 7822194192156302082076) (lf 15772016811) (lf 15772016811)) (node (lf 128106595147973) (lf 1071941932861472780) (lf 128106595147973) (lf 128106595147973)) (node (lf 130307833233612) (lf 9002749773083725561864) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 109960357789828) (lf 1144021518205829148) (lf 8707908145663846449220) (lf 109960357789828)) (node (lf 3288703017) (lf 918834384642424872) (lf 3288703017) (lf 3288703017)) (node (lf 8929188018558074372242) (lf 1130538756467507222) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577650871) (lf 8707610877302113878028) (lf 16577650871) (lf 16577650871))) (node (node (lf 99516339626131) (lf 1008906378532118582) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953493657) (lf 7527136368864564609070) (lf 12953493657) (lf 12953493657)) (node (lf 1827027) (lf 1130512369932877872) (lf 1827027) (lf 1827027)) (node (lf 3457297) (lf 9932832788) (lf 3457297) (lf 3457297))) (node (node (lf 990895282651873420) (lf 963853888912687128) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 175926223028284) (lf 7896161332227578953792) (lf 175926223028284) (lf 175926223028284)) (node (lf 7047258149) (lf 1130538761970434152) (lf 7047258149) (lf 7047258149)) (node (lf 3293509) (lf 130853024677926) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630585349) (lf 3539327) (lf 891803991590617126) (lf 4630585349)) (node (lf 97318390243469) (lf 9371756723147742019612) (lf 97318390243469) (lf 97318390243469)) (node (lf 876619) (lf 10403037272) (lf 876619) (lf 876619)) (node (lf 139654017663206) (lf 8560081958509419560968) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 5167620109) (lf 123156241842216) (lf 17181573208) (lf 5167620109)) (node (lf 3691421747) (lf 1144030862041055272) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269653364932) (lf 16846225512) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7852630109) (lf 82472902262806) (lf 7852630109) (lf 7852630109))) (node (node (lf 7822230220957885309060) (lf 1144019866924613667) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1564843) (lf 7527091336166825705524) (lf 1564843) (lf 1564843)) (node (lf 761941) (lf 1130512371275055172) (lf 761941) (lf 761941)) (node (lf 3522845) (lf 107762206408726) (lf 3522845) (lf 3522845))) (node (node (lf 1351717) (lf 7527055291976643887128) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 9371954907919625748556) (lf 1663171) (lf 1663171)) (node (lf 15369543845) (lf 8559919828922833928200) (lf 15369543845) (lf 15369543845)) (node (lf 3424597) (lf 127556503011396) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221798021) (lf 918817891968114712) (lf 9002893910262034235440) (lf 13221798021)) (node (lf 11142112670088899674150) (lf 8265042150715703230492) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 112713566560397) (lf 747682760227078164) (lf 112713566560397) (lf 112713566560397)) (node (lf 16443662547) (lf 1044949471886901256) (lf 16443662547) (lf 16443662547))) (node (node (lf 9597698182) (lf 1144008874291871788) (lf 1153055660595642472) (lf 9597698182)) (node (lf 16443220149) (lf 7896026213243641315372) (lf 16443220149) (lf 16443220149)) (node (lf 118211661586583) (lf 891802896575283236) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445881521099734106302) (lf 792723703900536868) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 819738705199775878) (lf 1144026466477916236) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 4094074909) (lf 8265096207105371308084) (lf 4094074909) (lf 4094074909)) (node (lf 193520556802136) (lf 108862053744710) (lf 193520556802136) (lf 193520556802136)) (node (lf 3457321) (lf 9002758787979561713686) (lf 3457321) (lf 3457321))) (node (node (lf 30239321546759) (lf 9371765728147973521432) (lf 30239321546759) (lf 30239321546759)) (node (lf 7822338331541218279556) (lf 882790748243132424) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638257831) (lf 936830095480487944) (lf 15638257831) (lf 15638257831)) (node (lf 3318163) (lf 16376266868) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355901063) (lf 819744752848519196) (lf 8707908134668730171440) (lf 13355901063)) (node (lf 7010555477762724118670) (lf 1144008871808172072) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 22414966854) (lf 738675561106538518) (lf 22414966854) (lf 22414966854)) (node (lf 1103514964915290292) (lf 675618018826567692) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 14161191059) (lf 954870335466537012) (lf 14161191059) (lf 14161191059)) (node (lf 12282388631) (lf 8265060173910305767468) (lf 12282388631) (lf 12282388631)) (node (lf 53332287332377) (lf 1130512369261789222) (lf 53332287332377) (lf 53332287332377)) (node (lf 3318163) (lf 13959807064) (lf 3318163) (lf 3318163))) (node (node (lf 10268893333) (lf 702645107438092312) (lf 10268893333) (lf 10268893333)) (node (lf 4228309039) (lf 8265060179407863906358) (lf 4228309039) (lf 4228309039)) (node (lf 1990885) (lf 138004548681836) (lf 1990885) (lf 1990885)) (node (lf 3359035) (lf 96768029491236) (lf 3359035) (lf 3359035))) (node (node (lf 26940786663433) (lf 9371900836136794882072) (lf 26940786663433) (lf 26940786663433)) (node (lf 1035937878814244998) (lf 140747891343368) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040960235) (lf 91268592222216) (lf 16040960235) (lf 16040960235)) (node (lf 3309929) (lf 135255903092846) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1335431) (lf 3391869) (lf 140748494929956) (lf 1335431)) (node (lf 59926403964941) (lf 6715398554930970476572) (lf 59926403964941) (lf 59926403964941)) (node (lf 128106595147913) (lf 85222084427796) (lf 128106595147913) (lf 128106595147913)) (node (lf 1067481769849749676) (lf 7305658325498614562824) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 2885787659) (lf 107214061027368) (lf 114362497564742) (lf 2885787659)) (node (lf 4362477609) (lf 918839882200645672) (lf 4362477609) (lf 4362477609)) (node (lf 64327135158293) (lf 16845684774) (lf 64327135158293) (lf 64327135158293)) (node (lf 2023669) (lf 7305793435686459179020) (lf 2023669) (lf 2023669))) (node (node (lf 117108525703317) (lf 918839888039215168) (lf 117108525703317) (lf 117108525703317)) (node (lf 105565331554456) (lf 9371810776238875213870) (lf 105565331554456) (lf 105565331554456)) (node (lf 1728715) (lf 138000521166896) (lf 1728715) (lf 1728715)) (node (lf 3195157) (lf 135249863294996) (lf 3195157) (lf 3195157))) (node (node (lf 19193643030) (lf 6641602569237720039448) (lf 19193643030) (lf 19193643030)) (node (lf 12953575601) (lf 9371909865326282195008) (lf 12953575601) (lf 12953575601)) (node (lf 7852564549) (lf 1130534364192292972) (lf 7852564549) (lf 7852564549)) (node (lf 3260743) (lf 108863462883376) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2483200005) (lf 89620398538776) (lf 1062940778773020710) (lf 2483200005)) (node (lf 130304007577741) (lf 7896026204447548293148) (lf 130304007577741) (lf 130304007577741)) (node (lf 1053954476615417994) (lf 130852286742638) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139654017630382) (lf 1153018270757289992) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 112711552835723) (lf 810742501865848876) (lf 1071986467645800556) (lf 112711552835723)) (node (lf 16308953267) (lf 7822203208151649861676) (lf 16308953267) (lf 16308953267)) (node (lf 9003002017000365523092) (lf 16846274670) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 208914457788476) (lf 11007016996) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 47832447000599) (lf 918844288233209928) (lf 47832447000599) (lf 47832447000599)) (node (lf 1466523) (lf 7822284277342989189172) (lf 1466523) (lf 1466523)) (node (lf 761885) (lf 138001863344196) (lf 761885) (lf 761885)) (node (lf 3473695) (lf 127553416003606) (lf 3473695) (lf 3473695))) (node (node (lf 88255274414891845003001860) (lf 9371729699350954491928) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926090784102505085681668) (lf 85221681725448) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7986815079) (lf 9530572808) (lf 7986815079) (lf 7986815079)) (node (lf 3539287) (lf 135253084520516) (lf 3539287) (lf 3539287)))) (node (node (node (lf 4764803079) (lf 1008895936929988632) (lf 8560181059691454447664) (lf 4764803079)) (node (lf 11142328850567662002214) (lf 9371864809538799108124) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 130306155323533) (lf 891797948303196180) (lf 130306155323533) (lf 130306155323533)) (node (lf 9224480056519836713138) (lf 1062924286098604040) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 95667109314694) (lf 954858789453594670) (lf 95667109314694) (lf 95667109314694)) (node (lf 134702322458773) (lf 7527136367765052981292) (lf 134702322458773) (lf 134702322458773)) (node (lf 999917328870719638) (lf 1044925283906158628) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17249067233) (lf 96766553423920) (lf 17249067233) (lf 17249067233))) (node (node (lf 963870386017198214) (lf 1008922875703066708) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 499741) (lf 7379562420672666271798) (lf 499741) (lf 499741)) (node (lf 141302345490641) (lf 1062958374113345606) (lf 141302345490641) (lf 141302345490641)) (node (lf 3391789) (lf 8707745990788493377558) (lf 3391789) (lf 3391789))) (node (node (lf 88859811084653856798556166) (lf 7896071238244798824472) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630279) (lf 138002669043720) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 1153002877594271752) (lf 16577781959) (lf 16577781959)) (node (lf 3473761) (lf 15838576728) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1677795335) (lf 900805692213452828) (lf 1153056756349190192) (lf 1677795335)) (node (lf 8781505959783715618958) (lf 900815587817930792) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 123159329734856) (lf 1130500273559961622) (lf 123159329734856) (lf 123159329734856)) (node (lf 13798732086116386390102) (lf 6493929530858903093260) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 29139004465171) (lf 1008913530995081268) (lf 29139004465171) (lf 29139004465171)) (node (lf 16577454263) (lf 9371909854331165917228) (lf 16577454263) (lf 16577454263)) (node (lf 12691792317210438565912) (lf 137999850078246) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3449251) (lf 127552879132760) (lf 3449251) (lf 3449251))) (node (node (lf 1286299) (lf 6715317487938654404632) (lf 1286299) (lf 1286299)) (node (lf 8523341871) (lf 8265105215404137693238) (lf 8523341871) (lf 8523341871)) (node (lf 1990887) (lf 138005219770486) (lf 1990887) (lf 1990887)) (node (lf 3522875) (lf 127554355527716) (lf 3522875) (lf 3522875))) (node (node (lf 57727649128485) (lf 774704900767809564) (lf 57727649128485) (lf 57727649128485)) (node (lf 48933166964805) (lf 10403020812) (lf 48933166964805) (lf 48933166964805)) (node (lf 15772246187) (lf 13959757832) (lf 15772246187) (lf 15772246187)) (node (lf 3408241) (lf 17181884534) (lf 3408241) (lf 3408241)))))) (node (node (node (node (node (lf 155655) (lf 3277173) (lf 8707610890496253411364) (lf 155655)) (node (lf 3154468875) (lf 1008892084880736284) (lf 3154468875) (lf 3154468875)) (node (lf 57729259986953) (lf 882790748511567884) (lf 57729259986953) (lf 57729259986953)) (node (lf 893029) (lf 135249057988616) (lf 893029) (lf 893029))) (node (node (lf 4899151881) (lf 954852741669879836) (lf 1044949475913433156) (lf 4899151881)) (node (lf 3288719401) (lf 900818886352863272) (lf 3288719401) (lf 3288719401)) (node (lf 1728595) (lf 137998776336406) (lf 1728595) (lf 1728595)) (node (lf 16577880279) (lf 129751768203276) (lf 16577880279) (lf 16577880279))) (node (node (lf 29139004465157) (lf 878307492667850806) (lf 29139004465157) (lf 29139004465157)) (node (lf 9076653868811560468630) (lf 8264952088618760306734) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 680011) (lf 1071947981182058534) (lf 680011) (lf 680011)) (node (lf 3178761) (lf 140753461428334) (lf 3178761) (lf 3178761))) (node (node (lf 1279072875734867980) (lf 7895909108658213191704) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 12819292335) (lf 7896107289032050409536) (lf 12819292335) (lf 12819292335)) (node (lf 1925283) (lf 130852286480472) (lf 1925283) (lf 1925283)) (node (lf 3473729) (lf 96768163708966) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1335443) (lf 3539325) (lf 7231916401692590342182) (lf 1335443)) (node (lf 59926403915789) (lf 9371729701549977747484) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044949476249747652) (lf 90170356514852) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1040495) (lf 9002758780282980319240) (lf 1040495) (lf 1040495))) (node (node (lf 13624270987) (lf 109962102112296) (lf 9076843028238220197958) (lf 13624270987)) (node (lf 105564995961004) (lf 954873077803057192) (lf 105564995961004) (lf 105564995961004)) (node (lf 102762974726248130400632900) (lf 13288824902) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2105589) (lf 8707908114877520871436) (lf 2105589) (lf 2105589))) (node (node (lf 117110136348821) (lf 954870336271843392) (lf 117110136348821) (lf 117110136348821)) (node (lf 1414164371881738282) (lf 9371864819434403758126) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 9224371956932425629850) (lf 1071953478740197424) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3408153) (lf 140747421188116) (lf 3408153) (lf 3408153))) (node (node (lf 319523) (lf 7822194189957278826520) (lf 319523) (lf 319523)) (node (lf 1597507) (lf 9371900862525073948744) (lf 1597507) (lf 1597507)) (node (lf 15638241477) (lf 1130538762373087342) (lf 15638241477) (lf 15638241477)) (node (lf 3457357) (lf 130853695766576) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11074084997) (lf 864774695634100248) (lf 9076843010646034153510) (lf 11074084997)) (node (lf 8707709976289488486564) (lf 7822284264148849655836) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12249124504285601153092) (lf 17181139086) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1657385143260479536) (lf 1153029265873731592) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 774704907278172292) (lf 918841537910636588) (lf 140753058463832) (lf 774704907278172292)) (node (lf 64324987297813) (lf 7527082324569524437036) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426915254295) (lf 2097403) (lf 65426915254295) (lf 65426915254295)) (node (lf 210015244632126) (lf 1704078) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 47832446984199) (lf 1144024264971190339) (lf 47832446984199) (lf 47832446984199)) (node (lf 9224227824150015983770) (lf 7822320306140008218676) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14832803997) (lf 1071964473856475204) (lf 14832803997) (lf 14832803997)) (node (lf 3260709) (lf 6125057705276382412822) (lf 3260709) (lf 3260709))) (node (node (lf 1026919682631049378) (lf 9371756720948718764056) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 125907840344261) (lf 16845438984) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449927719) (lf 114358739861512) (lf 7449927719) (lf 7449927719)) (node (lf 3342681) (lf 129755660517446) (lf 3342681) (lf 3342681)))) (node (node (node (lf 10134560903) (lf 1144021517937393688) (lf 1044949474571255856) (lf 10134560903)) (node (lf 131403519221927) (lf 9371954881531346681884) (lf 131403519221927) (lf 131403519221927)) (node (lf 8117504253868195217548) (lf 1130533258775068692) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7852433461) (lf 1153049057083326472) (lf 7852433461) (lf 7852433461))) (node (node (lf 18254004236) (lf 1144009973803499566) (lf 18254004236) (lf 18254004236)) (node (lf 34638307581975) (lf 7527172396562072010796) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348821) (lf 1130538757407031332) (lf 53332287348821) (lf 53332287348821)) (node (lf 3162371) (lf 891820487888912452) (lf 3162371) (lf 3162371))) (node (node (lf 48929945346057) (lf 1144030866671910996) (lf 48929945346057) (lf 48929945346057)) (node (lf 12685058205) (lf 9371810780636921724982) (lf 12685058205) (lf 12685058205)) (node (lf 1153045214564942032) (lf 1130538759688732742) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3457327) (lf 1062931982679998486) (lf 3457327) (lf 3457327))) (node (node (lf 1035927981531652258) (lf 8265042148516679974936) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 98531217821732469624815622) (lf 1062934733338279944) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282128667113555558440) (lf 7231799291609604079624) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3195235) (lf 130857453863016) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 8707745998485074772004) (lf 1106053)) (node (lf 11611234443) (lf 7084324429206577840156) (lf 11611234443) (lf 11611234443)) (node (lf 57730333745161) (lf 1044920335097200652) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315497005) (lf 738665111585325064) (lf 7315497005) (lf 7315497005))) (node (node (lf 110511187370117) (lf 1008913529384468508) (lf 1071964470836396100) (lf 110511187370117)) (node (lf 401455) (lf 1144013269854748712) (lf 401455) (lf 401455)) (node (lf 14295916691) (lf 1098963531296833558) (lf 14295916691) (lf 14295916691)) (node (lf 17114783927) (lf 6493992581253686394892) (lf 17114783927) (lf 17114783927))) (node (node (lf 83418980840614172431630340) (lf 954870335600754742) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12953510041) (lf 7527091332868290822190) (lf 12953510041) (lf 12953510041)) (node (lf 1810635) (lf 882802294390292528) (lf 1810635) (lf 1810635)) (node (lf 3457291) (lf 96766955749396) (lf 3457291) (lf 3457291))) (node (node (lf 846763051944411276) (lf 864774695634141208) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1581121) (lf 7896125303430559924288) (lf 1581121) (lf 1581121)) (node (lf 7315726437) (lf 1062977065811017832) (lf 7315726437) (lf 7315726437)) (node (lf 3178821) (lf 11140792358) (lf 3178821) (lf 3178821)))) (node (node (node (lf 872488965) (lf 3441023) (lf 8781442903887011250214) (lf 872488965)) (node (lf 97318390292621) (lf 7822230220953321111580) (lf 97318390292621) (lf 97318390292621)) (node (lf 1044949476249731208) (lf 108862054187078) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 8523735087) (lf 7305703361494888349704) (lf 8523735087) (lf 8523735087))) (node (node (lf 1946263563) (lf 116561319460904) (lf 1153056757825585222) (lf 1946263563)) (node (lf 12886352046) (lf 1008918473160097832) (lf 12886352046) (lf 12886352046)) (node (lf 134705007206597) (lf 1269848) (lf 134705007206597) (lf 134705007206597)) (node (lf 2089211) (lf 10067492886) (lf 2089211) (lf 2089211))) (node (node (lf 7822230220957885309074) (lf 1008911880586788928) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1548443) (lf 9371909855430677545006) (lf 1548443) (lf 1548443)) (node (lf 794717) (lf 140749300785200) (lf 794717) (lf 794717)) (node (lf 3440925) (lf 90170020102166) (lf 3440925) (lf 3440925))) (node (node (lf 1368227) (lf 6641611576436974796824) (lf 1368227) (lf 1368227)) (node (lf 680003) (lf 9371900864724097204300) (lf 680003) (lf 680003)) (node (lf 15906676901) (lf 140754334695542) (lf 15906676901) (lf 15906676901)) (node (lf 3408207) (lf 108864805060676) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13221601413) (lf 900809545872900120) (lf 8560172052492199690288) (lf 13221601413)) (node (lf 8707709976289488437388) (lf 7527172387765978988572) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306155323595) (lf 16845537300) (lf 130306155323595) (lf 130306155323595)) (node (lf 7986913395) (lf 8781541966586139164680) (lf 7986913395) (lf 7986913395))) (node (node (lf 7527046286980775231620) (lf 1008900885470511148) (lf 140753863868504) (lf 7527046286980775231620)) (node (lf 12148170901) (lf 9371756731943835041836) (lf 12148170901) (lf 12148170901)) (node (lf 12617969311018801217558) (lf 1130500274499485732) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 141304358887647) (lf 15973073006) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 118209782161559) (lf 1008918477656555596) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362575901) (lf 7896125296833490157620) (lf 4362575901) (lf 4362575901)) (node (lf 17114587351) (lf 140754334285892) (lf 17114587351) (lf 17114587351)) (node (lf 3211559) (lf 9076536757075279380502) (lf 3211559) (lf 3211559))) (node (node (lf 30239724216359) (lf 7822239225953552613400) (lf 30239724216359) (lf 30239724216359)) (node (lf 125908377247941) (lf 1130494775062216712) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040927463) (lf 81372987424776) (lf 16040927463) (lf 16040927463)) (node (lf 3473755) (lf 15570960488) (lf 3473755) (lf 3473755)))) (node (node (node (lf 11208351879) (lf 878296495806578716) (lf 1044931877553242160) (lf 11208351879)) (node (lf 105015105872015) (lf 918828887084204072) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707854109071898083468) (lf 140754333892628) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16443547861) (lf 1153055654153191432) (lf 16443547861) (lf 16443547861))) (node (node (lf 5570224147) (lf 900818886352986164) (lf 5570224147) (lf 5570224147)) (node (lf 11437512784544503578646) (lf 9371846803936382615596) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332287348761) (lf 882796796832153638) (lf 53332287348761) (lf 53332287348761)) (node (lf 3227907) (lf 114362498007110) (lf 3227907) (lf 3227907))) (node (node (lf 1261056275853262856) (lf 1144031966183538774) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 4362592303) (lf 9371846809433940754486) (lf 4362592303) (lf 4362592303)) (node (lf 106994141370981130044981282) (lf 127557308735592) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3506485) (lf 9076843001849941131286) (lf 3506485) (lf 3506485))) (node (node (lf 26940786663461) (lf 9371864807339775852568) (lf 26940786663461) (lf 26940786663461)) (node (lf 127008023044231) (lf 1130537656016338952) (lf 127008023044231) (lf 127008023044231)) (node (lf 1925227) (lf 8707538817509052563464) (lf 1925227) (lf 1925227)) (node (lf 3178857) (lf 135255768875116) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 1044925280483475492) (lf 1597573)) (node (lf 8633859947400709554314) (lf 7895981168451274506268) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 110514274869385) (lf 1130534357749841932) (lf 110514274869385) (lf 110514274869385)) (node (lf 130307833233580) (lf 9076536749378697986056) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 900803497552822404) (lf 94568939094056) (lf 1153049061109858372) (lf 900803497552822404)) (node (lf 4362477613) (lf 1008906378532012072) (lf 4362477613) (lf 4362477613)) (node (lf 1744981) (lf 11007123492) (lf 1744981) (lf 1744981)) (node (lf 140204310192311) (lf 7305703363693911605260) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 117108525670547) (lf 1144014371850010678) (lf 117108525670547) (lf 117108525670547)) (node (lf 1581237) (lf 7822284274044454305838) (lf 1581237) (lf 1581237)) (node (lf 1827019) (lf 114361021718576) (lf 1827019) (lf 1827019)) (node (lf 3490065) (lf 129752305074196) (lf 3490065) (lf 3490065))) (node (node (lf 8117414155484147122316) (lf 1008889885857480728) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1441187619047702576) (lf 8265096213702441074752) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7852630117) (lf 140753058881640) (lf 7852630117) (lf 7852630117)) (node (lf 3342661) (lf 135251071254566) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1409392645) (lf 116561319460899) (lf 8560181054193896308774) (lf 1409392645)) (node (lf 130304007577765) (lf 7084369465202851627036) (lf 130304007577765) (lf 130304007577765)) (node (lf 614411) (lf 16845488216) (lf 614411) (lf 614411)) (node (lf 1144045712696983726) (lf 8707655911099364409352) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 5167751181) (lf 139648916504616) (lf 1062977069367787624) (lf 5167751181)) (node (lf 12282405043) (lf 1008923970718318632) (lf 12282405043) (lf 12282405043)) (node (lf 990909030104334484) (lf 15838961772) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 208914994790492) (lf 1071939184216621078) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 1237015) (lf 1144019869408149568) (lf 1237015) (lf 1237015)) (node (lf 1564827) (lf 8264961099116549947444) (lf 1564827) (lf 1564827)) (node (lf 6241820701) (lf 114362363895876) (lf 6241820701) (lf 6241820701)) (node (lf 3359007) (lf 108861718052886) (lf 3359007) (lf 3359007))) (node (node (lf 29140078370853) (lf 7822203197156533583896) (lf 29140078370853) (lf 29140078370853)) (node (lf 1728707) (lf 9371954912317672259668) (lf 1728707) (lf 1728707)) (node (lf 9003074085041038983332) (lf 1152998479547695112) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3408215) (lf 129755526299716) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1105927) (lf 954852741401444376) (lf 9076680886557006659632) (lf 1105927)) (node (lf 91277957943850287122169894) (lf 9371846795140289593372) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 121510062301381) (lf 792718756500865044) (lf 121510062301381) (lf 121510062301381)) (node (lf 16577880275) (lf 1062963870396416008) (lf 16577880275) (lf 16577880275))) (node (node (lf 95667109314694) (lf 810743601377476654) (lf 1153056760107286632) (lf 95667109314694)) (node (lf 12148056213) (lf 8264961094718503436332) (lf 12148056213) (lf 12148056213)) (node (lf 135804653068487) (lf 1130512369127571492) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445881521099733975230) (lf 792724803412164646) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 963853893275631750) (lf 1144026463994478659) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 499765) (lf 9371900851529957670964) (lf 499765) (lf 499765)) (node (lf 193520556802136) (lf 138001997561926) (lf 193520556802136) (lf 193520556802136)) (node (lf 3162411) (lf 7231916392896497319958) (lf 3162411) (lf 3162411))) (node (node (lf 30239724199943) (lf 7379562404179991855128) (lf 30239724199943) (lf 30239724199943)) (node (lf 8412634141899923931268) (lf 1130511267736879112) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577847527) (lf 666607517547266056) (lf 16577847527) (lf 16577847527)) (node (lf 3375457) (lf 16510484598) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13356032135) (lf 864780749122306076) (lf 8781713125362212110384) (lf 13356032135)) (node (lf 8781505959783715651750) (lf 810743593928343592) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 22415261770) (lf 1130493676490096662) (lf 22415261770) (lf 22415261770)) (node (lf 2023543) (lf 9530605580) (lf 2023543) (lf 2023543))) (node (node (lf 14161436819) (lf 963869287243235380) (lf 14161436819) (lf 14161436819)) (node (lf 16577388723) (lf 9371864818334892130348) (lf 16577388723) (lf 16577388723)) (node (lf 48933972287513) (lf 114360350629926) (lf 48933972287513) (lf 48933972287513)) (node (lf 3326211) (lf 127557308629096) (lf 3326211) (lf 3326211))) (node (node (lf 10268893321) (lf 6346382606463792283672) (lf 10268893321) (lf 10268893321)) (node (lf 516151) (lf 9371864823832450269238) (lf 516151) (lf 516151)) (node (lf 1876163) (lf 130855843618926) (lf 1876163) (lf 1876163)) (node (lf 3391803) (lf 108862657576996) (lf 3391803) (lf 3391803))) (node (node (lf 57727649128487) (lf 8265105198911463276568) (lf 57727649128487) (lf 57727649128487)) (node (lf 8486466154191170060422) (lf 140754333794312) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906726091) (lf 96766150443016) (lf 15906726091) (lf 15906726091)) (node (lf 3342697) (lf 17181818990) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1597575) (lf 3416479) (lf 8707908128071660404772) (lf 1597575)) (node (lf 33538393350181) (lf 7084333436405832597532) (lf 33538393350181) (lf 33538393350181)) (node (lf 128107132035269) (lf 85222218645526) (lf 128107132035269) (lf 128107132035269)) (node (lf 130307430383788) (lf 936839991085285384) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1197998185629450251) (lf 98966985670696) (lf 1044949476047650886) (lf 1197998185629450251)) (node (lf 4362477609) (lf 954868679756480552) (lf 4362477609) (lf 4362477609)) (node (lf 64327403610181) (lf 11812429872) (lf 64327403610181) (lf 64327403610181)) (node (lf 17249001705) (lf 8560172032700990390284) (lf 17249001705) (lf 17249001705))) (node (node (lf 117108257235077) (lf 918839882200670272) (lf 117108257235077) (lf 117108257235077)) (node (lf 516157) (lf 9371846805035894243374) (lf 516157) (lf 516157)) (node (lf 2056403) (lf 1044931880975925296) (lf 2056403) (lf 2056403)) (node (lf 3277077) (lf 17181081620) (lf 3277077) (lf 3277077))) (node (node (lf 2342974) (lf 6715389545532692463640) (lf 2342974) (lf 2342974)) (node (lf 12953559217) (lf 9371954901322555981888) (lf 12953559217) (lf 12953559217)) (node (lf 7852564517) (lf 1130537662727225452) (lf 7852564517) (lf 7852564517)) (node (lf 3342663) (lf 13960085552) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630683653) (lf 774708756306296856) (lf 1107976775717814310) (lf 4630683653)) (node (lf 103915460010125) (lf 8264961085922410414108) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679437) (lf 138004682358894) (lf 1679437) (lf 1679437)) (node (lf 7449976937) (lf 936856483759947784) (lf 7449976937) (lf 7449976937))) (node (node (lf 95118293049477) (lf 819749701120606252) (lf 1099008065410072684) (lf 95118293049477)) (node (lf 8929043885775664726162) (lf 7895990184446622285868) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1098999269653250196) (lf 16846323828) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1711431637323710524) (lf 11141234726) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 5838659603) (lf 954873077803057187) (lf 5838659603) (lf 5838659603)) (node (lf 2056371) (lf 7896071253637961613364) (lf 2056371) (lf 2056371)) (node (lf 15101305045) (lf 1044942876092203076) (lf 15101305045) (lf 15101305045)) (node (lf 3490079) (lf 130851950936086) (lf 3490079) (lf 3490079))) (node (node (lf 88255274414894044026257412) (lf 7084360455804573614104) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681079912863791333380) (lf 698139315229851656) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274567) (lf 747675612596191240) (lf 7047274567) (lf 7047274567)) (node (lf 3178841) (lf 17181474884) (lf 3178841) (lf 3178841)))) (node (node (node (lf 2617434119) (lf 1008889885857701912) (lf 8707755012281399296048) (lf 2617434119)) (node (lf 97318524510375) (lf 8265096193911231774748) (lf 97318524510375) (lf 97318524510375)) (node (lf 130306960629957) (lf 1130512368053829652) (lf 130306960629957) (lf 130306960629957)) (node (lf 2007157) (lf 140746615881736) (lf 2007157) (lf 2007157))) (node (node (lf 3288440841) (lf 954870335063883822) (lf 3288440841) (lf 3288440841)) (node (lf 9002857884217955877012) (lf 7822284272944942678060) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108007568553951382) (lf 1130531060825522212) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17249067201) (lf 1044931880103510064) (lf 17249067201) (lf 17249067201))) (node (node (lf 963870385950048390) (lf 1008922871206674499) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953559221) (lf 7527136373262611120182) (lf 12953559221) (lf 12953559221)) (node (lf 141302345474257) (lf 1130533262130511942) (lf 141302345474257) (lf 141302345474257)) (node (lf 3440941) (lf 8560181045397803286550) (lf 3440941) (lf 3440941))) (node (node (lf 88859811120682653817520134) (lf 8265006119719660945432) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5839069255) (lf 85221278679048) (lf 5839069255) (lf 5839069255)) (node (lf 16577781927) (lf 82472499068936) (lf 16577781927) (lf 16577781927)) (node (lf 3490145) (lf 15972810840) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2751537159) (lf 900827138327379996) (lf 936857587298123844) (lf 2751537159)) (node (lf 8781505959233624260750) (lf 918829986595848232) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027423944) (lf 882790749182656534) (lf 14027423944) (lf 14027423944)) (node (lf 13798732086116386258998) (lf 90169349013516) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 46731190509587) (lf 1144013272338382900) (lf 46731190509587) (lf 46731190509587)) (node (lf 12282290327) (lf 9371954890327439704108) (lf 12282290327) (lf 12282290327)) (node (lf 12691760790363645214744) (lf 1044926383417786406) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3482023) (lf 129751902421080) (lf 3482023) (lf 3482023))) (node (node (lf 1269907) (lf 7084252369413516525592) (lf 1269907) (lf 1269907)) (node (lf 1040447) (lf 9371909859828724056118) (lf 1040447) (lf 1040447)) (node (lf 1892547) (lf 17181573275) (lf 1892547) (lf 1892547)) (node (lf 3350935) (lf 129753378816036) (lf 3350935) (lf 3350935))) (node (node (lf 57727112224777) (lf 810733698323644444) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259987013) (lf 16845471756) (lf 57729259987013) (lf 57729259987013)) (node (lf 9224444023324234301610) (lf 9127526408) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3441009) (lf 6494001601647080685604) (lf 3441009) (lf 3441009)))))) (node (node (node (node (node (lf 286727) (lf 3309941) (lf 9002758795676143108132) (lf 286727)) (node (lf 7181033515) (lf 6420241642551826022428) (lf 7181033515) (lf 7181033515)) (node (lf 57730333745221) (lf 1130512367516958732) (lf 57730333745221) (lf 57730333745221)) (node (lf 893005) (lf 17180983304) (lf 893005) (lf 893005))) (node (node (lf 4899282953) (lf 963859940924637212) (lf 1062963874422947908) (lf 4899282953)) (node (lf 3288719401) (lf 918833285130780712) (lf 3288719401) (lf 3288719401)) (node (lf 5839167571) (lf 1044920335768289302) (lf 5839167571) (lf 5839167571)) (node (lf 16577880247) (lf 130851279847436) (lf 16577880247) (lf 16577880247))) (node (node (lf 46731190509573) (lf 900819985864613942) (lf 46731190509573) (lf 46731190509573)) (node (lf 12953510069) (lf 9371756733043346669614) (lf 12953510069) (lf 12953510069)) (node (lf 190221686292554) (lf 1130537658029604902) (lf 190221686292554) (lf 190221686292554)) (node (lf 3211529) (lf 82473304375316) (lf 3211529) (lf 3211529))) (node (node (lf 10478164998020038557708) (lf 8264843990133075312664) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 17114325175) (lf 8265042170506912530496) (lf 17114325175) (lf 17114325175)) (node (lf 1990851) (lf 138004682096728) (lf 1990851) (lf 1990851)) (node (lf 3506497) (lf 107763280150566) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1597587) (lf 3359103) (lf 936845490656772134) (lf 1597587)) (node (lf 90673421184014633310388236) (lf 7084360458003596869660) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 936859236700815496) (lf 91269868142630) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 8523735087) (lf 9076545756577952743432) (lf 8523735087) (lf 8523735087))) (node (node (lf 13624500363) (lf 109955995164712) (lf 1153049061244076102) (lf 13624500363)) (node (lf 105564995961004) (lf 963880277192015912) (lf 105564995961004) (lf 105564995961004)) (node (lf 102762974726248130400632852) (lf 16845946950) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007273) (lf 1153049057351761932) (lf 2007273) (lf 2007273))) (node (node (lf 117110136283269) (lf 963875879145463872) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564861) (lf 7896161322331974303790) (lf 1564861) (lf 1564861)) (node (lf 1810525) (lf 1130534360165761072) (lf 1810525) (lf 1810525)) (node (lf 3424537) (lf 8707908119275567382548) (lf 3424537) (lf 3424537))) (node (node (lf 352291) (lf 7895981166252251250712) (lf 352291) (lf 352291)) (node (lf 565315) (lf 9371909869724328706120) (lf 565315) (lf 565315)) (node (lf 15638241445) (lf 140754334629998) (lf 15638241445) (lf 15638241445)) (node (lf 3490125) (lf 134152230699056) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13221568645) (lf 864780748853870616) (lf 1153049059096592422) (lf 13221568645)) (node (lf 8707655931444491223180) (lf 7896071240443822080028) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12249052438445024641036) (lf 698140415546802196) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 202317522370608) (lf 936857583271591944) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 918820095354028164) (lf 954857689941966892) (lf 140753326932056) (lf 918820095354028164)) (node (lf 11363464594523139899412) (lf 7822230229749414133804) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 47834326425623) (lf 747687708499165220) (lf 47834326425623) (lf 47834326425623)) (node (lf 1720444884563640382) (lf 1163352) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 84023517546404981246148614) (lf 1144024269602144328) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1548349) (lf 8265042163909842763828) (lf 1548349) (lf 1548349)) (node (lf 14832738461) (lf 1130534361507938372) (lf 14832738461) (lf 14832738461)) (node (lf 3309861) (lf 7305649325995941199894) (lf 3309861) (lf 3309861))) (node (node (lf 1026915284114751620) (lf 7084369463003828371480) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 112713432342661) (lf 738675560167014408) (lf 112713432342661) (lf 112713432342661)) (node (lf 7986798663) (lf 78074453098504) (lf 7986798663) (lf 7986798663)) (node (lf 3359067) (lf 135253218738246) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11208302727) (lf 89620666974236) (lf 1062963873080770608) (lf 11208302727)) (node (lf 105015240155279) (lf 783720896249823272) (lf 105015240155279) (lf 105015240155279)) (node (lf 8707800064226900869260) (lf 1071941933398343700) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13724904574675183108148) (lf 9003074032256896827400) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 18254004232) (lf 864790088797028387) (lf 18254004232) (lf 18254004232)) (node (lf 65424633159703) (lf 7822320301741961707564) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106603593) (lf 140748495478820) (lf 48934106603593) (lf 48934106603593)) (node (lf 3187075) (lf 114362363789380) (lf 3187075) (lf 3187075))) (node (node (lf 48929945329673) (lf 1008923970718318659) (lf 48929945329673) (lf 48929945329673)) (node (lf 12684992669) (lf 7527172402059630149686) (lf 12684992669) (lf 12684992669)) (node (lf 140752589668560) (lf 140754334302278) (lf 140752589668560) (lf 140752589668560)) (node (lf 3522863) (lf 1098960780235833366) (lf 3522863) (lf 3522863))) (node (node (lf 1035923583015338118) (lf 9371846792941266337816) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127008023060679) (lf 1130533257969762312) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257865) (lf 936831194992132104) (lf 15638257865) (lf 15638257865)) (node (lf 3260771) (lf 135255500439656) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 1138821) (lf 3277175) (lf 891802892078989348) (lf 1138821)) (node (lf 15772000427) (lf 7379472334386467536924) (lf 15772000427) (lf 15772000427)) (node (lf 12101460469257547055112) (lf 1130531059214909452) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 130307900154029) (lf 8560027915313891016712) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 83572078723204) (lf 1144003926019784732) (lf 1107993268392230980) (lf 83572078723204)) (node (lf 35737416605737) (lf 864791188308672552) (lf 35737416605737) (lf 35737416605737)) (node (lf 16309215443) (lf 1130537656955863062) (lf 16309215443) (lf 16309215443)) (node (lf 16577781975) (lf 8707601870102859120652) (lf 16577781975) (lf 16577781975))) (node (node (lf 86321931657363) (lf 963870386754863158) (lf 86321931657363) (lf 86321931657363)) (node (lf 1581239) (lf 7896026214343152943150) (lf 1581239) (lf 1581239)) (node (lf 2056413) (lf 1130511270421233712) (lf 2056413) (lf 2056413)) (node (lf 3375377) (lf 107762072190996) (lf 3375377) (lf 3375377))) (node (node (lf 990878240020267148) (lf 900803493189976088) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1441187619047702576) (lf 8265060184905422045248) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7852597349) (lf 1130533264412213352) (lf 7852597349) (lf 7852597349)) (node (lf 3195205) (lf 127554489745446) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1409359877) (lf 3473791) (lf 1153018272770555942) (lf 1409359877)) (node (lf 130303739125925) (lf 7896017197248293535772) (lf 130303739125925) (lf 130303739125925)) (node (lf 1663051) (lf 138001998004294) (lf 1663051) (lf 1663051)) (node (lf 140203773485231) (lf 936845488643506184) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1946263557) (lf 117658683621416) (lf 127557308317784) (lf 1946263557)) (node (lf 12886352044) (lf 1144026463994478632) (lf 12886352044) (lf 12886352044)) (node (lf 121510330671253) (lf 2056280) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056435) (lf 891795199121473558) (lf 2056435) (lf 2056435))) (node (node (lf 7822230218758660702340) (lf 1008911876090257472) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 2056381) (lf 9371954891426951331886) (lf 2056381) (lf 2056381)) (node (lf 6510321693) (lf 140754334122032) (lf 6510321693) (lf 6510321693)) (node (lf 3473693) (lf 91269531746326) (lf 3473693) (lf 3473693))) (node (node (lf 1400995) (lf 6715398552731947221016) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 8265105227498765598796) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 639588122027458568) (lf 16443547845) (lf 16443547845)) (node (lf 3457359) (lf 13960249412) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11074183301) (lf 900803493190197272) (lf 8707746005082144538672) (lf 11074183301)) (node (lf 1433647) (lf 7822320292945868685340) (lf 1433647) (lf 1433647)) (node (lf 114912724082829) (lf 738675560972320788) (lf 114912724082829) (lf 114912724082829)) (node (lf 7852679251) (lf 1153030365385375752) (lf 7852679251) (lf 7852679251))) (node (node (lf 918828892453707908) (lf 1008900880973979692) (lf 140753998102616) (lf 918828892453707908)) (node (lf 12685058213) (lf 7084369473998944649260) (lf 12685058213) (lf 12685058213)) (node (lf 12618104419557713788950) (lf 882795697320525860) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 141304358887615) (lf 16509943926) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 118209782145171) (lf 1008918473160097859) (lf 118209782145171) (lf 118209782145171)) (node (lf 532541) (lf 8265060178308352278580) (lf 532541) (lf 532541)) (node (lf 1843297) (lf 114362498113606) (lf 1843297) (lf 1843297)) (node (lf 3260711) (lf 747680007421476886) (lf 3260711) (lf 3260711))) (node (node (lf 25841275035655) (lf 7896026202248525037592) (lf 25841275035655) (lf 25841275035655)) (node (lf 117111747289221) (lf 792718755695558664) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577798375) (lf 6493920521460625080328) (lf 16577798375) (lf 16577798375)) (node (lf 3490139) (lf 15839395948) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13355835527) (lf 783715955829489692) (lf 1062946276331159600) (lf 13355835527)) (node (lf 131403384938639) (lf 963864884028997672) (lf 131403384938639) (lf 131403384938639)) (node (lf 7449698375) (lf 10403102742) (lf 7449698375) (lf 7449698375)) (node (lf 16443547829) (lf 1153056753664835592) (lf 16443547829) (lf 16443547829))) (node (node (lf 10134659219) (lf 918833290969448500) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730988573316399126) (lf 7822338316140471222316) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 48934106505241) (lf 1130511269750145062) (lf 48934106505241) (lf 48934106505241)) (node (lf 3285391) (lf 108861181329478) (lf 3285391) (lf 3285391))) (node (node (lf 1261056275853246472) (lf 1144037461594194016) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 532543) (lf 7822338321638029361206) (lf 532543) (lf 532543)) (node (lf 1892581) (lf 138004280246376) (lf 1892581) (lf 1892581)) (node (lf 3359031) (lf 9076897045045469675542) (lf 3359031) (lf 3359031))) (node (node (lf 22542605918217) (lf 7896161310237346398232) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035945575462789314) (lf 1107970729612066824) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7449976939) (lf 1153003977105915912) (lf 7449976939) (lf 7449976939)) (node (lf 3211625) (lf 17181802604) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1138823) (lf 3219847) (lf 1062939679261392932) (lf 1138823)) (node (lf 1417261) (lf 8264916049926136627228) (lf 1417261) (lf 1417261)) (node (lf 128107132035271) (lf 1098963530625744908) (lf 128107132035271) (lf 128107132035271)) (node (lf 1067481769849749676) (lf 1153011673687425032) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 109961364447366) (lf 107213926793256) (lf 9003074065242245660740) (lf 109961364447366)) (node (lf 4362477613) (lf 1144014369366392872) (lf 4362477613) (lf 4362477613)) (node (lf 64327135158341) (lf 16845668388) (lf 64327135158341) (lf 64327135158341)) (node (lf 9372058511608756486326) (lf 792710506137124876) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 86321931657349) (lf 1144014369366499382) (lf 86321931657349) (lf 86321931657349)) (node (lf 1482905) (lf 7896071250339426730030) (lf 1482905) (lf 1482905)) (node (lf 2056415) (lf 138002669371440) (lf 2056415) (lf 2056415)) (node (lf 3522833) (lf 130851816718356) (lf 3522833) (lf 3522833))) (node (node (lf 19193643030) (lf 1143997876691861528) (lf 19193643030) (lf 19193643030)) (node (lf 175926223028272) (lf 9371900858127027437632) (lf 175926223028272) (lf 175926223028272)) (node (lf 7315693637) (lf 140754334580840) (lf 7315693637) (lf 7315693637)) (node (lf 3162439) (lf 17181229094) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483134469) (lf 116559171977283) (lf 1044949473900167206) (lf 2483134469)) (node (lf 103915728511117) (lf 7379517370382741323804) (lf 103915728511117) (lf 103915728511117)) (node (lf 15772262603) (lf 127553751859304) (lf 15772262603) (lf 15772262603)) (node (lf 131407344877742) (lf 9002803816279254106120) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 95118293049483) (lf 783720904101576748) (lf 1071984268622545000) (lf 95118293049483)) (node (lf 12148170899) (lf 1144037459110920232) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269653364884) (lf 16846258284) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 208914994790460) (lf 1107967981235650582) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 3691192343) (lf 1144019866924638272) (lf 3691192343) (lf 3691192343)) (node (lf 2056383) (lf 7379562419573154644020) (lf 2056383) (lf 2056383)) (node (lf 761933) (lf 138002669535300) (lf 761933) (lf 761933)) (node (lf 3408159) (lf 13959872534) (lf 3408159) (lf 3408159))) (node (node (lf 88255274414894044227608610) (lf 7895990173451506008088) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1613893) (lf 9371954913417183887446) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 666610819303374856) (lf 1892455) (lf 1892455)) (node (lf 3424599) (lf 130855037943876) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1543577607) (lf 954870333587488792) (lf 1153029268558086192) (lf 1543577607)) (node (lf 11142328842871013457958) (lf 7822338307344378200092) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 130306155323589) (lf 1130500273425743892) (lf 130306155323589) (lf 130306155323589)) (node (lf 16577880243) (lf 140751448113160) (lf 16577880243) (lf 16577880243))) (node (node (lf 11678113930) (lf 819750800632234030) (lf 1153055660998295662) (lf 11678113930)) (node (lf 16443154597) (lf 9371765739143089799212) (lf 16443154597) (lf 16443154597)) (node (lf 135804116066455) (lf 90170356072484) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445881521099197104318) (lf 1044926382545371174) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 963870386017198226) (lf 1144026468625399884) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 4094009373) (lf 8265105214304626065460) (lf 4094009373) (lf 4094009373)) (node (lf 23623114844) (lf 1044943975603830854) (lf 23623114844) (lf 23623114844)) (node (lf 3244331) (lf 936845489583030294) (lf 3244331) (lf 3244331))) (node (node (lf 56628540203047) (lf 7527136356769936703512) (lf 56628540203047) (lf 56628540203047)) (node (lf 8412670170696942895236) (lf 1130512367248523272) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911047) (lf 8559955857719852957704) (lf 16040911047) (lf 16040911047)) (node (lf 3408225) (lf 2097360) (lf 3408225) (lf 3408225)))) (node (node (node (lf 7305658333200028598407) (lf 864776894858919964) (lf 1153051258790969392) (lf 7305658333200028598407)) (node (lf 8781442908838841073806) (lf 819750793317302312) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 22415261766) (lf 1130494776001740822) (lf 22415261766) (lf 22415261766)) (node (lf 69826975031351) (lf 891790800940744716) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7748434236364146507923) (lf 1008905283517022260) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819292327) (lf 9371900847131911159852) (lf 12819292327) (lf 12819292327)) (node (lf 53332287234073) (lf 138002669289510) (lf 53332287234073) (lf 53332287234073)) (node (lf 3350935) (lf 130855843512430) (lf 3350935) (lf 3350935))) (node (node (lf 10268876937) (lf 6420169582758764707864) (lf 10268876937) (lf 10268876937)) (node (lf 8523341879) (lf 8265096208204882935862) (lf 8523341879) (lf 8523341879)) (node (lf 1876131) (lf 138004682899566) (lf 1876131) (lf 1876131)) (node (lf 3473723) (lf 13959987236) (lf 3473723) (lf 3473723))) (node (node (lf 57727112241161) (lf 9371909843336049639448) (lf 57727112241161) (lf 57727112241161)) (node (lf 1035945575395639430) (lf 85221681758220) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943819) (lf 107761266884616) (lf 16040943819) (lf 16040943819)) (node (lf 3285391) (lf 135256305746036) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204363) (lf 3441021) (lf 9003056033251550101540) (lf 1204363)) (node (lf 26941055082509) (lf 7379481341585722294300) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912455598217) (lf 137998776778774) (lf 114912455598217) (lf 114912455598217)) (node (lf 1957999) (lf 747672310840082440) (lf 1957999) (lf 1957999))) (node (node (lf 9597722763) (lf 100066497314856) (lf 140751448621126) (lf 9597722763)) (node (lf 401449) (lf 963875879145439272) (lf 401449) (lf 401449)) (node (lf 48933972254741) (lf 16845766704) (lf 48933972254741) (lf 48933972254741)) (node (lf 2105591) (lf 114358605250572) (lf 2105591) (lf 2105591))) (node (node (lf 117110136316053) (lf 918841539252813888) (lf 117110136316053) (lf 117110136316053)) (node (lf 499755) (lf 7822338317239982850094) (lf 499755) (lf 499755)) (node (lf 1728667) (lf 1130531061630828592) (lf 1728667) (lf 1728667)) (node (lf 3162391) (lf 8707655917696434176020) (lf 3162391) (lf 3162391))) (node (node (lf 19193643030) (lf 7084324427007554584600) (lf 19193643030) (lf 19193643030)) (node (lf 17248559293) (lf 7822338331533634011208) (lf 17248559293) (lf 17248559293)) (node (lf 6778560549) (lf 1099009161364930670) (lf 6778560549) (lf 6778560549)) (node (lf 3457353) (lf 11811881008) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4630814725) (lf 783715955561054232) (lf 140748629147686) (lf 4630814725)) (node (lf 130304812884133) (lf 9371765730346996776988) (lf 130304812884133) (lf 130304812884133)) (node (lf 42336231399437) (lf 134150821625972) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449976881) (lf 8560172030501967134728) (lf 7449976881) (lf 7449976881))) (node (node (lf 112710479093893) (lf 864785697394393132) (lf 140753327751276) (lf 112710479093893)) (node (lf 1482805) (lf 9371729710346070769708) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 16510050422) (lf 1761367) (lf 1761367)) (node (lf 2089087) (lf 11812323376) (lf 2089087) (lf 2089087))) (node (node (lf 47832446984211) (lf 954873085252239432) (lf 47832446984211) (lf 47832446984211)) (node (lf 1400987) (lf 8265006135112823734324) (lf 1400987) (lf 1400987)) (node (lf 15101305037) (lf 1130531062973005892) (lf 15101305037) (lf 15101305037)) (node (lf 3522847) (lf 134150485868566) (lf 3522847) (lf 3522847))) (node (node (lf 99517413499013) (lf 7379508360984463310872) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115941660810297348) (lf 1130484879457419272) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274535) (lf 792711608869978120) (lf 7047274535) (lf 7047274535)) (node (lf 3211609) (lf 13960265798) (lf 3211609) (lf 3211609)))) (node (node (node (lf 4764917767) (lf 1008913529116033048) (lf 8781541988576371720240) (lf 4764917767)) (node (lf 97318524510351) (lf 9371900838335818137628) (lf 97318524510351) (lf 97318524510351)) (node (lf 121509793800333) (lf 138002669142036) (lf 121509793800333) (lf 121509793800333)) (node (lf 7852679253) (lf 8707908112678497615880) (lf 7852679253) (lf 7852679253))) (node (node (lf 149536802701320) (lf 963865988708352046) (lf 149536802701320) (lf 149536802701320)) (node (lf 1499191) (lf 7896071249239915102252) (lf 1499191) (lf 1499191)) (node (lf 1108003719927611542) (lf 1062939682415673380) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141304358772929) (lf 1062946278613024816) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1253401) (lf 1008922877850550356) (lf 1253401) (lf 1253401)) (node (lf 12953559213) (lf 7822284278442500816950) (lf 12953559213) (lf 12953559213)) (node (lf 1153045214564942032) (lf 1071965573368102982) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3457325) (lf 9002902903167637831702) (lf 3457325) (lf 3457325))) (node (node (lf 88859811120685952352403462) (lf 9371810764144247308312) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6912925767) (lf 137997836812296) (lf 6912925767) (lf 6912925767)) (node (lf 15503777959) (lf 6051207670890045292552) (lf 15503777959) (lf 15503777959)) (node (lf 3514795) (lf 16375513176) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4899020807) (lf 918823944650850332) (lf 891820484265033796) (lf 4899020807)) (node (lf 1450033) (lf 1008901980485435432) (lf 1450033) (lf 1450033)) (node (lf 15034097868) (lf 1130511268676403222) (lf 15034097868) (lf 15034097868)) (node (lf 13798700558169410289718) (lf 96766418878476) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 29139004497941) (lf 1144013269854871604) (lf 29139004497941) (lf 29139004497941)) (node (lf 16577388711) (lf 7084360467899201519662) (lf 16577388711) (lf 16577388711)) (node (lf 12691792317210438467608) (lf 1130531060959739942) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3514795) (lf 130851414065240) (lf 3514795) (lf 3514795))) (node (node (lf 1269899) (lf 7379400274593406222360) (lf 1269899) (lf 1269899)) (node (lf 12953575607) (lf 9371954895824997842998) (lf 12953575607) (lf 12953575607)) (node (lf 1892515) (lf 127553751547992) (lf 1892515) (lf 1892515)) (node (lf 3375425) (lf 130852890460196) (lf 3375425) (lf 3375425))) (node (node (lf 57727649128457) (lf 864776894657396764) (lf 57727649128457) (lf 57727649128457)) (node (lf 40136939708425) (lf 738675560435449868) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941613) (lf 127552476479496) (lf 1941613) (lf 1941613)) (node (lf 3457393) (lf 7305658340891777351716) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 548871) (lf 3162487) (lf 8560081973902582349860) (lf 548871)) (node (lf 90068884478223274941366282) (lf 6641602571436743295004) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933166948361) (lf 85221547114508) (lf 48933166948361) (lf 48933166948361)) (node (lf 892973) (lf 6493992579054663139336) (lf 892973) (lf 892973))) (node (node (lf 40134926082057) (lf 1008895937198424092) (lf 140751448604740) (lf 40134926082057)) (node (lf 4362477615) (lf 954862082686615592) (lf 4362477615) (lf 4362477615)) (node (lf 14430150867) (lf 1130533258909286422) (lf 14430150867) (lf 14430150867)) (node (lf 17114783975) (lf 135249326424076) (lf 17114783975) (lf 17114783975))) (node (node (lf 46732801187861) (lf 918834390481076278) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282405017) (lf 7084369475098456277038) (lf 12282405017) (lf 12282405017)) (node (lf 1827037) (lf 1130538757541249062) (lf 1827037) (lf 1827037)) (node (lf 3293449) (lf 936831195797438484) (lf 3293449) (lf 3293449))) (node (node (lf 103914386137229) (lf 9371648634557661675544) (lf 103914386137229) (lf 103914386137229)) (node (lf 17114325167) (lf 9371846814931498893376) (lf 17114325167) (lf 17114325167)) (node (lf 1990819) (lf 138005219033176) (lf 1990819) (lf 1990819)) (node (lf 3522881) (lf 108862791794726) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7158066364012550996100) (lf 3383707) (lf 8560081975002093977638) (lf 7158066364012550996100)) (node (lf 90673421238059478307602444) (lf 7379508363183486566428) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1044945627757707400) (lf 96767426281520) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 909359) (lf 1153012773199069192) (lf 909359) (lf 909359))) (node (node (lf 7453250302387237781643) (lf 112161125400616) (lf 1153052359779008582) (lf 7453250302387237781643)) (node (lf 11879694508) (lf 1008916274136809512) (lf 11879694508) (lf 11879694508)) (node (lf 134704470319301) (lf 1704091) (lf 134704470319301) (lf 134704470319301)) (node (lf 2105577) (lf 9933275156) (lf 2105577) (lf 2105577))) (node (node (lf 6641530511650192507012) (lf 963877535526600768) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1548467) (lf 9371900848231422787630) (lf 1548467) (lf 1548467)) (node (lf 6510321749) (lf 1130537658700693552) (lf 6510321749) (lf 6510321749)) (node (lf 3375389) (lf 1153049057888632852) (lf 3375389) (lf 3375389))) (node (node (lf 417827) (lf 8264916047727113371672) (lf 417827) (lf 417827)) (node (lf 581699) (lf 9371954905720602493000) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 140754334679156) (lf 16443613413) (lf 16443613413)) (node (lf 3539277) (lf 135251742343216) (lf 3539277) (lf 3539277)))) (node (node (node (lf 10000375941) (lf 864774695835664408) (lf 7305793455477668479024) (lf 10000375941)) (node (lf 8707709976289488486540) (lf 8265006121918684200988) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12249124504285601153036) (lf 1130485979774369812) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 202317522337840) (lf 891787498916200456) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 918828891447050372) (lf 954870334929666092) (lf 140753461166168) (lf 918828891447050372)) (node (lf 11363716799950764785684) (lf 7896017206044386557996) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 65426780905495) (lf 1130494776941264932) (lf 65426780905495) (lf 65426780905495)) (node (lf 141304358953199) (lf 15570419816) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 118207768879251) (lf 954875276826345539) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362575925) (lf 9371846808334429126708) (lf 4362575925) (lf 4362575925)) (node (lf 15101321431) (lf 1130537660042870852) (lf 15101321431) (lf 15101321431)) (node (lf 3326245) (lf 738672808166719510) (lf 3326245) (lf 3326245))) (node (node (lf 1026919682161262724) (lf 7379517368183718068248) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 125908377215173) (lf 1130493675550572552) (lf 125908377215173) (lf 125908377215173)) (node (lf 7986798631) (lf 1044913188003184648) (lf 7986798631) (lf 7986798631)) (node (lf 3391835) (lf 17181491270) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13355786375) (lf 107212853018652) (lf 1071971072335527984) (lf 13355786375)) (node (lf 131404458762415) (lf 864785690750451752) (lf 131404458762415) (lf 131404458762415)) (node (lf 8707854109071898132620) (lf 1130534358286712852) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16443662549) (lf 1153051256106614792) (lf 16443662549) (lf 16443662549))) (node (node (lf 149536802701320) (lf 864790095440904244) (lf 149536802701320) (lf 149536802701320)) (node (lf 11437260579116744491030) (lf 7896107278036934131756) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 48934106603545) (lf 792724804284579878) (lf 48934106603545) (lf 48934106603545)) (node (lf 3195139) (lf 107761669701700) (lf 3195139) (lf 3195139))) (node (node (lf 1261021641035644936) (lf 1144031964036055126) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1564735) (lf 7896107283534492270646) (lf 1564735) (lf 1564735)) (node (lf 140752589652176) (lf 13959913560) (lf 140752589652176) (lf 140752589652176)) (node (lf 3391797) (lf 140747555405846) (lf 3391797) (lf 3391797))) (node (node (lf 1035927981061849222) (lf 7896125281440327368728) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 118210990497927) (lf 1130534357481406472) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241481) (lf 675614716802023432) (lf 15638241481) (lf 15638241481)) (node (lf 3309923) (lf 17181769832) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1204357) (lf 3342711) (lf 8560181053094384680996) (lf 1204357)) (node (lf 11745452171) (lf 7527046286976412385308) (lf 11745452171) (lf 11745452171)) (node (lf 114912455614661) (lf 1062934733606715404) (lf 114912455614661) (lf 114912455614661)) (node (lf 130307497500845) (lf 8707601867903835865096) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 900803497552822404) (lf 1144000075715338268) (lf 140750642413636) (lf 900803497552822404)) (node (lf 3288703017) (lf 900819985864507432) (lf 3288703017) (lf 3288703017)) (node (lf 14430134419) (lf 1107970730551590934) (lf 14430134419) (lf 14430134419)) (node (lf 16577781943) (lf 6494001588452941152268) (lf 16577781943) (lf 16577781943))) (node (node (lf 117108257235091) (lf 1008906383028650038) (lf 117108257235091) (lf 117108257235091)) (node (lf 1499289) (lf 7379562416274619760686) (lf 1499289) (lf 1499289)) (node (lf 1810587) (lf 891809493645049904) (lf 1810587) (lf 1810587)) (node (lf 3408145) (lf 13959856148) (lf 3408145) (lf 3408145))) (node (node (lf 990895282651873428) (lf 954846689523728408) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1441187619047702576) (lf 9371864829330008408128) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7047258181) (lf 1130537662458789992) (lf 7047258181) (lf 7047258181)) (node (lf 3260741) (lf 129753513033766) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2483101701) (lf 3506559) (lf 8707745999584586399782) (lf 2483101701)) (node (lf 103915728511141) (lf 8264952078723155656732) (lf 103915728511141) (lf 103915728511141)) (node (lf 630859) (lf 13959913614) (lf 630859) (lf 630859)) (node (lf 140203773452463) (lf 792708307113869320) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3020136461) (lf 117660831105064) (lf 129756331606104) (lf 3020136461)) (node (lf 1466419) (lf 1008922871206674472) (lf 1466419) (lf 1466419)) (node (lf 134704470204565) (lf 15570526312) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056427) (lf 114359276781590) (lf 2056427) (lf 2056427))) (node (node (lf 7822230220957683957892) (lf 1008913531800387648) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564851) (lf 7084369478396991160372) (lf 1564851) (lf 1564851)) (node (lf 6241820749) (lf 891820488761327684) (lf 6241820749) (lf 6241820749)) (node (lf 3490077) (lf 96767089967126) (lf 3490077) (lf 3490077))) (node (node (lf 1466531) (lf 7084333434206809341976) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 9371909871923351961676) (lf 1630403) (lf 1630403)) (node (lf 16443547813) (lf 6493884492663606050824) (lf 16443547813) (lf 16443547813)) (node (lf 3539279) (lf 13154058308) (lf 3539279) (lf 3539279)))) (node (node (node (lf 13221666949) (lf 918823944382414872) (lf 8781532981377116962864) (lf 13221666949)) (node (lf 61026184060967) (lf 7896107269240841109532) (lf 61026184060967) (lf 61026184060967)) (node (lf 130305886871749) (lf 1130493676355878932) (lf 130305886871749) (lf 130305886871749)) (node (lf 7852679219) (lf 114358336815112) (lf 7852679219) (lf 7852679219))) (node (node (lf 95667109314694) (lf 1008913530458210348) (lf 9003074085033454960744) (lf 95667109314694)) (node (lf 12685058197) (lf 7379517379178834346028) (lf 12685058197) (lf 12685058197)) (node (lf 135804116164807) (lf 1130511269615927332) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445881521099734106334) (lf 2097294) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 118209782145159) (lf 1008918479804039244) (lf 118209782145159) (lf 118209782145159)) (node (lf 4094074925) (lf 9371864822732938641460) (lf 4094074925) (lf 4094074925)) (node (lf 193520556802136) (lf 138002669551686) (lf 193520556802136) (lf 193520556802136)) (node (lf 3326247) (lf 8560036930209727168534) (lf 3326247) (lf 3326247))) (node (node (lf 56628003282983) (lf 8264961083723387158552) (lf 56628003282983) (lf 56628003282983)) (node (lf 8412670172896167502018) (lf 1130500272620437512) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257863) (lf 7305577260705321746440) (lf 15638257863) (lf 15638257863)) (node (lf 3539291) (lf 15973613678) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11208417415) (lf 810737553593761820) (lf 140749300236336) (lf 11208417415)) (node (lf 131404458745999) (lf 1008900880973791272) (lf 131404458745999) (lf 131404458745999)) (node (lf 183625824419910) (lf 16845553686) (lf 183625824419910) (lf 183625824419910)) (node (lf 16443416757) (lf 666610819571810316) (lf 16443416757) (lf 16443416757))) (node (node (lf 12013707411) (lf 954862087988478004) (lf 12013707411) (lf 12013707411)) (node (lf 12282388647) (lf 7896125292435443646508) (lf 12282388647) (lf 12282388647)) (node (lf 53332287332425) (lf 891803996086911014) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293443) (lf 1044943974731415622) (lf 3293443) (lf 3293443))) (node (node (lf 84122774184073) (lf 1144037459110920259) (lf 84122774184073) (lf 84122774184073)) (node (lf 8523358271) (lf 7896125297933001785398) (lf 8523358271) (lf 8523358271)) (node (lf 1925349) (lf 129756331991148) (lf 1925349) (lf 1925349)) (node (lf 3424567) (lf 91270471270436) (lf 3424567) (lf 3424567))) (node (node (lf 57727112241189) (lf 8265096191712208519192) (lf 57727112241189) (lf 57727112241189)) (node (lf 963880284776317062) (lf 1130538755527983112) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7315742763) (lf 90169080578056) (lf 7315742763) (lf 7315742763)) (node (lf 3260777) (lf 134156391448686) (lf 3260777) (lf 3260777))))) (node (node (node (node (lf 1204359) (lf 3375485) (lf 1107975676206186532) (lf 1204359)) (node (lf 26941055131685) (lf 9371720694350722990108) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912455614601) (lf 140747891376140) (lf 114912455614601) (lf 114912455614601)) (node (lf 130307833036972) (lf 6494001586253917896712) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 109961364447364) (lf 95668450738216) (lf 1153051260133146692) (lf 109961364447364)) (node (lf 401453) (lf 900825483422728232) (lf 401453) (lf 401453)) (node (lf 46734814781461) (lf 11141341222) (lf 46734814781461) (lf 46734814781461)) (node (lf 17249001717) (lf 9076590794773249785868) (lf 17249001717) (lf 17249001717))) (node (node (lf 99516339658901) (lf 900825483422728227) (lf 99516339658901) (lf 99516339658901)) (node (lf 1581209) (lf 8265006131814288850990) (lf 1581209) (lf 1581209)) (node (lf 1826971) (lf 96767425839152) (lf 1826971) (lf 1826971)) (node (lf 3178773) (lf 134150351650836) (lf 3178773) (lf 3178773))) (node (node (lf 2342934) (lf 6420241640352802766872) (lf 2342934) (lf 2342934)) (node (lf 175926223011888) (lf 8265105220901695832128) (lf 175926223011888) (lf 175926223011888)) (node (lf 7315693605) (lf 1071986464089030764) (lf 7315693605) (lf 7315693605)) (node (lf 3211591) (lf 107763951239216) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630618117) (lf 734172511369134104) (lf 1044926379995103270) (lf 4630618117)) (node (lf 130304812916909) (lf 7822239228152575868956) (lf 130304812916909) (lf 130304812916909)) (node (lf 13758980235) (lf 129752775114860) (lf 13758980235) (lf 13758980235)) (node (lf 139654017663150) (lf 9076590792574226530312) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 112710479093899) (lf 878297596391964716) (lf 140753059315816) (lf 112710479093899)) (node (lf 16308936883) (lf 7084333445201925619756) (lf 16308936883) (lf 16308936883)) (node (lf 1098995421161226388) (lf 15973179502) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 208914994659388) (lf 140747555848214) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 5838675991) (lf 1144021520621748288) (lf 5838675991) (lf 5838675991)) (node (lf 1466539) (lf 7527136372163099492404) (lf 1466539) (lf 1466539)) (node (lf 6241755165) (lf 107762542116932) (lf 6241755165) (lf 6241755165)) (node (lf 3440927) (lf 10067050518) (lf 3440927) (lf 3440927))) (node (node (lf 88255274378863047984037892) (lf 8264925054926368129048) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681115943860034904130) (lf 698134917183275016) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7449944167) (lf 675618018558132232) (lf 7449944167) (lf 7449944167)) (node (lf 3473751) (lf 134153572876356) (lf 3473751) (lf 3473751)))) (node (node (node (lf 2617319431) (lf 963859940656201752) (lf 891809489148756016) (lf 2617319431)) (node (lf 11142328850567662002218) (lf 8265060165114212745244) (lf 11142328850567662002218) (lf 11142328850567662002218)) (node (lf 114912724033677) (lf 1130511268542185492) (lf 114912724033677) (lf 114912724033677)) (node (lf 16309182643) (lf 1044909887320686600) (lf 16309182643) (lf 16309182643))) (node (node (lf 11678113926) (lf 864786796906020910) (lf 11678113926) (lf 11678113926)) (node (lf 16443154581) (lf 7379562415175108132908) (lf 16443154581) (lf 16443154581)) (node (lf 1108007568553951430) (lf 137999715860516) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9408965512754617893054) (lf 891809492772634672) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 7896026202252887867526) (lf 963886881576763476) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 499757) (lf 9371954894725486215220) (lf 499757) (lf 499757)) (node (lf 23623114840) (lf 1130531063107223622) (lf 23623114840) (lf 23623114840)) (node (lf 3326251) (lf 882787996242837526) (lf 3326251) (lf 3326251))) (node (node (lf 88859811120685952419553314) (lf 7822284261949826400280) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8412670172895966150788) (lf 114359612276744) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911015) (lf 8707529810309797806088) (lf 16040911015) (lf 16040911015)) (node (lf 3440993) (lf 15570108504) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1122313) (lf 878307490923020316) (lf 9076870037741356564528) (lf 1122313)) (node (lf 8781505959783715651726) (lf 864786790262095912) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 123709085556937) (lf 792718756635082774) (lf 123709085556937) (lf 123709085556937)) (node (lf 65427854778423) (lf 78074721533964) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 1220629) (lf 1008905279020490804) (lf 1220629) (lf 1220629)) (node (lf 12819292311) (lf 8265105209906579554348) (lf 12819292311) (lf 12819292311)) (node (lf 12691792317210438565960) (lf 91269867700262) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3416479) (lf 17181573262) (lf 3416479) (lf 3416479))) (node (node (lf 84122707067016) (lf 6641530511643681980440) (lf 84122707067016) (lf 84122707067016)) (node (lf 516143) (lf 9371900852629469298742) (lf 516143) (lf 516143)) (node (lf 1925351) (lf 138005085552756) (lf 1925351) (lf 1925351)) (node (lf 3506491) (lf 11006574628) (lf 3506491) (lf 3506491))) (node (node (lf 26940786647049) (lf 9371954879332323426328) (lf 26940786647049) (lf 26940786647049)) (node (lf 1646665) (lf 698139315498287116) (lf 1646665) (lf 1646665)) (node (lf 16040943787) (lf 108860778528776) (lf 16040943787) (lf 16040943787)) (node (lf 3375473) (lf 17181868148) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1335435) (lf 3473789) (lf 9076843009546522525732) (lf 1335435)) (node (lf 59926672416805) (lf 7822203199355556839452) (lf 59926672416805) (lf 59926672416805)) (node (lf 128106595131529) (lf 1269902) (lf 128106595131529) (lf 128106595131529)) (node (lf 8523735147) (lf 8560036922513145774088) (lf 8523735147) (lf 8523735147))) (node (node (lf 13624254603) (lf 105564055535656) (lf 1098987168514900038) (lf 13624254603)) (node (lf 532529) (lf 1008911876090232872) (lf 532529) (lf 532529)) (node (lf 64327403610133) (lf 13154607172) (lf 64327403610133) (lf 64327403610133)) (node (lf 2023657) (lf 1062926485121859596) (lf 2023657) (lf 2023657))) (node (node (lf 99516339626117) (lf 954868685058244672) (lf 99516339626117) (lf 99516339626117)) (node (lf 516139) (lf 7896125293534955274286) (lf 516139) (lf 516139)) (node (lf 2056395) (lf 1062946279485440048) (lf 2056395) (lf 2056395)) (node (lf 3277079) (lf 114359142121492) (lf 3277079) (lf 3277079))) (node (node (lf 1335331) (lf 7379472332187444281368) (lf 1335331) (lf 1335331)) (node (lf 17248559281) (lf 8265060189303468556360) (lf 17248559281) (lf 17248559281)) (node (lf 15906709733) (lf 1130537662861443182) (lf 15906709733) (lf 15906709733)) (node (lf 3375437) (lf 127555160834096) (lf 3375437) (lf 3375437)))) (node (node (node (lf 9463472261) (lf 810737553325326360) (lf 8707908129171172032550) (lf 9463472261)) (node (lf 130303739076749) (lf 7379562406379015110684) (lf 130303739076749) (lf 130303739076749)) (node (lf 51132458639373) (lf 135250333253750) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449944113) (lf 8707745983091911983112) (lf 7449944113) (lf 7449944113))) (node (node (lf 112711552835717) (lf 878307491996762156) (lf 140753461969006) (lf 112711552835717)) (node (lf 29140480991253) (lf 7084360466799689891884) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426915254343) (lf 16846340214) (lf 65426915254343) (lf 65426915254343)) (node (lf 210015244697710) (lf 13154500676) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 5838659591) (lf 1008916274136809539) (lf 5838659591) (lf 5838659591)) (node (lf 2056363) (lf 9371810779537410097204) (lf 2056363) (lf 2056363)) (node (lf 15101304989) (lf 1062957274601717828) (lf 15101304989) (lf 15101304989)) (node (lf 3178789) (lf 135249997512726) (lf 3178789) (lf 3178789))) (node (node (lf 125906229502117) (lf 7896017195049270280216) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115943859833552900) (lf 698140414741495816) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986864231) (lf 882783601417551880) (lf 7986864231) (lf 7986864231)) (node (lf 3277145) (lf 13288276038) (lf 3277145) (lf 3277145)))) (node (node (node (lf 4765048839) (lf 1144003925751349272) (lf 1153030368069730352) (lf 4765048839)) (node (lf 105015240155303) (lf 8265105201110486532124) (lf 105015240155303) (lf 105015240155303)) (node (lf 130305886822541) (lf 85222083985428) (lf 130305886822541) (lf 130305886822541)) (node (lf 7852679221) (lf 9003056017858387312648) (lf 7852679221) (lf 7852679221))) (node (node (lf 18253709320) (lf 1008901984982138926) (lf 18253709320) (lf 18253709320)) (node (lf 30239992635415) (lf 8265006130714777223212) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108007568553853078) (lf 1071946881670430756) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17248821441) (lf 1071953477867782192) (lf 17248821441) (lf 17248821441))) (node (node (lf 13745439023113) (lf 1144030864524427348) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953559197) (lf 7896071254737473241142) (lf 12953559197) (lf 12953559197)) (node (lf 123709958095056) (lf 1130534361642156102) (lf 123709958095056) (lf 123709958095056)) (node (lf 3359023) (lf 1153030366324899862) (lf 3359023) (lf 3359023))) (node (node (lf 100617059360903) (lf 7822320290746845429784) (lf 100617059360903) (lf 100617059360903)) (node (lf 5839052807) (lf 1044920334828765192) (lf 5839052807) (lf 5839052807)) (node (lf 1908841) (lf 6124994647185017716744) (lf 1908841) (lf 1908841)) (node (lf 3539297) (lf 16509747288) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1677795333) (lf 918820090991370268) (lf 1153030369411907652) (lf 1677795333)) (node (lf 3288719405) (lf 1144009971319816232) (lf 3288719405) (lf 3288719405)) (node (lf 15034097864) (lf 1130512368188047382) (lf 15034097864) (lf 15034097864)) (node (lf 13798732086115580952630) (lf 13959790604) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 46731190542357) (lf 864791188308672547) (lf 46731190542357) (lf 46731190542357)) (node (lf 16577388695) (lf 7527082325669036064814) (lf 16577388695) (lf 16577388695)) (node (lf 12691792317210304249880) (lf 1062940781927301158) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3547567) (lf 17181032536) (lf 3547567) (lf 3547567))) (node (node (lf 1286173) (lf 7526974227183351070744) (lf 1286173) (lf 1286173)) (node (lf 12953575599) (lf 7527172407557188288576) (lf 12953575599) (lf 12953575599)) (node (lf 1990891) (lf 138004279394392) (lf 1990891) (lf 1990891)) (node (lf 3408193) (lf 135250937036836) (lf 3408193) (lf 3408193))) (node (node (lf 10920688686960707141640) (lf 918820090991149084) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 57730333745223) (lf 792718755963994124) (lf 57730333745223) (lf 57730333745223)) (node (lf 893035) (lf 129751499767816) (lf 893035) (lf 893035)) (node (lf 3482023) (lf 747687704002871332) (lf 3482023) (lf 3482023)))))))
set_option maxRecDepth 524288 in
private def p28552 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2527c5c04f07a11ba600e801701a11b9e00486e90dcd3e1e2fa84388fdf027c22680c687eb01c41fa4725a1ea1f4a38cc7d709ab20443924007800e00048ce43f5875e13542ec83f484bf0e1c36b40d78b460f3a03dc5a50bd1000e02b805901b6000c7608f991f0e014c03d407d8b2206da001c0db00aa015c02980031d563cb4797807b84c2035a03cc1ab1f15000e06d805700a6000c03c8f9b1d861c6406b40798006036c03d807900fa015c029825f0e32456c7c885d50fde463c2078f84a2b7014c2ee91c303d2035c1808ec71d963b342dc918f0c6a103c2f88ebf22b63b2238cc7191d7609a47c8471984c60984765425f9d7a3e0c7d1800584da035a001c0db00ae014c0018f9b1d863e2413081ab0bba0792001c07b00f201f402b80530006001438c825f2386035c7634719a3423e3212fc1ab0bba0984763841504be46fa002c00300f601f402b80530e32001406b8eba800b014c2ee80d700091c6600180db00f601e403e80570e321fbc8c84f8b85f6079a38cc2610bba014c002c005231d097e7c581e6800b06ac2078ec51d7e00148ba825f1d7211047538ec9009a08cc2d581c480070ebc06d807b00f201f402b805900a63e0c2ee91a107ea463c7cf8f9d097a103c2db8f97000a1c640018f710926126c7858fa501da013416c812d236a052c8c051c5870a1b42255c4a70956148a8e1c1ab0ba2079238cc00700021c6215cc2b9068547062a08466a37f0ebc20a85cf07e546f6027812ca3770d341c947bf90261faa376c6ed0f7e13ea8dcc2150551464e07681569f17052c4c646d78d561b5a0f0c1ab03c11fbe0298f8b23423e341d791931f2217541fa84d50fde16e47c95191a322103c402863b1f1d464e02991a11f1a16dc1d787ef07ea15b42bb85d91f26464c21d8441000a3e3c7b782330c291fbe02991a11f1a163c25e84d50fde3e4a8dbc40f231d46d62ee83af01b601ec03c807d00a63af413691a107ea3e8c7cf84bd09aa163c2db8f9d1f4e1fbe8c9843b0fde178a8d9c54d08f946c61d681a900a2009a8d7c4870a4546b6208919e987716a422d83d6900b115423d46f18de2201261ccc3b1872148a8d5d1a50fd946a62d8805107a504263e887908007127400180010211469e3de91a5902a1d028d1c4bd09f51fbe3f786ed08fa1efc2a684fca34310548cfc5cf231d1d1e24e89de8deb03bc1a140058b6e163c002800122ea178c05987f3036e0ee637a8746814f05f4053425f893a0ee212dc25f04b60d0a1dcc0070002163c2db83b88e33163c1dcc5e322b20ef2084c4fb07721ef440a80b10e3204228cec4fb22ba0ef28adc44122b5466e3fa87be8147028c06850778b6e16e483b43ef875e0fba8c7c3af07e146161d7918e8dff1cf42aa86ff0fbd1cce8c28732a33311c48cbc6fb0e7144563e985548f5b44543d651958be218c28c9c5b922b5464675f8f9704c23e128c7c5dd07e146362ed81e6a31703b40a8518988ee157a871c53f21c5461e1b2818e8f5314b423885550f52461641387d2a30704840898026821f043c08d8026a3033e640f48f82831f150c0c7517f8a8212ca8bec5d922f70ebc1fa47b58f6a15528bcc3af0bba0fd28b3c17922cd07a60d585dd03d145de29e847708c545d62db915aa2cb05e48b25173904e1ea28b8c78f0e371fd438d516f8a7a118a8b6c8150f1945ae2ee81e6a2d31ca43ea46fb8df61eb23acc81b0eb11ed688487d48df31be43da51678a8a45961af8190a2c71e443e88744a2c30d7489e43b9800e00041dc915f89f645763c688150f7943962a290e4a1db15ac876878a8da31aac368515b800e00042c783bb0bc645663c688150fd9455e0be80d0904b209432251558ed2204440e51538ba618c28a8c20904e5453e2bc857f0c6145362b6856f0c61452e3978820a29302a42fe913ca28f191c412c825104e1fda8a2c0811be51ff637d87fca2570d548955143a1ea205a35fc6230d7d450605e8190a27f06b40d78342a1cf0dbc31190e7072144f61048246a1cf439c36150eb8c4643aa89dc74910261e2a89cc06101220034068513780d2034289ad0f1072144ce37d871101c51d4e3bf872990361ca2389d0f1071d1bf63c280e30dfa1c4a372c6e50ea6081a898c36104811d9e40d8766a25f0ec41d98522a217442c324512d81ee196c25a512b8a7244a630386b8a24f0acc892c20906c20d0a891c539030143c6884877e8e030d5c30386450fee1fe438086f70f522064878512186c6045c1cb511f832206341b1812ca23b14e435b511b8b5a0f5288cc73f0c73204c3a446378c6e15dc31c51178c4e3b2a06ac0d5002a035a3c3c6ff0f0d1d9637f87648fc31b943f0856aa227444c36151158ffe20b2889c82d0ec71ffc3b1475f904e1d7a888c0ed004d443e24384b4a21b191435c910b8ff2442640d8818a20f0a7c882c36d22070e4c880c19b21ff1df487ec8270e6543ee311837b21f31b0c0cd90f7905e1cee3ee873aa1eb209c41250f3904a20b438086fb102e1eb4878c6b90a0211ca877c361048543b640987e0a1d70dbc36190e98726439e41288270ef943960bc80c121c70d940c8472f8dfa1cba870c0e321bf1ca440d870e831f05e408c818e872f05e40c74395872e0c6c1ca50dd8a5a0d2c0c050db86da066286cc2890c4e191a86bc43508c1) (q (ReplayFast.packedGroup 6 0x209c3ba476d904e1db23e5c7f51019081e40582068dc7204c371456b8fd215aa3e4c7e70ad51f1e3f2856a8a0b1f3c28247c58f9214123bbc7cb0a091dd63e285048ee71f3428247578f8e1412191c77706451d563ba83228e171dcc19142078eaa081a375c757040d026e385809a80131bac00446e38dc60022377c6ef00111bce3798008a4db05e4936529f8baa0fb2929c05f24a549862009260a45f0ebc91741b78b2e06da7c3c3b11f0d3e2e1d68f8a98770eb461d40d7875a035a03cc06f00f14a762e8807aa1c705e487140f582f603d232cc6ad0cb1084e0d682128d9f1aac36746d38d561b4a36ac6ab0da907960d581e483c706ac0f14439876210e20c5c179031506360bc818c832705e40c941c78352071a0e1c1a9038507160d481c487a30eb41e843d7875a0f5a2fdc6af0bf50fce1d783f2857706bc15d4491876612420e0c1a9038144761ac911c87a70eb41e943cf875a0f3a8c6c06f231949460379250a38701ac8e141e980e607a28d4c3ad23514a6e22b83d2a467009c2bd81e4a2b3121c26b424b880a45620edc5bd034647b40ed4245848a0ca412552318826463a074c05b034603a49189232a483101492052998076490294bc0670f7f17548c747498b761d243df9218a4cb16a493251278706449a94ac2bd02594a4e03291fa8e9f1dec3a747958a12135a3a4c1a3074e1d243ca81db07c60b7425e8156a5230bbc1a143bb806e02cc1dd528f8a96097a8acc03b23a2456492051eda3da178a946c08d001a034a8c6c1ab060246320f3c1ab03ce0794177825aa3f706ac8fd5241874a163c920528b80ae178c0a29286a50b0e9c942517980e645e290bc0f10a4512b62569216877b0e941de52898346076a8b5c1ab22d54a1e016816501114a1626083e2a48b068c922516b85f645aa941c06d22f5496e2c69218a3f7176c92d47f38be247ea2f9c5f30a451c262f88610828b1fcc38440e981d205840a2527582ea49d2267c4d3099d4a062a084b487e30ebc03383f0a4ff172c2f4527d8b321284332527b803a03623b8c8270ee20c8a93cc0e902c2127401d810aa4ef0d8416d457f8afe18d293ac041011d49ce1d785cf08320fc292ec1ab22d512ee33e925d0e9d12de25b8509097549c637886648f870d74120472181d212740a284fb0e421dec3e1526f8d2213721eac3ad07a949b62a1818ca4d715bc31a471d8076127407483bd028a1e2c409871ca4cb0eb40259264902b0b3c16583428f1b1e3424e88150f7a13fa876c5ed21d949a60748144a38709848e152678af615f4013526588be0f4a22ec45d08a2148a267c4cf0a45498e3408588a4c30164926525f882217a292ec77b101d1f8e40a87e30ad51e460d581e68de31bc43c848079026201a92dc2fd03cd49662f88634a32705c48c951ef8e521cd233fd1ef0f1919ee33f85690cf5495e01891e6a4ab068c2e382e503b5494e0d185c903b549462e88078a49f093406c524d874e171425f83e2a49709a406a422b846a08ac1a152498a261182923d1dd0fd5491612781d8a3cf0e942cc849b0779137e1d7841323cd137626e851109bd46160399184a487121c26d5241893a0ef288dc3ad223548e61729238a47f171426383e2a47b486402c923b8fe20224383c7d10e0d48e60d19232a46f003c0058150a46b002c0a952338b7a016c0ed43ed875e0fb2918c74d0e3f1fd438f522f80da0fc2916c6890d16055287bd0f7033148ae29d92298a8e157a8b5c07322d5489e08c85430969489623b861a82b300fc0468015018d05560ac801702a9471634591c4a4473fdc7c082c31e3548860d48049038146d61b691b4a43f03b4093461b8a76157a30bc61b0ade185a90ec81f0ebb1ffc3ae521b831a03b488f52198b76178a90bc4a90a4548563118701852e1c0217cc09d01850bce17c82f30685484e07681529deb189c77a5113a226095a3f9c77b0fe506de0d08035044606da908c0ed0259483e04e80cea41b02740635067a27e0d0c32a82baa0cb4194833863b20c520661918819102d481e0899206a4171b7c2b2519186fe4642904c0d3041602741244567875a14ec29e83d68acb159c28385648ef30c8c3c48778905720ac3b7c8110edd481e2a18396832305e40c852058d9a0dfc3195203813a0312900c17d02f203128ffc7971003205440051fd813a03428fdc6c70c6147e60d6820b004d47de00c8588a3eb0e9c02f83e2a3e71d0c401c7f5100547c60d585d70b11028603080a08e831d048f7c8150e0947b631c87eaa3d71e544098702a3d3082413847b190221ec28f3c04507a947962c486ad0ca6148a40cc8270ee11bde40c86f723c71f542a951e18a561aca8efc3a5077547764098794a3b7476c8ee8f8d03d63de28eec1f903e63dba8edcf711f3e07bc7c151d9834206da8ebc2710c6947561a986b48ca31ab432851d38c6a08241a146518ca2148a8e8c58f080a178a050c2090142033a066c0ed02510326064800d019946d68da8552a39f0dcc09a8198a39b0ddc0cd51cb87021aac34086db0da547261b591baa38f0d5c30586b8a37f15548dac393233b1f6c3ee8784a2eb15248ba519184120a8413b51818a6a181488651758d561b741c086d4a2b7133437c87368263154c24f8180825704ac0078130812f06a402185af05aa071a04ac0970016) (ReplayFast.packedGroup 6 0x20729e0c625277f0dec36153bd8a921582879c62321e54d2e2d581c484af095c9a58472a77714d435c465585f601bc8c540ef8caa03ba9dcc14121ee1b123adc34f056206cc162875b044d4ede34586d2a76b14ec98053b3902e43d49d8c37526fd4ebe2a486d90ac1471e29a91c68eb71da43ad4447885e111a9d6c5470ac54eae1b788248f63152436b44a58f6212929d4c6ef0f914e9e1a986630d6d4e9640b93a3a1ea4e861bd937ea73f16a41ea438f85360e3a9cec2b1271d4e6e87886b8904b188c41253998c0a1ad29cbc51908cd4e5635c93938ef6110a415c67505d620ac3605391885e110a9c7c66322a94e3608e84b4a71314fc9c4538b8c0a110a9c4d0e3072e011c05a810d004d45561a991550d6d4e1e3b78736a70b175c0f153838a7e0e5a9c0c5490abd409e0f69026a6ff188c361537d84824dee2d581c6a6f317f435c53778ffa191a9acc35d05424d629bac48709b14dce2178472a6e34a64233536f80d6009a9b6c62510494dae23d8564a1e743cc3614ee181aa3b829b4c38126cf1b6c1d0536580e2462a412c8250d85453e2e9914e8f5b17641f6476b8f5a11ba35dc42f26bd06161a98663020e0b1c3b587690e5e20740c286bb015217f4123536382820f6c8cc819ca6c303f40c05155a2aa0b1a9afc6c30f5a11ca9aec48709614d6e091839689471ec4251535986fe0e829abc53f202d4d5633a86c0a6a71b7c9a853018a8e1582222d30108894d4629d8560a69f453493f534d8ba2078a9a5c7650f5d1c8e3918166a6031e8c396477b8ef62082391c7290e45070602681c0a4bf1bec238521b8a7e45928f5c53f0321425603883ee8eab1c4439c46e787064a4413d45a180ae10042e4808923d60f8a219c59d26010b8e24e84ff233600ec3c792ee85bf010c0e2421b8832486a10bc5a324bd04f62d085a32129026e0d083a70e0a1c0c8d2863923ba476492983e30436085c17182df027a1d543738433013544460349110a69303c401353478b920762077c0ef05754d16126927b80d249ec0ad534384da03629a0c00301114cfe12680d4a50f1524369407b8b9601ea33fc02d250e19fc92052ab89424aaa99ec6fb0eed00160358004a6771c1c3f893398b7a178a2bfc5790afd4cde016840725dd4c962d89324a62f013498b52958b3a4a52973c5b100a24b9a16cc04d0b5e0b640e353358f661322999c04b07a14cc62c89300a65f16c402883d6a65b00c4044532b8b6e178a994c0ed05a604b2993c2d5038d4c9602883d4a64709849075321873e0ab298fc40f0fc94c6e2c7931aa63b168c20d87e4a5d30144974523f809e48fa3f2c04b0fc94c6e1de91df0a5e121498cc4470f461dda922c5c324894c5e2d2931585a6071a989c071233d4c462ce91dea617173c985530f883617a2986c4350bf54bae24e92eaa617105491753098b9e17a2114d30703ce15b40e381c5059208a412d834305ea0782983c22f059a0702982c22906850996132839905554c0e030809d1e954c0601a821d23b14bfe2d781c6a5fb141c26d52fb8ada463a97cc36122794bde03192f582e6024a979c5a503894bc6288855ea5df12741de52ed8cde12da975c59d23b2458c1de52e98ba21694973c79103ca071c89381c4a5cb16c40e352e3808a107404852e18b62071296fc23103894b760b092dba50a1304376c6ed0f314b66031817301194b5e02181c0a5ab019404652d380ce1064048527380ce49ca968c43b08f54b3e022841f0121045e08b83630a8a0e5a94ac03d077a06e4249929488d716f40fa81d888cb1194285846aa55f18e47a59253003a4aba7a5c5c900be18e492781d89e8f3d1c2608f4aa50b017494252cd8c96479c33e87cb0f1d4b2e2a987570fa908461088588a593130c33e44af895e0f5a808c5770c213d168088f44a58f19bc25852c58b964962961c06701194b0615e8318a57f093410a82a6a4b7493425f925aa29f453c34a52bd85ae12c23c6c78d0f114aee2ea917aa5730b9426180e8a56f14ec25952b58b1e178a959c53d08c14ac63f59218a3a345b43f691d0a55f0b740ab52ad8b1a178a955c59907792d9e09b813516cd4aa609c83e2a54f0c9418152a58b460f4a80bc35f072d3d2e26390169e8f3d1c25f8f4aa4b71e648cd84fc9ee7496c7b952a380ca0242950c54503194a6e259851908c54a66289855ea02313042619010a4b73ddc2608f2aa47f12bc88d523d80ce0fba90dc0670ffd450621b80a6a23f334466985229f0f018c0a9409f813e11447c348278b9617a436c914c90371b642b248138a7e0632408c5110969203613185d703c9202e2ee83f28fff173c1f9471d82c21c72098c52d02611c860b087208feb100c91e47e982f2486a3f3c179223d0eee1d283ba8fcb0eb494d47dd807e02323edc06101191f461ff925a8f9f0e9c91f407d834201f23e6c545228106d60d081b4837706840dd41b9834206e21dbc3a5076d0efe1d283be83bb068c0ee43e3874e0f8a0ecc1a303b1075e0d181d68f13101494c473d8f121cf2398c7890e611c563c487148ee71f743b947a58fba1f6a3bdc7dd0f491bae3bd86ea8de71dec37946ef8fa21bba3e0c7d10f81026e3ff809a8f471ffc3d1479d8ffe1e723a8c7ff0ea11c463ff87108ed320443b4475790361d5a385c81b0e151e8640d87a08eeb))) (q (q (ReplayFast.packedGroup 6 0x30462ea925897fb058c26085a090cf1a8464d8bf901b6307c0308bc08d431a8462f8ca7112a219a219c03d0b3a507c2194ae38ae615d401348958b52011420e8ae290cf304464d833d0656219c0d481ab048235644498895043a500a44ac17910ca06a40578bfc90cf317c43380410052347c64d889517f2327c6248cdd0e8a04249208caa912b010c64948679a3e317c64d817b02fa009c43381f903e602342b988c11926325c0e383070f21219e2b98867112a071a5dbcbb7193d225662f8c9b011a0a7ca0c486782f2219c19e832b048222540578bf89a3f32bc608cca718be326c350833d0656145c199859f084217a42e585d10b9a230413986d70086347c120924f284229fc53286231822087466f5421867a0ccc1398291157a188c66f81eb1a05507e8b191dea83b167c3084c37808630daa0dc17b02fa0eb40228026a80f0cf41999406a8330c44450489582f605f44498895004d505e31886a70da550568ab8270a827350c63292ab27fe3672632ccdf262e3192a08c69f09b5503e2cf83390a3a17c42c486a50d3e196210bc5cf042d50362038d7ca8170e44a04d19d0aa9501e1398d1ea80b1274376533188aa185a987c27703c9354600985889a6f12f460b4c5f98be2f02697cd2f07fa101c6a84d2f9a5e100469b52bd8816102469b52678e0e1fc495a52338c7e326a3f9c5d30fe533760fc933098bf326c06d940298b3013c90f4c1780b20f8a60ac5f123e1302e0f78cc898070eb41d7842697ff05ec0bc850f0a3a04a495e812697ef16a45714aed8b72178a571c45507a523060bd817d24cd18662bb8618916f48cc0db46a1993632cc45b832b067a091c290850f0a3a230498786a117ee0114020846909662b8c5768d3308425022576c22108822bb4601915718312b8e28e850f008a0104259852108d21a841108bff08822bb46018c5f15c61efc62c4c03893a32aa5ffc045193d2b8e290850f076a0fe42348ae297ef4c3c5e04bb799460fec65746a1976e0114021804119ba19046058bf70d42305a5fbcbf717fa300c195850f0672147460a82db09722ffa987c0db17f149a63208caea4671d1438393409b2f30ac9a18cee9a9b35342008d669a7f1a9c6724cff8c0a29aa607c17d26852ffe25082c315892f465e88051008a2f125e8cbd1008633325fac2fb246d2f8e02a815f24d1230631e8cb6916f0cac19e8247186e2f8c195833d048e05ec199817d17fe2fd466e88c1116e09cc0d58027181e33fc31e8c1099ff11049874c0f99ba05e443580b1181d22de66e817b02fa22dc69f8d97049e33fc0d592329a7f22dc0be80d902f605f492781ab004e0eb469f530f875a18f46a14cdd99ba50146074bf597fe2f8c195833d048e14840bd83330a1e05f423483ad004e06ac1398d1f249e22dc5fa8cdd843a088466e524f8a42145c287851d184a093c61c4d1f82fa03625ffcbe306560cf4123852102f60ccc287817d1a3e2ffca038469075a009c0d5827301b2309a5f1c32b067a091c290817b0a1e05f45f18d1f17fe493c6648223280e119c23483ad004e06ac673857d0aea224c0f7930f1a35501e664822302f605f446084411a26342c1d68027035615d467383d3083a2f340f68892a49f0cac19e8247186f05ec0be924e97c730dc195833d048e05ec0be8be3043e08849278bfca3af0cf419991d6a49f07140d48573004d2f8e195833d048e30dc5f1850f0a4211a430288c0a3630d2c6b7c36d072123060bd817d1182230c0134d3f918630a42208bf497c70cac19e824717c605ec0be83ad2362009c69f88931ab2107c6b781eb03ee2f226b7ccc503e22f126accd5903f207cc6624d5999b207ac67d4d3f86560cf4123817d02f60eb40138be31ab235bc69f4d8b8d12135a6b7c57d0aea07e40f585e919f535660be817b2362324a69fc17d02f60eb44498026986f0cac19e824717c605ec0be8c0f19fe30dc01381a919ba08740f58892986f0cac19e824717c633fc607817d075a0ebc69f8d59006e172402f8d6f19ba08742ce81eb23b230dc39f4d6f8ae6071261bc63903b2493c61b4be382f605f40d580270ae6501c6078be3038a33725f1c5730bae08746b7940b1b1650340fb85e908422f8aa06c21d1129502e0fc8894a80f143c29083ad08d2501c2878521075a11a410f86051185501e2b983ad280e08844618441038a3332a04c6411a75501e0e28bfc916f05ec0be88b7116a009aa02c21f17f9500e0be80d117e9500609b81968ddb12fc376924ca5cf177403992e6a7ff0b540e153fd8b52169c25853fb86d20b9c1c893f98ede1e029fbc6af0bea148a976c52d26c1049609292eca7eb0eb41d88460a7e7020407353f1885610942e7917aa7df11c49f6c6fb0f6d4fae29693e122d2154a9f4c52d27c24f9e8b48554a7cb066c3998556a7c7146428984da844f1ccc2a94225844e0c7411253e186aa02bc0c153df8a7e1582839c2810c4a41ca80dc6d90da9400e707901b03ea400a9eec06d09c14f6e1c382798d12152c369427584f20cc413a53d9823249b23b9c77310424e9a9ebd3af170d4f5608c84b2a7a70a5430493aaa7a3152436c93cf870e1b529e6c53f22414f2e2ed81e2a793123c07a50f386f643ca889c37b22254f1e28484daa7730dec33a93b8a78b14fc36e93bca78701ac0f044a5894a) (ReplayFast.packedGroup 6 0x184a33fc3e30016468433f474782ca1d1a33fcc6107c732cc43383e307ee499495e83e310ce32cc1fb926517a10f8e6578867196605e40be83e30cfe00a4018802f186a306c0658c45187919fe1f188670cfe308c61c8c3f18460ebca0f8c0f009630a261cc86707c619fc6118cb3187231146b9863f1a2530e661c8d0a988b16a498f4c23996630d400592008cff0f8c4338cb30cfe002c0368c37185d19fe61183e30cfe30fe659833d06665054608467f9846219c0458c3919ce344c02b8c3f008e19fc6294c3f986e32ca61cc63f1871308e1f18867184601cc61f4c23875e507c024804700e6303c60c8c2f011632cc0bc845901920854611467f8cfe345a611cc2325d630c261fd2331873148428b850f0a3a455c61c4c1b867233321f1c867188a0f8c0148031187e32ca1f1c08b196605e40be83e3018a30dc0618c1b042a08fc3c98c4d1ee9306e21d8c6487c732cc045800b008e306c62f843b07c645b4632cbed1869306e02480470016022c10a83e3234a01f464943e398ca05ec38287970112057465185bb07c612f48ab81531832057c60d4c6582fa016402b8d9698bf05e40644c4d877201f2622c867196631146878d2300b2317c0148c4c98bf30dc6894c4d8b7602a40458cb302f2012c0248d0b1992344c22c80c9042a01f439f874523ba04241f1846d2635311665985210a2e143c28e863f187235cc61b800b22ad30fe61a9200987b08fc7ba4c3588b2117c6994c2b8be2302e22a861097db163c8ef4be9881e2fda5edc40f0e352f46a068d3a8fb71ed435c471b88aa46a2045ccb30e361f6c0458bd10672219a5e8cbd11a3607ec6644bd183fa07dc66c408b81162f025dfc309062a05523edc7db01162f042e886a7281d1f6e3ed83390d42002c2cf81c701162f043538c5f0612503c19e833300d609dc0f1433980920ce23edc7db1a7e07dc5dcc6a71a551c6e659871b0fb62ee45df86a718152efe34f8bbf0c3a2ee41198ceb00160cf4199915728452efe28b8333177e17c42e59416977f2ee43ed859f1a0630fc6c18da103da33ac119878f18ca00a40e18d4327fe0af42038d9d1856504a5ddc3090f212ee606c86a718851f6e04586a717e11e3e0288cea8e3732cc045817b0fb606c42d58ceb046601349ff800b0052070c15e8bb9186a2f445ef8bdb17762fa42c7840525de12743c7871b2336200c93c927d177e192c5f682ff02a2056c0ae91a2986b32bc0fa8c96977332cc3ed85ab0466070c15e93ff19d60144026800b0116313406c91fb1772311461a8c31183230f461492bd18e2495a622cc8518f631146408c8f1916163c99b849d0c9649c2638d17124f130ae32586f08fb7022c5e0808b178a1f6c0358c2a8fb7022c5e287db185531360bd85170a3a01bc8c682fb22d6135c0ad4c498876185a61fcd0303da337a605cce503da34225e2cc0b178a2f7a378c6f124f930ae61a81fb1845302e6058cfb03da3362605c1f503f633125e2cbc903de2f123edc17d04c2033a390c16f01190ce62d5823f0389022e28b851d0fb605740ba817318160ce40d591fb2836136c615808b10162edc6368ca31956312464f8cbd00ba5012045c1ab283605cc0ba817b02fa0fdc04588c1004e1e441d782dd18da328c624805d193e32ac2608720986f11649004c2b8ba2309e187879086731f6c0b985170a3a0ce46139411043518ae34c84da8673302c8ab8c0b0fb605cc19e85170666309c615808b118233bc19c869f0d4e0c5c36982ab0c6209ea19cccef1182145c28e84d9067a0ccc19c82710c6a1a7c1818c1b0d4e18ac6844c2b8b3e0cf41998091007e1a8493f827b062e0aaa605c7db02e6018403280671816309e9208cd119aa324a605c5170a3a136419e83330672317c34f827b0606306c612862b98560ccc28b86d7196e30c461f84c105ca2c343158b7a8fb71f6c605806100c6306a605cc4d0fb605ec350803f0126230461b8c0b18da054c0a882ff184d302e605807918e231dc0fc8c84986f08fc61b4c4d99aa1f6c0bd8c6d00c6054c0a882ff05f6324c6268cd099ab010c6754c4d8a2e14746138ae309ad309e28b851d0832135a5ffc5170a1e157a571c59f26111f6e3ed8095008201145718417194d2b8e28b851d0266136428784b31946309c65547db8a42143c5ff8c4d0fb6335404987dd19de33dc231861102f605f45714cf7883e506c0d58cd11d7133be0bd817d0b02160c0134cd580ca31345ff8c611926334664b81ef195d31863538d7a9817356468d8c0b19cd31362d58ceb189a0712628c5d30c69313611f8866984f3124a138c9e97ff225409985170a1e147404a808d0842105c030806509b22ffc2598c51189a33ac6138d3b18c23554a138d7c984f07cc6134c4d8a3a143c2598517026613646268cef19a2509c66a81ef1af933466aa81ef19a133be66681ef1a75313663081ef189933ae119934a98a3147428784b30a2e04cc26c8cf719de33ac6289427898212740b089eca64f16bc993542582ca1fd288cd11923b10cae19e832b02f205f406280c90092090aa11c27b054d508601f8090a83f05ec0be81ab00e6009a06cc26102fa01ac06c54198a720d6435c540f9a5607c46845403a1fe0e42920cc9b195e07cc64b4d1f9a3e339c0fe8cfa9a3f07c40fa8d1a98bf006400d85cb281d)) (q (ReplayFast.packedGroup 6 0x1a7435386070c0617fc7d28fa71f3e23344648a150c9616e4664866510061f1a0acc31502b23ea43518d551db6295a590c6071f41295e5578a6f0a6244a20accd5915e22aac3038d3301021ae47198a570a4a14c40ac8363175226de091819290b30c5442e89a70c0e34cc83a86b9130a1a8c2988d5513dd1ac614f8309062a0d341ca877f0f061ca4884871110b20aac59091631f4226dc7d486a31f4a3e74358911703060604054816502c209146f98f2f037a4b624dbc2ab132626dc4e781cb1f521a9c7c18f9f270a18ec7d1516386c21514060819305a60912590c29f072a1e0c3a887110efe44241a6885d22b62aac5b88b210102072c0ff81b1048a02a4073515b853e0e543bf91091eab0d346ac485d9ab227a242cc3610d560e1c1048d591eaa350c75a885910ba1a8c34e91170a7233240c18181015203dc12481a9059206fc892851d0a1e145c25a865904be257488551179db6280a42ec209070e0d843558cc1224a0b2412480a918a64fcc501485984120e1c1b083150d5621744c288590a72060c88e80a90cb6092416481bf224a116c28e85170cb2097c885c62f0b113d5618a89e915563b6e04080e49dab03dc3378d3a9d6b08241b081790182449416482489d630a1c8e44ccd8a8633326dec0b3088d36ee106930c9b4303dc32d8d3a9b3b447407b865b096d365e59e8d83869a441a6bec3650182091a6a1c62d26191a3e5ab868f0a4a2e6c1a68d430efe1ca488486b91afa18145d84d7d8a8a15045318bb319920c544fb4d439a860e526bdc04925bd1f3e1b187ce9ae705040cc4d5d8c0a442c6acc605277535560918d3a9a9b14e49f04d4385322ad269fc3c30b6534ee1e084b69a6744ac29c914b27c134be3038fec866f0cdc1244ca386da0e4a347cb9b053e0d3418a8309072a27dc5be877f0e5244243478bb30a624de4697468f869a0e543bf91090d1e1ca43be90fd06d2328c6408bb49a5f2e6c1a685311a5e1ae43038afa9947121c25a8ca301ee448c5314d2f86c22e6c1a6853119921ae45318605176203040c982d31a570914124820905551a3e32d866f1a561ada342c6850d1e1622695c5311765348e1b18396982f0dcc9b148b787f6305a3a3c4070e8d00d601a88b68f1b10143c64ca38a86328a68dc58d15d9345e1a89360805700ac9a0403b80764bba375c1a50dd51b960d286e4840f06941034d1386ea4d52629c35918a5343e03593229a1700f49884d0980be4d1a09ec59f0279340e29893a699f7101c92b4cf780764aaa32ac1710ca91f3e2a1935a80bb01743e747cd82f21f32679c35f031d12be2d684ae99cf0ebca0f4ce580a24b82405c07310151c969d087250aa9337e294855499b346a49328240999b0e5c0c8809d230504860908192999314c407f8359030133162a483850da532de1a48293071930f629b8c3c995f41840b18f549947048c33784b4992f0d949c44c098a5a154a603cc09180e148a647d15b0331322e0cd8c858eaa0392640c1370331317e2aa8c5f0fa531ee217852f0a0931de283851118e319bc9c64c6584e609dc04e936e98a714e40c14c3f87020e1c5878c53170a473439a872918ca149429f853d187d31b675a84bf1d6131961c0838701aa2c3c63286cd222d31961c08c53277a2e12630c0e30e1a317e87e819a98a70e1c626c54d01aa311623f8ec2987f28fc5bf8359187b02c40c1445b8d0e498a227c44f08b6148a60bc0310b1e1fd42dd858f243200c43f687eb22da47741de84e7182d30e68cc8196986f12149f784ca986b00bc2c887f488d7015c235423d8b5608f40e24c31a2da469494a44af809e12ba617c03d0b3a0ef2614cc29185e07f40fa8ed2985f3b6c0f88ed4985336ec6de81f31b8d30960369156983717543184c0f8016463a5e8c54d0dc12ede1e0842a867b085403e40cb81960cf45e0467f993e32ac1fc8ca2867b2edc3508c1b19662f4419e83f72402117c0be81790186085421d8c37011634cc33f8f74976f0cf41fb8c1b196601844338c0f24022f4422f8c291d710cf64338c1b196630dc5e89265184a2304033806500c23ae46148bb70b960cf2614c17d02f2030c10a92010876022c33f8d32984b306c61280908cff167433f4c2598364804659817d02f2030c3068c3700ca01848eb833c984704d46364c1b801600fc3504bd182f205f411f80c28cff00f45e843e3807a16748ec40cb996619fc0658c1b07c634bc5dc8d4c9837032c1fb8cb315c60f8a065c67f1966032c607cc3710cd032e60780cb1945303e6079157185d303e0368c2e8197219c607802f192632cc33f8c0f006205e40be823f186a032a607c67f1966219c61b8c0f10ce0cf46178c1980d647f219ec33d066609cc06a8c2e981f219c65983e30b3e17c4308861308b208fc7ba8cb308b2172c2f88635049a303c1368c2e981f32cc22c843b00b2022c6798c35268e44ec9884bf7803647da5e8d1df22c647625dcc41b17ed19fe33f8bb907c519fe00583e3067a0ccc33f85d117a24c3c00591fd0d412f461f1800b0d42303c659467f8cfe002c3508cb307c6167c5e8800b280e309233fc67f00161a8402583e3011632cc0e480571a5e306ca03924f18321c0c31c924503b217246ae4c1980161a840238029011230640b28c309837002c3508c0f8b3e2f462f88611017e) (ReplayFast.packedGroup 6 0xf5c997804b048121662bd85810c6106f61b081bd2809081e2eb863281430284103837f1b060e0c5b08387153e0c544ed8081026a1b8470293631e8119a68728b8c856f0d6461e42079b0602841038381162e0e146de42079b060c4c9888b9a83930d6489140d9891a1a0c33482b68013081c00440a19b060af4050831301b22164a0786bd0d1e311418481c916c131161368c44839307241048277239201ac5cb83730d5605040cd87370ede0b9c1579157224932162428c8e90b3360c18980a1153e036413182bd281e1af435590f923922e5c42c91270a2e1a2c12f485996c20dcc13e8141056732140cc40d99b060c4c49780a104120af4a09915104e2187406c86ab01160acc184847f16c20dcc0cd87390df611cc2178b8d26de21646538d96a8270c4c6c182bd04fa2a7ca0786bd21f20c245b0941186e6322aa07c3132787360c87d8b9a81b303645cd50f786f643dc9df51458c463fca87cc0850d1e2e1242cc00b002a0d840df82430482183c06242b384120d8435580d122ae47f40108241037e365a06cc37b21f102866c180d906262c5c54f828306c2327442c8c9b1d7a0acc183834313b602848a24ead82c23762636c22d0685307e6368eac8ff7018c0a840d9983e360c1898309153e07249e18c2101b219143fd4c1f8612503c6c18313162e2d840e5831513b602046f88c1f1d75503e6c18313153d437e031808c81bb314c86f80dca81b0dec689814121ed4e361bb938ca51b3f647ed863b1fad1c8e1ac872322451db63b68726983f018494640d981b2307a6decdbd16c14c4658b86250dc24c42a03c06302ad501601f8240a1f3454430e90f8a7ff4e149e586d0a7e709dc13885d727df01943c853bb802a03129d3c3f70bc54e3631290f89b2f0e1c6cb5389893e1ada9bcc60d0b114dbe1b0917101820b4c1205363a46e4b629b0c0951be54d6e09a82ea936f150c4db5355a79607a40f0806f09b94d360408083154d4d2e1b48390a2c703dc8b15347810202144f15341a3e6199299bc34d0d6d4c8e34986d6a637035476753118c6e3fca6cbc62f0c5a365a987d1ef187929f68e68a7ca61b176c1395309815209223fdc7fb269a3aea977c33104914bae28484d8a5c3330c89f52df86d2440a95ed25d09b94aae0a483e709b94a56284851908d14a3e6608cc3224d49f687e8ed4a4f3452c6295271869a43aa935c061012145c60609170a26744cc39c524fa49e2b4a931c487244d495e29c86b88643442435c42ed8a720d6492b818084a3094419082ec9b7b0a2c1b98627239a1ce43b1825903962a7a3bdd1c70ef636f292bd14b2239493e6a68a3aa48b196c35b41e580de0792920c111023e009a919c753072536f629a860b1b7931ee2428c7aa40343f48e651f78ada49aa69fc60f1a7d475e7f98fe70c763fb25bcc0d104f527ce0a089f2939f273c09b8b78856f0adc32c46f18de233da578c60715e14726344928e975b35645d651a3869a441215ac2b5004d365e1b09125227e0adc2c4468f9b2e022c34751718a8a064a8b1c65b05b544a614c829314dd445e7e58f7503de3e2283acebb1d7207bc7634b75872e2dd40c84211a27e08441a1404980924bca76ac36d03353ad6036842696eb011c0634b7183220e5c023920c92571d4c1ca4859962e2a7c1418ebd153e2c5c5b093c303960a0c7c147fb9d723b1c0fd81ef1b72295c75d47f997ee162401080d2866f0cdc16d420d868644fc10685888ca7500c8e7438da1fe0e32322c36105924c120acc04b07ad022e0ac808b15be181c32286530c2d1e062a28fd508b20642329cadf055a2dd2322cadf052e0ab47d0408b82b2022c3c0416d8ca61622045c31506122a7c4ed8b61053a02045b88a9f062a276c04085fd01160a74495892f0d560e1c42c91250d461a7415b82cb0c8a097c2f8862f0b12183c5c6842f02d919161848b61062a276c28885070a9612d45cb8bbf172604e4221c4e71e6d05b65c685350bfa18742f886450c221fe43fd85a90f42442426a84b708861acc5c984a1093605b23c0c1590f0135563028fec90bb0a7454f4781862a0c2454f89db16c20a740408b71062a276c54f8081053a1aac1c38781171a3ad4523885d0e5a2ea638880e48f0308241c3831513b62a7c040829d06c21aac302808b224a0b2412480a901ce1c3c3948c530f02291a5baca9f053a2dd452380af1f36116473e4b7586c615140c884591f352dc61558b17039637cc52b8f8290b32a7c2fe808b053a24ac49786ab070e449415b82cb10b2291c5b8860d0c1e162422d862f0da12dc65c6847d01623e6c11c8e7e90b30e1c1b086ab16e211f422c854510b12dc60c582391f35295e03281e090bb0d6429c8cc903023b545c94781870e1aac75a8b8d08fa1ad63028fcc82b305642fe834d062a0c2414f83950efa1dfc3c090fd2212135435a86b90cb6149429c853110ba185c52b83c11aaa12c425b8985140628ec24380f70102297c09c816694af27bc8e78b749193187436b485d8bfa0d3414f83950efe442435c85390efa43f4184831510ba26148e78a3a90bb0d3418a829f072a1dfc884877d21fa0c2487285fd0d7214d442e91cf16e121661b0817903260b2c89247c7855a3ea2358c47d1fa90566358834d053e0ab41ca877f221221643c187110e5205647d48fa10d46)))) (q (q (q (ReplayFast.packedGroup 6 0x27cea49936c90bb04d44f9422f817604540c540a1814221741178fa897670184a0a80d0814308bc0508259070251ba53ec00d001603424d3c043011905b6897816d0a4508be4d3825905560e1c11786d104d23b3a2c2d3270b5e3542117c2590d021a2c4d382ab014208240458585045e3b3c1c386ab04d24f3c28b83430dd20aea2c2c69f0d32269c53e82ab0142161483a808b134e096434583190d0e1a04155838701421aac1318079252647ec9e78177002e002c2898517057604bc12d822b046e50f42fdc47d1d85161612c86870d020e1c104808b04c209a49e785130a2e2ecc80390e9180634fc2c282370bf6116c5fb801f01a1161634386810d160e1c10486ab227e161422d82391a8543a623f9116a00f1a1c340868b0d5644e40308d3f23fa03442c2801f004208dc2fd845a976711f488b4585a27e0d0c12485850c1e4de24d3c0a105424c6a3e3c37305624e1a050c0a10ebb0ab489440a1862e028206ec373270d0286050838b053e1f1a050c0a1011629f414e875d159228bc4e080af010203723aeca7d134e020453e829d061a50443ae49a794fa261439689a6976306cc54f46bb86f61aea2d3c5a70ce12e6e2a2811529412df68748d128d77188c35d4b2d8c0e209257dc605200d096604590fb16ae2ad414e825917362bc61a39104903b0d948b84769826a519212ccaf104b20d7c87d8ab5053a022c5ab835315f633cc872830b17662ec45be949b0cc631841589399015220740c5876929312bee87d8af104b20d7c0bc8ab5053a022c5ab89f701022bec10482a106fe34b471c8343055e45545d981211b2e023257dcab513ee2cb41bb830d01162d5c5be819b056204d40e5942c84b30c5c87d808b16ae2ad453189f704b204d41868b7c8e5b0a740d9872c95e3449404590fb16ae2ad45788afaa24b43ec55a8afb01162d5c0d99125294504862a1836501760482a54d1fd2699529e09a8f40a94b07bc728437986f2066a52dc0fd14b5465e8cb937295e3022c0d994a30152459c57854a39d1248847c0416782ce0662163c347058d528605e818ca93f4394358549d8d06123426b51e58bb247929adc7370ede4d6aa4dc37306f62df21a7c201069e1c2a9adc2b126b5526607b82c6a8fb45343844af18c2e3fb43028af094fb29f454f8a0327f30d2c88342e985620da49a593f905d14c3e987819aa8b72cf41bb947ca247516c891543d8a8211a4a1e8466a92f16ac30854959f423e8c31d8f9e819f007c00c80cea927007400b80d2a8b31a24921543d878211fa53ed43d14fa0a841ae8a03061a516253eca030a72022c5448a7d062e1cd44c987291a2d52462fe8244a91f1a4c921514986b24522a46c047024d522e32b848f05751c8e150835d0e4552261bd8652a90f0e0c8a853fb85624fea335c4b3096a19ac1e9548588fe3f52a41c57d0b0618c22c2c585004a0aeaa40c01d001e0312a3fc01d01894556331853102024552a3ed1011d6151ee31293b8a8cf448c88e80f728cd296e0808a5aa8f3040478d547786a63562a3ad4572296340aa39d0271a2d51c62b68632a8df0d741d046fd8dfa0e52894d1291f514c8e1c29322a8db173c2c444738c4e11caa35c3850d1651a636d86d2a8cf196c887546586e643f40ca54638c0e0a5c412482b86ea20aa379c0f902061bcaa1ed43d14dd51862d281c68e5b181c396472395a60c7e39a931084b3020407e872284ab096418f8254a8bf1694122545d8cd6199c885545b85864472a2cca9315a61cd4a0d545786a214cc0838180a71f14e4083938ea8ab1dfc9a54ad386b214e4394910915a5493e0208126a2930adc8a58d589ae70dcc6b94ad398a6452435c472d815e1cb46a64a3b8e5206023aec08b166628ec569924f0c0e06cc3ae545380a24b92395c72b0ed20b129c3c14105d64e1c0cc5451801e005c046544f8cd61622a26c01f00220312a25c3b3075a12c2a24c36f26fd442e316910aa88f002c0944c1984ee30641395445802a002c06354438042004c061536186f60662988c37b03351a3e2a084690a3212e2050ca471a662b7a045c313057a4c44045831526221af40509129057a0ab43479360a62302841569129262151060338090a87f0f94214543d9a66280aa1dc5e10c9144a68949433a8662b7aa1cc487286f0f048bf54358ef62e32a19c28f153d50c60378274a85f06b40d58272a85b4e1c173542b8b56184aa14c4870a820f042585133a266506aa13d0fd2835508e87a93bea83f4d340378270a8370dcc0cd54178a82443a9a6c27704e24d1e2eb8790a35f15048d74def9bfa37c40f78dee8d1f1a3c9a3934d13255056006808ca827123c291540f86920e4a9ddc73709aa05a29dbc94b129e009a90ec66f0a86503a8e3d1c7243a4eea38ac385276d039e38a80e6a81f048c88754058e760c8a9ddc0b30c1608920b3c73709aa059a768cedd04463b429b7c041025107561b7839283a707540e993a8a6db01a40a853118dc23ea2900d0f12239455e900870d01c5449653180af15f543e628d850d09651d76057872d8e5a1d7411250278ea60e42803c28b06f24db26dec5331b79217614f885c9ff71f7401f93ba991f323c80390271c61323e64781f503f63fea703c533069636f607f81809b2f0184032827098db0d841648c6c991f381c0f78e16988b) (ReplayFast.packedGroup 6 0x22ba42cc04917b62e842d286af0d5a06a42f2858917ee004ca30869f10b1226614f88a090b32eec694833f066a341c0f88859051609cc44c4c6797b235146c28d991b4600c42ca92610f2e45b48f3803b17e7367c16c8c6680930124a15827d17b616942ef86af0d5a14340d485e50b122fdc010801328c204945f986230c8e508c3fb4bf38d5625544b186051a82360424e849b18c60b646cd4bdb97e62f6c2d2927f17b20cfc19a86ab253a09cca91829d0d4e34b2a91caa90c4a29e25f9c5a524fe32e25edc04908f52e865d0804308422f6ca304ba18d4a2fcc5f58bd30b4a0f645ec86af0d5a1454286851b035219cc2588bdd09ae126c25f8ba112ae17942c44bd9aa462f646528bc3080232b2024c51f0a1a50ac0248468aa5f147c286846306721182a92d52517a9547e201951eaa472f64021952328c2514ca9795151aad54be5ec952328a6010ca30952f07f632c2a97d5151a79548e1fb8bdb862a02525ecc3f717b645c45ec55218a3e14343c794ef08cd2f6e5ed95312a4234f41fb93252352514c16a8d8f0a36196c169928097b754842058bdb256a17546c285b10c7618fca97878f1b012f6ea938d450c7618fc6a0942b1a192f66a908bd307ee2f6495a85d517ce33942d8953117c20cfc1968bdb0fca548c1235521aa4210241fb840522e22f72a90d5312a422f841fb9170aa6306a42d2946ca97f1abc35683af297d54be3578d2118163452180c6ad0d56176c1808694a6530134994552d87f633daa95c6411ab5365634e8d9497e72fbc34d8bf2a8db1abc35683af28d954a6a918be69637188c58d48598d5621628efc44123bd50ae357942aaa4f1abc3558c1aaa4b0ffc5ee55238d5e18ec5f2942b846650aa996c409265954862038d7eaa3f102c6a9551d9afe100c5ee551b8c7e32e2a88d5111a19546631f8d84aa2f18fc6ba5515aa2a0fec1ff8d38aa2b354c2028d30aa2733d402f8d4ea56b1abc35681a9075a16c42c452ad875e1abc35681a9255a16242da85d5256a544631f8d44aa1f18fc6cc52ad8b5616bc95685bd0c823402956c641255a366aa86c5bb0b7a33c26afc63f1abd542e6c088951ad154262c7858d1a8d541e9928477265d541610f91d8aa0716b49fe55018c0a1f6aa7fc58f07f64862a7ec49b0b3219922e2c4bf0b8a19f2152c39f05493dbe6f781fb03ea3dbaa7dc553233a4d2aa7cc36d237d53de1ab86070fb553d62958c5ea8d30d7456941318efe1e1439491090f4a04c488e4801870251a20ddc0390b3606ea2b4d2db098215a427d866510021ef2269c4d30f5953ce030808ea9e31a440a8534585ba4d12a77c23119c901261188048a9db10842f451f58b9247d28f9d1f3037153ae01e81baa9d348cc86e54e7a7ce4372a72c53d2601538e29e93aea9c314ec25854df81ee12daa6ec5190a1612c2a6dc54726e95306288855ca17742bc85d849b21095086a609420a9b3150425854d78d224972a23c017288d535629d935ca9a714ec25885110ac1534609a83732025533e29f8192a7fb14ec88745f3a7fa184435785f2a3df07248f78198a81f0d3414a86072736503aa66c5cf07d912966818663094950be1a88180a7ab150c9ea4c3583f630d2976c35125d9026e02f809a8e93017c3a441858a620612957c069255d3196a178c648e3b0e9438e47db8a561f6aa64d4c9170213c44e954c989ea13bc4eb534986965322963c69109ad0496337944b024a4b1c9a484b6a9972a84a068a8ca4df052c9374321869a0c82a64d027030552b62d194aca98f16b41eb54c586da3202a61c7d50aa9530600a800b01851cce3998554a97f17742c44ed99d7a39ce6dc80db1ce52bae4d484f515d5117e76c8dc501b639da0acc45f02b152f68c684d6a97707ec0f69034866f0cdc1e854b9803a003c06354b781e204a2a55c1a9295526de1b189b6a96b110449c54b3810605aa7cfcdf31f3e07d47c154b188124202a57d241072d52b602583d4a95706b412154a38a52149c5c441d5869a0752a50c5fd0195527e2d183d4a93329240588b8ea92729742788986a92352444eb84eb1721524627884e313b10cde0288336a8df39fc7cd54658d460b6aa27c6ff032d5056149828711690b7e2d582de8c3315b430c5387844e065a106c36104194de684c90ad0806393a9b6c5a9079d05662d48158a6b70cac350517180ce010c04847338e660662809c22703313ffe021926a9c17404c70581ef03f63872705ce0b03ea3ffa809d0131cae07b481b433786c2012c02783369cff39fc06d8df8a00f401c8b842b5a27e0ad41a15257a1e20e528b8d171050609fc5335171956e0a3c53b4713869a1c4c99b512986da317a892c1f31a1143a63d28556a00f0a4c143829914c932be6578e2c8ec3515c8f78d728d8b005c005812e8ccf199ca27434f86b21ca48848c5324ae02a4a484281a2863562129c62505620dd4140834f040220a439a87610d8a066417282528ebb189c76f40a1a00e028212ec347220d0286050875c84b3440465b40a1862609641c080a106be0e8412c80a102f20d7c1c0830d04ba0c5c13c815510ba3aaa833d2210382062a12ec6ab01aa492c12e86e920ce1b4283ac1351d6d401ea4f80a0939f04640c9485d90ba273a6aec37326b535461a68d5c9a87150c0c847f9819e1fe2601c06902a5)) (q (ReplayFast.packedGroup 6 0x24e4600893d0b0215cc1d686110c0a3f645ce8fb2950f16042bd8c15275e20a44a28631150e188c7ed4c15a75e4e844a24c01875a0ecc29d8c01182712cc606c65b01ee0bb2600c3ad076653825fbc6ab0a9244ba25cc3ad07661ca488481c9223a03dc32d84b897e70eb47d74bdb8a562f6654394c288c70ec41d693f508c617f40548ba1a4f250625cec49b093a0bb2572c3ad1f752a1e8848729075a44740e4865b01ee127c25b893c94030bd494849898b3600f48f994fc92d7040407e8a0092772a1c4fd80ff131122de0329274915f18e48ee92a9251121661ab86070a561ae22cac2a128d100ee2ca803a8f331e647e447bd8f7a3ccc2618fc48f7b130425f8f3e8f771eec786849b1e2d1eee24f849d1f6d1e667e583ff1f791c862f894710c2113ee028800119ce4b9a000c7211ad20004a2982bd256a16c45ec850d0a360b544508d77096a3174997849f2a4234543cc8d6d0b1a545c2ea85d70ba6353ca8984fb1af11e66000945305aa16c4450850d0a3612d499285e525691c86000945305aa0004a2985b11142143428d84b52a0e0c4c35586e1198519965f78bdd097e2f5230fc359226a50622d7c413247913ee325924d23fe19921dbc09711424a02003c2d909610006003800109f60edc6ab44fbaa62001c658404980c61c82003c00700023292003c0072a4e32e2003c0490c76001a17ec24d08d5001e00082fd1a62356ca158d11076e355c6af8339180a00dc1db8d570b1e50ac6888bd9000e10ec5f6916d0fda30b40028cf103e64ce21dbc6a71ac90bf6a9882fd1b1a0ce4a158c0d1a3a036c27d8be085fb1abc3558c1b076e50ac6a08d990b6e13ec5f2803105fa16ba2e2c7eb0c3e1f822d7cd4117b236042c28d9b05b2092c6314585a3a2479a17ed42b09f62f940188bd90d5e1ab40d481f51a02177492e80790b0a0b7417e8c871b363fac6c084c3259913ee20b9170876f06a41db85af297e16ac8c2841709f516be64e84f783e632621dbd51117b206a41db84f72a1e16aca5f92ac89ef163c5ec932b1a490ede5ec87ed22da0edc6908339180200dc5f6843b000d0ede3f6916d17b218fc6cc8339182600dc6c2878923ce2fca024c6af2a5e01240008d4f2a6235b427b8cf500e618ec6ba880d076d13de0008d4f09ee35dc69a85af2a6235b4355863b0b8916bea988d6d0b7a068c2c783a5075e2f64357851f0d5a0d0428a850d0352479445085891af231742ea864b19ee43b46ba44f78002353ca988d6d075e1abc35681a90b5e16242ea84f68b8b45346ba44f78c7635d2000c00119510ede3208d148093525c6b8403b806e477a003c6af292d000635685c509ee16ec0008cad00920f645ec850d0a3612c4a8480071a8e178c3f591dd250a31f41db849f18ae00ec21382d317ed0ede28d850d09622f6455183b7084d001e656851b0a1a12c427b85bb000201241ec8bd9116e001c551842700862f6c3cc87d10fd6092c8ee928525b2311a3ccc5bb0f31001e24d849d000e2faa3ccc24b18d113de0248cb080031ab42e2804909ee34f40008be1195a363c67d878b23ba49846ca8d9089ef000427b8bd303ea07f46768d0d040e50ac6a2863b1a8113de35684f70b8b16bc16c82d521f219c227bc049195a00041ec842717b21ab4286851b096213dc2fe85ab285622842e28beb12d6126c0f9893d1796305431f8be68b8b1aac0fe8c550e8e059418b878d17a234b227bccad0a361434258804900020f6421385bb074e2f6427b85c517d607f469345c589f6126c49d85c50c822f3a2e2c58f03fa33ec69685ff0f161a743f0864b1a5113ee5f281fd1a4113de656851b0a1a12c402483d90002109c5ec86ab09ee366c5f2849b03ea2e8c68082070c46366227bccad0a361434258804900020f6421384f709f621645f544fb97b2147c286849b0c0e18145728ba1173913de10395290c76081c6d2869d18cd000604b8049000232c201dc06302de269a000ccad0a361434258804317b216eca8480011a8e00ec94292d9191900ee5ec879722da00ec003cbdb18d1000600080070d3a2f642dd8cad250a1e5c8b6851b0a1a12c45ed88ae800f000400386af0d560edc63a81f318d618ec8a98c88876f010c96c4001800e32b428d850d09620edc000849b093e31f462b81732651000600383b7195a010c2e2800125b231f2000c4bf17b213dc3de87bb22da47748f38001249913de27b84fa8b8b4b6464844fb80862f6463c84fa89ef01840318c1c876f32b4a8485bb17b2130494287970f3245b48cd87cb0b8a126c1db84f7087646ca2e2cd4919da192c17285c4800f32b42dd8bd900ca4a4c00392850f321f2c682849b093e352462b864b0b8a0b749f7856d114134160218bd918f24b6a003ccad2a124a4c032804317b24b646488c7d0936001c63cc15d0119001e25f80070dd931ae63c942b190d2fde551866315052f6e02182d302ea2eeea28812c974308c423442078d5e1aac131820692d72f94a158bce915f369c6a5952d18d52286026931490b307d468241258c4625aa024cbdb1742012442c851507b2146c33984d70b4a1abc356850d035217942c48bf70042004ca3081251142343468c84bf12ae127424d8c5505b2349a450c51507b2146c33984d7114212fc2638c83115e0c4c44c48af83e2494467c48a1853a) (ReplayFast.packedGroup 6 0x624009808d0762150c09283af075a11fc21386a528950ece1d98f808c2b3a147be82231fd1160639288c28ae70e0436844618dee21621d8c6150dca0ec4467894e876318542c0857307620eb4283861308c11de637b86b88c2b16042b986150ef23f32372c6e51841257619f895c894b14c4242810109492fce0fb81eb03f2387a5edc1250af52f661c694c4973b0db465b4a87819649a464d495d8002090a4abc31b1ab11bce15086f292ab3ef47e484c11e69253e2c08573075a510c30984649293150ca254945a98a43fc6b7493d826e3d02399c52b29a1193e0a08f408c8f24bc2a6893d08fa193c36d94f70c8e1cca49ec021003624e60688ec2925f0a7c485491d8a5a0d2ca7c490b8a560d34a7c422789d6089ca62490389d604dc80948f9a33a0e42467c1790a8a44ba445c377191515ee2bd88cf0ae616043098607003600840688ec88af70e8c44585810ae64394308857b08fa3f32478c7bb1e21236e1fe8dfc8ea7131c7b2454f8ea606021d9ce0503da3e520c4c54f024a0c5c497852b03120eb41d983a310ee4f544918d0310421e942aa892e918f4dcc8b9872691870e8c44848bf8a5644520c4c54f07460c5c0c488e9224221da455c7d511034424681454f869a153c6b7487b8f6a340a42ac29b0729153e18a8125075a0ecc3bf91090a9e1b0447c93d51a062572360c7850f4a11022a7c7850f4a0e8c092888b088314ac2aa43e1869a50249a54189824a24bc1d683b30a9e062442a81250a0e24bc2a78189123a18142c085730c220ebc1d683b307c2135c22086e1126e19cc481909706ea1b04414910923c2506424d88770a86248a42ac92709c613ac491884927aa1cca2a7c5450e650626092892f0a4a16042b983ad123a18443029089218a1b841f089270a9e1f4c3ea910923c2506443b85431246121425087751e4210f40c48e9e90670a848b047998a8e135a3c9c6052755193e00d80210c9d1de6302860711851d7e2a384d88e670e8c43b46f386fe47a2378c5972a091bb63708fe08cff152c291457b8c0a253a1f0c54b07c112e67d78fbf07fa37ea24cc3730e6511061d783b3258d04961d185810ae612e4092853d0a7e184435a8880824b12e41d185650932110433f8bf70b0215ec1d783ad1f923ef42af84230c62151c7e7869b1fa612fc09246e580360084068467f893216042bd887b0a7e2fdc4a286310c463f3a323d0e5117d12e625c84990746110443d853f17ee25142c0857b0cfe191c31891448cff12e424c83a3088221ec29f8bf7128a16042bd86e489730e8c24c84410b0215ec23b84b9110214fc5fb867f12aa1b963188623197112e61d18499088211dc2c085730c22181425c467f80360084323864f81a23b3a25ccfed196a191a220c5810ae6004c1d6802102f2327c43d8bff08ee0314440861117f211046594499875e0eb454384990cfe12e224cc3af194a0fec24c8cb0897312e432383af09321e62323c3b1076615642ad852289732a1c1d78fc707f23f821d1c3a3075e0eb424c84b91f563ec41ff8fae89730e8c24c84b907f20fec7eb44b987460ebc24c8fc1080a3efa24cc3f70af615cc2f4446d8c962622231c37729e9111629c939328310e8e1d1846d088a2574a3a893c888b12e4231846d088a12643278b9d0c8d193e7e4855b1fc11266009817f004212e423180c5088a193c5ed8b9d0e6a12643728cab17ee4c444aa46e5888a14e4220843d2832205c410872f0392125c3ba464f8972118c2368647a292252224cc3b10766301c74e85591d4111b66008499074611b224cc3ad076645fc60686ec87c30ebc1d98d8a874714e42aa8855093211141d183b1075a1f4c3ea87d90fbe1d7c8b9872922122f6c38887fd0392314c88e941901ee02a401d865b0bfa1e2c3c9868f08d220cc286850f1a6617fc05583e10cbe193c47888ab053a1b94313825501ca07d432346e5918e0d6446d86e50b2a449c3bc892306d2242a1f0c5990de21f84379862107c211d242ac4450d961f54394910918a61104a0c46cb8a72155224cc5390aaa11141d687d517b624e44a4446d804a006c009802122924eda222ca8706b214e4012801b00260eb4010846d093224e43ea8555276e10bc61e80b1088912662368499150e304c4ae446d89322a1c25c8539076611b488e88210e5e1e940e480f7286e15544ae446d875a3eec54384990cb61bb44ae846d17e60ebc1d986cb09d6255c34e84d68d97126432d86ed17e61b2c42a46ed8a82512a365c57b075e006c1d6830f0d3a1e447d58fb91f0a017c3764499950e14e4a3a893d0aaa1f5439491090392447424f8bf288db14e42838bd90aaa1f4c3ea87292212072488e8c1d0932127c3ba85810af60ebc1d6908f20fa11b484586cb0c6130761d883ad0a72141c5ec85550faa4424a0c85fd0e52314c05484691272304e572894897b32a1c1d683b3127a51d44ae8c1328952b961ac9500950f2a1c57283ad0ab2156c6508c9f225d2a1e1d68fac88c711dc231494186de0e42231c53d08c524f604588f892731ca48848d9d039112e649c89410a722a1c49e8bd9097130568a5941889730eb47d78c150faa1ca488484b918a650642a094b4982b24e46048940950f24e44a08539075a2a1c7d791e317b71ca488481c909424472543c93917b6250249cca870a7a))) (q (q (ReplayFast.packedGroup 6 0xafc1a1838506f222ca15fc1a91ee2061c1b18f0b057e226a639cbfb17f239f463c82a29783184c10e425986da0962427c84f178200640d4801f01a23ae41118ec8909f213c449421d84423dec10e8fa08443088c1108f709783160c2ba8612909f0b74578828f0e3a2bc4427830b0559213e059801100320234156837d0736213c0408bc3178244fa427c0a918e6459c4274af18022006463a8af1011a20ec0408bc3178231f61568c7986fa0e6c89f4af184fa0c1c18588b915e222f263ac2dd053a1c760d58f8303523dc40d591db002200640f68df325b2024404692d3259e3cbc7ce83f702ea3e647cb805b09823c2c2ce871c98e720dc057883a85d70ac41754c6b816602c450b4c6988fa11fc20d846898cf43ec4ca4c65802a002c0624c63a806066262ec53b078245dc28c84b28a6f14dc058934898b314c43ab48c7918e30f262bc3db08e93156417873b2621311e36c8c00988313ac2a94c3389d63022616c34d27360e4a37bc5270dee340a610c5490dba0e04369454f8696153c1d84c1d8e524424a334c13896a31642584c0b86de0d1c29c947289ef000464e895d192a13dc0fc8cb0980f4eec0cc4c058e5244240e4912d0d6d300629f93bc97ff0bec52b4633805e07b402b91192511099e13382ab070218ca5fbc58f00ae07d499d932c97df01ac9a14013813a011c009492b852624ac9f0468b8d1633125f5c06d07dd17c62f885d50b11194632884ab0ce12f9ea7a831b0fb52f6e293855297ab151c8ac481190224d425e7c089028a346a009c01322212c6e00994ae841b004c10642b580260ad2576c0132481199e00986669587004c885496b80265172108c0130421258e0098ccc929f004c632445b8026116a4a0c013192d1a160098684821f004c087493b8026460a493c01323f123a600991f08b13004c2c440278026009a467d18f0aee10e2461c54b0d121b3a452c06d1d8522660339230900f201c6fb83f91be9201e20384011f551de62958778900b01141e846298b7216dc6d14301800212f425f84c119c60c0463945c58c0e181456144f78d5e5072218c5d127dd0b8e3118b5280bb0174493420780b2100492d405d840e0174171840b2a3e549ca8c42e399861a74171820700ba13dc2189527100910c613e833f066a09cc1458a7880bb081c02e95272a3501761038ca900ba5494a8a88952a560ffc320950b2a29017610382e31986543427b85150a361a8c34e892309ae23a43f5863923ba01746838d871ac6449492992851882093416e927b1921017628d851509ae13dc2e2851b0a2a135c00088e90fda1fac8d2863900ba334c6788cdd247230146168c7f007e018497a405da3ba01742188cf91866320c0b992ae8b8b17145ea8bdd086312fc55242e3840e32a466180010d3a0b8c2e2918511322f1c5f78bd5034216442dc83a72a4a1a8c90c8beb17ba1fb43f5864b097e201c3f1867d0cf20dd4314843126bd22668c2951f040e330c65482e30b8a1a74402c001192a32fc6528cad0b2249849238aec8b8b00040fc81fd178d0b8e34e8001116e0b8c64a8cbf195a312c65081f90b72092a103c20719390b8e03292e2840f330c654894912760e7c34e820703de0b8c40285c5012a05cc0ba8cbf195a31bc95c8c4a900b07bc2de8001065a102c02b8403005e10246c38d531a72549c6c2889903b248e4619824d190601a41548805241122663a591a523b218ec10a93311b0117163578bdd07fe10145ea8bd32a4e2f9c31d8be50b52302a171c1ef0b7a178c3f687eb234a18e41718cbf178648e404a817318dd0b8e0f7802f08d601f412691b8840f330c1cf86ab19521b842a6869d0d4625240d0893b1132230c64c8cbf197632b4103864b197217140fd8bc300ca22dc04a8c4b02ba4b8c1718ca08b8b16e457688a50b8a2aa2461c5150a36250467c88cf2a3a230c6a949418a2a146c1ff84050816250446788c317a9233e032809502e64b8c4679514928333c46768941179525260008c949283019c022809092771a8c4914937800207d40fd8cc6924f22646584923800216442c68ce091d34ce42f185b91a0d230e8b588c2919f145428d92931187136c40548998d4e330a448c1eb03ee2f2a43bc00119d2332c0f68bce90d7189c3118b2a90c7189c58d48499d6243fc1bc47b580a2339497c92e48da325ac49d43a3a9220e8a323c00f24690e8e5c98b9709ce276a1c7cf9f071e37f40f88f8c871f07f40f98df083130d1c1c740138312004a092d3a30fa5004e5ed83a31092049432388910a560d3400941258f6a2524092401390920dbc0098862824b212409286470da20dbc009852b069a218e8df829b11311ed632d88490a561ed499b4849824a0e8c009884910ee13ac2788927124648744a488e90cb60d4c29585578f6a1ada092c6e50026191c49b85570fa643d443181250d85218e009864706f624da372c52b069a0a7c8da46d190c613c44b145fb868e0e422c0c5490d9d15ee295872487630d2c4a041258026188c49b4013802604942bd86470a561602010c52d0e49006e14e8eda8027004c010801b01a2049487285fa875b0dfc150915086ab04d424c4013874604942bd801329ee21aa012c3551b79004e1d88189075a15141af802500260e5c189812c8763049423e83b0875f0dec64043ad8036) (ReplayFast.packedGroup 6 0xa1e3538a8684ff032c89f82870b0615d41a7827f0b0615d40d581eb0c263e3a1a7c1a90b0615d43098f7a850f224c1af834510ca305429c85830aea06a45e0818284ff184c7d04211835a06bc1ae94ab29420d0a061c30d02a1007e0638211073600641a780c704fe004400f821106be030c04680d11db1084613f80c7069e00440d68019035e007c10880c3050e1434287834306fe033c1cc808d1db10a1e13f8011003e08440618023069e049c2c185750c26031c36f830d0afa06b400c8587035e06a498093af0ac2055c34a85150a2e0d0c068917b29060dfc1438f150c2a0a8a108c0c70dbe1594186827f069e15f400881ad0032008c2c381af003e05e429f921b092230049808b7508ae145434a8157057e0d0c068917b2906023c1bf828704223cec5b3884a84ff031c36f81ad035e0d7413f8179092214541a1839919ed0a1e43587bd1d8909fe06386df06ba06b40d781a90aca09fc29e85610a2a145c1a1839929561164120427f8b0615d40d681a9289a18441244211900e12e2063c2870db20d3c2ba8011107e031c2b3821119da0e249148477192e326c1eb4211850e0d3c06386d9107e15f42ba801100320f548c78c9b071233b2063c2870db233b41a782870db220fc13f857d00220064011836d0712031c29e922908ee463c64d812d18160e5c872834504220a7c6628392818f0d3c0088023003e0314063853f06ca0e5c09686a326b90e2664888f284ff0a1c36c94830032007c06881ab035a09fc1c490e323d60aa4192827a87130d3c0118011024e006400f80d1050e1b647618c0b0d4612da13fc019003e034414386d9069e160c2ba801103523b0c2ac827f19ee091460586111db24894047427f8356006400f80d1050e1b64a41827504fd0a1e0d581ad0032007c63c84910a920344a41828721c647ac192827b055209fe13f8ce6850f31e429f8011003e0d3c98084910a2214542a482870712031c67b827d0aca158c4768cf91922319a2b1cce1113d0e2605485652906006400f80d102f206ac0d681af21ca115c8bf818704220d0c1b3838904ea09f4630428798f212442a49483003214fc00f80d1069e15d40d58011035a008c2c38671025a1f9c1cb832506ca09ec06382a90aca339c00c801f01a2115c76282870f762362248c53f260205e41a780110046161c9a88563025a1f9c2488397065a0d943f7c7ef0a4520fe41f884510be31f61a990e698f3321c1a7856518164d44a41853b004600440938511096620442ba86a518f20f4c22a91d698f3520c2c18575057e18448eb4c0b80460d3c00881270aea161c3388c7d181631e41eb847707a9302e48f8c0b11dd31e663c88f098fb0d3c63e885292a3160c2be8950990f0d3c345831898ab02340d581a91a2125463698c870d9d0d3e1a78c5519f21b7c36c8bf908ee2544670c8e7126624643118353053a46024a8c299072a1dfc884834d1ab243ac4a84bf98afa15d40d58011003206a404885e91a210d3e1a78c5517f21cb42c185750c22482c008858710e6338448c91870c0a19c448f83d721752fe61a78c550e5a482c43990e519c11cb614c91a2869f31540d48d070dbe1b64686829906962fe447d872d28ea0e54468895f0efa1dfc1a7853b183a43f415589671ae633d25fccc551a0e1b7c36c8d0d06962fe268cc53d26e134563538d119ede37bc7c681ed1ef134362be85750356004400c81a91266452448c94830c463f3c7c88f7d08ee07b404885e91bdd341e62a856519f315f42ba81ab03523e047ca81ef03da3f9ca768e0498ab226c67c886506a634042be80191fc251d4454853b276a4ebc45688b318aa1afc8bd8d05897e3f1a680c6df0db2227c87388b299f314fc9d790fb116533de2c1857521ca0d9430894aa84ff505413f4cf5835606b400c801f2906034413d8cf1870643ec4894ceda1f624ca673c8d7051609fa670c8e706a6160c2ba8613117a181c670853f275e43cc4994ce1917a004400f8873018602bc7414ccd862e227a476c8fb0f2623b2662c77d0efe43d48848ccd1a063312666c9092762257a662d44911f532de29d93ae8c5714ec243862b221d327e1a794549817220c605895e9937151c00c802326ea53c45ea4c978afa00648db4c91868e0db41c8877d21fa32349888966991b0d1c4a248f391ce23cc1a6894499130dbc6414c87870e18d2641cd0321e217ea63fc53b0ab931f641f9475106d31e607f810110dd0a1e1438ebc98eb0a7c6304c7388ee15725fcc29b21d52bc63de8fbf1fbe131c79b48b99e8e3d148064869885e4c62427c73b105e4dfa38ec35128e50de62a59458857f11dc2b242a3917220ec07e886884230844578889284ff033c75e4211909e0b741088bfb17f209fc1478c7d0e3909fe4278211061a227c14982ad1cf90846008801f01860c34108818704fe227c149830f0022006404682a3055a37ca151c839054605941568f0a85470ab47ce427f861a0b7414782ad0e390846008801f01860c34063854502f215f42ba81ab0032161c0d781a905ba0e5c13f828f0e3a0a8c1c18211192a32640f68bc302ea1f7213fc30d02f209fc2be85750b0e06bc44f889705260e0c10882ad193909fe1868011003e213c126827f18e6030c0bc8201035a06bc16e82a30e3a327444f834906d632dc3be90fd0ee2)) (q (ReplayFast.packedGroup 6 0x227a108c21903560eb410886ab29050a260608610850f0c843bf4267870e0d0a10cc27d04a622f414d8892819f09342c1857d0c6a189c7f9402383563e541448ff900460b9414383830431008e7a080cf05ee06a47c081ab1f2a00640118151199a05cc0f68e04819f033c30e826709e6158a143c2891ff2033c30e826711aa0a1c480428983563e540d48f8105120b8444f44f3870e0a1c7fc82e1819e18741b383250b0615d434f8fe723ae18ec30887810c3e087a144c1ef0d3e3f9a143c34d03563e541b38cf105ca318a10cc219112d099e1c383851186235400c802302b6193c46e421999f23f52067c2671fe6099c10c837f019e3b2a10cc1a904ce3df40d58f91064a15d4008801900460a1c1c383850d923fc410c828905ca3cec0a8817302e2063c7008fdb072e07b42a283d70d461eec454428984ce0d9c48088d505120d341c98fa30efe44246ac890721ca0aa210cc267050e1b247f8838506ce1a9c35182191fc63fbc7ed82e1062a227c41c889d069a194a170c1a91efa06ac7c88011004602641618f150712049c700815d00ae00bc2058bce850f1b8414380c70d4e086444f4287803e0af40d48f7d03563e442ba80110a7e4f343e786a70d3a1a8c18482191fe23fbc7ed88b3107222a444e82e105ca192c4c4882b09e63ed445688a307ae11dc914426784ce1b34a41426784ce06a419285830aea06b414382412956184422c8fd4850f06ac7ca81a91f023ea40f585830aea184c1438fec84cf160c2be8266849f3af4765824f1d750a5614a88928ac7188c471454f835606a42a78f951f0207ac7d4454f835606a435391da871b0db41c68d728a1f1bfc8e6421186fe0a841084491868e502a1cec28b22ad0e4614f828b11ad0ba61a88c3c85a3152436a42cf904a24ca146c865123a22c210cc1ab03523e447be81ef1fc507fe70c81ef1c9107460d581a91a29067e1ac852b29d20b0c38940998132239a098c6610cbe15aa094c36d18c50266063821f11ea00ce365927d0fa500262ba85870ce2087c0948009006623ba02ac7290faa0a8a019c34b06da04c41c84009804600440979475006606a40049222806714b4429836d0e390026a3a88350a5a0d2c0d5819f03521a9c18788a912120da49a582b10c3e12449a4877d0efe1e0c3b885930cbe1ca48848751043202642f790dd2246231401980f9193e09f400482e927f607fc80080550b724ea2004c1cb03a20022094c0c7043e23d4a3a8958818f158c146821f07160e7433980c706120b4442083690716031c184834b0022008c40384910252196c16742d1873a19cc2b1828d043e0e2c06383090022008c4038129059e196c16886a305da153c41b850e873b0e742b1828d1032087a41bc54712a120661c580c706120d2c0088023100e04a4167865b05a21a8c2488da91b560d9c89f42cf8716031c0d781a905b60c94369838b018e0c2416748078716031c2a380190a76121c337910f2316136a385d3c70ab90e762b1828d043e0e2c06383090d121a64167c539035a06a438582cf122622cc403829b06d22344616934906c217f498442cf86de153c1d8839d06c20b3c3bf93fd221244ac462470b8a72210442f83690a9e0d843854807a2560a5492b46d38db209e230ac36d281d0d6e0d781a924ed0a361468549043e0e2c0088023035e06a406386d90e2a185436985630d324d4409482db06c20db429c834b06b61c2ea07883a8c2b0e2c0638315064a0e2c06386d90a92004401181af0352185434c82db26a204a230ac6d90a922542146c28d0ac70e2c18a80c6851b0e2c0638309043e0a341b0838b0ac6031a2a7c36f0a9d143e0d781a90a1d158e0d781a906da153c4b3891310be04e48f7850f81ee03fc16d866f12bd0a361c580c70612087c1a5850f06da158c42f88d1051a22ca2b1c3910efa43d4689894510810a361468bd88a9f0d2c0d781a90a7212448b1854e8a1f0e2c0638309043e0d2c48689672912215a10fc21f053e20dc1a6857d0aea004400c83950efe1e1488487a51ab221f4220888710ca0234040850f0bd21a9c23b8e548a1f004400c8c54844307bc5e5421f861e21c410f834d06d2318c1c8813302821df444290fd06f24c44446421f9106087c331831510dd087e4418531061e21c41b4834d226a1ada10ec21d1d06088473d821f1cf912e61589154892348041c8439d8696409c703437d9cb63d9c0af8f2286b735bc3be877f21fa1ca470391cf12110a8e2788bda84ff0d8ca674253862609fc1bf837d07020d9c12988fb11a2244c471835304020ac43858735062e473c42f425384a609fc9c6831706fa0dfc46a801900460544a53883c84a709fc1bf838104a623449c688b484a7160c2ba86130afa09fc902825306fe0e0415188fb11a6181c83942a384fe0dfc1be838106ce0a8c1ab891311c60ac442c820110310a8e2c185750c2615f413f920506fe0df4151860720e62352151d3b310b1094e00f827f06fe0df41c088cb12da243c46f825311e909fe13f832d074209fc2c185750d4e184c0d581a9196a476c64a8c9d050f087c449427f84fe181c0d68019004606bc1438311060a0d6c41d88bb068605446114287835a06bc1518343050e0e821c4c011004605d409342a3873a0d7c0088023062e049c1518f1a869f3a3c6d781ed1d15) (ReplayFast.packedGroup 6 0x2243828703234a477494285c11fe23b348e1826d1f4e4b143788fea84c300d47c980cd24a23f9201ac02d019a3f947ef8401005e013c5fe85c91e7e3f4c98e8bb91d0e3fac2cb81b7044600d439f863302ba18e416e8d091d9a09344f940cd805a026c1fb858d1f2609847e285bb019a12bc7fa8fdf0ad23dfc0fd8c350fa2058c3f58f3f23ba01bc17d8d37232503367e9809b07ee00b422b84551fbe3a1c7f585691efe07ec01a815d02c6033479f458d813616341e1802d0b4222847bf45a18b421c0c31c846b049a1c148d281f500be00bc03e8fa7042a0a947fc458d8b421c1c3f881f501360fdc01684af1fea163499c45a180ae07d404d83f7005a15a47bf8591005e02240ae8fd3081e3f7c7e281631e7e03b43a480691d990336076804f0782115c22987e70199162e0358ecc800b3fc40028ecc8ad3024c016426184c2026a1c8c1fd101a3e9a0edc0730f7d026e016809b01263dfa04dc1db1f260e44701858b013600b47ef85690caa3cfa2c5c15d186a0c3c92e8fc483b70e44701802f013600b491f8ff50b1a015c0ed815d1fbe102c91d933883b7017c7d383911c06015c017809b005a48fc7fa858d0bbe3f7c205933903b61fb416e86a9234a0e7c96081b88ad3102c0b1898c872300b40ba8094813700b40498f7f03f607bc70188b71f25024e2d888a0805b024c7d3809b1fca3c6465e8fdf0722380c205802d1f8a08a42b48f7f00a24c9c4038ff51f2616340fa928a8ad3026c7f280931f4e00b47e282291fbe0e44701840b1e3216440fd856925163e4a2b4c09b1fca0e4470181fb005a3f1478c8fdf02ca102c8b5817704c22632114c5bd0b6e3e4c7f88073101900b604d8fe50b763c647ef83911c060594205802d01263e9c65e85691efe01449938ff50b1a127c3fa92dd03ea3cfc7c9806f045115a60b28c34894f01142099440887f46147c943919fa6011420e81d9a4d63b32049c1d9012607ae20e8fd2812707641c88f7f0b624c948d483b707223dfc992849303d63f1404d8fe51fbe0ffc76681d900c216c402884a71fea163497b81c701263cfc15e815d0ad107ae0f581d99d9a026c21f8fc51fca3f4c0ec843c887f380c7e9809b1fca07f421f8f19005a026c7f294251fbd10fe04d8fe507223dfc31f8ff10b62162c6158fea887b103c91743919d9a026c1c88e0300be3e4c7f280db0c7e3a1c7f8809d17dd0e467f28265112a3f4a132c6411fd507ae04d8fe5113207662ea81ea81373b3478c809b001601a4030806d00d63cfc7018fc51f2610fc7bf8265005a07c421e409b9fbe026c7bf91ad1f8a01440ec82659f4e4bcca308cbd04ca0e420ecc09b1efe07647018cbd0f023e4c0f88f1902ca00b402b8bfd0b42100479f84bd01121c0c31c8d09268a494a0ecc051083e49aa04dcf1901363e4c8e18fa71fa64c7420d8e8701b6380c022926a813707640698e0300723f4c98e8e870d9a026c0f68057011200d43818feb1e9600345dc46cd82ca3f7a21fc0d31c0607b4017806900da3cfc7e2843d97fa3f7a069c061259d017e7e98ecd01a6380c02f8fc526161b347f281eb8c7e3fc2069c0d303d63f92069c05f1f8a1904069863f1fd609346088ff084c3103c7e941d983b23f120f5c05f1f8a3b340ecd30b1fa5034e0f5846b0c72210202fc1d900be380c04dc4011fbd017e0ec805f1f720fe47ef405f9fa6026c2e4805f03d6225498e8feb1d0e06dc069873e83b3026c0ec8e031fa610841ec8261086705cc04a41d99fa6076406d8e8683b300bc04d81eb263a3ee42ce81d90e7e1e2c37891d91a163fac10a8c4883b3172402f80d38c72076412680d51d99026e7f280d30866380c06d809a88673f94069863f03d63f4c3de8cdd0e7e1d1432091dd02123fac8fa88951f7210cc617843f087a4dcc242933c81a7034c7f247bd9fca026c069c3ff1fbd026e74385910b92017c0f587bd1c0600bc420863908d63b34126809d01a601a479f88af01360222420c02f0b221cfc14b91d88f7b16440f592b126063b32130c1eb1fbe13743de8aa4812f18ec7f8403b9fbe0fdc7dc88411f8a00ec7c985bb012e010478c87890f1647749428f3f1d9a09845ff4097a5aa4b640ae81751e7e4b6c24e8f18807716ec0f78f7f0086335404b92d91fd63fd479f849b250a4b6c3cb816122da3c6401d82d31d0e08c496b4841882e3f4a41fc5bb29fe092c3f58f1923ba01249428f3e907b05940b18f1900263cfa41dc535085e141241cc60510d1055e007800b02ad20de9769169186520d68a688e88297152c0a5481986961df43bf90fd0e52436c0b08180900f0004973414b8296523a3c0c00125d11dc629d93ac80930104024475182e24ca238ec59d29d506ee16181ba8d171b643454713865a257237fc60d1b751b3620b92968d97000466346c98002334a322c001199d18d60008c4e8c3f00045e345ef8002336a2b5c00119ad158e0008ce283a70004665409b83d6026a0d1c1a303a509461b8825089e70d448914337a6da0cda245c36316350eb60008c6c872300043224229800208a2190c0a906da31d2170c119103909e61c086db04f10a2624584b2843323e42a942118432084417085830aea09f41ae94ab035a06a4120828904fa06b40d4835d048202a4a5585fd17420a2c43642e18722084614f8211053a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x254c1758960887f0d341d583a90a721dd43be8d6e88671b6415f43bb87560ea4282836d0e7a066a1d6c61d23910e6e6798399872214e429a887e87230eac1d487770df60e361d383a908e10e261d583a70752251c29a835ba4be1dda19ec60528310bf6302844485f71cc415b42f5905e4e82177c2ef10fe33cc48d42ef88ee48941e0920b0a224f5443a42eb82324894288943685bf128c3e242d187560e9c09b84ca859f0b9431942cd8892485c8de42c999be0a9e8b482e8854b345c3b682ea852b0ea41d58756851b340c410826b8f4a0a8a132c45526d909860458b4484a71734002423d804e049c09680b51a8508de8728480846b0134a30422d86ca0642115c20904f508a636c8580843f451c9bf42138426087c4be810713bd087e07e81011499084e51389bd01fe2d0a01dc2c30075084632592c880774d040dc4009801200ea018c0090061004e0048012841b00242f841f9801251b20f5c009091505b6004816c83cf002457641e18012199a0ecc0091585075e004896a83a300244b141c38012116a0d7c0090d09043e004810e835b002449d41ab801225020d4c0090b11009e0048026833f016c92a409980a24c9a004c0990012153a073c53f2451031e78582c31f49026600481ad0352031c458852b0132039c44f409986da0d3400481a9281e224c1088cf71ee20e4c43280990efd031e00485830aea067c44f80c719ee224c14a86131641067e00481ad0352039e12980e706ba33dc12180a910ca17f45d040e7801206b40d487c304a5033e80180cf207e07b472e40cf83f607bc71040cd9a2a0eca04dc34707190266884872922560724279911d112603dc44d865b06b5008e7f381ef1f29007e81e901903da396a00ccdb30446399a008c6072219002604d80230022002437080c710e60d646868d008013004401180cd01361aac00c8387001221cc44f914917f2246444f88730afa15d42c381af019e44fc115820d046e0264a3a891f0a820f04234929522fe3034a6e400980320e1c06686ab0022008c13e821f018e452400f8009227e033c48588b0819f06a464981ab0d4e3342004c0c704fa08dc11a836100120a34a1e81d117f214641c49436803f031c10f891d1295006604d82aa8023033404d85830afa15d42c3817906ca439430880111232181465a913f06ce00641c387f91d91006613e82ce8023026c15580cd21ca0d940bc8023013609f400886e10d560e1c89f40118022006400f86d9279a02340e888a70f2622ca011c0cd0136039c01180c71faa33e444f402381423f5467c889f1faa33e40d48f81198633040d58f9504fa15f42ba8587035e087c0678023227e08ac10682371d1202647f681b7033e1cfc1b48639072a075c3c185bd0b864dda073c09b019a05e41b280cf00464b82069c38705a10336156809b87360e6404d913f073e330a04dc39f1981025e36f8cc280bf121c92194d709b100ee087918a806b0e3c3538fa91c0a07c47ca40318a8624ec887402da4ba52f2015d38527961b3a002c0351fca00b47dc8005080a3f7a002c03b000a00b401a84270061001602f8fa7006a3f94114802d1f72001401a8fe50b1e47b47ef80351fca001401d8e031d9a01b404b809b1d0e00ac0b18f3f22d63e4c99f846a8137017c7d3803b1c0600d47f28d0f241e0bf47c94097805a3ee4002803524ce3f9202fc0351fca18fc7f88265006a00b401d8031084e017c7c98c1104da3b3202fc02d1f72001401a8fe50b1e4ce401d8e03005a3ee401a8fe51fbe017c7bf81a900ae00143f88707265a036c766883d1d0d00ee01a8fe5005a3ee400280311fa6105c7ef883f1f8900160028feb012e00ec7014097812e3e4c01a8fe5197a32fc0fe81fb1f4e03347bf403b806200d47f2802d01363dfc0fc803b1f4d026e0028feb012e3e4c65e8cbf0b56010c16f81c7047a08b41d68a0114ae09ac7664097806a3f940fa81ef03e6380c7bf8cd51f4d001601a8fe5012e3e9c0f98f930c7a001204bc031005a00d47f280971f2607d401d8e02812f00d47f2858b101a025a018c09b1c0600c465f8cbd006a3f940fe8fa703ea3e4c0fd8f7f019a3fac31d8ff91fe20e44131938500160a9417782f5260e4c12066c5ab046633ac0e1800d00160b3416481e704b615dc1098a0103c100c60668fd3006a3f940168fb90136380c01887ed22da4b445f640cd805a3ee401a8fe50b1e48642f18fc5006a3f942de843e81373f7c04d8f93006a3f9445b8f19019a3f142dd802d1f721e243c591dd250a10cc79f40cd887e026e04d8f7f0086076204dc0351fca07bc04d87ed0199026e04d8fc5005a3ee401e80351fca07bc8b691a517da01f421d821501a63fac30c922f1d99034e01a8fe503de00b47dc803d234a01f48b6860917d903360168fb90b1e4ce204dc05f1f4e00b47dc803d006a3f940f780771fa603348fa80d30e96342412682a701360cf2069c03d0b1e45b48d28bed185e01f4217852f090a0eec0738504819b00f40f787970f3646943a7807d257e342204dc74502124b4468540358d4e3fe2016c0351fca00b470180d31d9900d60168e0303d6026a016c02d019a3f9401a93171efd00d60668fe5006a085c7e24035819a3f9401a81f703da3e9c7c991c31d9900d60668fe51fbe100402c802f006a3e4c1308f3f02c6) (ReplayFast.packedGroup 6 0x353415b8aee874f02a4a1e4305a1ca2692091c123060a2e5c045836d16aa44042fd43058a5644a40918305074e1aac29589d929ee2b742aa87d30faa43f439491cf16be066c5f3831b0bfa18145c590e5148a4bb40c18dbd167602a45c891270a4250f21d3c92f024615ec5cc43058a5644a418243a5869a502a182c4631629048e18283a50246022c5aa8353176a0e9c39193a314be205c8728bac874f022c5aa8af7014234cc14b8a5f06be2acc83381b3073e3dc21d2cb29271a048c5da4305874e128c22283a508b60c141af837f26cd0c1622283050749116e13e845a860b14aca7b8a130aaa1f4c3ea90fd0e52473c68b8ad1060a2b1a251c4a30af627d2251c30d0a5615ec1aa8b7a888b1b6c9ac443f95a61f521d3c52b087e128c23184450aaa43943e98b1f21fa54048e78353074d128e21f852b08c628842aa87d30faa43f439491cf1a2e0e9e1d38b0c88df0304419445b8a5653dc2aa8a6d0fb202045d4444588c653dc55d443f88c626d2206c37701020a0c64543aba71a26d21d4d1cf16190e9e1828b00874b53dc4d2439ba32e47321cccd5d239d0e46874882087131b7c9ac435b8a56503a18fd0671ee10b7e36081d4852b0f149f8428782660de212cc5ad079d0746337942880630b7c01841178d1a1a0c0d44031806214e414a8117073625ba0c3c34b0282318a08bc295030e00c429c829507560e9c1d482790db625943bb87570df61cd46b98911238a18742374031852a0b7c018895b0a620eac1d481170ee623da08bc29505be022a018c2df052a045c4a680311112150c80b840c830f360c496411785be0a540188889103a233412c892d050e0e62018c2df052a222408b83a5074e0464089885b0062061c7608ebf03a202f41e08067127e020c6dc41d186b60e420c3c1870026074403680611e66058c6fb4031852a0b7c4448543006245944964287852a0dec4b781238db60282018c36d05be0a54143894d1112048c47b811910b617ec646877d12ca43f487a91cd11c200c49d0896e8063121c2a181790d561a241bc854b2392135c03885230c5a18bc0184287852a0b7c4448543050e182c11688cc850f0b7c14a85351112048c47b82870bf502f605b80bd004d0bf61a9950085bf14ac1d583a90eea22fa168c37b27c9045e18f8117052a0b4425182df12ca09e4496403183c210dc01842d1852a0b7c4b74117822e0a5444482fd022e0a542958888822f0b4408b8389062e0a544a6840d88b624b21c4c2fd06b70a5429585351299045e168811705bf0ea41d5852b2595045e14a835b12b60b7c08b88f686b70a5467982e1125a096446642df874a0eac1d485310cc60b7a168c29505a2216c295829510b60bf61d583a925950b4609b82d10f721cf40cb42eb835a49b214ac2fd052a0c7c206835b05d60e9c1d483891286305c61b8915026e0c2c4304389852a0e242064295852a0c7c21f835b05d60bf42728943180221e214ac29505fb0bf4206831f12d245d430e835b07560e9c1d48c590f5611ba14ac31f0a4a0a542228533026e2182299c40d063e149414a844502820c2c48a444586b614cc222429586b614cc206829518411496206835b05d613942738943109a0c4434588eb0ec224121c4d1750712308221fc6df08190a563398294881b128c21f831f12690e2630e86730a490d6e1ad84a3063e24d465b892086b70c7c20683890b12223c1d583a7075214e41ad45898a924d4a292c3ab074e0ea423793ed09910a561d583a705290e2618f89610dba15242b0853d0711103618f8525081a4f144b0440d8dbe33cc1758c0110c2250c27682d10f6e1e742064525863e0bf49e2896885670dc409a82b285fb0bf418fc37b063d0bf625182fd126a0bf421fc4a3074a0eac1d493af0a4a14f421f891a85fb151c17e85838dbe4f7a17ec3a505d6160c21d82fd0dbe3f847dd93b501ae0f447f380450816381217ec58305d60bf443c40e985ca03a22c3c4350351160e36f854705d60e947f08fbb0ac24ed42b28453079e3e2c4a385ad1e36127c7fb444587560e9c22243cd8a8e490a087c10f004e0f34259457d89861afa2bac05d0a4515a61f683ef0ada002c1e9454f87a65352282c071231d128e1b6839889170f441e7800b25f50a5614a9334881b0e941d38083081911ae0228067011d0c7e1d383a9063e4dfa17ec3a507520bf222dc34d0a6a0e941d486052729111614a87b309950e6e14a87ab074e0ea4311846e87330e9c1d4919903350c7e311876a85d70c7c23b82eb21f60e6a175c31f08ee0bac6008398873711144a9431f85d6159217ac62321ed0bae36f82eb0db2360c1cd8875126a0dec18f82950a6a246c22d892519021cec17a445b88ee039a1cdc3ab075214e41ac87750eae1c9c3be88170e6a07246de8d170d6e473c07b865b0736116c09b8d6f12424ff4492445ba6c206641b6893487370e6c9b088fd060a24521cdc3a5074e05840af8faf1f7e104c6fd438d853e14d43028c2c85df14f463942eb85d60e3423b920b05d60e341dd854908760eac1d48847126a0dec9bf882918b20a54490853905dd0e361d583a9088a246c428839b071a0e2462c87aa888b0e941d583a90a6a10fe3ba879f27150bae1758565074a0e9c7e3840f1f750eee29e918885d71b6421f83bb0a6a14c487d8861111e)) (q (ReplayFast.packedGroup 6 0x11e626d84d702921efa0c5c54d08fe14ac894847880b7153423f8fd50dc21a2435e852b031613bc2a6847f061e016a277c133289d12065ca8b3f28ae292223cd4c91f910a0e85b863b217909a6134828307f6236a141cfc1081237da134cfab1f62100c6fa426783de092a11bc17b282508b634486e083d30114027817680b73cd425e800509ba07a47c4805b0b8e0b9433d880f0e9e0774944828305563e6a109c6550172009a0c5c12b0a9a12047878fc90316084a0c9d325273e09220c5c4ef09ea118c4d9416f8d56082413341218ada0f5a089c56d0ae215bc15d91d2802717c41b280130a8604841bc81130232170405a819282270de4344854b090e135c0388543243a04841b2808f022608f2047c365072d004e2f8868906ca1534009808f029205ba047c5f10d12004c26e808f00da062c2a682371d85062e2f8868906ca1534955808f02df051c2b9818b028e15cc2a5811502de170449390e50b7e035412f847d04d251ba047c6890a961b0426d848f0d99004e2f886890a960d942a690e50b6e11e47e485f70026062c1cb8f0f01764ccc2848fad09ae1d1c038808f1bf1004e2a5801300e21efc991918a8027135c284822d00263b0a2fbcfc90d120014872854b0d82136c26e8f35045a123c2fb9185266615cc1848f891f5a019c1728df902c6101c4e345b78be21a242a583650b6e1bb4377818b072e142426b807123fa3b0a377c54b0d1216dc87280ed0dde46f4027830907ae462c2f383e700c610a2377c54b0d1216dc07686ef00e20544184812d001a24e2377c04908491bb687291b28b6f136c2db85f6829b053c0a680268b6f137436083e70b6e08b2371c54d0dd91b362b9822c8d83142497e46858c1e18340d446558caa009a340d46128a6109a33ec2d70d51045e2d981168ccf17942f381a88cc7123426d4659919e148a32ac9272281186624686588c270d1c9a545c1829217022b9c0b50ae5182e03381768bc7149c2f145f18be243ec49790e506ca27745c785290aaa1f4c3ea90fd22e644248e78b630d220c243058543240e04841cb823d029e10bc23883d909b9182e59f8d03172917de1b28509091e08b41cb80bb025917c649785f1062a0d940c790e5167e528c43d8b948be324bc1bd831506ca063c872819b0e6a43f488487d319be17b65c48d03166d178e2948baa8ba7121c2a08c708b93009c34e92aa8b87019c26e45c1828e009a2dfc0b5014e142c11645b7816a07aa1cdc61d0735168606a8ec28b27005c005812c8b1301045dd45738176009a135c26b0f0911a634081d8856b189c9b94131856a04c414f8131053a2a720c1c3510305116e29e855908ee15d21d5cc6523f90c8e2fe9294826304c418b83230756468c2db43ab988e360c3458b5f148a0d641b9930f28222e2c2198b83010a2a72191d1a3064508be1b2822e8753450c6814323856a0ae2182c12303850bee56994c285732e5c098830f16be0dcca7a42b5862e04c2128c1cb04aa094430e86730ae507563be829f03a90ace35682b88263360c03a4031806204c20d1c0310345080601886e2838700c43e441a580621f8a0c2c0310fc1048e01886ee80eb048c03a89d9034a08040e18983030a34cc4d241858386260c1ae82a104120c4c18689bf1322273414e82b1030a27b4899941101520214419824113c2183c4508c5c8387070c87286071349080603a89e7034a276409186050386260c0588535088e0bec3d341c38dbe0dfc1af921b26ae4d6418683a1015203dc1898991134a273413e875b137d069603a812313b206944da86df075627d41c08549184251ac21989cd13c226449ff8095039602142f0869f1c3d06964da89e7034a260c0d3c28b0162455a0d2d3c513ea0a2c312839b2226279c100830480eb070c2d08123034a17040d38074854b19046c941a7a9c60a9469981a6854b0d74150872315a60c3439a82a4834f43ec57c4075834a170409186df00ea035431b886b1e0501d636f853d0a9245d4610946b086648b42e98c510f5a49642fb85f500ea314c39390fd034d01d606a946b015202bc053846900ea2aec56882b315cd01d6a3583810d560d74124802b012a514c028807519de0ad2152d41b16f5069e8e683a8834b170409185890a7206942e4854922ea3084a35861d0ce6069c5b78373026a0a941898b4a834f0d6446341a580620d64391837b08b61c9c398872f21fa43d441191cf0d7e4efc88e94190b7e17b42c9864b0cfa20243f181a5034e0c8a2c4c5c10b864e342e08589024517268a48bae8b131b7c2c48c21245a1524a3580d51d6e04d48a48b6e8b1316240588bae8b87452458f45c1824643ec5308549184219cca35831314720e6451645a1824616842dbd0fb1731168636c868b16be0554a53458fa1c2314a0e1c1c302464f1436f830d02aa3d0409a90fb16f516360b18f408b17181429a84470f3e1e8c87a881f12ae4dfa2c4c39d1655070e09185890b1643ec5cc83870a921a2c36c815516be4f3c94381350c3a18b43398eb70e02070c1cc924b15ba183c59d80c125f1162e5c581230b1243ec5cc85490d161b645af93cf239e18748cb42b38516020c1594589962a4e345cc868b0db205545af80d520e914ce31387008a4b14e468b42df853e0b7a290d169088113963ea84408947020414e8e3888b7) (ReplayFast.packedGroup 6 0x1b460aa893c8077166c01d41358dea11f40aa86b10d6a04d42758731026e1c7464686d08e631ccc598413596de2d2c1a9813502522e2c38ec6db1e811bd618486f48e3352e4a2281528deb14ac23e86b50dae1bd2381d0fd28011bd61868b8b16961bce29583df86da1242080c3df1452040452a43df81fa03fc5a443dd87ba0f7c18246b188fa1ad43588baf0de314ac36bc4eb026e4e1a358c52b0d621b5a377c31b18790d263538e0a85270d241ca934b05262b521a4c349068e2b2a163c64b058d1bb61dc812c8d6b11f435a813082d704e40b546d788fa04c235ac52909d6154c3ea910912ae240a358c37b120511f6497847c874b14ac1d2447d8d6211f400486b48da314aca688b5a8d9b4f9c9764651869614b41b6865104311ad6a7b8ad882d702040b546b18af609e4004847d29ee2bca349c9a127d225fa346d3b115990a4614881b3201111f6004854d08fa185c35a467f85fa2afa328c34b0ca235ba33dc3730bad19e611b802687230e4442c45f9887217e41a146558c46189c4dc40a7924e029a0c3c373030d194629688188c57151c315404386ca010a320c4e317b5129627384a48c7f0024098446b882611aa31ec0610fb918662d686508c170d6460e45f78a7620422f8c15d0da11616202858486d70dac1b48b0a8baf03f48f7428186b20a022dbc29715b116ce2048bf68b431a7426d40d981b20eca2cfd1a919b2090a167c5c7059d11fe22b85b2889f1c64a59432b8196219c2fe832a87671aac33f43378b3e517a119c507249107962a5932282a34a54a6c4043a40e15ca01ac06300ce4dd2011d23718ca0542004c009006a4d6401a800906ba008c18682790a9a0c4c9aa82330c6e11f423f86ff07420cbc021869f0d4a186433340438b4218dc1c791db0086071c2d58571089e3fb20a8d47f02a1008e295800904f218dc13e80350a9a168419b86ff0046177c119847f0842105433385e5293a1a0c283851309ba15540f287d90ffa19242fe8c6904620eca119c0351fa9008e13c8637061a4d5401191d704663e0219bc035066d106602294c6822f4c4c26b4035801209e41ae803504120c4c150837f0b6e29f408b8c1923fa45340368069038e13743f98242822f0a84104835d26fa20ca01ac009062e002401a830d28a24d543fd8117134e019c136c69d09b900d6004827904da0c349aa80350b4109b61cf8008822f002413c85a10c6e09b42a6841909ba1a5c34d868d0d06445c23e841d0dfe1a1408b44198832105c88b45d38ada404228ec51d01b109b6004831704d916fe2b885790bd109b60048c4d06fe0a84104854d012a16dc18686a708fe51bc2df803504da30622dfc52b222a3f246fc8fcb08162a3c3b4898c8b6f464437985d7061a1a7403c92bc8b4314ac2aa850f0fa64e8c53f44a191e23f742508fae89df419427790b30c7e42e2277c63d0c8242d21dcc17b0de90ba678f8e4f02be3d82151ce2d1c3607cc72842478a121b049b284d68427091c2d582408417270c17e89ea81b3146ca45834281a3153423e85a0814f009c2b980a680b7082c2df40138816101471d40098012034406c400980260024295821327b6016c49785550faa1ca418a852b0e4a2e545248cc913b9084e004931a81b30cdc004c0d90426153400486e081b32f4410983870d561af4104805b042a12f406c91c90d1207640df866d0546179c0028d3f0a9a11f47ba8ca71fa23f2c40a864b0b723c3c33c81bb0772203a151c05b0426472406c81d90cda06fc34486ab070e1af41048361042a12f42a6847f1eea0a8c307824304c600146538fd11f12192c2e38679101246940dd88151e1d0a8e34482bd042a0ba40028fd11f5a192c38e8743100653f47e4422d854645a466442138a9a016c62685b70dc214ac2a586ab045a036406a84ef042516de49780130a5615543e990fd239a286c8a48b10889f3fcc37f86670c763f9a1e2c54d2909084e36093e309ba136c11b83e707ca084c34280bf078a4a5219bc54d0d610ba61e785ad066d0a1e24384d700e2490a004c54d00b6036433784870a960de434491c909ae07640388009078e0c2418a918b096d034602d866f090e15342e9928101a208b4370854b06f2135c038814b8612462a068c05b0cde1534a14948480b7016c009892f089e0344143852d0aaa1f4c3ea90fd0e520ba4a1792ed01ee50e44ea872528362e3c0a58b5a850f11043e990fd2622065c1438a4881a3113c49780130b6e14b42aa87d30faa43f48b9872928ae1c94a0d8b95289e2d742a5813301a116de52185270e4a155462f944f14921f4c1b981330a9645cc0688a32889f24bc0098a250a5a15543ea872900b6113c0c582b7166d113e4978013144a14b42aa87d50e521f4c8b990fd2836065c9888b2f026612042a580d18d264c8c06884dc831750a4606943881a318741ec847480b7016c2a68009890e017423f8fd5194e1b842a5868906f2135c98980711f961efc8c791c926463f3c36b856d0aee0354198863b0c7e3f347cd8611047215048a0844f00124a6a02dc05b0a9a004c23f8fd50dc21a242a5818b189a097c31784790b6e142428c848d091e0524342846723fa02fc109405b8a9a004c23f8fd50dc21a242a5805b04be062c06885b789ba1efc362860a81a3052476183ab24960344a37800d24d5))) (q (q (ReplayFast.packedGroup 6 0x1d3c1ae8463001218fc9b4830d04fa05544d681410cad1d3e23181cd0e9d09460a082508f4f506c76a8b628aa3382c2618ddd1e9207d47a1444f89d6113c27485508eab150c4e7472b85160a5c14e8a6481c7038c3aa819683630d4415e81b128a6537c39547a5918e2c2a3d1d22103820632395c72b285d1dce1a888f886f31a2423c88c282931aac2a5848706f2051c0a4817d82fa043a0c0c5390301161e1b985868e9314c49ce437786da0dda229c52b06790aee0128b0283a305740e840f381e60aea09ac15d02690b3622982cc848f141c123421f8c46087a27bc32d09ed00ee01c803a8e87189c511432387820c8c2aa467f878214b42aa854106471f54394910906460ca2139d14d04e5149e293887a839b0c5c0e6444186a2149c08387490aa5073649781cd29ee2b64378867e839b1dcc09894f71b061bc455f87430882118c3ea8ab72212340c0e6879a8ee7360ca7b852b061e1dca3a1cd8329ee1d0a320c8ab0c8108661b782188967115c259479f972a51d459f437786f60ddc58c479d9a0628da3c9d0fb149105f60be8792839b121c0e6457da1fa43d42be93608f3753dc56d417b825e05ec90b4797a52a45fa3c9c5410a4610dc08742a7854e15520cec34703391e169f48af48f0329246898a328eef2e1ca1d8aa08d1b1a34570401186ae00423b9c49915991d863028af28e8743ec5704621a81a2d7223ac62108e906061ac872922124e240c046f1862a052a329c36f0e850e9692e87910ba210a21adc06928610d565c78d1316b5052e184814b062618fc0e8852b0ee60e9424c89c483a3052c15e81d106aa18fc27586ab06b632ac893435b829600240aa863f09d604dc79b435582960af40e883130a9a1b84947854d06261b841aa84bd0da10d5631f814a824b04942a9414b82960c4c09a852b04d60db41a6940f0ec1052e1aa814b062609ac1a687cf06da0d6c293940a8ca310d4333435586260c24295835529ee44a456643558a560d5230ad4f71351089e37881308297052c2958313044e25ec30a8972844f53dc019899c82970c4c0a5852b0ca253dc505822714251946295865129ee2b7427594d106122b320a5c3130af6052ca7b8a0b045b0d341b68653061228220a5c651045a53dc570814b15b51dce1b6837313891db63748c028767152c26d84d7076604cc1ec842d18711dae618874a8ecb07b47c1474994761f523a3c509272d1a5684684c71ead15c62b8856d0d29195e7a0839f1e5d0d6e1ad89a284d753dc4ce41d78a82182c8f141d188c600920a5c54b0d120de40eb8287029500960e88025125e0c5c57e41d186260744497863f04d614aca27426b828209aa0e8c1d1200e242a0e8d4f7156d009601289ab03a21bc458041d1804a074413c857b16090746012892f15f900961898025125e26ba012c0250c7e13ac29583090ec900963a48025026a401c1548f9d09d613d409881d703a203dc2958b0f29ce2872012c0250a56002431f8747120653441b6826b86122c1a012c0250ca2195c1358a1e8ecb154c3ef878729a22c1c42a8a748e9304d487287cf200e0aa47ce84f10e9112660a0849880ab53dc55e4025935e2c4c02a80248caf2e745024025935e2adc589802514350aee32b82ba8ec354044d0432398a6506405483228eaf13ac27189f08e9f53dc4cb4749a9ee2ae23a3c74709d613c459247479366138c4da47438a5a0d2ca0541d78cde505a0e6c54b23921a240eb81cc821f15040874587828250b46b9446588ca47041e58586888f111c708901d03ea4012326c0131c9d166619392a68aff003c005815a888f111c0f781fb1c45111e82081ed1cbd004e0098732863b3f646ff81651e250a167888f0502c6372a12bce5126f20ffc7224255809e0f4a0a9c07102a508162bf91f70ce1055e0ab921e84072a241588a92839f121c60941cda85211e20cec36f16f903ae1a590e6806f0a14313842f0c0a14d41bb937304ae1eac3d7831d040608143d091090eae1cf43b2844727224e640ce8255006e166432680eb039a073c18245838a8e160a39dc53b09690ca61ac8c0485330a64938420f8652083c5ba473194fa53ca375c73107d900c637580308e67420c85684071ca11cc65f5839a8e5f0a7c4c5472392f6275c08389ba873717548c28274867b0e6c4f4833d13ee022c4e08721a74a51da19ec33d0db602841cdc33d0736185c39086df1a5e2682390c33d0736185c36f8d5487370e6c39086dd21f627aa390c721278a4d6439789ea8e4325fc39089eb0e461cbe9c689b08e4345d49ac89b105163b841ced24b1d9d0e6e36f860507120e6c9e2921b01520e747f6872122890e761ce89b887370e6c140938d12e90e6e8a4898712ea0e6c8ba471d8b4a0b6a35ac1550c9d0cf619e871d13d21ad4411878710aa264a38ec33d0e3a1a2c8ad834d053e4b7c4e4449782f20d940b744958db24f6a19ec71d13b612544bd89d50a6a0d6419e88210e5e060440f87a3102e181407b842f27221dd41da8483092e4adc4eb449593aa1a2c24a46b38d1208a224ac9c506e6509c30285350f3e205ca3b86b3137610bc0cd844727221cd40548757136e12544eb471da1f627748ad89ea8deb15cc871428185024e8235acf5513b50f863038a0e826b1bc429581350dea1ad423e8b6f07c22e2a09ac3130269) (ReplayFast.packedGroup 6 0x42e010807505be2892019c02100ea00245188033167d03ce3298abe81a304d432989ba80ab008401280550a5603cc068814b021653dc0d68ac48297008427884e3027618fc9f489988217194c59c40f3804201d451580d109e2138c09d897681a30b4402ac02100ea00245a98a311a662b2c31f84e3044e1b9459f40218296008406880f300aa05ac098810b0a82182c272410b82d618fca3a810b02d105ae27484eb024605ac33f8d33133d048e27484eb0a5a0094091867f0ca606b44e94123897a14b4012854d0ca606b41d1405581e60344010814b06a6048c31f813100ea060c278818b00aa13d4a7b8a0c80ab14ac02a418b80ea08620c1c07529ee25ca091c4eb0a5601d4091855512f61f4c18690f51a2625e2079c0d1004203cc164813508a601d401286930aaa194c3ea85950a1d03ce09a807505fa25fa068c021029601d400480d1030651d40d8863f026203cc0c593e915d506c6296800909d613a43ab89e50a820c8a0c1c0d100ea0024a49898709d613d429583530262294c02ad4290cb6155a010c1830042060c29681cd004a06b402a8183029604ec2748009036219fc4978b868363052c09d84e3001224bc5ca4055830614b40e68075004a24bc02a81ad85420d7417d418383060c5c29581230a5604ec03a80090aaa1f4c87a830f0f01060e18b800900ea24bc524416b89d6138c0b4d3e91345034603a813501a1052e168814b03a206c40b58183036201d40048987147a0d4c105852b00121ac403a8c4102721f543eb844f2212135452986b71b4205a20b5c14b03a206c400481c30a5a075c31f8131035a11f42438541065224ac3bf816b1351075e00488371812274413589dc838701d41a98009149214ac0e141b183ae14b460487d50e5250bc88484f3223a196c16081b11eed075e168813b00ea002451e852b0aa61f4c3ef90f50f0e184c18b8780830714b411381830262075c23e4227844e00920e8c30d03a1082e31f8391142d074600486e28307002441b93eb1351052e012852b0416052c2a987d30faa1f7c87a87290f0e0a341a881d125da060ca2b8d130152272c0e687790bfa0ec44198b5c851b01d4295814b0aa61f5488487d321ea082c3ce8d130519082e03a852b004a052c2a987d50fbe1ca43c3820b06a24bb40c1942f28ae02a418787791a9a17f41d889a310661c8a105c07504160a3631f86f70431082e03a852b0296082c2a987d321fa1bdc1d78980843353dc508420b8a56082c1a38218841701d437b830b1485052e004820b02960a34497879e8297082c0a581d0851b082c01281cd044f0a841ae843f1811082e03a800914ba0a34320813b130d074631f813b0a5a154c3ea872925da515c9f589a2838701d400494fb1479052e0048837029506b603a800914924fac570414b835a27c203ac52b00ea052c0e8872500121ac4a7b90e5159505ae0e88009052501d637990fb06a6052c146852b00121ac40ae81c3044e05ac03a863f041615543ea91090d6e196ca1494f702ba002457594d115a905ae1a9814b0a5631043ea91090d7217f4a7b80250012052c358846f18821f5c26a84eb15aa05ac5384227861a070a105c00929ee2bd20e1c009038618fca7b8ae083870024295814b0d6213ac23090e515c1052e87d80090386052c4e1852b044e070c00486150012070c0a589c306a6082c0128209054235f42fe87da841700240e1814b0415089e1ef89dc83871b4487d81c30a5207341b280090bc633cc3aa8321171d070e39281c284030e345a741c3a25204ec0048c5f0aaa0dcca2787d3038610bc5c7830b16e5070e8b984450ee904fe176865b182504ee31f81cc82470dbc248410b8a424bb2079c0090f0a2972068c0d10012261c15389ea81a30024296852914b101560048a49293214b49f38182804b43ec2318009004a18fc02a402588c60024068810b164e14ac01286d71371009600480250a5615541a987d50e521f6c2fe85410a9a03cc5118c53074e0ca2085c527004903ce17081cc815b0d942b9913c80131bc44978009044e14ac47294f70aaa2afc3e987d50c7e43f48b987292212317c36b831b032e2f9ca8086b7027e04ec30185ff166e43945128c53039202b4055812304021c5c085865d03860f7423a4009925e03cc29586cd0012089c079852b29ee282c36b863e84d70da43b941438cee050c18241ad89c61102079c92f044e03cc31f81cd04d503ce11380f306a614ac00482270a9a06b42aa87db0fa61f542fe86030bfe43f439491091ae61adc32f845d12f6210ca178183020603e405480ab07ba50f421687a888bb14ac39485410012089c2a6830f14660ca40c183a78a320e9a0d6c6410a56089c4eb830f035903ce079830f0a1d06b624c8b5c81e714ac17e849916b5002637981790d560024079854b0d1211f424391af050e10dc0d682eb08ba45fa079c227026203cc28790e50a5653dc36b899c81e7089c00482bd039a0b8429584c50aaa125c3ea9109061e03cc91383532489143e09a82fd13a9131617e850f1621002611384c5001214ac43d879a898b089c262813121ca19043cd46d1a1ca0732262c227057a14ac2aa87d522120bf42f64445898a11c2113c2270889195e3688130888b195c22281cd0a5653dc1868c5f06e6266a32bc657044f09e41134657862e)) (q (ReplayFast.packedGroup 6 0x179c05686d9086615240879175184209e430e86730262045453d829d28221f1c0408aff06220cf208ad1971ae5043e06a82ab14ee2c4414e86051dba4b1434f86ce821b311c07980d90d1617942f380ad03c610cc004828b06e21b6406a810d22ea308413c861d0ce604c46b981410e721cdc3b186fb0ede1be4128937313fe11cc8f78503062e322c26681650679043614582ab1da6072c54c81a713f903ce36c8c010bce10cc06c80ad0d1603cc5838a1922ea0d6430e87a481e7036421985e70bbe02b406a868b01e60e0447f8a8d006e2d6a079c009051602b434586d90a921b5438480f3021a2a44206831706790436313828b26e645cc3fb86050c8503ce1558b5b0c0a3b72070c0e113f202cc4ff40e1815e02c453540d98bce02b436c838b05560a7c83780d91036002421084151c72128c82f869f040e41e206cc43301b20a7c2ef8c471aa227fa06cc5e7015a1a2c21980d9053e45241a5836b2466314a06cc5e7015a1a2c219834b0bbe02c414f836b14f60e4c3c187fd21b102b636c80ad016f0e1c94340ad88d24f42050c53f1a45026e010813100b6360c05080b7015a311c187809b01b22b6c1d4868c81b302840108131016e02b42a383bb188e016c6c1809b242a2e5468182970c0e207c3fe8776816f04649318487031e4f6406c8327016e05cc9e4810f0d32170a056c00900b6360c5c9853115be0084098800906ae4f0c14b86070a6644341d68b168143028402d8c471b06048c1bd86bb15b216dc59640a18012360c02d8adf171a02b405091c681b32e6c0bb92a1016e1702068c4572665004e326801329621cca056c00915be2ec459e40a1801250ca02dc31700b5022e1b289270ae6090202dc0210262439411780ad00120084098805b0d124f0a02dc00927860084098808b061e082411783650a960e1c8e4851d08f2136c95585c10142016a045c0210262022c344822f21ca029c056c53f245206ac00a80170a8e15842e4847a814f00249e1408b81aa0084098822f06ca016c2e093e30d820e5c04592ab21ca04d2050c20906ca00840988179070e472437491fd014618b492580ad04260c3c308854501b1022e08a810d014d008618a83170042034404590e5188e360c04dcb3f242a2afa045c0210116026c0688c470b8a185c1b682011fb215f40ea409b81a20c84871408b8042034459b8c470d762cfa010c31701a2311c187808b27be1594288802121ca02840b4834721ce026a050c53f023212cc9ec40219b06034429f830f00420284107813b031e4f641929445055a52a2050c0d1061e311c87191870152052c050408b861e0344623808b21ca05ac0c793d9068a02a407090e701a2311c187808b21ca05ac0c7834527b202a429f81190306038434b80f30cea0012070cd8301c1060e94084b70a22115c2af40e182ba2d8c57082970c0e35cc39a87390eb2442438886fb0ffa089435c80e10c92140461a847082d703441878c47013631f40688c47061e022c8728169813603cc689837510524424681946315b503ce90a8acc8137360c5b18b9501e6340a045c30f01a214fc01086a302d6083c156808b0232063c9ec84b7064a5114025920d2699022e068853f02d61e8c1878c470136022c09dc0d1188e0c3c0b5816881370ab409d836d03060a7c04d413b8c2e04ec550416b81a20c3c62390e3230e02a40c4814b06da188c0b5414b8296205c87a858b06a90626068853f06ca0e5c07b9187061e311c050836d03061d241c68baa8307320c5bb408b81160a7c0c1416982d21a343bd835483070db41a38ca3071a1dfc4408b6c82d71b0c4188787068e0a7c8c08189033a2a420b4c8292212052ea3b85ec8143461c050413b95c22e3c3028290826b11ec761412588b211fa091cae10ef62e3a068c00901a20c3c5998123062e2cf2091c29f06d235cc87e877d2375042e303875a81a30c5c12e800902162b7c01093c3004a181c1878b610246034440b8d0323aa2e4c32d8119244e12dc28884890796076434e825e82470024a1a8ade821700241a9830f0cd200245b08d5901e7205c068d0fd1ae5022e14f819c80430c5c04593cd0042034457e8c47160a4f3414c8a7281a30c5c068808b279a0084187884928f62cba068c08b188e4f340108d83167d022e010808b01120aea045c31700120084045800928b50226004808a80ab0fdc044402186a6441c010403386a60ac4a028d7280430c5c019802106a6311c58c8055162218148794033862e008462380d10552401c01940d1a1ca461c15e80d1014302845ca40d195f64f048a185ec814314c424290e30152439441c8b8e80eb181c3028ad8804300240108317162d0086004802119e6461c03a402180420c5c00480758a662b7a010c31721ca008202ad0e5200e0aa435e80d50c6e188c76f403381aa18dc3ae402580120282010c009171a2c5c5c9842f090a14bc99e82b480131bc42bd80250066008403a80091462270c6998acb0c7e13ac11340258af600cc01281cd05420d74295802100ea002417d8a30806714ac02a80210012153437081250066042c1ac80d127d203cc31f81230aa61de43ea85fd0e5244240e48c53223a03dc054865b0d1e0f041e241258066042c572813b0a56015401086530aaa2cdc3ea87292212072488e80f70cb634ec59a84e90249) (ReplayFast.packedGroup 6 0x472c34382990d0a2a0c1b982190102322a0a5c037015e067209dc135025a00dc292819c826b0c4c0778317137a43ec4f28c210ce6078413c82990f8e04c2096c72721fa03bc09a812d026235cc1d7813a825b03bc18b89e11ae60a64345812c82770a643458166826b03bc36f830d05320c5c09a82e10ed21c9a09ad4e501dd04b698889e482475204a4640ef862e075401b819d004a098407e81c90e4e1b6c87a93a1029501ae1b9930e806f03bc0358037011209841af90e502460a5c19e831f036605a2077c13500d64f1418680370a8a1b7c9808167053204c433a80050ae200841af87cd26ae4ee4431837f07421a7c450831301de04b437493df00d6008404a835f02f2145412d8d111d8a2a8c273898c826b01ac9e2830d006e151436f930102ce0a640988675000a15c490d93530a2215943f2869929b101ae6c1806b21f62e1a035cd83045e152461f901b1b0600dc30e870121ca2b5a01bc03700d60af4130406b806e360c117813b026a009436d8721029500de9b586df1b0600dc6c18b7f049a14d4162805d0a7e05e408782e105ce11ec87d842f170e1524761873100d6028c291848310761dd439e881712ae066a035c3650a7e005c005806b00da438c1cb8fcd1bf23e247de9265047e02046848fad0ed63dd2173cd8316fe1dec56b42c5a6d61b7c6c1860516fd07860f081d485232dfc63d8b8282cf11040ce829102ce1f3c5a34167862227945d28167191a2e1a0b3c31113ca2e9409b814b088206741a9853f202e0c3407b829906e60ac46b981670e6a1cdc3b3876f15520b140f682e685232e8c1488ba506222794220819d09ce052c29f9017061a03dc14c8b6706e6301a220c31113ca2e942208b8708a60c4c5a344538a4a1c0c393444186222e944f2835912890c4618b82919b062e1a10cc29d152e29a4145883314f1083e28494c083af151c38541079c4a130c6ef40098012075c10c810705210026004820f031d06762208a4f1b0628fc0ce8453053250346b98a530e6a4424230831129c6289ca3b8a4a88c3360c51f819d0882293c2298299281a294c36e86b488a70674345845288831104229d0fb14a511066c18279147d0a662208b590532118451a93c508a511862308b09271a11045ac8b6b062e2a3c04a89c70102271c14c8c2104f248b45b38dda88c30a642208b590dbe34cc9ac8ace88830a642208b650a7a4ebc2294441853211046238453a1f62daa220c36d0a6e28d221fc3d32a060f42141c6a30c220a0a1a8c3870f610d2e18a805a85f705747628ebf1d8e05d417d8ea6868f0d1c100834b031d0d1e1a38351035502960528342881b02241d443858a0e10fc22085430a8a114c135808904a309440538201075a0d4c1c2840d08bb0a740d844538882113e18a809a88830224220443f857210fc0448200887f0af421f809b088306ac8a483a90a82094221fc26b094a0a342a185410356107e8a48250881b029c34488c923010f861cd83f087bf18241f041d38d96074c0f8861e87af181c67f431b842a0c6a1e2c54f29aa013c9fe43c19cce18ec7344283850642fa1d8c7950ac10eb6100828d09720a4a107c0ff041d02ce05880b302510bee24e82fa875308040d5947505190e9e1d3903303da403a1d3c1fb03ea3ff21d1cf752976529470d425784ae4de4205840121350e667ed8e0102c63cea1c9c50925e10e46818903b098e3d321c0cfd70702428c2618f5a870312fc2608f6a860b0c949774285a65e0b6c2d4830482bf0a141c0815f02ca3cda1c0cdfb02c2376a1b8c6230c4e2c8a1b7c6230c4e2c621b5c6a326a10d5e2859298806f2dfc48b8b0f006e2a5a114c3ed0f5a175411442f5890e123c096422d8cde4ff20f0c68b13c906b69fb81e0825304a46c18a0a825304a418b8972825306b4116812914161b7c980853d141e185c6aa422d942604dc11682f5142d08b60948357141504a60d68371142604a450b86d906d60dbc5084129845a04a45034371991a08b4503436fa76a06b2094c34706da06b464685fb0252284c3be813321ea1afc33983cd191228421b5c15d092608b4503812b28f10d5e0d685490db21c5450488010ce60e641898a0686ab1b6c0f143458db6009219ec39f00490c8e01083218b0604c218dcc6b015e2962185c6070ec107ce68f8bdf179207cc5e64305809e0f5a17ec41f008a0f520ddc49f0376469c16042fb880a457c3c442ed9fae13047e040098012296a101c00904050b86004833c84c3002413042078012081a16fc00910b90b46004949a859300243c642c1801213e215ac00909f90a9e00484fe85430024599429980122da2149c00916c10a4600489ee851b00245c9426b8012276a12ec009125109460048b8c845f00245c2422780122b22112c0091699086600489c0841f00245a8420b80122d52100c0091679078e0048b5683b300244fb41d7801226120eac00913c507460048ade839b002454441cb801229ba0e1c009152506c60048a9e835b002450a41ab8012291a0d3c00914c506760048a50831f0024517418b80122ad20c4c009155d060e0048a0282d70024555416980122a9a0a5c009174d04ee0048b9e826b00245a2412380122ba208cc0611d690456702858d1fc1043e29f9121013504362a383ba81e71ab435781a881b3002408680f301b2)))) (q (q (q (ReplayFast.packedGroup 6 0xba62e7918f0016527c8c29313006e1a7c7a9902320a607b417285c7033e1d343e582110d4a41420e5c2c1230a4c4c17d930b05da121c174869f0d82072c98e82a78d4a12c20e5c3cd092612f47b88245054e3b443b281ca854f0d3c7478e971cf2067c0b182a70e990bee353906885db2b8c160c2c104b60ba63538e3885831a9c82f42b78d8e306a153d19b058100d62a38034851f51447c3427b8a8e46ba113c49b19f645741474225833e0b9425d421f8a8e14ec2b086a327f905ce0b98226843b0214445421b8a7e0084980813083cb0a3410f419383ea376a0bac591274d05ce0f287532191011618b804482d71b0498040e58f761282022c16b02ea086c02286a503a21a9c2fb404582e6039415b923d02d6011409882a715e1011607282b7043648f4022816b02e62254935847b254604c4174845708922bc42888549043a0bb40c982ab048a0894a2981bf076d064e022820904f60c941c18305032615c41db42ed861e453a10ecce504390ba607282b7247a05ac0b9847b026214f457882c58d3a158210dc2c5056e05cc10d82e78d3e0b6e5788130858b0adc072923d05690876156821d23b6360c53342b5856a3f047eb823f1f610ade0b9816b053205d431584bd01ca0fc4939856d09be44e417d42b5856a095c1348faa856b3efc1238fae83133b14760823f1d7d03960c480e5056a360c3c942b5a7f243ec07282b5026205ac0b98175056e2bc420b84130aca0c5435184b70f3d0aee7eb84c31e710ade07282b5026205cc187869d0c9e2d8a072c16b0a920eec15a8131031201dc07282bb056e2a6414e9411061e2d6a15dc16b03120ad409893f901cb15241dd807701ca0db4396838d13fd03962a483bb13fa290429a829d085e039438690fd22e61dd42228196856b05ac0b982b50a8e0a642d0841707250ade05880df0e1a1c3c87e87290dde066a15ac5470aca158420b92ea854f1a742b242998a8e0a62150c53b0cd50a6626c850904da4c020f2c4c1097e3db20e6c69520f90626087816a830f0a741458a7683070bb479c416b861e05ac0c18077282105ae14e816a8307060c18b829283071cb40b5c1c3062a0c5c0e68203036207940c1816b271e06242438131030e06c20b5c31703620c540f28183040607340ba938f031205ac94086a3004905ae0d8818303860da429b816a852b0fdc15a429187ee0ef2147c3f7054d00de2038036851b178401b4279881200da134c405006d0216042803684cf13b401b4261880600da12dc401006d095e1ff803684a30ff401b424787f600da11fc3f9006d08b6205803684534c443d3403386e600ca102c011045107961c5809a83a3168c17e417d8a720ca20b6c00b05290526079816c827f14fc40980410fcd00ae2d182548023004424a86b30db200ac34493b52602206c10c86c100e2468410286a88023360c015854b04f204fc04d826b02920eb4146825103ca14c430e90e503a20a5c008414984f204fc0bc83850d12121c1d9413f84f206ac09f840d0292107a09fc27900560ea413c802b040206ac13580fd0a961a249218487070a04fa015c02b011101ee9218487022d00ae2a586890db21a2c015867d01b201ec2ae820f06f2091a03dc6890db200ac33e80d929ca11ea015c6d929ca1a2413c86d9092a1b4c197832505560cc4359802b02fa1aa4336807b0e1243bc803417d81b2172c2f4866d0e3900ae11686d306620c9419784950d661a2c36c854b0d1205f416d866d0d4a1c2401590ef047e106412b91db07ad095e78e8feb20da40a48389009209a171c133423f991e0f5c7d0417d8d661a2403dc6d905aa1aa406c807a828f121c1439243028e05f2034c06927b908be3418662844f42a484f8f5d09ba130c09842258a7a0914a83846682af17e429140c3844a01240ab80c3084e04d423b84ae818703b403883170185055e18b830d0626055a112c317061a0c4c352815782ae073e2c181e082af04ac0ab853b039d08662a383b083c7188c3a141e1861a05520eac6231561020e04180368217042c31182e1241611dc01b81d5276220b437d8c570641042e9e2899505c243949e289a924360754054935701ee0a3c189810b138507569e281d5061a27420ead21505c24394186899a833b185c1858e83016606720e4c567245106ce2ee80730a8e45ea0cec31b15e505fe54c86bb1541059e174816702c205946f24169826e21aa0b3cf1f1e0e058c6e84013802610ac01b414b800246a49928449235d04ee1ed803680130024186813a801304ec004808905420dd41a281e2801302240ae814b0576059c0f1808922920894312828b02fe4dfc412858f26be20a42fe80a9085a1ca4a1e80090391059e1a2813a8297022409d833d02960d740128ad310524dfc1aa414b811234cc113413b811208040bf8347053e440c044836d040103fe07e80ff1589021e0438036826b10a412b8036825b01c495d40ef84d200de0778d83006e2e0c87d8b87045e30fc36940379b0603bc87d8b87045e1a2c14c80ef1b0635cc39a9109025a00dc0ce835908760dcc9cc865b0c0a05048f780f70f421cf425e853927220a441da84b7170104b66c180ef16fe08bc29e90fb27ad03be0968037033a04ec629814b062600dc0ce812d056e2d045608c53015204d40778d8321f62d1c2a48c210d16) (ReplayFast.packedGroup 6 0x3d246f481ed1e9d07de2a3821f276a121c0b885a083b3151c92e802d0ebd074e353801283a338147dd82511f8d06fe0de8e591c7e09a472e41bd837a42241169090837b09e401b90c0835b43f43be8ca2814b029429141ab8ade0f2c21c412987be04a207fc0ff0251069e6fd82571bed06568589087006e39520a4cdfd029237ea0c7c30f032a1af4060801101120d1c0c78188832b1af406080110112062410084530571063e8d8877f0e522514292820a831306246c181aa8313009436d90fb034d0026004818e82df415482f82511c71043e08790fb03b105460e9889110ed05161048383224e1bb2092c10f022743ec04e410f8d7a031206fc4490959031604e80c129c60b82060c09d004a1b6c6c1826a813b02746c189dc813b030404e89a88183076417080c1137218dc062827d01aa265477a84770439031606086371372195406a828b1dbd03061c481d8813b07640858d33130d022e7178251209101de12d823f1c5101a60a2805480c30e0c1048d96806b099c1744007813a02a4034800700c2030417e82ed041201ac23b82e104fa01dc04580351b6a037c6e2870d02c243f46db819506ce507a01ac08b018a01ac060800700c211dc1708081014200d2045c0c500d60304003827d00c211dc17082fd05da0824034809d015201dc1b0832b05a60b2c02390ef1d7205bc6dc8ec50ba607dc0b19195006a3aac1ad8111011501de03b93f301be0e1c38690fd045103160358318813b001c03080c105da438c089406981820bf4176820900d609f418c8361013a0904169827f00d102760308007018211dc13e806b05c20bb417e8209063218f4087809d06c2057c16982cb05ae011c87780c503ce1f3c036828505320b9c213411d8d3e2bc2087c09d226d01a6030800702260302030c06b023a01ac0348061011a019653e8ec280c301a4032806700c201aca28810f280e04c440d827d05fa049413a914f026e307a087c54700d201ac13e831905da0bf410481bd011a4b64033826d041e1362034c06b000e09f4761810f0a8e0c6417682fd06c20824915839328de054403491fc82a31a7434f82ef0aba004c622853f0792480c1094125853a1cba087c29d0262206c12340c186360472003c007021e049406082e1010637e2092c47b0183001c060811d81120c62060c0c1023a0bb417e8209000e09f418c836125f2090422a82d505a612dc07282c08183030408e82fd021e115c8fe806d01de1a7c101834481830bb40878e7301820c7a08ec53d270248a4092410f800e0252035c31b062e001c035829d053e10cc190406b86360c5c087806a822711dc035c29d006b0a7c0354007806a001c89c8ec2806b00d473f80078226001a056ce6304d2390a003c31b062e043c01a80ad000e0474176827d066e17a42e7830b065e036c01b825b1d31047617e80ad04fa04743748a7d06160bb417e8209058209f40a88189006e127424d8dd51cbe04bc16c9130831338f406d8e9a82a308b40a4c2691be9047622f83291b7e09a46e34113862e00d4056827d22720bf41f08188815b02b413e82ed08f6115412240ad84fa3394a29871b25f20bf2048c2ed048a1ed417e4007815a00d40898091000e044c21882b4812309f422f811d04b6036c73a400788f602b418d853b006a0c5c13e82ed05fa08241388325070e0a741208149000e02420a4c317090e0496098829d048d047613e845f1b8208fc6df4113815a00d418d831705fa497429d827d10ce1bac1cd82750a8e121c0d694d480d727f45468a9906b201aa056c31705da00d418d827d08f629f414e8091023a02b412292ff02a102b617682fd041209f4433860f08964dec120832d04f604c4056824681230bb417e820904fa1e5c95b860f0c1a14442438489035204c412383870c5e4c3412f403586360c5c0878035075600d453e803506360c5c08791fd00da0744025834f0122209c15a4091806a0c6c04891fd002e01b406a834f062e043c17c81d1009611641a9862f0c5a1524137827d089a082429e80b70d3e0a940a4811304761a6409241138e26090c0df8112854b09f415280ca86a74d3c077434f862e0c6c087803505f247f400b80d5041209f44a78387068b0a7414f8321a1f62a820e8c31b03a21592123c29f2995074601a809123fa01b43538134812300fc935403586360c5c0878321007e50840488c65048e3bc4033834500c63abc775823f09823b94098803503a10d167788ef304ae3baa123c03f0122019c032827d08ae0bf4104827527e60e1c9a783451dce3bb41238ef8868b0d1477182691ddd0d1611f82571dd10cc672d8e6304ae3932197cdf7047e37d2190c31b062e043c18fcdb904fa0bb417e831f1de200dc12d822d1dca3bac10b8ef2863f0c7c1948ee704f2094477c83211dd90ca601b825b045a3b8c7748321a4ba1a7c13a8203269d0c7e10484570b3e3194192934c86370c5c188c29f08b9008601081308097012c22b9202861737ec06d8e8085fb0a7c0c342fb9c9a39b425f8e5a85db0a7414b829f14cd080e36c80b68387080c0c5882b03850ba609d8e4685830a7c14e8a9a83970b04a6682c105da3dc40e582e90b9e463c005949f1c52167401e91851c2e4c4c6f08e3303421a7c71b82fb0d4a38d217dc49b05ca171c3258211101245b40d28601077d)) (q (ReplayFast.packedGroup 6 0x4c407e866503f624dc06d86c88217002428a850d0ac21a74351851b008a05742d080090a2a14342b083410a3e146c109813115e2103c6568bc31942089c65d410993f6452454240fd9afe355c25f8d9081b70c042b54075801214541a0851f0a3614342b0821301b6107403a800106765144a3282d709624dba06dc00900ea147c1a0851b0a2a14342b0845b05c2022e00480fd18960af428a83410a3e146c2868561042632b45e1894902c60b5c6378cbb011607ec0f68cb124a23262045c9490b3600bc0dc8745234a04243f68cfb1942106c2078cb10fa2329203ac0090a3e0d0428d85150a1a158422d82e100020cfc355808b01fa312c091812b0be609245e1819d17f632d406d8c9d24e20e7c03a40fd995a05945e1408b8012147c1a0851b0a2a14342b0845b05c2084c35686ab082e107404590f901fa042ca3e85a7195a25246258cbb0f7632e416182e28217002428a83410a3e146c286856108b6000419f8ffb049103f630b8cb50b8a04a407e8c4a81170024170924f01da0a94098813718dd00ae004853f06ca0e5c045810b005647ec004805b242604c48bc8af0821f15cc01e408b8012016c045802b03be0c62085c00906ca14fc1cb80090056016c085800b00e601bc17a875e8217002437a802b002e123c076810b0f221a44004854709b5042e00485470bb617742704103a7060022077c137026102ee1be80bb1d5a37b205dc16502c63c22015c00900b6022c015831880c3311c004405380120d949c1402b80120d9429f802b072d010e21380ee8057002405d802a807b438c004402b80121a2c1c182dd00b60d94104853f02f2093487282e10056010c0a2834307720bcc24982f1079a04c408186a70d46064411e80530286018413381190dce043c1338005084e03dc2618c1b0bd63cac79881a1007a1674148878b0c7206140ee864b1ea1018602986a30d4e0b7410a824d00c200147d780f70215050e104823104e6071a085c6a706923ddc01e859d07c61cfc3a28639021207741488e1d04f240da030c05305ba093404a806100ce08c445c8173070207341c8859b0215040e004817900b60d94021814504120bcc1c1834305e20f3409883b90056439417082dd049a08f4a69856500a61a9497f847b0206043e0338af0821700f42de81dd22760a42081c00501ee040c0ee86390fd6042c70590c302ea4062085c4c31e81040e81e810702c63cb207bc5b90575010e004802b0706016c29f851b0a2a010c1b584b080871abc19d85890b2648440d783030ada1a7c348804307e603ba021d17b084d00ae004838300b60d9429f817900560514908833b0a2a0b14181402b8012514c8728383041203dc28a802b0d3a4d42015c00902f20d9415986af0056145419d84a9095e0b7410a853f0606012402e85f3078e09240d480b5008616d40a683e9026219944a48c990c66166c4918d8e8057199c01540f78012514c872817904120e0c1b2808b06860bcc178810301ee16a438494870472438a07bc00904120d940bc82f307060d0c17883cd055e514c257868b01ee0acc02d8249021e1a9c085809508f615a409a410ba8a60d941048249021e0f1c08581a8821f0024354931d0ac9042e00483c728a60d9410482490486022c1e6813100b61a9c085931f15e1042e00485eb04fa0f340989453042a2bc423580051f963dd40d085b90b2203340bf93a7072a1fb43bf91a5034a1d9c16381b4820700241e6813106ca15b41e985d31a56010c1f48af081bb187c1108be0817702ec871408b87120022031c06700c609b203bc08b01ba01dc82340f98d4e05bc1148e5b211e07c411f40dd811601dc01b8e2a80bf514c11a8012805b121c016805e8183002c95240a7801a002c01f82ea814708b482c4025a4ba3442004c009021e0c5c012403187ba132c0a184c8804b009401886e0811301f400dd1ab274d00260048031014e002618680a3004a006c09880890012062409b86db05a2175a051c089004a006c098815d01460c3416f81551e5e0a7436d81c28037006c1868156803743ec00882d103361ce4388801b0315028e19e80a302161b7c2c181cf127a04c2051c323067901b603680a280671d0402a403180620c4435e8089013603040088131035a004409880890d7a026c06094010e721c4400d81b0806300440448189031e00c414f831b0526080413582df0cf500c60448347031e06240088131220a097414982011ae605041b98d33056200cc39a91ef0e52442408180f918a64474a0c80dd0b0e02ac32f86610bfe19dc0d18030854b123c3af429b845a38b2145c22d006e424a056c0ad1cb50a168a684ee84ff359c6b5822d17ad09be13a824f23b629ec53b8a7f27a6299212fcf5f098642aa128c623214d06d62c881b480b74f3402d41578022029a052c0a502ad06be0d783028397323c0e58e2e848f15e41f642419be63e8404083d6830f0a6c0c340b78b9617a49a788270d3e02da11fd03104a2387211dc23b1bf63ebc1288fbe84770cbc01b825b1f5508a6114825b006e41fa114ce4d047e390a112c5c70449087e10f90811c76096c83d421f843e00dc1289098843f391411f8e4e8117022c82b421d899e1eb2109c55b0ae902de2c080b723ed06ae12a84ad002b15b40d58015231d082e34f807a835b53141a681ac8407) (ReplayFast.packedGroup 6 0x31409d825081ff181c07f413d9ba6375412b8dce81e3379c6f182691bd1009e21a843703520fac01340e982e6082a072c08b0369033e072824f163a2c9c1408a1e816f0ab411582aa802b00547ec409983220abc0a140159bfe096c00a8fc280c7013c07887e7296d00560318015076a06fa031c6a7053e533201dc1450532050a00ac063002a02dc01d918501d204f40a580cf264a026404981af17d63c020a5d185207e03f465990c1216611240de8feb0296425409884c31ed1052e2e38cb3097a05cc29184d11ed20b940cf874d0e3e1f2c5f182111e4a48fc867413d81d2018c00a80b7196653348cf800b293e0934224818a81d3005484885cf26263d64a6684bd00764614817806301fa02dc65980e9099e3fac2f485a5027a402c32581ed044903a634f93e280c7005405b8cb300c611ec84240638ad205cc031823d001a002c8c788cf0ada0f3c2558238816f36346a085a303f101ee34f86a702d500ee00a8e3f1cba168c2e7803b181e0f4a01dc5a317ca32cca66919f00160f54126844900f5005665985df002a38fc5f28e591ca600ec732923f1bae02dc07e8449037a46147f58e21035612f40b9814b0a46033c26880e91bd502de2d6825907a600340058569119e02da01dce5317ca32cc01d8feb043b134c0de85d90f5a018c8c7800b047906f607e8449043900ee72c8e5317ca177c659864b007603f422491851c4206ac25e81730296148c06784d104aa37aa0d5c131212a130c6f5403b97ca177c65991a91c1e122c2499185019e00ec6eb856902e6018a00ac0150379018e0d58f8a802b08b400a8beb1df5005611690af1b0232cc0b9814b202a07ec031816f090e148c224801507a6003400588ce80c7122c8c2903902e612f46c08cb301fa112429184cf09a23fac7b182e5033e1d3438f8be31e423bec0278063245d06f62ef81bc84ff096c11690a284f342c472a825b2139095632582248147095413c825b014509e671582571c6102b6056828b218609e4847426b9bfa3f5c12d8fc084ab41ac717826120ad00de06d904b20d600dc71841498292095411682791f5d09567eb80371f61069e0d3822d04c23efa060c2550182467a12ac2b10ad20174243817302de09fc291801507a60954005826a8563035c1e7880507a215b46078134848709dc23d80fd062e173415582ad0d4e08640a181310a222bc4022823b041205c43528242855f03f41e7420984124c742e885cb04ca527c992800d00160c145bc429f853e0512154c1730116050a152d05d20b218ec82d42a19f1e3e3431d8f90853f067414cc0fd08f50a4e54a8a8d000e49c2148c1730a32142c9f185f509b20adc091426b82de09ac13f800d0cb109ee545927115010976243825c83a73bcc1168dc280cb01140e9818b0346019461d42778d4e05120e9c1d3028902de0b984aa801302dc0044213842600220ecc1d9001107de0fb80088437086c004427385320022138d4db001105ae0b5800884d70a84004425da56e0022126c27b001106ce0d980088187030c004410d821a002209fc13f0011092e8b7800884934acc00442438e76002211fc2ef0011086610c8008841f083c004423d887e0022073c0e7001108e61e2800883af075c004423598fe0022102c205001108c665b800883930724004422987260022113c3570011036606c8008814302840044221a7be0022100c5810011079e40d800883bf0f3400441dd87760022069c0d30011073e68c8008839b1dc400441c78d1600220e1cbd5001106e62fb8008836b0afc00441b1a9aa00220d7d3fd001106b6a838008834b534c00441a3a45200220d0d1eb00110676980800883234d44004418f902600220c5d22b0011062630d8008830b482c0044175a2ee00220b9c547001105be29d800882d31524004415788ee00220a6c6d9001105162b280088287158400441298abe0022091c55d001104662ad80088217156400441098a7e002207ec53d0011036e06d904904f238ba06dc22d04d238a205ac351001101ee00485470ee21a6c03d4097a57613ba045c6df001101d63cc800880c715b41ea405b8c422e52024d3af0011011e00485150a1a158428f83410a36116c023807516e2012436f82a9200e3272024c009066a145428685610d5e0cfc35686ab264209c441a8276808f00242868075072e064428a83410a3e146c2b0845b00b602d417080470056079c00485150a1a15841a0851f0a36084c34e808b082e012403182da808f00242868075072e0644023851f0682146c28a856108b6016c1708001067e025c351869d0556090c2f9815901b60af465689491976001427b846d1941036e2c492110012145428685610d5618dc28d85a1073205a46374097812e002203ac075001214541a0851f0a3614342b08213008a0c3c0ae845b0d5e1ab418b86670d461a7418a810b02e2036c084811909ae04c407e8665025230d4091856a8253000428f85150a1a146c88f8c5b05863582091cc35040e158a08cc15d0d5e1aac2078c1b24ba04645ee8be117a60b245de411982ba04644918629274e1fb43f891a50e0e01ac09186350c8a092c2b54123805e01f402a821500ae0ab467441199afe34f41138d8e81b7002428a83410a3e146c109800101b6103c92e8e0b088e037411389371a79036e28a851b09ae))) (q (q (ReplayFast.packedGroup 6 0xde0b9943f07ce03cc33c4029806e00eca7780170052129c27d838e807700dc00b8029094e13ec0ab81cf0f1e0e3a01bc0170052055c01b83e9002601144d3403982ae06fa01bc01702ae009c07e81a90b56062a013c0fd004d00a60ab80fd0b9e10442d281a9004f10d486b83390495005e0138017000245c40a44027802e00048c28027247a1eb484a813101e2382c01d84c304d208b47204027800207e200bd4cd02e603f435381428003085c00b80010baa00e40138029006e03f423387bf00e20a4494f4037894e017404f9185178a4a7c0b980fd0452148a014c5b1264a35ec23240278f7e002c94f8027035a4c9c04981ae804f549c22487bf00164a7c2539185178a09341ea80112299000600b84a7230a009c0008e0b00521eb484a8131007608b408381ef0aa2384a014d185094e2f1422b8455089203f40b9802f060a00a405b8d2b087a15b4196804c805f0ab4014c39f028500060138449002e00040d685b100a2514c0e286ff035217640148173049a0a1c4604029894e04c40148317024a021c133828d1cad00a684a8beb04fa129c8c282ab016e02d419983670052042c18a8115024900a622484ad02ee057c0f2809c804f005c01480270b6235ec0e74029894e46143c783a2802f129c8c2801708aa00a40178036804f461425383a2802f005c27784a7230a009c0d68051264e024c0d78beb1851009e013931f0892129c8c28151178a091402586eb04ea01360b991af14fa0f52025c72b191d009e8c284a702a215b42d885ad245e2f14647827509de06f40c3808b0d51005e00b856f253e17540088630802f1efc0058017253e05cc8c284a702a20f5401381f3235d00e62d4820c806f40d40f882a2805f00a40fe82a2805300dc831401d884a087a001c5df02ba01140258055003a004c001801b1ee2323c2c8802f00724092001c0570005007600e80030096103c02b805502ba40b42d99054803b000c025840f00ae015400e815d005217542e980590c76413c2d9902a8053000c014917b00e20092014c0470216053408c80030096103c02b801d062a1a740fb86a300be17f430b947d019608541a590770052136c291817100da09d40674029808a177c28c84d102ee05ec014804d1ee2323c2c8808880bf012c00183e70216053408c85df003a4d6c02f84d10049017ea4a93f71835016682685b32051015e03985dd184d01560228df280970074022847b006f0a6c830401d808a00dc001815d0bbe0c54187925d28a63dc46478591003a41bc71c902d045a00bc01cc5bd00ae01a49d340378bbe036c019c15700250076351869d00060c3c92e80450bbe007401b8f9d045a0a6c5e68e371c6a385c224810b042600b46f084d1212900b62618254803b0c3c18a8157176e0434073816d0039000e00180450bbe010c18b8011006600b418a826d0d46514c0b88f71191e031c13d402d808a177c02180a3026a055c001926f02e600b49978f7100660574136806f00f24d1c2e982a5186a37ca019c00324de05cc25e80450bbe028c021815d04360c54a298f710b22017c14a87c10fe200cc64781d90a12050a019d3a70b76417a001c0450bbe010c001801b862a514a001c0210262177c0228f7100be000c64781fb1c56130425f8de1231a38da001cf71004201142ef80a3008604d40ae8061042a006c715802f00fa1d14383805500063a4c0258ed68037008402f8591026201142ef80a302ba13040198de1003601f401c81711b99006e2dd801a806700bc02c803300f901860108f71008a177c051813502ae057406480e11b5e30d4749405f808a177c051813502ae0574717905703f600bc02c80550e0a469403e82150192038474a401d803a05dc3628249026a017c009401d829a04d40098061003a01ec0328285039101ee038815a80c304d403880130b82017ea378159012d00ee70582030986398482181ed203d009601d804502ee017c030828d01260094098807b0d3e085c578407b9a22202c0c14025808a0c3c03d802504e5017e02f809b03ee0114187813102361a9c08e81448237344492e8f7315e2060c0fd869d1c09026e118804502ee046c1878315262e0b64a2988a126f61a040d8914d0ae245e4098928d0542001415d84c30325017e022830f062a05dc02f817300f609cc92e8d11038201341a5812f091e1ba42d08ece80bf0114187831502ee04c401086c500be055c04d811d034a344416c932f0d5245f402141a5a3f64974578411d882a047204dc69d15e245ec8bc856d1142033202fc14500be0e9468a4061808a0c540bb814904761a9c352807b0ffe086c0d286c4807700ec022814d0462004403081771fc23d040988315098608bc362917d000900ee18b823d026200ec0868238807708f40988173007608f4098804502ee05cc18b807b0b420c540a4848f090e07a404d812e849305cc11485a0847b0c5c1878d83299508e60bf836d071a43ec5564233826208be7f08fc709823d02115c25f2141089607e81288423103c03a41a7834e09aa105cd051fc1011e19680468183004c0608134806b00d409841ff8af2141411741f981fa07e4353819c83f305240e9c045012906fe113824881e3382c078822d040505ae1d3816a8357074c778418b846604a2090ca7d02424a0a073c0e7004105ae0ff8e088297) (ReplayFast.packedGroup 6 0x5cc289815f247a49cc2d7841700ce00243ee824a8037006c0b9813112aa006c0b98131021608ba00fc173051d00760b98718803705cc0aa82ff02e604c4002801d097e006c7e4401d82e604c47de801b8216082a00bc1690225004e87d8b8f002204c40e38b5b029a05a46b9873522120c540c885ec80171a740028f3509863f22004c009002e2ecc761400982d2005c170800b002604d40b381b3012604c41d1800906120c4c14981391e69002600982e102ce013c0c2801b001232bc156802b0555006e09386e91d85005e00d830f008a0c54005801302d204d492e94531a22005a00dc18900320114187813524ba0c5400994530746002c0908017029a3bda00cc1dd0001005e0988317299601ac8d1400b84920512004c2ed00560bf2000c1d3000200240d34001803e002404a8149003e006c000808b061a0062000c0090036007400f80950262005c000880b212a0fb423d83ef0f5a15b422b800b07aa26dc18c85990341005e4058027048e005a013c2e12352099c70540018262025484a83ed08f60fbc2b6800b07aa017400080290216099c0af8cab01bd007e00d801d026208141f6847b0af2005c11e401d8012007400d8beb0355007691e801b80120a7c34e801d00360c3c18a925d0232017404581d302e611ec0a3844f0292115c2248237004e05dc0f4812e80370a7c00e869d03a6002400f814908f6461408c805d0116074c0b9801b08ae1124014802d004f01c43df8026805b05cc26d81df00c6057a014c0c5131603ac4b8402782e601c426882130666309405b86a0803f05cc0ff801708f500760b982250012074c06040098d3e1a9c0048045004e533410b801f0039009e34f86a7043204c4578869f0d4e002410c8045061e1a940b881b90afe527c11d40098d4e1a7c04a8009004e03a409894cd05f6020c0a540278d3e1a9c00482010b7e09dc23d8017012a1a94004800126260744a4f804f004e020c062898f0c463ca4863849f21a9009e72d8e6b1cd2376424f81d4803b083c0b9811703ad00660aa8000802b000420b81448003074c0008279032a005485890b7045a395200ad4cd02e6073409180fd01ad000602e8f41003a02b40008d891cb6430c13090a10032433423d844908aa115c8c280151d4240f40fa819f0e9646940db90191dfe06b41268bea8033396c13090a11b12009a000c01d00020064198822d04b6429200cc019015a009e02e821c80332fc41168d928003009c00e80ad1e8200a4261813102e6137426d9243091a06b413280d1002a000488d800b230a1efc00c83c11cc5006611690211d4a41142cb8223059d000601484c3015a000400c40299cda08b48694019805208b47358e151bb200640dd4029a1a240847528f27044606ea000cf8b00024614014822d208a095486840299cd600b47134027803a02b402e8f41017648fc027802702c60cc45f8821d0d51009e056805d1b12396c86590c304c2021c8508be9002a18ec86381db08f64a7c81e81bd097a0954866401d804e0f640e88029006a04c400e869f219900d62d18173013100a601383d91e8213040148130804f009c01481310d3e08aa019c317024900a634f84dc804f009c00591a0804f007ca4f802704e208ca013d2a5293e112402e930b299a310c126401f88f6074407e819d2999007626384bf1ecd003e007803f027d006e0bc84570342063c1b180df0599005e00f80170036055c01b8134803700cc004801f0d3e006c00b8085006a031401d8029003a005c00f80330d3e006c0138009010a00d4062829d0076070c01c403b826204ec3118e4a806b021400f8017006a021400f80330d3e005c014829d003a005c00f80330d3e070c013803983f2168c0d685e90ba2072c1558209055900a607e81a308aa07e200ec029003900ce00f8085051a37f2014c1c300ea52b43a3402781ca03f4154801b024a021c00f808b1cb604941338130803f006c00f94511f0e009c0988125026e3cd200fc1730036007a013c1570129007e0ee80948037005c00f802902ae006c21180270ccd006e00d801e8053007c00b80291ffe006c02185a5253a17a407c8243008500a600f801b003e005c0148033008a010c2d2929d0bd2090c13a4033802e0024022804280530c5c1558187008a01da00fc045005209dc0148157002e08ec0ab869f0066137409885a30bd217443538253003e12fc115403382ae03f4353830f0d4a05c40ce81b90afe527a014c0170052011409a8457008500a600b8045026a055c0218455006600a409a8157051a0c5c1558263008611547f3828d02ba37f49468fc10d3a081c13f403380860c5c04880a2805304d40ab804308aa005418b8e0b02d6096c12b8e0d1b622fcc11180a3055a34ac1b0813b062e04d40ab8e0b02d6096c12b8e0d17e6028c156834b00762f14021844902ba03f40988173049a186422381bb027a013c0bd4017802e01342538033009600a40ab8038809b005c0198157044e05d2025c4110ca205d2019c017009600a4019804d00a100e601c83a280a30ab40ee81b323b501360728016809700dc00b40398366077201bc15704ed00ce00b80370066173c3428038806700cc03380450fb900ce01b8033002d00ee06e89370bde07b467e4037894e00a400b841101fa055c05f80b90786114401b91791a21)) (q (ReplayFast.packedGroup 5 0xc5c045822106260054000823f05c20c3408085f1002e3fec0a2814326b21084284861701664b5c07f81d91d463a440f78e8c802f00540058009062e0c4c0458221000208fc170812b26b2185c07f831c8017002406a8001002218dc18b808b04420c4c00a812b047e0b84186800b26c6008c00b81e306e202c46d68e7702ca39ba00bcdc91dfa0594754400b801200040088637062e022c1108313002a04ac11f82e1003e078c1b880b1003a3fec005801704e5007e7598efd02c23aa200ece711cee058473740178012000418b808b04420c4c00a812b047e0b8420b815e802b0024000808b046a005492182710d32103c0d840158012121c045823502de0c4c0008221062e030c609825d0d320842004c1730262002418b817303c20024019813701163d02004c169002e05cc00480210c6e035400a81e31d95005600b801502d20ddc0cd90fd0efa46c200ac1690c6e035400a401782e600240108169002e00741b68a49003e2b8414b80af004e038a00fc01d06da05a400b837316c6145c28a912702d205cc00480211492141c28880250f3e04cc0be8735032d00760048169002e007c00e802b00520c1c5b1402b82e60024010816903361cd439485070a2205f4240402982e604c40a082dd001205a40cd87370df21cd48848729126231dc02d8485030247bc6299419223a321408280fb015617fc301864b0061009e09980250011007e9fc801d82e600240108169002e006e6c18a48802f0dec427800906f606640998024802b0dbc765400b82ce0b82004c1730a0e144400d800b003a0004004807102a604b4909917b051212d4a1b856d0aee103c14140098036002c00e8015002e00a40008bb7001100560b985070a2216bc00f84b10d46005200ec00b003605cc2838511299a1044153400b8036005c0b9800b2586191c02080268017002c00e801b0366005c0b9813102d200045df8027288e0b4c8bd92bb0bca0e6468881d5026e110a00ec01b002e05cc050811f0222054c961801d0053042c08a401d86c606840b9801b014204440a981450d4e002445280bc8017006c00b817300160074095802902be48f420b86a3028900a6005801b02e601c4014401d8016005c283802b011e0634016815f00021a8c0da801c805b006c033800f011900ae005801b02e6164c014d17b0af215b4338400b803605cc09880290056164c909917b22fa0fbc2f286a90216002a015c01b002e05cc2838511011e040c0c683270056057c07a923d24e6105c03380bd001100ae00d81730eda425400e81571d8500a600d801702e604ac013876d00e20fd484a917b0bca1aa40858ec2804f) (ReplayFast.packedGroup 4 0x3001e0024005801105c2001c084812908f6105c207841502860004351869d000a004c1f385a1091e043c0064013826203bc15d8ddb1e6e3cf479880f700fe02042c2400f8012000c003810902861a7413682da800f002c003800f21bd001e005801105c20004003800d8c2e0bb41568240800f00340058011021205e41b2803d00a603b4087800900de02a40a18049002a0004353869d0086004c0a781c30ea2033400386fd02fd004e0048155177e0bdc178859309520292006c071001a014c076810e801b002403881090252004423d840f0286002c00a86a3001a004c9098719031d004e004800b02f204240d884d10fde007a006c00900e20424094847b082a01240058179002a0004006864714fa2fd400b83e509a2148c00e802f004209ba008c0090031000e87d8003002200240008d832292006400940038002006c00880010092079c0a681c701fa11ec06c8fe7000e000c155839d01a5004600490fb0032031400080111b0629248a48b8e8023053400881c70cad00862fa8630803f04243f4401d82121e8a007c0a7001d005e08481ea802b011c654400b862e113a000c00901160c3418b8001047e0b8432b8009062e022c1108313002a04ac78d80090016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28552 : (runProg 6 (evenMask 217) (s28552,get4 s28552 0) p28552).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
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
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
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
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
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
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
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
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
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
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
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
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h15 h16 h39 h56 h62 h64 h72 h79 h80 h84 h92 h103 h108 h120 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u39 (R u15 (R u8 Z309 8) 15) 39)
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u56 (R u39 (R u8 Z2040 8) 39) 56)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s28552 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3843,Z7495,(R u1 Z3 1)⟩,⟨(R u29 Z1044 29),(R Z5081 u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1827,Z6056,Z1827,Z1827⟩,⟨(R u62 Z2742 62),(R (R Z6789 u16 16) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u8 Z158 8),Z4156,(R (R Z7741 u40 40) u108 108),(R u8 Z158 8)⟩,⟨(R u56 Z1205 56),(R Z5341 u84 84),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z6266 u108 108),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u124 Z3026 124),(R (R (R Z6939 u16 16) u80 80) u108 108),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z475,Z4470,Z475,Z475⟩,⟨Z1406,Z5515,Z1406,Z1406⟩,⟨(R u45 Z2299 45),Z6432,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3341,(R Z7158 u7 7),Z3341,Z3341⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z4914,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u93 Z1583 93),Z5710,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2516 113),(R Z6636 u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3616,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3878,(R Z7556 u64 64),(R u65 Z30 65)⟩,⟨Z1111,Z5109,Z1111,Z1111⟩,⟨Z1863,(R (R (R Z6112 u7 7) u16 16) u80 80),Z1863,Z1863⟩,⟨(R u56 (R u39 Z2793 39) 56),Z6813,(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4272 u84 84),(R (R Z7781 u64 64) u108 108),(R u65 Z232 65)⟩,⟨Z1229,(R Z5372 u84 84),Z1229,Z1229⟩,⟨Z2156,(R (R Z6312 u16 16) u80 80),Z2156,Z2156⟩,⟨(R u124 Z3089 124),(R (R Z7021 u64 64) u108 108),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z503,Z4527,Z503,Z503⟩,⟨(R u29 Z1477 29),Z5554,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2326 109),Z6476,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3430,(R Z7273 u108 108),Z3430,Z3430⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4957,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1656 u80 80),Z5768,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2550 113),Z6694,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3672,(R (R Z7429 u16 16) u80 80),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4074,Z7620,(R u65 Z63 65)⟩,⟨Z1142,Z5139,Z1142,Z1142⟩,⟨Z1943,(R Z6164 u7 7),Z1943,Z1943⟩,⟨(R u56 Z2853 56),Z6846,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z293,Z4334,(R Z7818 u108 108),Z293⟩,⟨Z1317,Z5433,Z1317,Z1317⟩,⟨Z2198,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2198,Z2198⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z7073 u7 7) u16 16) u80 80),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u15 Z531 15),Z4572,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u93 Z1498 93),Z5608,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2360 109),Z6552,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3489,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3489,Z3489⟩⟩,⟨⟨(R Z930 u84 84),Z4986,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1749,(R (R Z5970 u16 16) u80 80),Z1749,Z1749⟩,⟨(R u49 Z2587 49),(R Z6739 u7 7),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3730,(R (R Z7455 u16 16) u80 80),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4119,(R (R Z7660 u40 40) u108 108),(R u65 Z115 65)⟩,⟨Z1180,Z5182,Z1180,Z1180⟩,⟨Z1971,Z6210,Z1971,Z1971⟩,⟨(R u62 Z2964 62),Z6872,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R (R u8 (R Z376 u7 7) 8) u40 40),Z4403,(R (R u8 (R Z376 u7 7) 8) u40 40),(R (R u8 (R Z376 u7 7) 8) u40 40)⟩,⟨Z1375,Z5463,Z1375,Z1375⟩,⟨Z2241,Z6392,Z2241,Z2241⟩,⟨(R (R Z3314 u120 120) u126 126),(R (R Z7117 u7 7) u64 64),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨Z569,Z4671,Z569,Z569⟩,⟨(R u93 Z1531 93),Z5658,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6592,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3538,(R (R Z7370 u40 40) u108 108),Z3538,Z3538⟩⟩,⟨⟨(R Z983 u84 84),Z5015,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u39 Z1784 39),Z6008,(R u39 Z1784 39),(R u39 Z1784 39)⟩,⟨(R u56 Z2647 56),Z6767,(R u56 Z2647 56),(R u56 Z2647 56)⟩,⟨Z3765,(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3852,Z7507,(R u1 Z18 1)⟩,⟨(R u93 Z1070 93),Z5090,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1834,(R Z6076 u108 108),Z1834,Z1834⟩,⟨(R u56 Z2750 56),Z6797,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z165,Z4171,(R Z7749 u108 108),Z165⟩,⟨(R u56 Z1210 56),(R Z5347 u84 84),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u109 Z2115 109),Z6280,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3031 124),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z481,Z4486,Z481,Z481⟩,⟨(R u124 (R u92 Z1443 92) 124),Z5522,(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨(R u109 Z2314 109),(R Z6446 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3359,(R Z7187 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z715,(R Z4939 u84 84),Z715,Z715⟩,⟨(R Z1604 u79 79),Z5718,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2521 113),(R (R Z6650 u64 64) u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3620,(R (R (R Z7415 u16 16) u40 40) u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z35,Z3882,Z7573,Z35⟩,⟨Z1122,Z5118,Z1122,Z1122⟩,⟨(R Z1869 u108 108),(R Z6130 u7 7),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u39 Z2801 39),Z6819,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z247,(R Z4286 u84 84),Z7794,Z247⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z5381 u84 84),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2171,(R (R (R Z6320 u16 16) u40 40) u80 80),Z2171,Z2171⟩,⟨(R u124 (R Z3099 u108 108) 124),(R Z7049 u7 7),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z507,Z4533,Z507,Z507⟩,⟨(R u93 Z1486 93),Z5572,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2331 45),Z6488,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3452,(R Z7289 u64 64),Z3452,Z3452⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4965,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5797,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2554 113),(R Z6710 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3680,(R (R (R Z7433 u16 16) u64 64) u80 80),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4080,(R Z7645 u108 108),(R u65 Z67 65)⟩,⟨Z1146,Z5147,Z1146,Z1146⟩,⟨Z1951,(R (R Z6174 u16 16) u80 80),Z1951,Z1951⟩,⟨(R (R u56 (R Z2866 u40 40) 56) u64 64),Z6850,(R (R u56 (R Z2866 u40 40) 56) u64 64),(R (R u56 (R Z2866 u40 40) 56) u64 64)⟩⟩,⟨⟨(R Z297 u72 72),Z4349,(R Z7830 u108 108),(R Z297 u72 72)⟩,⟨(R u92 Z1335 92),Z5438,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R Z2210 u47 47),Z6354,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3244,(R (R (R Z7077 u7 7) u16 16) u80 80),Z3244,Z3244⟩⟩,⟨⟨Z547,Z4596,Z547,Z547⟩,⟨(R u29 Z1502 29),Z5618,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2411 109),Z6564,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3498,Z7314,Z3498,Z3498⟩⟩,⟨⟨Z936,Z4993,Z936,Z936⟩,⟨Z1754,Z5978,Z1754,Z1754⟩,⟨(R u49 Z2591 49),(R Z6744 u7 7),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3737,(R (R (R (R Z7461 u16 16) u40 40) u80 80) u108 108),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4130,(R (R Z7666 u40 40) u64 64),(R u65 Z125 65)⟩,⟨Z1184,(R Z5317 u84 84),Z1184,Z1184⟩,⟨Z1975,Z6224,Z1975,Z1975⟩,⟨(R u124 Z2976 124),(R Z6880 u64 64),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4428,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1382 u28 28),Z5468,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2247,Z6404,Z2247,Z2247⟩,⟨Z3320,(R Z7131 u7 7),Z3320,Z3320⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4691,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u29 Z1554 29),Z5667,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2496 49),(R (R Z6604 u40 40) u108 108),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3566,Z7383,Z3566,Z3566⟩⟩,⟨⟨Z988,Z5024,Z988,Z988⟩,⟨Z1801,Z6018,Z1801,Z1801⟩,⟨(R (R Z2677 u84 84) u120 120),Z6773,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,⟨Z3774,(R (R Z7479 u16 16) u80 80),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,Z7537,(R u65 Z22 65)⟩,⟨(R u93 Z1083 93),Z5095,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1847,Z6086,Z1847,Z1847⟩,⟨(R (R Z2781 u120 120) u126 126),Z6803,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z4188,Z7754,(R (R Z190 u72 72) u84 84)⟩,⟨(R u56 Z1214 56),(R Z5354 u84 84),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2133,Z6288,Z2133,Z2133⟩,⟨(R u124 Z3035 124),Z6966,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z491,Z4495,Z491,Z491⟩,⟨(R u92 Z1451 92),Z5533,(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨(R u109 Z2318 109),Z6460,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3395,(R (R (R Z7195 u16 16) u80 80) u108 108),Z3395,Z3395⟩⟩,⟨⟨(R Z721 u80 80),(R Z4946 u84 84),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5732,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2526 49),Z6668,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3639,(R (R Z7419 u16 16) u80 80),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3886,(R Z7598 u108 108),(R u1 Z39 1)⟩,⟨Z1133,Z5126,Z1133,Z1133⟩,⟨(R u45 (R u39 Z1885 39) 45),(R (R Z6142 u7 7) u108 108),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6823,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u8 Z262 8),(R Z4294 u84 84),(R (R (R Z7802 u40 40) u64 64) u108 108),(R u8 Z262 8)⟩,⟨(R u29 Z1255 29),(R Z5402 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2183 u108 108),(R (R Z6328 u16 16) u80 80),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u62 Z3175 62),(R (R Z7061 u7 7) u108 108),(R u62 Z3175 62),(R u62 Z3175 62)⟩⟩,⟨⟨Z511,Z4549,Z511,Z511⟩,⟨(R u93 Z1490 93),Z5589,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6536,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3458,(R (R Z7297 u16 16) u80 80),Z3458,Z3458⟩⟩,⟨⟨Z883,Z4970,Z883,Z883⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5810,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2558 113),Z6725,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3710,(R (R Z7447 u16 16) u80 80),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4087,Z7649,(R u65 Z71 65)⟩,⟨(R Z1169 u7 7),Z5152,(R Z1169 u7 7),(R Z1169 u7 7)⟩,⟨Z1957,Z6182,Z1957,Z1957⟩,⟨(R u113 Z2927 113),(R Z6857 u40 40),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z4366,(R Z7841 u64 64),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R u92 Z1346 92),Z5448,(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨Z2230,Z6366,Z2230,Z2230⟩,⟨Z3259,(R Z7083 u7 7),Z3259,Z3259⟩⟩,⟨⟨(R Z559 u79 79),Z4618,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u29 Z1506 29),Z5633,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u47 47),(R Z6574 u108 108),(R (R (R Z2457 u16 16) u40 40) u47 47),(R (R (R Z2457 u16 16) u40 40) u47 47)⟩,⟨Z3512,Z7329,Z3512,Z3512⟩⟩,⟨⟨Z944,Z5001,Z944,Z944⟩,⟨Z1760,Z5990,Z1760,Z1760⟩,⟨(R u113 Z2605 113),(R Z6756 u40 40),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3756,(R (R (R Z7465 u16 16) u40 40) u80 80),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4142,Z7673,(R u65 Z129 65)⟩,⟨Z1195,(R Z5326 u84 84),Z1195,Z1195⟩,⟨(R (R (R u39 (R Z1999 u7 7) 39) u40 40) u47 47),Z6238,(R (R (R u39 (R Z1999 u7 7) 39) u40 40) u47 47),(R (R (R u39 (R Z1999 u7 7) 39) u40 40) u47 47)⟩,⟨(R Z2997 u126 126),(R Z6885 u7 7),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u65 Z441 65),Z4444,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u92 Z1389 92),Z5476,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2255,Z6416,Z2255,Z2255⟩,⟨Z3326,(R (R (R Z7145 u7 7) u40 40) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u92 Z594 92),(R Z4905 u84 84),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u29 Z1564 29),Z5675,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2508 113),(R Z6612 u40 40),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3589,(R (R Z7399 u16 16) u80 80),Z3589,Z3589⟩⟩,⟨⟨Z995,Z5041,Z995,Z995⟩,⟨(R Z1814 u103 103),(R Z6026 u64 64),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2708 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3799,(R (R Z7484 u16 16) u80 80),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3874,(R (R Z7551 u64 64) u108 108),(R u65 Z26 65)⟩,⟨Z1105,Z5103,Z1105,Z1105⟩,⟨Z1854,(R Z6102 u7 7),Z1854,Z1854⟩,⟨(R Z2785 u126 126),Z6809,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4260 u84 84),(R (R Z7769 u40 40) u108 108),(R u1 Z200 1)⟩,⟨(R u8 Z1218 8),(R Z5364 u84 84),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2146,(R (R Z6300 u16 16) u80 80),Z2146,Z2146⟩,⟨(R u124 (R u92 Z3082 92) 124),Z6992,(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩,⟨⟨Z498,Z4518,Z498,Z498⟩,⟨(R u92 (R Z1460 u84 84) 92),Z5541,(R u92 (R Z1460 u84 84) 92),(R u92 (R Z1460 u84 84) 92)⟩,⟨(R u109 Z2322 109),(R Z6468 u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3413,(R (R Z7200 u16 16) u80 80),Z3413,Z3413⟩⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),Z4953,(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨(R u92 Z1637 92),Z5742,(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R u49 Z2530 49),Z6676,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3647,(R (R Z7425 u16 16) u80 80),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4058 u84 84),(R Z7613 u108 108),(R u1 Z43 1)⟩,⟨Z1137,Z5132,Z1137,Z1137⟩,⟨(R Z1920 u103 103),(R Z6154 u7 7),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z6828 u64 64),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z283,Z4318,(R Z7808 u40 40),Z283⟩,⟨(R u93 Z1293 93),Z5424,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2187,(R (R Z6336 u16 16) u80 80),Z2187,Z2187⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R (R Z7068 u7 7) u16 16) u80 80),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z522,Z4556,Z522,Z522⟩,⟨(R u93 Z1494 93),Z5601,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z6544 u108 108),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3464,(R (R Z7301 u16 16) u80 80),Z3464,Z3464⟩⟩,⟨⟨Z907,Z4978,Z907,Z907⟩,⟨Z1734,(R Z5958 u7 7),Z1734,Z1734⟩,⟨(R u49 Z2577 49),(R (R (R Z6733 u7 7) u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3724,(R (R Z7451 u16 16) u80 80),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4102,Z7654,(R u1 Z92 1)⟩,⟨(R Z1173 u7 7),Z5164,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨Z1966,Z6198,Z1966,Z1966⟩,⟨Z2942,(R Z6864 u108 108),Z2942,Z2942⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4394,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1353,Z5455,Z1353,Z1353⟩,⟨(R Z2237 u108 108),Z6378,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 Z3296 124),(R (R Z7111 u7 7) u108 108),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R Z563 u79 79),Z4654,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5653,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2469,Z6582,Z2469,Z2469⟩,⟨Z3528,Z7357,Z3528,Z3528⟩⟩,⟨⟨Z959,Z5006,Z959,Z959⟩,⟨Z1765,(R Z6000 u40 40),Z1765,Z1765⟩,⟨(R u113 Z2615 113),(R Z6763 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3761,(R (R (R Z7469 u16 16) u80 80) u108 108),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z4151,(R Z7687 u64 64),(R u8 Z146 8)⟩,⟨Z1199,(R Z5330 u84 84),Z1199,Z1199⟩,⟨(R (R Z2078 u72 72) u103 103),Z6248,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R Z3020 u60 60),Z6920,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z465,Z4452,Z465,Z465⟩,⟨(R u92 Z1393 92),Z5498,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R Z2265 u60 60),(R Z6424 u108 108),(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3333,(R (R Z7152 u7 7) u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4909,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1568 29),Z5693,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2512 113),(R Z6624 u40 40),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3596,(R (R Z7405 u16 16) u80 80),Z3596,Z3596⟩⟩,⟨⟨Z1002,(R Z5073 u84 84),Z1002,Z1002⟩,⟨Z1820,(R (R Z6042 u16 16) u80 80),Z1820,Z1820⟩,⟨(R u113 Z2726 113),(R (R (R Z6785 u16 16) u40 40) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3827,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3827,Z3827⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3847,Z7496,(R u1 Z9 1)⟩,⟨(R u29 Z1056 29),(R Z5083 u84 84),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1828,Z6062,Z1828,Z1828⟩,⟨(R u62 (R u56 Z2745 56) 62),(R (R Z6791 u16 16) u80 80),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨(R u8 Z159 8),Z4162,(R Z7742 u40 40),(R u8 Z159 8)⟩,⟨(R u8 Z1207 8),(R Z5342 u84 84),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2083,(R Z6268 u108 108),Z2083,Z2083⟩,⟨(R u124 Z3028 124),(R (R Z6941 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z476,Z4472,Z476,Z476⟩,⟨Z1412,Z5516,Z1412,Z1412⟩,⟨(R u45 Z2306 45),Z6434,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3351,(R (R Z7169 u7 7) u64 64),Z3351,Z3351⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z4915,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u93 Z1590 93),Z5711,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2517 113),(R Z6638 u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3617,(R (R Z7411 u16 16) u80 80),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3879,Z7568,(R u65 Z31 65)⟩,⟨Z1114,Z5114,Z1114,Z1114⟩,⟨(R Z1865 u108 108),(R Z6114 u7 7),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u56 (R u39 Z2795 39) 56),Z6815,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4274 u84 84),Z7785,(R u65 Z233 65)⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z5375 u84 84),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2157,(R (R Z6314 u16 16) u80 80),Z2157,Z2157⟩,⟨(R u124 (R u92 Z3091 92) 124),Z7022,(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩⟩,⟨⟨Z504,Z4528,Z504,Z504⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5558,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 Z2328 109),Z6478,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3433,(R (R Z7277 u64 64) u108 108),Z3433,Z3433⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4959,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1659,Z5773,Z1659,Z1659⟩,⟨(R u113 Z2551 113),Z6696,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3675,(R (R Z7430 u16 16) u80 80),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4077,Z7621,(R u65 Z64 65)⟩,⟨Z1143,Z5141,Z1143,Z1143⟩,⟨(R Z1945 u40 40),(R (R Z6166 u7 7) u64 64),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u56 (R Z2863 u40 40) 56),(R Z6847 u64 64),(R u56 (R Z2863 u40 40) 56),(R u56 (R Z2863 u40 40) 56)⟩⟩,⟨⟨(R Z294 u72 72),Z4336,(R (R Z7822 u64 64) u108 108),(R Z294 u72 72)⟩,⟨Z1327,Z5434,Z1327,Z1327⟩,⟨Z2199,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2199,Z2199⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R (R Z7074 u7 7) u16 16) u40 40) u80 80),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z532,Z4587,Z532,Z532⟩,⟨(R u93 Z1499 93),Z5610,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2362 109),Z6554,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3493,Z7307,Z3493,Z3493⟩⟩,⟨⟨(R Z931 u84 84),Z4990,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1750,(R (R Z5972 u16 16) u80 80),Z1750,Z1750⟩,⟨(R u49 Z2588 49),(R (R Z6740 u7 7) u40 40),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3732,(R (R Z7456 u16 16) u80 80),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4120,(R Z7661 u40 40),(R u65 Z116 65)⟩,⟨Z1181,Z5186,Z1181,Z1181⟩,⟨Z1972,Z6216,Z1972,Z1972⟩,⟨(R u62 Z2965 62),(R Z6873 u64 64),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R (R (R u8 (R Z377 u7 7) 8) u16 16) u40 40),Z4418,(R (R (R u8 (R Z377 u7 7) 8) u16 16) u40 40),(R (R (R u8 (R Z377 u7 7) 8) u16 16) u40 40)⟩,⟨Z1377,Z5464,Z1377,Z1377⟩,⟨Z2243,Z6396,Z2243,Z2243⟩,⟨Z3317,(R Z7128 u7 7),Z3317,Z3317⟩⟩,⟨⟨Z574,Z4672,Z574,Z574⟩,⟨(R u93 Z1532 93),Z5662,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2485 u80 80),Z6596,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3540,(R Z7378 u108 108),Z3540,Z3540⟩⟩,⟨⟨(R Z984 u84 84),Z5016,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1789,Z6010,Z1789,Z1789⟩,⟨(R Z2652 u60 60),Z6769,(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3767,(R (R Z7475 u16 16) u80 80),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,Z7526,(R u65 Z19 65)⟩,⟨(R u93 Z1076 93),Z5091,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1838,Z6078,Z1838,Z1838⟩,⟨(R u62 Z2754 62),(R Z6799 u108 108),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z182,Z4172,(R Z7750 u108 108),Z182⟩,⟨(R u56 (R u8 Z1211 8) 56),(R Z5351 u84 84),(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨(R u109 Z2116 109),Z6282,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3032 124),Z6947,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z483,Z4488,Z483,Z483⟩,⟨(R u92 Z1445 92),Z5523,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u109 Z2315 109),Z6454,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3366,(R (R Z7190 u16 16) u80 80),Z3366,Z3366⟩⟩,⟨⟨(R Z718 u80 80),(R Z4941 u84 84),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1606,Z5719,Z1606,Z1606⟩,⟨(R u49 Z2523 49),Z6654,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3632,(R (R (R Z7416 u16 16) u80 80) u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3883,Z7574,(R u1 Z36 1)⟩,⟨Z1124,Z5120,Z1124,Z1124⟩,⟨(R Z1870 u108 108),(R Z6134 u7 7),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u39 Z2807 39),Z6820,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u8 Z249 8),(R Z4288 u84 84),(R Z7796 u64 64),(R u8 Z249 8)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),(R Z5385 u84 84),(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨Z2179,(R (R (R Z6322 u16 16) u80 80) u108 108),Z2179,Z2179⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R (R Z7053 u7 7) u16 16) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z508,Z4534,Z508,Z508⟩,⟨(R u93 Z1487 93),Z5576,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6490 u64 64),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3454,(R (R Z7293 u16 16) u80 80),Z3454,Z3454⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4966,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5801,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2555 113),(R Z6712 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3682,(R (R Z7444 u16 16) u80 80),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4082,Z7646,(R u65 Z68 65)⟩,⟨Z1147,Z5148,Z1147,Z1147⟩,⟨Z1953,(R (R Z6176 u16 16) u80 80),Z1953,Z1953⟩,⟨(R u49 Z2895 49),Z6852,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z298,Z4350,(R (R Z7831 u64 64) u108 108),Z298⟩,⟨(R u92 Z1336 92),Z5442,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R Z2211 u47 47),Z6356,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3245,(R (R (R Z7078 u7 7) u16 16) u80 80),Z3245,Z3245⟩⟩,⟨⟨Z548,Z4602,Z548,Z548⟩,⟨(R u29 Z1503 29),Z5619,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2420 109),(R Z6568 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3500,Z7318,Z3500,Z3500⟩⟩,⟨⟨Z941,Z4995,Z941,Z941⟩,⟨Z1755,Z5980,Z1755,Z1755⟩,⟨(R u113 Z2602 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3738,(R (R (R Z7462 u16 16) u40 40) u80 80),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4132,(R Z7667 u108 108),(R u65 Z126 65)⟩,⟨Z1191,(R Z5318 u84 84),Z1191,Z1191⟩,⟨Z1976,(R Z6232 u64 64),Z1976,Z1976⟩,⟨(R u124 Z2986 124),(R Z6882 u64 64),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u1 Z421 1),Z4431,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R Z1383 u28 28),Z5472,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2249,Z6410,Z2249,Z2249⟩,⟨Z3321,(R (R Z7137 u7 7) u40 40),Z3321,Z3321⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4692,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u29 Z1555 29),Z5671,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2505 49),(R Z6606 u40 40),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3569,Z7386,Z3569,Z3569⟩⟩,⟨⟨Z990,Z5028,Z990,Z990⟩,⟨Z1811,Z6020,Z1811,Z1811⟩,⟨Z2681,Z6774,Z2681,Z2681⟩,⟨Z3793,(R (R Z7481 u16 16) u80 80),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R Z7546 u108 108),(R u65 Z23 65)⟩,⟨Z1091,Z5096,Z1091,Z1091⟩,⟨Z1848,Z6088,Z1848,Z1848⟩,⟨(R (R Z2782 u120 120) u126 126),Z6804,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4254 u84 84),(R Z7758 u64 64),(R Z191 u84 84)⟩,⟨(R u8 Z1215 8),(R Z5358 u84 84),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2136,(R (R Z6294 u16 16) u80 80),Z2136,Z2136⟩,⟨Z3044,Z6973,Z3044,Z3044⟩⟩,⟨⟨Z492,Z4510,Z492,Z492⟩,⟨(R u124 (R u92 Z1452 92) 124),Z5535,(R u124 (R u92 Z1452 92) 124),(R u124 (R u92 Z1452 92) 124)⟩,⟨(R u109 Z2319 109),(R Z6462 u40 40),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3397,(R (R Z7197 u16 16) u80 80),Z3397,Z3397⟩⟩,⟨⟨Z722,(R Z4947 u84 84),Z722,Z722⟩,⟨(R (R Z1630 u16 16) u64 64),Z5733,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2527 49),(R Z6670 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3641,(R (R Z7421 u16 16) u80 80),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3946,Z7599,(R u1 Z40 1)⟩,⟨Z1134,Z5127,Z1134,Z1134⟩,⟨(R u45 (R u39 Z1886 39) 45),(R (R Z6144 u7 7) u108 108),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R Z2835 u120 120),Z6824,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u8 Z263 8),(R Z4310 u84 84),(R Z7803 u40 40),(R u8 Z263 8)⟩,⟨(R u93 Z1281 93),(R Z5403 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2184 u108 108),(R (R Z6330 u16 16) u80 80),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z7064 u7 7),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z512,Z4550,Z512,Z512⟩,⟨(R u93 Z1491 93),Z5593,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2336 45),(R Z6538 u40 40),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3460,(R (R Z7298 u16 16) u80 80),Z3460,Z3460⟩⟩,⟨⟨Z894,Z4972,Z894,Z894⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5846,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2574,(R Z6730 u64 64),Z2574,Z2574⟩,⟨Z3718,(R (R Z7448 u16 16) u80 80),Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z88,Z4094,Z7650,Z88⟩,⟨Z1170,Z5156,Z1170,Z1170⟩,⟨Z1961,Z6186,Z1961,Z1961⟩,⟨(R u113 Z2933 113),(R Z6858 u40 40),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4370,(R Z7842 u64 64),(R (R Z349 u72 72) u103 103)⟩,⟨(R u92 Z1347 92),Z5449,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z2232,Z6368,Z2232,Z2232⟩,⟨Z3260,(R Z7095 u7 7),Z3260,Z3260⟩⟩,⟨⟨(R Z560 u79 79),Z4619,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5637,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z6576 u108 108),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3517,Z7333,Z3517,Z3517⟩⟩,⟨⟨Z953,Z5002,Z953,Z953⟩,⟨Z1761,Z5992,Z1761,Z1761⟩,⟨(R u113 Z2612 113),(R Z6757 u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3758,(R (R (R Z7466 u16 16) u40 40) u80 80),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4146,Z7678,(R u65 Z130 65)⟩,⟨Z1196,(R Z5327 u84 84),Z1196,Z1196⟩,⟨(R (R (R u39 (R Z2001 u7 7) 39) u40 40) u47 47),Z6240,(R (R (R u39 (R Z2001 u7 7) 39) u40 40) u47 47),(R (R (R u39 (R Z2001 u7 7) 39) u40 40) u47 47)⟩,⟨Z2999,(R (R (R Z6886 u7 7) u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z452 65),Z4446,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u92 Z1390 92),Z5480,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨Z2257,(R Z6418 u40 40),Z2257,Z2257⟩,⟨Z3327,(R (R Z7146 u7 7) u40 40),Z3327,Z3327⟩⟩,⟨⟨(R u92 Z599 92),Z4906,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5679,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2509 113),(R Z6614 u40 40),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3591,(R (R Z7402 u16 16) u80 80),Z3591,Z3591⟩⟩,⟨⟨Z996,Z5042,Z996,Z996⟩,⟨Z1815,(R Z6028 u64 64),Z1815,Z1815⟩,⟨(R u113 Z2713 113),(R (R Z6781 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3800,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3875,Z7552,(R u65 Z27 65)⟩,⟨Z1106,Z5104,Z1106,Z1106⟩,⟨Z1856,(R Z6106 u7 7),Z1856,Z1856⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z6810 u40 40),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R (R Z218 u7 7) u13 13),(R Z4262 u84 84),(R Z7770 u40 40),(R (R Z218 u7 7) u13 13)⟩,⟨(R u56 Z1219 56),(R Z5366 u84 84),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2150,(R (R Z6302 u16 16) u80 80),Z2150,Z2150⟩,⟨(R u124 Z3083 124),Z6995,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z500,Z4519,Z500,Z500⟩,⟨(R u29 Z1468 29),Z5550,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2323 109),Z6470,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3417,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3417,Z3417⟩⟩,⟨⟨(R (R (R u15 (R (R Z748 u7 7) u13 13) 15) u16 16) u47 47),Z4954,(R (R (R u15 (R (R Z748 u7 7) u13 13) 15) u16 16) u47 47),(R (R (R u15 (R (R Z748 u7 7) u13 13) 15) u16 16) u47 47)⟩,⟨(R u92 Z1643 92),Z5746,(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨(R u49 Z2531 49),Z6680,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3651,(R (R (R Z7426 u16 16) u40 40) u80 80),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4062,(R Z7616 u108 108),(R u1 Z44 1)⟩,⟨Z1138,Z5133,Z1138,Z1138⟩,⟨Z1924,(R Z6156 u7 7),Z1924,Z1924⟩,⟨(R u56 Z2841 56),(R Z6840 u40 40),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z290,Z4322,(R Z7809 u40 40),Z290⟩,⟨Z1304,Z5425,Z1304,Z1304⟩,⟨(R Z2188 u108 108),(R (R Z6340 u16 16) u80 80),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R (R Z7069 u7 7) u16 16) u80 80),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R u15 Z525 15),Z4561,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u93 Z1495 93),Z5602,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2356 109),Z6546,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3465,(R (R Z7303 u16 16) u80 80),Z3465,Z3465⟩⟩,⟨⟨Z908,Z4980,Z908,Z908⟩,⟨Z1735,Z5962,Z1735,Z1735⟩,⟨(R u49 Z2578 49),(R Z6735 u7 7),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3725,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4103,Z7655,(R u1 Z102 1)⟩,⟨Z1175,Z5173,Z1175,Z1175⟩,⟨Z1967,Z6200,Z1967,Z1967⟩,⟨Z2946,(R (R Z6868 u64 64) u108 108),Z2946,Z2946⟩⟩,⟨⟨(R u8 Z365 8),Z4396,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1358,Z5457,Z1358,Z1358⟩,⟨(R Z2238 u108 108),Z6380,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z3297 124),(R Z7112 u7 7),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R Z564 u79 79),Z4655,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1527 93),Z5654,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2475,Z6584,Z2475,Z2475⟩,⟨Z3530,Z7364,Z3530,Z3530⟩⟩,⟨⟨Z960,Z5007,Z960,Z960⟩,⟨(R u39 Z1770 39),(R Z6002 u108 108),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2616 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3762,(R (R (R Z7470 u16 16) u80 80) u108 108),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u8 Z147 8),Z4152,(R Z7733 u40 40),(R u8 Z147 8)⟩,⟨Z1200,(R Z5331 u84 84),Z1200,Z1200⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6254,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R Z3022 u60 60),(R (R Z6932 u16 16) u80 80),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z466,Z4466,Z466,Z466⟩,⟨(R u92 Z1394 92),Z5502,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R Z2266 u60 60),Z6426,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3335,(R (R Z7153 u7 7) u108 108),Z3335,Z3335⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4910,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5697,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2513 113),(R (R Z6626 u40 40) u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3613,(R (R Z7406 u16 16) u80 80),Z3613,Z3613⟩⟩,⟨⟨Z1005,(R Z5075 u84 84),Z1005,Z1005⟩,⟨Z1821,(R (R Z6044 u16 16) u80 80),Z1821,Z1821⟩,⟨Z2731,(R (R (R Z6786 u16 16) u80 80) u108 108),Z2731,Z2731⟩,⟨Z3828,Z7489,Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3848,Z7498,(R u1 Z10 1)⟩,⟨(R u29 Z1057 29),Z5088,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1832,Z6068,Z1832,Z1832⟩,⟨(R u62 (R u56 Z2748 56) 62),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨(R u8 Z160 8),Z4166,(R Z7743 u40 40),(R u8 Z160 8)⟩,⟨(R u56 Z1208 56),(R Z5343 u84 84),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u45 Z2084 45),Z6270,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3029 124),(R (R Z6942 u16 16) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z477,Z4475,Z477,Z477⟩,⟨(R u92 Z1440 92),Z5520,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),Z6440,(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61)⟩,⟨Z3352,(R (R Z7173 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨(R Z696 u13 13),Z4916,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u93 Z1592 93),Z5712,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2518 113),(R Z6640 u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3618,(R (R Z7413 u16 16) u80 80),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3880,(R Z7570 u40 40),(R u65 Z32 65)⟩,⟨Z1118,Z5116,Z1118,Z1118⟩,⟨(R Z1866 u108 108),(R Z6118 u7 7),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u56 Z2796 56),Z6816,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4275 u84 84),(R Z7786 u64 64),(R u65 Z239 65)⟩,⟨(R (R Z1249 u84 84) u120 120),(R Z5376 u84 84),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z2159,(R (R Z6316 u16 16) u80 80),Z2159,Z2159⟩,⟨(R u124 (R u92 Z3093 92) 124),(R Z7026 u64 64),(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩,⟨⟨Z505,Z4531,Z505,Z505⟩,⟨(R u93 Z1484 93),Z5566,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2329,Z6480,Z2329,Z2329⟩,⟨Z3434,Z7278,Z3434,Z3434⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4960,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5778,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2552 113),(R Z6700 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3677,(R (R Z7431 u16 16) u80 80),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4078,(R Z7622 u64 64),(R u65 Z65 65)⟩,⟨Z1144,Z5142,Z1144,Z1144⟩,⟨(R Z1946 u40 40),Z6170,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R (R u56 (R Z2864 u40 40) 56) u64 64),(R Z6848 u40 40),(R (R u56 (R Z2864 u40 40) 56) u64 64),(R (R u56 (R Z2864 u40 40) 56) u64 64)⟩⟩,⟨⟨(R Z295 u72 72),Z4342,(R (R Z7826 u64 64) u108 108),(R Z295 u72 72)⟩,⟨(R Z1328 u28 28),Z5436,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2204,Z6350,Z2204,Z2204⟩,⟨(R (R Z3237 u47 47) u61 61),(R (R (R (R Z7075 u7 7) u16 16) u80 80) u108 108),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨Z536,Z4588,Z536,Z536⟩,⟨Z1500,Z5612,Z1500,Z1500⟩,⟨(R u109 Z2364 109),Z6556,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3495,Z7311,Z3495,Z3495⟩⟩,⟨⟨(R Z932 u84 84),Z4991,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1751,Z5974,Z1751,Z1751⟩,⟨(R u49 Z2589 49),(R (R Z6741 u7 7) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3733,(R (R Z7459 u16 16) u80 80),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4126 u84 84),(R Z7662 u40 40),(R u65 Z117 65)⟩,⟨Z1182,(R Z5313 u84 84),Z1182,Z1182⟩,⟨Z1973,Z6218,Z1973,Z1973⟩,⟨(R Z2970 u60 60),Z6875,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R (R (R u8 (R Z378 u7 7) 8) u16 16) u40 40),Z4425,(R (R (R u8 (R Z378 u7 7) 8) u16 16) u40 40),(R (R (R u8 (R Z378 u7 7) 8) u16 16) u40 40)⟩,⟨Z1380,Z5466,Z1380,Z1380⟩,⟨Z2244,(R Z6398 u64 64),Z2244,Z2244⟩,⟨Z3318,(R (R Z7129 u7 7) u40 40),Z3318,Z3318⟩⟩,⟨⟨Z580,Z4675,Z580,Z580⟩,⟨(R u93 Z1534 93),Z5663,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z6600 u64 64),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3543,(R Z7380 u108 108),Z3543,Z3543⟩⟩,⟨⟨(R Z985 u84 84),Z5020,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1799,Z6012,Z1799,Z1799⟩,⟨(R u124 Z2662 124),(R Z6771 u40 40),(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3771,(R (R Z7477 u16 16) u80 80),Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3855,(R Z7532 u108 108),(R u65 Z20 65)⟩,⟨(R u93 Z1077 93),Z5092,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1840 u40 40),Z6080,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨Z2770,Z6800,Z2770,Z2770⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z4186,(R Z7752 u108 108),(R (R Z188 u72 72) u84 84)⟩,⟨Z1212,(R Z5352 u84 84),Z1212,Z1212⟩,⟨(R u109 Z2121 109),Z6284,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3033 124),Z6954,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z486,Z4490,Z486,Z486⟩,⟨(R u124 (R u92 Z1446 92) 124),Z5526,(R u124 (R u92 Z1446 92) 124),(R u124 (R u92 Z1446 92) 124)⟩,⟨(R u109 Z2316 109),Z6456,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3392,(R (R Z7192 u16 16) u80 80),Z3392,Z3392⟩⟩,⟨⟨(R Z719 u80 80),(R Z4942 u84 84),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R Z1627 u16 16) u28 28),Z5720,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u49 Z2524 49),Z6656,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3633,(R (R Z7417 u16 16) u80 80),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3884,(R Z7577 u64 64),(R u1 Z37 1)⟩,⟨Z1128,Z5121,Z1128,Z1128⟩,⟨Z1871,(R Z6136 u7 7),Z1871,Z1871⟩,⟨Z2828,(R Z6821 u40 40),Z2828,Z2828⟩⟩,⟨⟨(R u8 Z258 8),(R Z4290 u84 84),(R (R Z7797 u40 40) u108 108),(R u8 Z258 8)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),(R Z5389 u84 84),(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨Z2180,(R (R (R Z6324 u16 16) u80 80) u108 108),Z2180,Z2180⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7059 u7 7),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z509,Z4535,Z509,Z509⟩,⟨(R u93 Z1488 93),Z5580,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2333 45),(R Z6492 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3455,(R (R Z7294 u16 16) u80 80),Z3455,Z3455⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4967,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5802,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2556 113),(R Z6713 u7 7),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3684,(R (R (R Z7445 u16 16) u40 40) u80 80),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4083,Z7647,(R u65 Z69 65)⟩,⟨Z1148,Z5150,Z1148,Z1148⟩,⟨Z1954,Z6178,Z1954,Z1954⟩,⟨(R u49 Z2901 49),(R Z6855 u64 64),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R Z299 u72 72),Z4351,(R (R Z7832 u64 64) u108 108),(R Z299 u72 72)⟩,⟨(R u92 Z1344 92),Z5443,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R Z2212 u47 47),Z6362,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3246,(R (R (R Z7080 u7 7) u16 16) u80 80),Z3246,Z3246⟩⟩,⟨⟨Z554,Z4603,Z554,Z554⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5620,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨Z2435,(R Z6570 u40 40),Z2435,Z2435⟩,⟨Z3503,(R Z7325 u108 108),Z3503,Z3503⟩⟩,⟨⟨Z942,Z4996,Z942,Z942⟩,⟨Z1756,Z5982,Z1756,Z1756⟩,⟨(R u113 Z2603 113),Z6752,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3739,(R (R (R Z7463 u16 16) u40 40) u80 80),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4134,(R Z7668 u108 108),(R u65 Z127 65)⟩,⟨Z1193,(R Z5321 u84 84),Z1193,Z1193⟩,⟨(R u39 Z1989 39),(R (R Z6234 u16 16) u80 80),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u124 Z2987 124),(R Z6883 u64 64),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4434,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1386,Z5474,Z1386,Z1386⟩,⟨Z2251,Z6412,Z2251,Z2251⟩,⟨Z3324,(R (R Z7138 u7 7) u108 108),Z3324,Z3324⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4706,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5673,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u113 Z2506 113),(R Z6608 u40 40),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3572,Z7395,Z3572,Z3572⟩⟩,⟨⟨Z992,Z5036,Z992,Z992⟩,⟨(R Z1812 u103 103),Z6022,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2682 49),(R Z6778 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3794,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3868,(R Z7547 u108 108),(R u65 Z24 65)⟩,⟨Z1095,Z5097,Z1095,Z1095⟩,⟨Z1850,Z6090,Z1850,Z1850⟩,⟨(R Z2783 u120 120),(R Z6805 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),(R Z4256 u84 84),Z7760,(R (R Z192 u72 72) u84 84)⟩,⟨(R u56 Z1216 56),(R Z5362 u84 84),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2144,(R (R Z6296 u16 16) u80 80),Z2144,Z2144⟩,⟨Z3051,(R Z6975 u108 108),Z3051,Z3051⟩⟩,⟨⟨Z496,Z4511,Z496,Z496⟩,⟨(R u124 (R u92 Z1455 92) 124),Z5536,(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u109 Z2320 109),(R Z6464 u40 40),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3399,(R (R Z7198 u16 16) u80 80),Z3399,Z3399⟩⟩,⟨⟨(R (R u15 (R (R Z745 u7 7) u13 13) 15) u16 16),(R Z4951 u84 84),(R (R u15 (R (R Z745 u7 7) u13 13) 15) u16 16),(R (R u15 (R (R Z745 u7 7) u13 13) 15) u16 16)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5737,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2528 49),(R Z6672 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3642,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3947,(R Z7606 u40 40),(R u1 Z41 1)⟩,⟨Z1135,Z5128,Z1135,Z1135⟩,⟨(R u109 Z1905 109),(R Z6146 u7 7),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6826,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z281,Z4314,(R Z7804 u40 40),Z281⟩,⟨(R u93 Z1286 93),(R Z5411 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2185 u108 108),(R (R Z6332 u16 16) u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7066 u7 7),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u15 Z518 15),Z4551,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u93 Z1492 93),Z5598,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z6540 u40 40),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3462,(R (R (R Z7299 u16 16) u40 40) u80 80),Z3462,Z3462⟩⟩,⟨⟨Z905,Z4973,Z905,Z905⟩,⟨Z1712,Z5856,Z1712,Z1712⟩,⟨Z2575,(R Z6731 u7 7),Z2575,Z2575⟩,⟨Z3719,(R (R Z7449 u16 16) u80 80),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4096,(R Z7651 u64 64),(R u1 Z90 1)⟩,⟨(R Z1171 u7 7),Z5158,(R Z1171 u7 7),(R Z1171 u7 7)⟩,⟨Z1962,Z6188,Z1962,Z1962⟩,⟨(R u113 Z2934 113),(R (R Z6862 u40 40) u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z4374,(R Z7850 u64 64),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u92 Z1348 92),Z5453,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2235,(R Z6374 u108 108),Z2235,Z2235⟩,⟨Z3261,(R Z7101 u7 7),Z3261,Z3261⟩⟩,⟨⟨(R Z561 u79 79),Z4620,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u29 Z1508 29),Z5638,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64),Z6578,(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64)⟩,⟨Z3521,(R Z7335 u40 40),Z3521,Z3521⟩⟩,⟨⟨Z954,Z5003,Z954,Z954⟩,⟨Z1762,Z5996,Z1762,Z1762⟩,⟨(R u113 Z2613 113),Z6758,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3759,(R (R (R (R Z7467 u16 16) u40 40) u64 64) u80 80),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z139,Z4147,(R Z7681 u64 64),Z139⟩,⟨Z1197,(R Z5328 u84 84),Z1197,Z1197⟩,⟨(R (R (R u39 (R Z2002 u7 7) 39) u40 40) u47 47),Z6244,(R (R (R u39 (R Z2002 u7 7) 39) u40 40) u47 47),(R (R (R u39 (R Z2002 u7 7) 39) u40 40) u47 47)⟩,⟨Z3018,(R Z6892 u7 7),Z3018,Z3018⟩⟩,⟨⟨Z455,Z4450,Z455,Z455⟩,⟨(R u92 Z1391 92),Z5493,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2260,(R Z6420 u40 40),Z2260,Z2260⟩,⟨Z3328,(R (R Z7148 u7 7) u40 40),Z3328,Z3328⟩⟩,⟨⟨(R u92 Z605 92),Z4907,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u29 Z1566 29),Z5688,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2510 113),(R Z6616 u40 40),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3594,(R (R (R Z7403 u16 16) u40 40) u80 80),Z3594,Z3594⟩⟩,⟨⟨Z999,Z5046,Z999,Z999⟩,⟨(R Z1817 u103 103),(R Z6030 u7 7),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2719 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3823,(R (R Z7486 u16 16) u80 80),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3876,Z7554,(R u65 Z28 65)⟩,⟨Z1107,Z5105,Z1107,Z1107⟩,⟨Z1857,(R Z6108 u7 7),Z1857,Z1857⟩,⟨Z2787,(R Z6811 u108 108),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z221 65),(R Z4266 u84 84),(R (R Z7775 u40 40) u64 64),(R u65 Z221 65)⟩,⟨(R u56 (R u8 Z1220 8) 56),(R Z5367 u84 84),(R u56 (R u8 Z1220 8) 56),(R u56 (R u8 Z1220 8) 56)⟩,⟨Z2151,(R (R Z6304 u16 16) u80 80),Z2151,Z2151⟩,⟨(R u124 (R u92 Z3085 92) 124),(R (R Z7009 u40 40) u108 108),(R u124 (R u92 Z3085 92) 124),(R u124 (R u92 Z3085 92) 124)⟩⟩,⟨⟨Z501,Z4520,Z501,Z501⟩,⟨(R u29 Z1470 29),Z5552,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2324 109),Z6472,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3422,Z7233,Z3422,Z3422⟩⟩,⟨⟨(R (R u15 (R (R Z750 u7 7) u13 13) 15) u47 47),Z4955,(R (R u15 (R (R Z750 u7 7) u13 13) 15) u47 47),(R (R u15 (R (R Z750 u7 7) u13 13) 15) u47 47)⟩,⟨(R u92 Z1645 92),Z5754,(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R u49 Z2532 49),Z6690,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3656,(R (R (R Z7427 u16 16) u80 80) u108 108),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4066,(R (R Z7617 u64 64) u108 108),(R u1 Z45 1)⟩,⟨Z1139,Z5137,Z1139,Z1139⟩,⟨Z1931,(R Z6158 u7 7),Z1931,Z1931⟩,⟨(R u56 Z2844 56),Z6842,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z291,Z4326,(R (R Z7811 u40 40) u64 64),Z291⟩,⟨Z1307,Z5430,Z1307,Z1307⟩,⟨Z2189,(R (R Z6342 u16 16) u80 80),Z2189,Z2189⟩,⟨Z3211,(R (R (R Z7070 u7 7) u16 16) u80 80),Z3211,Z3211⟩⟩,⟨⟨Z528,Z4564,Z528,Z528⟩,⟨(R u93 Z1496 93),Z5603,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2357 109),Z6548,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3467,(R (R Z7304 u16 16) u80 80),Z3467,Z3467⟩⟩,⟨⟨Z926,Z4981,Z926,Z926⟩,⟨Z1736,Z5964,Z1736,Z1736⟩,⟨(R u49 Z2579 49),(R Z6736 u7 7),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3726,(R (R (R Z7453 u16 16) u40 40) u80 80),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4104,Z7656,(R u1 Z103 1)⟩,⟨Z1177,Z5177,Z1177,Z1177⟩,⟨Z1968,(R Z6204 u40 40),Z1968,Z1968⟩,⟨(R u62 Z2952 62),Z6869,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R (R u8 (R Z374 u7 7) 8) u16 16),Z4398,(R (R u8 (R Z374 u7 7) 8) u16 16),(R (R u8 (R Z374 u7 7) 8) u16 16)⟩,⟨Z1360,Z5458,Z1360,Z1360⟩,⟨(R Z2239 u108 108),Z6382,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3300,(R Z7113 u7 7),Z3300,Z3300⟩⟩,⟨⟨Z565,Z4656,Z565,Z565⟩,⟨(R u93 Z1528 93),Z5656,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2482 u108 108),Z6586,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3531,Z7367,Z3531,Z3531⟩⟩,⟨⟨Z962,Z5011,Z962,Z962⟩,⟨(R u39 Z1782 39),(R Z6004 u108 108),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2617 113),Z6765,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3763,(R (R (R Z7471 u16 16) u80 80) u108 108),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z4154,(R Z7734 u108 108),(R u8 Z148 8)⟩,⟨Z1201,(R Z5335 u84 84),Z1201,Z1201⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6256,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R Z3023 u60 60),(R (R Z6934 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z471,Z4467,Z471,Z471⟩,⟨(R u92 Z1395 92),Z5510,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R Z2267 u60 60),Z6428,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3337,(R (R Z7154 u7 7) u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4911,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1580 93),Z5701,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2514 113),(R Z6630 u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3614,(R (R Z7407 u16 16) u80 80),Z3614,Z3614⟩⟩,⟨⟨Z1008,(R Z5077 u84 84),Z1008,Z1008⟩,⟨Z1822,Z6046,Z1822,Z1822⟩,⟨Z2734,(R (R Z6787 u16 16) u80 80),Z2734,Z2734⟩,⟨Z3829,Z7492,Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3850,Z7506,(R u1 Z11 1)⟩,⟨Z1065,Z5089,Z1065,Z1065⟩,⟨Z1833,(R Z6074 u108 108),Z1833,Z1833⟩,⟨(R u62 (R u56 Z2749 56) 62),Z6794,(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨Z161,Z4170,(R (R Z7747 u40 40) u64 64),Z161⟩,⟨(R u8 Z1209 8),(R Z5345 u84 84),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u109 Z2110 109),Z6276,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3030 124),(R (R Z6944 u16 16) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z478,Z4478,Z478,Z478⟩,⟨(R u92 Z1442 92),Z5521,(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u109 Z2313 109),Z6444,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3357,(R Z7180 u40 40),Z3357,Z3357⟩⟩,⟨⟨Z714,Z4920,Z714,Z714⟩,⟨(R u93 Z1594 93),Z5716,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2519 113),(R Z6648 u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3619,(R (R Z7414 u16 16) u80 80),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3881,Z7572,(R u65 Z34 65)⟩,⟨Z1121,Z5117,Z1121,Z1121⟩,⟨(R Z1868 u108 108),(R Z6122 u7 7),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u56 (R u39 Z2797 39) 56),(R Z6817 u64 64),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨Z244,(R Z4278 u84 84),(R Z7793 u64 64),Z244⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),(R Z5377 u84 84),(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨Z2170,(R (R (R Z6318 u16 16) u40 40) u80 80),Z2170,Z2170⟩,⟨(R u124 (R u92 Z3096 92) 124),(R (R (R Z7038 u7 7) u16 16) u80 80),(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩,⟨⟨Z506,Z4532,Z506,Z506⟩,⟨(R u93 Z1485 93),Z5571,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2330 45),Z6484,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3451,(R Z7282 u64 64),Z3451,Z3451⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4961,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5782,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2553 113),(R Z6708 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3679,(R (R Z7432 u16 16) u80 80),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4079,Z7643,(R u65 Z66 65)⟩,⟨Z1145,Z5143,Z1145,Z1145⟩,⟨(R Z1948 u40 40),Z6172,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R u56 (R Z2865 u40 40) 56) u64 64),(R Z6849 u108 108),(R (R u56 (R Z2865 u40 40) 56) u64 64),(R (R u56 (R Z2865 u40 40) 56) u64 64)⟩⟩,⟨⟨(R Z296 u72 72),Z4344,(R (R Z7829 u64 64) u108 108),(R Z296 u72 72)⟩,⟨(R Z1330 u28 28),Z5437,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2209,Z6352,Z2209,Z2209⟩,⟨Z3242,(R (R (R Z7076 u7 7) u16 16) u80 80),Z3242,Z3242⟩⟩,⟨⟨Z542,Z4595,Z542,Z542⟩,⟨(R u29 Z1501 29),Z5616,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2409 109),Z6560,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3496,(R Z7313 u108 108),Z3496,Z3496⟩⟩,⟨⟨(R Z933 u84 84),Z4992,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1752,Z5976,Z1752,Z1752⟩,⟨(R u49 Z2590 49),(R Z6742 u7 7),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3735,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4128 u84 84),(R Z7663 u40 40),(R u65 Z118 65)⟩,⟨Z1183,(R Z5316 u84 84),Z1183,Z1183⟩,⟨Z1974,Z6220,Z1974,Z1974⟩,⟨(R u124 Z2975 124),(R Z6877 u64 64),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),Z4426,(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨(R Z1381 u28 28),Z5467,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2246,Z6402,Z2246,Z2246⟩,⟨Z3319,(R (R Z7130 u7 7) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4690,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1553,Z5666,Z1553,Z1553⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z6602 u40 40) u108 108),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3564,(R (R Z7382 u64 64) u108 108),Z3564,Z3564⟩⟩,⟨⟨(R Z986 u84 84),Z5023,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1800,Z6016,Z1800,Z1800⟩,⟨(R u124 Z2668 124),(R Z6772 u108 108),(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3773,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3857,Z7533,(R u65 Z21 65)⟩,⟨(R u93 Z1082 93),Z5093,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1845,Z6082,Z1845,Z1845⟩,⟨Z2779,Z6801,Z2779,Z2779⟩⟩,⟨⟨(R Z189 u72 72),Z4187,(R (R Z7753 u64 64) u108 108),(R Z189 u72 72)⟩,⟨(R u8 Z1213 8),(R Z5353 u84 84),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u109 Z2122 109),Z6286,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3034 124),Z6959,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z489,Z4494,Z489,Z489⟩,⟨(R u124 (R u92 Z1449 92) 124),Z5532,(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨(R u109 Z2317 109),Z6458,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3393,(R (R (R Z7194 u16 16) u40 40) u80 80),Z3393,Z3393⟩⟩,⟨⟨(R Z720 u80 80),(R Z4945 u84 84),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5724,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u49 Z2525 49),Z6664,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3637,(R (R Z7418 u16 16) u80 80),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3885,Z7592,(R u1 Z38 1)⟩,⟨Z1132,Z5122,Z1132,Z1132⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z6138 u7 7) u40 40),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2831,(R Z6822 u108 108),Z2831,Z2831⟩⟩,⟨⟨(R u8 Z261 8),(R Z4292 u84 84),(R (R Z7798 u40 40) u108 108),(R u8 Z261 8)⟩,⟨Z1254,(R Z5398 u84 84),Z1254,Z1254⟩,⟨Z2182,(R (R Z6326 u16 16) u80 80),Z2182,Z2182⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7060 u7 7) u40 40),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z510,Z4536,Z510,Z510⟩,⟨(R u93 Z1489 93),Z5587,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2334 45),Z6534,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3456,(R (R Z7295 u16 16) u80 80),Z3456,Z3456⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4968,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5806,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2557 113),Z6719,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3688,(R (R (R Z7446 u16 16) u80 80) u108 108),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4086,Z7648,(R u65 Z70 65)⟩,⟨Z1155,Z5151,Z1155,Z1155⟩,⟨Z1956,Z6180,Z1956,Z1956⟩,⟨(R u49 Z2902 49),(R (R Z6856 u40 40) u108 108),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z4352,Z7834,(R (R Z347 u72 72) u79 79)⟩,⟨(R u92 Z1345 92),Z5444,(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨Z2229,Z6364,Z2229,Z2229⟩,⟨Z3258,(R (R (R (R Z7081 u7 7) u16 16) u64 64) u80 80),Z3258,Z3258⟩⟩,⟨⟨Z558,Z4604,Z558,Z558⟩,⟨(R u29 Z1505 29),Z5624,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R (R Z2456 u40 40) u47 47) u64 64),(R Z6572 u40 40),(R (R (R Z2456 u40 40) u47 47) u64 64),(R (R (R Z2456 u40 40) u47 47) u64 64)⟩,⟨Z3506,Z7326,Z3506,Z3506⟩⟩,⟨⟨Z943,Z4997,Z943,Z943⟩,⟨Z1759,Z5984,Z1759,Z1759⟩,⟨(R u113 Z2604 113),Z6755,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3741,(R (R (R Z7464 u16 16) u40 40) u80 80),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4138,(R (R Z7672 u64 64) u108 108),(R u65 Z128 65)⟩,⟨Z1194,(R Z5322 u84 84),Z1194,Z1194⟩,⟨(R (R (R u39 Z1998 39) u40 40) u47 47),(R (R Z6236 u16 16) u80 80),(R (R (R u39 Z1998 39) u40 40) u47 47),(R (R (R u39 Z1998 39) u40 40) u47 47)⟩,⟨(R u124 Z2988 124),(R Z6884 u7 7),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4442,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u92 Z1388 92),Z5475,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2253,Z6414,Z2253,Z2253⟩,⟨Z3325,(R Z7139 u7 7),Z3325,Z3325⟩⟩,⟨⟨Z593,Z4707,Z593,Z593⟩,⟨(R u29 Z1557 29),Z5674,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2507 113),(R Z6610 u40 40),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3575,(R (R Z7398 u16 16) u80 80),Z3575,Z3575⟩⟩,⟨⟨Z993,Z5037,Z993,Z993⟩,⟨(R Z1813 u103 103),Z6024,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2688 49),(R (R Z6779 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3797,(R (R Z7483 u16 16) u80 80),Z3797,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3873,(R Z7550 u108 108),(R u65 Z25 65)⟩,⟨Z1096,Z5101,Z1096,Z1096⟩,⟨Z1851,(R Z6098 u64 64),Z1851,Z1851⟩,⟨(R (R Z2784 u120 120) u126 126),Z6806,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),(R Z4258 u84 84),(R Z7762 u64 64),(R (R Z193 u72 72) u84 84)⟩,⟨(R u56 (R u8 Z1217 8) 56),(R Z5363 u84 84),(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨Z2145,(R (R Z6298 u16 16) u80 80),Z2145,Z2145⟩,⟨(R u124 Z3079 124),Z6980,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z497,Z4513,Z497,Z497⟩,⟨(R u124 (R u92 Z1458 92) 124),Z5537,(R u124 (R u92 Z1458 92) 124),(R u124 (R u92 Z1458 92) 124)⟩,⟨(R u109 Z2321 109),(R Z6466 u108 108),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3412,(R (R Z7199 u16 16) u80 80),Z3412,Z3412⟩⟩,⟨⟨(R (R (R u15 (R (R Z746 u7 7) u13 13) 15) u16 16) u47 47),Z4952,(R (R (R u15 (R (R Z746 u7 7) u13 13) 15) u16 16) u47 47),(R (R (R u15 (R (R Z746 u7 7) u13 13) 15) u16 16) u47 47)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5738,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2529 49),Z6674,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3644,(R (R Z7424 u16 16) u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4050,(R Z7612 u108 108),(R u1 Z42 1)⟩,⟨Z1136,Z5131,Z1136,Z1136⟩,⟨(R u109 Z1906 109),(R Z6150 u7 7),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2837 u103 103) u120 120),Z6827,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z282,Z4316,(R (R Z7807 u40 40) u64 64),Z282⟩,⟨(R u93 Z1287 93),Z5420,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2186 u108 108),(R (R Z6334 u16 16) u80 80),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z7067 u7 7) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u15 Z519 15),Z4552,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u93 Z1493 93),Z5599,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2338 45),(R Z6542 u108 108),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3463,(R (R (R Z7300 u16 16) u80 80) u108 108),Z3463,Z3463⟩⟩,⟨⟨Z906,Z4974,Z906,Z906⟩,⟨Z1733,Z5954,Z1733,Z1733⟩,⟨(R u49 Z2576 49),(R Z6732 u7 7),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3721,(R (R Z7450 u16 16) u80 80),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4098,(R Z7653 u108 108),(R u1 Z91 1)⟩,⟨(R Z1172 u7 7),Z5160,(R Z1172 u7 7),(R Z1172 u7 7)⟩,⟨Z1963,Z6196,Z1963,Z1963⟩,⟨(R u113 Z2939 113),(R Z6863 u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z4378,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u92 Z1349 92),Z5454,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R Z2236 u108 108),(R Z6376 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3263,(R Z7109 u7 7),Z3263,Z3263⟩⟩,⟨⟨Z562,Z4652,Z562,Z562⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5646,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),Z6580,(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64)⟩,⟨Z3525,(R Z7355 u108 108),Z3525,Z3525⟩⟩,⟨⟨Z958,Z5005,Z958,Z958⟩,⟨Z1763,(R Z5998 u40 40),Z1763,Z1763⟩,⟨(R u113 Z2614 113),Z6759,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3760,(R (R (R Z7468 u16 16) u80 80) u108 108),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z141,Z4148,Z7683,Z141⟩,⟨Z1198,(R Z5329 u84 84),Z1198,Z1198⟩,⟨Z2067,Z6246,Z2067,Z2067⟩,⟨Z3019,(R (R Z6894 u7 7) u108 108),Z3019,Z3019⟩⟩,⟨⟨Z459,Z4451,Z459,Z459⟩,⟨(R u92 Z1392 92),Z5494,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R Z2263 u60 60),(R Z6422 u108 108),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3331,(R (R (R Z7151 u7 7) u40 40) u64 64),Z3331,Z3331⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4908,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5692,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2511 113),(R Z6620 u40 40),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3595,(R (R (R Z7404 u16 16) u80 80) u108 108),Z3595,Z3595⟩⟩,⟨⟨Z1001,Z5050,Z1001,Z1001⟩,⟨Z1818,Z6034,Z1818,Z1818⟩,⟨(R u113 Z2720 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3826,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3877,Z7555,(R u65 Z29 65)⟩,⟨Z1108,Z5108,Z1108,Z1108⟩,⟨Z1860,(R (R (R Z6110 u7 7) u16 16) u80 80),Z1860,Z1860⟩,⟨(R u56 Z2789 56),Z6812,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4270 u84 84),(R Z7779 u108 108),(R u65 Z227 65)⟩,⟨(R u56 (R u8 Z1221 8) 56),(R Z5368 u84 84),(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨Z2152,(R (R Z6310 u16 16) u80 80),Z2152,Z2152⟩,⟨(R u124 (R u92 Z3087 92) 124),(R Z7017 u108 108),(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩,⟨⟨Z502,Z4526,Z502,Z502⟩,⟨(R u29 Z1474 29),Z5553,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2325 109),Z6474,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3427,(R (R Z7265 u40 40) u108 108),Z3427,Z3427⟩⟩,⟨⟨Z830,Z4956,Z830,Z830⟩,⟨(R u92 Z1650 92),Z5756,(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨(R u113 Z2549 113),Z6692,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3671,(R (R Z7428 u16 16) u80 80),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4070,Z7618,(R u65 Z62 65)⟩,⟨Z1140,Z5138,Z1140,Z1140⟩,⟨Z1942,(R Z6162 u7 7),Z1942,Z1942⟩,⟨(R u56 Z2847 56),Z6843,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z292,Z4328,(R (R Z7814 u40 40) u64 64),Z292⟩,⟨Z1315,Z5432,Z1315,Z1315⟩,⟨Z2197,(R (R Z6344 u16 16) u80 80),Z2197,Z2197⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z7072 u7 7) u16 16) u80 80),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u15 Z530 15),Z4571,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u93 Z1497 93),Z5607,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2359 109),Z6550,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3488,(R (R Z7305 u16 16) u80 80),Z3488,Z3488⟩⟩,⟨⟨Z927,Z4985,Z927,Z927⟩,⟨Z1737,Z5966,Z1737,Z1737⟩,⟨(R u49 Z2586 49),(R Z6738 u7 7),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3729,(R (R (R Z7454 u16 16) u80 80) u108 108),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4118,(R Z7659 u64 64),(R u1 Z104 1)⟩,⟨Z1179,Z5178,Z1179,Z1179⟩,⟨Z1969,(R Z6206 u108 108),Z1969,Z1969⟩,⟨(R u62 Z2953 62),Z6871,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R (R (R u8 (R Z375 u7 7) 8) u16 16) u40 40),Z4402,(R (R (R u8 (R Z375 u7 7) 8) u16 16) u40 40),(R (R (R u8 (R Z375 u7 7) 8) u16 16) u40 40)⟩,⟨Z1374,Z5459,Z1374,Z1374⟩,⟨(R Z2240 u108 108),Z6386,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 Z3309 124),(R Z7114 u7 7),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z567,Z4670,Z567,Z567⟩,⟨(R u93 Z1529 93),Z5657,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6588,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3536,(R Z7369 u64 64),Z3536,Z3536⟩⟩,⟨⟨Z979,Z5014,Z979,Z979⟩,⟨(R u39 Z1783 39),Z6006,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨Z2628,Z6766,Z2628,Z2628⟩,⟨Z3764,(R (R (R Z7472 u16 16) u80 80) u108 108),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z4155,(R Z7740 u64 64),(R u8 Z152 8)⟩,⟨(R u8 Z1204 8),(R Z5339 u84 84),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6260,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R Z3024 u60 60),(R (R (R Z6938 u16 16) u40 40) u80 80),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z472,Z4469,Z472,Z472⟩,⟨(R u92 Z1396 92),Z5512,(R u92 Z1396 92),(R u92 Z1396 92)⟩,⟨(R Z2268 u60 60),Z6430,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3339,(R (R (R Z7157 u7 7) u64 64) u108 108),Z3339,Z3339⟩⟩,⟨⟨Z671,Z4912,Z671,Z671⟩,⟨(R u93 Z1581 93),Z5708,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2515 113),(R Z6632 u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3615,(R (R Z7409 u16 16) u80 80),Z3615,Z3615⟩⟩,⟨⟨(R Z1010 u28 28),(R Z5079 u84 84),(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨Z1826,Z6054,Z1826,Z1826⟩,⟨(R u62 (R u56 Z2736 56) 62),(R (R Z6788 u16 16) u80 80),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩,⟨Z3830,(R Z7494 u108 108),Z3830,Z3830⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28552 ok28552)
